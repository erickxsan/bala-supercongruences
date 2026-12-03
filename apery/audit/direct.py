"""Direct coefficient of exp(N sum c_i x^i/i), WSL Python and system GMP."""
from ctypes import CDLL, byref, create_string_buffer, c_ulong, c_size_t
from math import comb, factorial

lib = CDLL("libgmp.so.10")
def convolution(a,b,n,q):
    if len(a)==1:
        return [(a[0]*x)%q for x in b[:n+1]]
    width = ((min(len(a),len(b))*(q-1)**2).bit_length()+7)//8
    def encode(seq):
        return b"".join(x.to_bytes(width,"little") for x in seq)
    raw1,raw2=encode(a),encode(b)
    values=[(c_ulong*4)() for _ in range(3)]
    for v in values: lib.__gmpz_init(v)
    try:
        for v,data in zip(values,(raw1,raw2)):
            lib.__gmpz_import(v,c_size_t(len(data)),-1,c_size_t(1),0,c_size_t(0),data)
        lib.__gmpz_mul(values[2],values[0],values[1])
        raw=create_string_buffer(len(raw1)+len(raw2))
        lib.__gmpz_export(raw,None,-1,c_size_t(1),0,c_size_t(0),values[2])
        data=raw.raw
        return [int.from_bytes(data[j*width:(j+1)*width],"little")%q
                for j in range(min(n+1,len(a)+len(b)-1))]
    finally:
        for v in values: lib.__gmpz_clear(v)

def inputs(n,q):
    a,b=1,3
    out=[[0],[0]]
    for i in range(1,n+1):
        for seq,x in zip(out,((b+2*a)//5,(2*b-a)//5)):
            seq.append(x%q)
        a,b=b,((11*i*(i+1)+3)*b+i*i*a)//(i+1)**2
    return out

def unit(x,p):
    h=0
    while x%p==0: x//=p; h+=1
    return h,x

def coefficient(c,n,p,K):
    q=p**K
    d=n
    h,base=unit(n,p)
    assert base<p
    step=1
    carry=[1]
    while True:
        # Degree i at this layer represents the original degree i*step.
        layer=[0]+[(base*c[i*step]*pow(i,-1,q))%q if i%p else 0 for i in range(1,d+1)]
        exp=[1]+[0]*d
        power=[1]
        for k in range(1,d+1):
            if h and k*(h*(p-1)-1)>=K*(p-1): break
            v,f=unit(factorial(k),p)
            keep_term=h*k-v<K
            power=convolution(power,layer,d,q)
            if keep_term:
                factor=p**(h*k-v)*pow(f,-1,q)%q
                exp=[(x+factor*y)%q for x,y in zip(exp,power)]
        product=convolution(carry,exp,d,q)
        if h==0:return product[d]
        carry=product[::p]
        step*=p; d//=p; h-=1

def literal(n,minus):
    c=[0]+[sum(comb(i,j)*comb(i-1,j)*comb(i+j-(not minus),j)
            for j in range(i)) for i in range(1,n+1)]
    a=[1]
    for k in range(1,n+1):
        value=n*sum(c[j]*a[k-j] for j in range(1,k+1))
        assert value%k==0
        a.append(value//k)
    return a[-1]

if __name__=="__main__":
    samples=[[1,1,7,64,647,6901,76120,859216,9863303,114689746,1347186307],
             [1,1,9,91,985,11101,128475,1515032,18116825,218988046,2669804209]]
    for sign,target in enumerate(samples):
        assert [literal(i,sign) for i in range(len(target))]==target
    for p,top,bases in [(7,4,[1,2,3,4,5,6]),(11,4,[1,2,3]),(13,4,[1,2,3]),
                        (17,3,[1,2]),(19,3,[1,2]),(23,2,[1,2,3])]:
        K=3*top+1
        rows=inputs(max(bases)*p**top,p**K)
        for base in bases:
            prev=[literal(base,j) for j in range(2)]
            for r in range(1,top+1):
                N=base*p**r
                now=[coefficient(c,N,p,K) for c in rows]
                if N<120: assert now==[literal(N,j)%p**K for j in range(2)]
                delta=[(y-x)%p**K for x,y in zip(prev,now)]
                assert all(z%p**(3*r)==0 for z in delta),(p,base,r,delta)
                print(p,base,r,*[z//p**(3*r)%p for z in delta],flush=True)
                prev=now

    for prime in (7,11,13):
        for multiplier in (prime-1,prime,prime+1,prime+2):
            for sign in (0,1):
                assert (literal(prime*multiplier,sign)-literal(multiplier,sign))%prime**3==0
    print("24 literal checks near the first carry")