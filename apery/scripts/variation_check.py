"""Check (7), (8), and (9) independently in F_p[w,s]/(Phi_5(w),s^5)."""
from math import comb
from sys import argv

ZERO=(0,0,0,0)
ONE=(1,0,0,0)
a=(0,1,-1,0)
b=(-1,-1,-1,-2)    # w^4-w^3
d=tuple(b[i]-v for i,v in enumerate((1,1,2,1)))    # b - (w²-w⁴)
e=tuple(a[i]-v for i,v in enumerate((0,-1,0,1)))   # a - (w³-w)
v=(0,0,1,1)
unit=(ONE,ZERO,ZERO,ZERO,ZERO)

def run(p):
    def add(x,y):
        return tuple((i+j)%p for i,j in zip(x,y))
    def sc(m,x):
        return tuple(m*i%p for i in x)
    def mul(x,y):
        t=[0]*5
        for i,u in enumerate(x):
            for j,z in enumerate(y):
                t[(i+j)%5]+=u*z
        return tuple((u-t[4])%p for u in t[:4])
    def step(x,k,lin,divide=False):
        y=[]
        if divide:
            inv=pow(k,-1,p)
            for i,r in enumerate(x):
                y.append(sc(inv,add(r,sc(-1,mul(lin,y[i-1]))) if i else r))
        else:
            for i,r in enumerate(x):
                y.append(add(sc(k,r),mul(lin,x[i-1])) if i else sc(k,r))
        return y
    pref=unit
    Y=[]
    for n in range(p):
        if n:
            pref=step(step(pref,n,a),n,b)
            pref=step(step(pref,n,add(a,sc(-1,d)),True),n,add(b,sc(-1,e)),True)
        term=[sc((-1)**n,r) for r in pref]
        total=term[:]
        for k in range(1,n+1):
            term=step(step(term,n+k,a),n+k,b)
            term=step(step(term,k,d,True),k,e,True)
            term=[sc((k-n-1)*pow(k,-1,p),r) for r in term]
            total=[add(x,y) for x,y in zip(total,term)]
        Y.append(total)
    B=[sum(comb(n,k)**2*comb(n+k,k) for k in range(n+1))%p for n in range(p)]
    DD=sum((-1)**j*B[j]**2 for j in range(p))%p
    plus=sum(j*(-1)**j*B[j-1]*(2*B[j]-B[j-1]) for j in range(1,p))
    minus=sum(j*(-1)**j*B[j]*(B[j]+2*B[j-1]) for j in range(1,p))
    assert (2*plus-DD)%p==(2*minus+DD)%p==0
    for n,row in enumerate(Y):
        assert row[0]==sc(B[n],ONE) and row[1]==ZERO, (p,n)
    assert Y[0][4]==ZERO and Y[1][4]==add(sc(35,v),sc(-20,ONE))
    assert add(sc(3,Y[-1][4]),Y[-2][4])==add(sc(10,v),sc(5,ONE))
    for n in range(1,p-1):
        z=add(add(sc((n+1)**2,Y[n+1][4]),sc(-11*n*(n+1)-3,Y[n][4])),sc(-n*n,Y[n-1][4]))
        invn=pow(n*n,-1,p)
        invp=pow((n+1)**2,-1,p)
        corr=add(sc(invp*B[n+1],add(sc(10,ONE),sc(-15,v))),sc((invn+invp)*B[n],add(sc(10,v),sc(-10,ONE))))
        assert add(z,add(corr,sc(-5*invn*B[n-1],ONE)))==ZERO, (p,n)
    print(f'p={p}: {p} coefficients, {p-2} interior equations, both endpoints',flush=True)

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    for prime in map(int,argv[1:] or (7,11,13,17,19,23,29,31,37,41,43)):
        run(prime)
