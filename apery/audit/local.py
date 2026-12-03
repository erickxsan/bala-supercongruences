"""Independent local identities. Fractions or indicated finite rings only."""
from fractions import Fraction as Q
from math import comb
from direct import unit

def vp(x,p):
    x=Q(x)
    return unit(abs(x.numerator),p)[0]-unit(x.denominator,p)[0] if x else float("inf")

def residue(x,m):
    x=Q(x)
    return x.numerator*pow(x.denominator,-1,m)%m

def Barray(n):
    out=[1,3]
    for i in range(1,n):out.append(((11*i*(i+1)+3)*out[i]+i*i*out[i-1])//(i+1)**2)
    return out

def row(b,x,y):
    return Q(b+2*x,5) if y==0 else Q(2*b-x,5)

def block(p,P,b,d):
    def side(P,b):
        hi,lo=[],[]
        for size,arr in [(p*P,hi),(P,lo)]:
            x,y=1,0
            for j in range(size):
                arr.append(row(x,y,0))
                t=size*b+j
                x,y=((11*t*(t+1)+3)*x+t*t*y)/(t+1)**2,x
        L=[0]+[(hi[i]-(0 if i%p else lo[i//p]))/(p*P*b+i) for i in range(1,p*P)]
        H=[0]+[(hi[p*j]-lo[j])/(p*(P*b+j))**2 for j in range(1,P)]
        return L,H,lo
    L,H,_=side(P,b); other,_,lo=side(P,d)
    return sum(x*y for x,y in zip(L[1:],other[:0:-1]))/2-sum(H[j]*lo[P-j] for j in range(1,P))

def local(p):
    B=Barray(3*p**3)
    h=sum(Q(1,p*i*i) for i in range(1,p))
    D=sum((-1)**j*B[j]**2 for j in range(p))%p
    for n in range(1,3*p):
        for sign in (0,1):
            assert row(B[n],B[n-1],sign)==sum(comb(n,j)*comb(n-1,j)*comb(n+j-1+sign,j) for j in range(n))
    for e in (0,1):
        for m in (p,2*p,p*p):
            def form(scale,j):
                def v(n):return (B[n],B[n-1] if n else 0)
                return sum(x*y for x,y in zip(v(scale*j),v(scale*(m-j))))
            for j in range(m+1):
                x=form(p**e,j)
                assert vp(j*j*x,p)>=vp(m,p)
                if e==0 or m*p**(e+1)<len(B):
                    assert vp(j*j*(form(p**(e+1),j)-x),p)>=vp(m,p)+3*(e+1)
    for A in [p,2*p,p*p,p*p+1]:
        for k in range(1,A):
            q=Q(comb(p*A,p*k),comb(A,k))
            assert vp((q-1)/(A*k*(A-k))+p**3*h/2,p)>=5
    for sign in (0,1):
        c=[0]+[row(B[i],B[i-1],sign) for i in range(1,len(B))]
        def H(j):return (c[p*j]-c[j])/(p*j)**2
        def J(M):
            L=lambda i:(c[i]-(c[i//p] if i%p==0 else 0))/i
            return H(M)-sum(H(j)*c[M-j] for j in range(1,M))+sum(L(i)*L(p*M-i) for i in range(1,p*M))/2
        def I(N,r):
            return sum(p**(2*r-2)*c[i]*c[N-i]/i**2 for i in range(1,N) if vp(i,p)<r) if r else 0
        def residual(j):
            y=B[j-1] if not sign else -B[j]
            return (H(j)-p*h*j*y/2)/p**3
        for j in range(1,3*p*p+1):
            assert vp(residual(j),p)>=vp(j,p) # follows with room from the two-digit bound
            y=B[j-1] if not sign else -B[j]
            assert vp(c[p*j]-c[j]-(p*j)**3*h*y/2,p)>=3*(1+vp(j,p))+2
            if not sign and j%p: assert vp(residual(j)-B[j//p]*residual(j%p),p)>=1
        for M in [1,2,p,2*p,p*p,2*p*p]:
            r=1+vp(M,p)
            z=J(M)
            assert vp(z,p)>=r
            assert vp(I(p*M,r)-I(M,r-1)+2*p**(2*r-2)*(z-H(M)),p)>=3*r-2
        if sign:continue
        def V(n):
            return sum(Q(2*(-1)**i*(2*B[i]**2+3*B[i]*B[i-1]-2*B[i-1]**2)+5,i*i) for i in range(1,n))
        for s in (1,2):
            n=p**s; delta=V(n)-Q(V(n//p),p*p)
            mid=block(p,n//p,Q(-1,2),Q(-1,2))
            assert vp(mid,p)>=s
            assert vp(J(n)/n-D*(mid/n-h/20),p)>=1
            assert vp(J(n)+D*delta/100,p)>=s+1
            assert vp(delta,p)>=s+1
        assert vp(V(p),p)>=3
    print("local R1-R3, input, centered/bilateral and residual",p,flush=True)

def triangular(p):
    h=sum(Q(1,p*i*i) for i in range(1,p))
    for a in (-2,1,3):
        # R=(1-x)(1+a*x); includes r1=0.
        b=a-1; r2=-a-Q(b*b,2)
        for s in (1,2,3):
            n=p**s; mod=p*n**3
            def total(m):
                prod=G=1; v=0
                for k in range(1,m+1):
                    x=residue(Q(m,k),mod)
                    f=x*x*(1+2*x)*pow(1+x,-1,mod)
                    v=(v+prod*f)%mod
                    prod=prod*((1-x)*(1+a*x))%mod
                    if k<m:G=G*(1+a*x)%mod
                return v,G
            (v,g),(w,f)=total(n),total(n//p)
            assert (v-w-residue(n**3*h*((1+Q(3*b,2))+(r2-Q(b,2))*Q(3,2)),mod))%mod==0
            assert (g-f-residue(-n**3*h*Q(a*a+a,2),mod))%mod==0
    print("R13 R14 generic families",p,flush=True)

def fourth():
    # Unscaled terminating hypergeometric expression, fresh finite-field computation.
    q=1009+22 # 1031 prime =1 mod 5
    B=Barray(72)
    def mul(f,g):
        return [sum(f[j]*g[i-j] for j in range(i+1))%q for i in range(5)]
    def factor(x,a):return [x%q,a%q,0,0,0]
    def rat(x,a,y,b):
        r=[pow(y,-1,q)]
        for _ in range(4):r.append(-b*r[-1]*r[0]%q)
        return mul(factor(x,a),r)
    for w in [j for j in range(2,q) if pow(j,5,q)==1]:
        A=lambda j:(w**(j%5)-w**(2*j%5))%q
        a,b=A(1),A(4); d,e=b-A(2),a-A(3)
        eta=10*(w*w+w**3-1); alpha=10-15*(w*w+w**3)
        def Y(j):
            pref=factor((-1)**j,0); t=factor(1,0); acc=t[:]
            for k in range(1,j+1):
                pref=mul(pref,mul(rat(k,a,k,a-d),rat(k,b,k,b-e)))
                t=mul(t,mul(rat(j+k,a,k,d),rat(j+k,b,k,e)))
                t=[u*(k-j-1)*pow(k,-1,q)%q for u in t]
                acc=[(x+y)%q for x,y in zip(acc,t)]
            return mul(pref,acc)
        for n in range(1,72,2):
            T=sum((-1)**i*(2*B[i]**2+3*B[i]*B[i-1]-2*B[i-1]**2)*pow(i,-2,q) for i in range(1,n))
            X,Y0=Y(n),Y(n-1)
            assert (B[n]-X[0])%q==0
            assert (eta*n*n*T+2*n**4*(B[n-1]*X[4]-B[n]*Y0[4])+2*(alpha*B[n]*B[n-1]+eta*B[n-1]**2))%q==0
    print("R15 unscaled terminating 3F2: 36 odd lengths x 4 roots",flush=True)

if __name__=="__main__":
    for p in (7,11,13):local(p)
    for p in (7,11,13,17):triangular(p)
    fourth()

def endpoint_hypothesis():
    from math import prod
    h=sum(Q(1,7*j*j) for j in range(1,7))
    f=lambda x:x**3*prod(j*x-7 for j in range(1,7))/(1+342*x)
    r=lambda x:1-x*x
    value=0
    prefix=1
    for j in range(1,8):
        x=Q(7,j)
        value+=prefix*f(x)
        prefix*=r(x)
    discrepancy=(value-f(Q(1)))/343+h*f(Q(1))
    assert discrepancy==Q(383,35)
    print("R13 with only a nonzero denominator at 1: residual",discrepancy)

if __name__=="__main__":endpoint_hypothesis()
