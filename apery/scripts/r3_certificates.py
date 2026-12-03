"""Exact certificates for the proof of Theorem C (all heights) in the paper.
Eight independent blocks; run with `python3 r3_certificates.py`."""
import sys as _sys, pathlib as _pl
_sys.path.insert(0, str(_pl.Path(__file__).resolve().parent))

# --- block 1 ---
from math import isqrt
def primes(b):
    return [p for p in range(7,b+1) if all(p%j for j in range(2,isqrt(p)+1))]
def jets(p):
    m=p**3
    def block(t,x,y):
        out=[]
        for j in range(1,p):
            k=p*t+j
            x,y=((11*(k-1)*k+3)*x+(k-1)**2*y)*pow(k,-2,m)%m,x
            out.append(((x+2*y)%m,(2*x-y)%m))
        return out
    def pair(t,A,B):
        out=[0,0]
        for j,(a,b) in enumerate(zip(A,reversed(B)),1):
            den=pow(p*t+j,-2,m)
            for z in (0,1):
                out[z]+=a[z]*b[z]*den
        return [x% m for x in out]
    A=block(0,1,0)
    K=pair(0,A,block(-1,1,0))
    L=pair(0,A,block(-1,0,1))
    S=pair(1,block(1,1,0),block(-2,1,0))
    h=sum(pow(j,-2,m) for j in range(1,p))%m
    for sig,sign in enumerate((1,-1)):
        assert (2*K[sig]+sign*5*h)%m==0,(p,sig,"constant")
        assert L[sig]==0 and S[sig]==K[sig],(p,sig,"quadratic")



# --- block 2 ---
from math import comb, isqrt
from functools import lru_cache
import sys
sys.dont_write_bytecode = True
from certificate import matrix_levels, evaluate

def mm(a,b,m):
    x,y,z,w=a
    i,j,k,l=b
    return ((x*i+y*k)%m,(x*j+y*l)%m,(z*i+w*k)%m,(z*j+w*l)%m)

def tr(a):
    return a[0],a[2],a[1],a[3]

def newton(rows,m):
    d=[]
    while rows:
        d.append(rows[0])
        rows=[tuple((y-x)%m for x,y in zip(a,b)) for a,b in zip(rows,rows[1:])]
    return d

def sample(d,x,m):
    weights=[comb(x,i)%m for i in range(min(len(d),x+1))]
    return tuple(sum(w*t[j] for w,t in zip(weights,d))%m for j in range(8))

def shells(p,r,K,levels):
    old=[]
    for e in range(1,r+1):
        k=K-2*(r-e)
        m=p**k
        D=p**(r-e)-1
        polys=levels[e-1]
        @lru_cache(None)
        def pref(b):
            out=[(1,0,0,1)]
            for j in range(p-1):
                n=p*b+j
                den=pow((n+1)**2,-1,m)
                A=tuple(den*evaluate(f,n,m)%m for f in polys)
                out.append(mm(A,out[-1],m))
            return out
        rows=[]
        for b in range(k if e<r else 1):
            U,V=pref(b),pref(D-b)
            sums=[[0]*4 for _ in range(2)]
            for a in range(p):
                if a:
                    den=pow((p*b+a)**2,-1,m)
                    for sig,(u,v) in enumerate(((1,2),(2,-1))):
                        T,R=U[a],V[p-a]
                        x,y=u*T[0]+v*T[2],u*T[1]+v*T[3]
                        z,w=u*R[0]+v*R[2],u*R[1]+v*R[3]
                        for j,t in enumerate((x*z,x*w,y*z,y*w)):
                            sums[sig][j]+=den*t
                if old:
                    co=sample(old,p*b+a,p**(k-2))
                    for sig in (0,1):
                        t=mm(tr(U[a]),mm(co[4*sig:4*sig+4],V[p-1-a],m),m)
                        for j in range(4):
                            sums[sig][j]+=p*p*t[j]
            rows.append(tuple(x%m for row in sums for x in row))
        old=newton(rows,m)
    return old[0][0],old[0][4]  # 25 I_r

def certificate(p,r):
    assert r>=2 and p>=7 and all(p%i for i in range(2,isqrt(p)+1))
    K=3*r-1
    lv=matrix_levels(p,r-1,K)
    lo=shells(p,r-1,K,lv)
    hi=shells(p,r,K,lv)
    modulus=p**K
    delta=[(a-b)*pow(25,-1,modulus)%modulus for a,b in zip(hi,lo)]
    assert all(x%p**(K-1)==0 for x in delta),(p,r,delta)
    return tuple(x//p**(K-1) for x in delta)


# --- block 3 ---
def direct_checks():
    from fractions import Fraction as Fr
    from math import comb
    def bs(n):
        b=[1,3]
        for i in range(1,n):
            a,d=(11*i*(i+1)+3)*b[-1]+i*i*b[-2],(i+1)**2
            assert a%d==0
            b.append(a//d)
        return b
    for p in (7,11,13,17,19,23,29,31):
        N=3*p**3 if p<=13 else 3*p**2
        b=bs(N)
        h=Fr(sum((Fr(1,j*j) for j in range(1,p)),Fr()),p)
        for t in range(1,N//p+1):
            n=p*t
            for u,v,w in ((1,2,b[t-1]),(2,-1,-b[t])):
                dx=Fr(u*(b[n]-b[t])+v*(b[n-1]-b[t-1]),5*n**3)-h*w/2
                assert dx.numerator%p**2==0 and dx.denominator%p!=0
        for r in range(1,4 if p<=13 else 3):
            for n in (1,2,3):
                N0=n*p**r; M=N0//p
                def F(i,L):
                    return b[i]*b[L-i]+b[i-1]*b[L-i-1]
                for i in range(1,N0):
                    if i%p:
                        assert F(i,N0)%p**r==0
                for j in range(1,M):
                    e=0; q=j
                    while q%p==0:
                        e+=1; q//=p
                    if e<r-1:
                        assert (F(p*j,N0)-F(j,M))%p**(r+2*e+2)==0
    for p,r in ((7,2),(7,3),(7,4),(11,3),(13,3)):
        K=3*r
        b=bs(p**r)
        levels=matrix_levels(p,r-1,K)
        for s in (r-1,r):
            n=p**s; m=p**K
            for sig,(u,v) in enumerate(((1,2),(2,-1))):
                c=[u*b[i]+v*b[i-1] for i in range(1,n)]
                total=0
                for i in range(1,n):
                    t=i; a=0
                    while t%p==0:
                        t//=p;a+=1
                    total+=p**(2*(s-1-a))*pow(t,-2,m)*c[i-1]*c[n-i-1]
                assert total%m==shells(p,s,K,levels)[sig]
    for p in (7,11,13):
        for z in (0,1,2):
            for j in range(1,p):
                T=p*z+1+j
                L=min(7,T)
                for l in range(1,L+1):
                    A=Fr(comb(p*(T+l),p*l),comb(T+l,l))
                    h=sum((Fr(1,k*k*p) for k in range(1,p)),Fr())
                    err=(A-1)/(T*l*(T+l))+p**3*h/2
                    assert err.numerator%p**5==0 and err.denominator%p!=0
    print("Direct input, termwise trace, independent shell sums and binomial lift: PASS.")

direct_checks()
ps=primes(5000)
for p in ps:
    jets(p)
assert len(ps)==666
print(len(ps), "primes, last", ps[-1])
for p,d in ((7,20),(11,14),(13,12),(17,11),(19,11),(23,9),(29,9),
            (31,9),(37,8),(41,8),(43,8)):
    for r in range(3,d+1):
        print(p,r,certificate(p,r),flush=True)
# Independent adjacent-shell certificate for the additional primes through 997.
for p in primes(997):
    if p>101:
        certificate(p,3)


# --- block 4 ---
from fractions import Fraction as Q
class R:
    # m,s,w,h,g,x coordinates; only the first three are reduced.
    def __init__(self,t=0):
        self.a=t.a if isinstance(t,R) else (t if isinstance(t,dict) else ({(0,)*6:Q(t)} if t else {}))
    def __add__(self,b):
        d=self.a.copy()
        for k,v in R(b).a.items(): d[k]=d.get(k,0)+v
        return R({k:v for k,v in d.items() if v})
    __radd__=__add__
    def __neg__(self):return R({k:-v for k,v in self.a.items()})
    def __sub__(self,b):return self+-R(b)
    def __rsub__(self,b):return R(b)+-self
    def __mul__(self,b):
        d={}
        for (i,j,w,h,g,x),u in self.a.items():
            for (I,J,W,H,G,X),v in R(b).a.items():
                if i+I>=3 or j+J>=5:continue
                e=(w+W)%5
                for f,c in ([(e,1)] if e<4 else [(f,-1) for f in range(4)]):
                    k=i+I,j+J,f,h+H,g+G,x+X
                    d[k]=d.get(k,0)+c*u*v
        return R({k:v for k,v in d.items() if v})
    __rmul__=__mul__
    def __pow__(self,n):
        ans=R(1)
        for _ in range(n):ans=ans*self
        return ans
    def inv(self):
        c=self.a[(0,)*6]
        a=1-self*(1/c)
        assert all(k[0]+k[1]>0 for k in a.a)
        return sum(a**i for i in range(7))*(1/c)
    def __truediv__(self,b):return self*R(b).inv()
    def __rtruediv__(self,b):return R(b)*self.inv()
    def cf(self,pos,d):
        return R({k[:pos]+(0,)+k[pos+1:]:v for k,v in self.a.items() if k[pos]==d})
def symbol(i):
    return R({tuple(int(i==j) for j in range(6)):Q(1)})
m,s,w,h,g,x=map(symbol,range(6))
def q(i):return s*(w**(i%5)-w**((2*i)%5))
a,b=q(1),q(4)
d,e=b-q(2),a-q(3)
A,B=m+a-1,m+b-1
K=(A-d)*(B-e)
P=K/(A*B)
D=(x+d)*(x+e)
N=(x+A)*(x+B)
cols=[x*D,(x-m)*N-x*D,x*(x-m)*N-(x-1)*x*D,(x-m)*(x+1-m)/(1-m)]
rows=[[c.cf(5,i) for c in cols] for i in (1,2,3)]
for i in range(3):
    j=next(j for j in range(i,3) if rows[j][i].a.get((0,)*6))
    rows[j],rows[i]=rows[i],rows[j]
    piv=rows[i][i].inv()
    rows[i]=[v*piv for v in rows[i]]
    for j in range(3):
        if j!=i:
            mul=rows[j][i]
            rows[j]=[y-mul*z for y,z in zip(rows[j],rows[i])]
u,l,ww=[row[-1] for row in rows]
bstar=-3+5*m+5*m*m
RR=-bstar-K*u
KJ=K*m*(l*A*B-1)
assert all(i+j>=2 for i,j,*rest in RR.a)
assert all(i>=1 and i+j>=3 for i,j,*rest in KJ.a)
def ga(t):
    L=-m*m*h*t/2-m*h*t**2/2-m*m*g*t**3/2-m*g*t**4/4
    return 1+L+L**2/2
G=ga(a)*ga(b)/(ga(a-d)*ga(b-e))
F=(m+a)*(m+b)*ga(m+a)*ga(m+b)/((2*m+a-1)*(2*m+b-1)*ga(d)*ga(e))
z=3*h/2
sumf=1+(m+a)*(m+b)*(m*h+(m+a+b-d-e)*z)
tail=1/((1+d)*(1+e))+(m+a)*(m+b)*(-10-5*m+3*m*h+(2*m+a+b)*(3*z-20)-(m+d+e)*3*z+15*(d+e))
Y=G*(RR*sumf-P+K*l+K*(u-l-(m-1)*ww)*F-KJ*tail)
eta=10*(w**2+w**3-1)
res=-(1-m)**2*Y.cf(1,4)+(eta-5*bstar)/(1-m)**2+5*eta*m*h/4
assert not res.a,res.a
print("Endpoint lift to p^3: PASS")


# --- block 5 ---
def check_cycle(p):
    # F_p[u]/(u^2-d0) as pairs; arithmetic including reciprocal is exact.
    d0=next(j for j in range(2,p) if pow(j,(p-1)//2,p)==p-1)
    class F:
        def __init__(self,a,b=0):
            self.a,self.b=(a.a,a.b) if isinstance(a,F) else (a%p,b%p)
        def __add__(self,y):
            y=F(y);return F(self.a+y.a,self.b+y.b)
        __radd__=__add__
        def __neg__(self):return F(-self.a,-self.b)
        def __sub__(self,y):return self+-F(y)
        def __rsub__(self,y):return F(y)+-self
        def __mul__(self,y):
            y=F(y);return F(self.a*y.a+d0*self.b*y.b,self.a*y.b+self.b*y.a)
        __rmul__=__mul__
        def __truediv__(self,y):
            y=F(y);return self*F(y.a,-y.b)*pow((y.a*y.a-d0*y.b*y.b)%p,-1,p)
        def __rtruediv__(self,y):return F(y)/self
        def __pow__(self,n):
            r=F(1)
            for _ in range(n):r=r*self
            return r
        def __bool__(self):return bool(self.a or self.b)
        def __eq__(self,y):return not(self-F(y))
    def det(a):
        if len(a)==1:return a[0][0]
        return sum((-1)**j*c*det([row[:j]+row[j+1:] for row in a[1:]])
                   for j,c in enumerate(a[0]))
    z=F(2,1)
    w=next(j for j in range(2,p) if pow(j,5,p)==1)
    a,b,d,e=(w-pow(w,2,p))%p,(pow(w,4,p)-pow(w,3,p))%p,0,0
    d=(b-(w**2-w**4))%p;e=(a-(w**3-w))%p
    roots=[v for v in range(p) if (v*v-v-1)%p==0]
    assert len(roots)==2
    columns=[]
    for v in roots:
        y=v*z; g=F(1); values=[]
        for j in range(-1,p+1):
            n=z+j; f=F(1); S=F(0)
            for k in range(p):
                S+=f
                f=f*(y+k-n)*(y+k+n+1+a)*(y+k+n+1+b)/((1+y+k)*(1+y+k+d)*(1+y+k+e))
            assert f==1
            values.append(g*S)
            g=-g*(n+1)*(n+1+a+y)*(n+1+b+y)/((n+1-y)*(n+1+a-d)*(n+1+b-e))
        assert values[-1]*values[0]==values[-2]*values[1]
        columns.append(values)
    assert columns[0][0]*columns[1][1]!=columns[1][0]*columns[0][1]
    for j in range(p):
        n=z+j; rows=[]
        for k in range(5):
            D=(k-n-1)*(k+n+a)*(k+n+b)
            rows.append([D*(k+1)**i-k**(i+1)*(k+d)*(k+e) for i in range(3)]
                 +[-(k+n+1+a)*(k+n+1+b)*(k+n+a)*(k+n+b),-D,-(k-n)*(k-n-1)])
        U,V,W=[(-1)**i*det([r[:i]+r[i+1:] for r in rows]) for i in (3,4,5)]
        G=U*(n+1+a-d)*(n+1+b-e)
        for Y in columns:
            err=G*(n+a-d)*(n+b-e)*Y[j+2]+(n+1)*V*(n+a-d)*(n+b-e)*Y[j+1]+n*(n+1)*W*Y[j]
            assert not err,(p,j)
    print("Cyclic solutions and all contiguous equations: PASS",p)

for p in (11,31,41):
    check_cycle(p)


# --- block 6 ---
def direct_period(p):
    # Exact polynomial numerators and denominators in F_p[z], before truncation.
    from functools import lru_cache
    class P:
        def __init__(self,x=0):
            if isinstance(x,P): self.v=x.v;return
            v=[x] if isinstance(x,int) else list(x)
            v=[a%p for a in v]
            while v and v[-1]==0:v.pop()
            self.v=v
        def __add__(self,x):
            a=self.v;b=P(x).v
            return P([a[i]+b[i] for i in range(min(len(a),len(b)))]+(a if len(a)>len(b) else b)[min(len(a),len(b)):])
        __radd__=__add__
        def __neg__(self):return P([-a for a in self.v])
        def __sub__(self,x):return self+-P(x)
        def __rsub__(self,x):return P(x)+-self
        def __mul__(self,x):
            a=self.v;b=P(x).v;c=[0]*(len(a)+len(b))
            for i,u in enumerate(a):
                if u:
                    for j,v in enumerate(b):c[i+j]+=u*v
            return P(c)
        __rmul__=__mul__
        def __pow__(self,n):
            a=P(1)
            for i in range(n):a=a*self
            return a
    def jet(f,g):
        h=next(i for i,x in enumerate(g.v) if x)
        assert not any(f.v[:h])
        a=f.v[h:]+[0]*5;b=g.v[h:]+[0]*5;out=[]
        for i in range(5):
            out.append((a[i]-sum(b[j]*out[i-j] for j in range(1,i+1)))*pow(b[0],-1,p)%p)
        return out
    z=P([0,1]); w=next(i for i in range(2,p) if pow(i,5,p)==1)
    count=0; nonzero=0
    for t in range(min(p,9)):
        a=z*(t*(w-w**2));b=z*(t*(w**4-w**3))
        d=b-z*(t*(w**2-w**4));e=a-z*(t*(w**3-w))
        mat=[P(1),P(0),P(0),P(1)];den=P(1)
        for j in range(p):
            n=j+z;rows=[]
            for k in range(5):
                D=(k-n-1)*(k+n+a)*(k+n+b)
                rows.append([D*(k+1)**i-k**(i+1)*(k+d)*(k+e) for i in range(3)]
                    +[-(k+n+1+a)*(k+n+1+b)*(k+n+a)*(k+n+b),-D,-(k-n)*(k-n-1)])
            @lru_cache(None)
            def det(cols):
                if not cols:return P(1)
                k=len(cols)-1
                return sum((-1)**(k+i)*rows[k][j]*det(cols[:i]+cols[i+1:]) for i,j in enumerate(cols))
            U,V,W=[(-1)**i*det(tuple(j for j in range(6) if j!=i)) for i in (3,4,5)]
            prod=(n+a-d)*(n+b-e)
            g=U*(n+1+a-d)*(n+1+b-e)*prod
            if not g.v:break
            A=-(n+1)*V*prod;B=-n*(n+1)*W
            x,y,u,v=mat;mat=[A*x+B*u,A*y+B*v,g*x,g*y];den=den*g
        else:
            js=[jet(f,den) for f in mat]
            assert all(J[1]==J[2]==J[4]==0 for J in js),(p,t,js)
            nonzero+=int(any(J[3] for J in js));count+=1
    assert count>=3 and nonzero>0
    print("Direct period polynomials:",p,count,"specializations;",nonzero,"with nonzero cubic term")

for p in (11,31,41):direct_period(p)


# --- block 7 ---
def height_four_local(p):
    m=p**4
    h2=sum(pow(j,-2,m) for j in range(1,p))%m
    def block(t,x,y):
        out=[]
        for j in range(1,p):
            n=p*t+j
            x,y=(((11*n*(n-1)+3)*x+(n-1)**2*y)*pow(n,-2,m))%m,x
            out.append((x+2*y)*pow(5,-1,m)%m)
        return out
    values=[]
    for t in range(4):
        A=[block(t,1,0),block(t,0,1)]
        B=[block(-1-t,1,0),block(-1-t,0,1)]
        mat=[]
        for i,j in ((0,0),(0,1),(1,0),(1,1)):
            f=sum(x*y*pow(p*t+d,-2,m) for d,(x,y) in enumerate(zip(A[i],reversed(B[j])),1))
            if i==j==0:f+=h2*pow(10,-1,m)
            f%=m
            assert f%p**3==0
            mat.append(f//p**3)
        values.append(tuple(mat))
    def mat_digit(j):
        return tuple(sum(values[i][k]*lag(j,i) for i in range(4))%p for k in range(4))
    def lag(j,i):
        a=1
        for e in range(4):
            if i!=e:a=a*(j-e)*pow(i-e,-1,p)%p
        return a
    # Scale p origins from the polynomial matrix A_1. Both arrays contain the two coordinates.
    mod=p**6; A1=matrix_levels(p,1,6)[1]
    low=[(1,0)]; high=[(1,0)]
    for j in range(1,p):
        x,y=low[-1]; k=pow(j,-2,mod)
        low.append(((k*((11*(j-1)*j+3)*x+(j-1)**2*y))%mod,x))
        x,y=high[-1]
        a,b,c,d=(evaluate(f,j-1,mod) for f in A1)
        high.append((k*(a*x+b*y)%mod,k*(c*x+d*y)%mod))
    S=T=0
    for j in range(p):
        x,y=low[j];w,v=low[p-1-j];a,b,c,d=mat_digit(j)
        S=(S+x*(a*w+b*v)+y*(c*w+d*v))%p
        if j:
            X,Y=high[j]
            err=((X+2*Y-x-2*y)*pow(5,-1,mod)
                 -p*p*h2*pow(2,-1,mod)*j**3*y)%mod
            # h2 was needed mod p^4 before the division by p^5.
            assert err%p**5==0
            R=err//p**5*pow(j,-2,p)%p
            q,v=low[p-j]; T=(T+2*R*(q+2*v)*pow(5,-1,p))%p
    D=sum((-1)**i*x*x for i,(x,y) in enumerate(low))%p
    assert D*D*(S+T)%p==0,(p,S,T,D)
    return S,T,D

def centered_digit(p,s):
    # Evaluate W_(s-1) at b=d=-1/2 with unit first column.
    e=s-1; P=p**e; q=p*P; m=p**(2*e+s+1)
    levels=matrix_levels(p,e,2*e+s+1); b=-pow(2,-1,m)%m
    def array(t,a,x,y):
        if not a:return [(x+2*y)*pow(5,-1,m)%m]
        out=[]
        for j in range(p):
            n=p*t+j
            if j:
                A,B,C,D=(evaluate(f,n-1,m) for f in levels[a-1])
                h=pow(n,-2,m); x,y=h*(A*x+B*y)%m,h*(C*x+D*y)%m
            out.extend(array(n,a-1,x,y))
        return out
    large,small=array(b,e+1,1,0),array(b,e,1,0)
    L=[0]*q;H=[0]*P
    for i in range(1,q):
        z=q*b+i; f=1
        while z%p==0:z//=p;f*=p
        w=(P//f)*pow(z,-1,m)
        val=large[i]-(small[i//p] if i%p==0 else 0)
        L[i]=w*val%m
        if i%p==0:H[i//p]=w*w*val%m
    total=(sum(x*y for x,y in zip(L[1:],L[:0:-1]))*pow(2,-1,m)
           -sum(x*y for x,y in zip(H[1:],small[:0:-1])))%m
    assert total%(P*P*p**s)==0
    return total//(P*P*p**s)

def endpoint_checks():
    for p,r in ((7,4),(11,3),(13,3),(17,3)):
        N=p**r; mod=p**(3*r+5)
        b=[1,3]
        for n in range(1,N):
            b.append(((11*n*(n+1)+3)*b[n]+n*n*b[n-1])//(n+1)**2)
        prev=0
        for s in range(1,r+1):
            P=p**s; x=0;tw=0
            for i in range(1,P):
                f=1
                while i%(p*f)==0:f*=p
                weight=(P//f)**2*pow(i//f,-2,mod)%mod
                y,z=b[i]%mod,b[i-1]%mod
                n=(-1)**i*(2*y*y+3*y*z-2*z*z)
                x=(x+weight*(2*n+5))%mod
                tw=(tw+weight*n)%mod
            diff=(x-prev)%mod
            assert diff%p**(3*s+1)==0
            if s==1:oldtw=0
            td=(tw-oldtw)%mod
            assert td%p**(3*s)==0
            W=centered_digit(p,s)
            assert (td//p**(3*s)+50*W)%p==0
            prev=x;oldtw=tw
    print("Bilateral endpoint and centered digit: PASS")

endpoint_checks()
for p in primes(997):height_four_local(p)
def digit_D(p):
    x,y,total=1,0,2
    inv=[0,1]
    for j in range(1,p//2+1):
        if j>1:inv.append(-(p//j)*inv[p%j]%p)
        u=inv[j];v=(j-1)*u%p
        x,y=((11*v+3*u*u)*x+v*v*y)%p,x
        total+=(1 if j==p//2 else 2)*(-1)**j*x*x
    return total%p
assert all(digit_D(p)==height_four_local(p)[2] for p in primes(101))
# Optional independent reproduction of the larger D search in pure Python.
# The 500000 run used the same half-digit recurrence in compiled integer arithmetic.
# print([p for p in primes(500000) if digit_D(p)==0])


# --- block 8 ---
def independent_fourth():
    for p in (7,11):
        M=p**3;N=p*M;m=p**4
        b=[1,3];c=[0,1]
        for n in range(1,N):
            b.append(((11*n*(n+1)+3)*b[n]+n*n*b[n-1])//(n+1)**2)
            c.append((b[-1]+2*b[-2])//5)
        h2=sum(pow(j,-2,m) for j in range(1,p))%m
        def res(j):
            f=1;t=j
            while t%p==0:f*=p;t//=p
            dx=(c[p*j]-c[j])//(p*p*f*f)
            return (dx*pow(t,-2,m)-h2*pow(2,-1,m)*j*(b[j-1]%m))%m
        rho=[res(j) for j in range(1,M)]
        for j,val in enumerate(rho,1):
            assert val%p**3==0
            assert val//p**3==(0 if j%p==0 else b[j//p]*(rho[j%p-1]//p**3)%p)
        E=sum((b[t]%m)*(b[M-1-t]%m) for t in range(M))
        E1=sum((b[t]%p)*(b[M//p-1-t]%p) for t in range(M//p))
        U=sum((c[j]%m)*(c[N-j]%m)*pow(j,-2,m) for j in range(1,N) if j%p)
        S,T,D=height_four_local(p)
        assert (U+h2*E*pow(10,-1,m)-p**3*E1*S)%m==0
        assert (2*sum(x*(c[M-j]%p) for j,x in enumerate(rho,1))-p**3*E1*T)%m==0
    print("Both separate contributions at the fourth height and the residual Lucas law: PASS")

independent_fourth()
def check_triangular_formula():
    from fractions import Fraction as F
    def at(q,m):return q.numerator*pow(q.denominator,-1,m)%m
    for p in (7,11,13,17,19):
        for s in (1,2,3):
            n=p**s;mod=p*n**3
            def total(m):
                P=1;v=0
                for j in range(1,m+1):
                    f=1;t=j
                    while t%p==0:f*=p;t//=p
                    x=m//f*pow(t,-1,mod)%mod
                    R=(1-x)*(1+4*x)*pow(1+x,-1,mod)%mod
                    A=x*x*(3+4*x)*pow(1+2*x,-1,mod)%mod
                    v=(v+P*A)%mod;P=P*R%mod
                return v
            # r1=2 and [x^2]log R=-8; F2=3, F(1)=7/3.
            h=sum(pow(i,-2,p*p) for i in range(1,p))%(p*p)//p
            rhs=h*at( (1+3*F(2,2))*3+(-8-1)*F(7,3), p)
            assert (total(n)-total(n//p)-n**3*rhs)%mod==0
    print("Independent triangular identity: PASS")

check_triangular_formula()
def check_endpoint_jets(p,smax):
    from variation_check import ZERO,ONE,a,b,d,e,v,unit
    reference=None
    for s in range(1,smax+1):
        m=p**s;mod=p*m**3
        def sc(k,x):return tuple(k*u%mod for u in x)
        def add(x,y):return tuple((u+w)%mod for u,w in zip(x,y))
        def mul(x,y):
            z=[0]*5
            for i,u in enumerate(x):
                if u:
                    for j,w in enumerate(y):z[(i+j)%5]+=u*w
            return tuple((t-z[4])%mod for t in z[:4])
        def step(S,k,lin,inv=False):
            ans=[]
            for i,r in enumerate(S):
                if inv:
                    assert k==1
                    ans.append(add(r,sc(-1,mul(lin,ans[-1]))) if i else r)
                else:ans.append(add(sc(k,r),mul(lin,S[i-1])) if i else sc(k,r))
            return ans
        def prod(S,T):
            return [tuple(sum(mul(S[k],T[j-k])[i] for k in range(j+1))%mod
                          for i in range(4)) for j in range(5)]
        def ep(n):
            P=G=hi=lo=unit
            harmonic=0; tr=0
            bn=[1,3]
            for j in range(1,n):
                bn.append(((11*j*(j+1)+3)*bn[j]+j*j*bn[j-1])//(j+1)**2)
            for j in range(1,n+1):
                q=j;f=1
                while q%p==0:f*=p;q//=p
                x=n//f*pow(q,-1,mod)%mod
                L=step(step(P,1,sc(x,d),True),1,sc(x,e),True)
                Q=step(step(L,1+x,sc(x,a)),1+x,sc(x,b))
                T=step(step(L,1,a),1,b)
                hi=[add(r,sc(-x,t)) for r,t in zip(hi,Q)]
                lo=[add(r,sc(x*x*(1-x),t)) for r,t in zip(lo,T)]
                P=[sc(1-x,t) for t in Q]
                prev=G
                G=step(step(G,1,sc(x,a)),1,sc(x,b))
                G=step(step(G,1,sc(x,add(a,sc(-1,d))),True),1,sc(x,add(b,sc(-1,e))),True)
                if j<n:
                    h,k=bn[j]%mod,bn[j-1]%mod
                    harmonic+=x*x
                    tr+=(-1)**j*x*x*(2*h*h+3*h*k-2*k*k)
            hi=[sc(-1,t) for t in prod(G,hi)]
            lo=prod(prev,lo)
            B,C=bn[n],bn[n-1]
            assert hi[0]==sc(B,ONE) and lo[0]==sc(C,ONE)
            eta=add(sc(10,v),sc(-10,ONE));alpha=add(sc(10,ONE),sc(-15,v))
            edge=add(add(sc(-C,hi[4]),sc(B,lo[4])),add(sc(-C*B,alpha),sc(-C*C,eta)))
            assert sc(2,edge)==sc(tr,eta)
            return [u for S in (hi,lo) for t in S for u in t],(2*tr+5*harmonic)%mod
        high,X=ep(m);low,Y=ep(m//p)
        diff=[(u-vv)%mod for u,vv in zip(high,low)]
        assert all(w%m**3==0 for w in diff)
        digit=tuple(w//m**3 for w in diff)
        if reference is None: reference=digit
        assert digit==reference and X==Y
    print("All forty jet coordinates and both Wronskian endpoints: PASS",p,smax)

for p,s in ((7,4),(11,3),(13,3),(17,2),(19,2)):
    check_endpoint_jets(p,s)
