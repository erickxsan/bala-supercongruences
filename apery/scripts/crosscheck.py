"""Independent exact checks on the matrix recursion and the two scaled kernels."""
from fractions import Fraction
from math import comb
from certificate import matrix_levels, evaluate


def ct(n):
    return sum(comb(n,k)**2*comb(n+k,k) for k in range(n+1))


def apery(n):
    B = [1,3]
    for i in range(1,n):
        q,r = divmod((11*i*(i+1)+3)*B[-1]+i*i*B[-2], (i+1)**2)
        assert r == 0
        B.append(q)
    return B


def residue(x, m):
    return x.numerator*pow(x.denominator,-1,m) % m


for p in [7,11,29]:
    digits = 8
    mod = p**digits
    levels = matrix_levels(p,2,digits)
    for e in [1,2]:
        for t in [0,1,p-1]:
            for v in [(1,0),(0,1)]:
                cur,prev = map(Fraction,v)
                for i in range(p**e*t,p**e*(t+1)):
                    cur,prev = ((11*i*(i+1)+3)*cur+i*i*prev)/(i+1)**2,cur
                for row,x in enumerate([cur,prev]):
                    f = levels[e][2*row+int(v==(0,1))]
                    assert evaluate(f,t,mod) == residue(x*(t+1)**2,mod)
    print('rational matrix products:',p,flush=True)

for p,s,h in [(7,0,1),(7,1,2),(7,2,2),(7,3,1),(11,2,1),(29,1,2)]:
    P = p**s
    M = P*h
    N = p*M
    B = apery(N)
    assert B[:21] == [ct(i) for i in range(21)] if N>=20 else B == [ct(i) for i in range(N+1)]
    for u,v in [(1,2),(2,-1)]:
        c = [0]+[(u*B[i]+v*B[i-1])//5 for i in range(1,N+1)]
        assert all(5*c[i] == u*B[i]+v*B[i-1] for i in range(1,N+1))
        mod = p**(s+1)
        def L(i):
            return residue(Fraction(c[i]-(c[i//p] if i%p==0 else 0),i),mod)
        def H(i):
            return residue(Fraction(c[p*i]-c[i],(p*i)**2),mod)
        value = 2*H(M)+sum(L(i)*L(N-i) for i in range(1,N))
        value -= 2*sum(H(i)*c[M-i] for i in range(1,M))
        assert value % mod == 0
    print('direct J by integer recurrence:',p,s,h,flush=True)

