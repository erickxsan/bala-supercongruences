"""Single-block height certificate, using the pure-power reduction in the section."""
from array import array
from math import isqrt
from certificate import matrix_levels, evaluate


def pure(p,r):
    assert p>=7 and r>=1 and all(p%i for i in range(2,isqrt(p)+1))
    s = r-1
    P,N,mod = p**s,p**r,p**(3*s+1)
    A = matrix_levels(p,s,3*s+1)
    C = [array('Q') if mod < 2**64 else [] for _ in range(2)]

    def put(t,e,x,y):
        if e==0:
            C[0].append((x+2*y)%mod)
            C[1].append((2*x-y)%mod)
            return
        for j in range(p):
            u = p*t+j
            if j:
                k = pow(u*u,-1,mod)
                if e==1:
                    n = u-1
                    x,y = k*((11*n*u+3)*x+n*n*y)%mod,x
                else:
                    a,b,c,d = (evaluate(f,u-1,mod) for f in A[e-1])
                    x,y = k*(a*x+b*y)%mod,k*(c*x+d*y)%mod
            put(u,e-1,x,y)
    put(0,r,1,0)
    val = [0,0]
    # P^2 times the half Cartier convolution. Pair i with N-i (N is odd).
    for i in range(1,(N+1)//2):
        j = N-i
        f = 1
        while i%(p*f)==0:
            f *= p
        weight = (P//f)**2*pow((i//f)*(j//f),-1,mod)%mod
        for a in (0,1):
            c = C[a]
            left,right = c[i],c[j]
            if f>1:
                left -= c[i//p]
                right -= c[j//p]
            val[a] = (val[a]+left*right*weight)%mod
    for i in range(1,P):
        f = 1
        while i%(p*f)==0:
            f *= p
        weight = (P//(p*f))**2*pow((i//f)**2,-1,mod)%mod
        for a in (0,1):
            c = C[a]
            val[a] = (val[a]-(c[p*i]-c[i])*c[P-i]*weight)%mod
    assert val==[0,0],(p,r,val)
    print('pure PASS',p,r,'scaled residues',*val,flush=True)


if __name__=='__main__':
    import sys
    if len(sys.argv)==3:
        pure(*map(int,sys.argv[1:]))
    else:
        for p,r in [(7,7),(11,6),(13,5),(17,5),(19,5),(29,4),(31,4)]+[
            (p,3) for p in (53,59,61,67,71,73,79,83,89,97,101)]:
            pure(p,r)

