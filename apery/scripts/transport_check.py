"""Integer minors plus exceptional-prime tests for the relative matrix congruence."""
from math import comb, gcd, isqrt
from certificate import matrix_levels


def det(rows):
    a = [row[:] for row in rows]
    sign, den = 1, 1
    for k in range(len(a)-1):
        if not a[k][k]:
            pivot = next((j for j in range(k+1,len(a)) if a[j][k]),None)
            if pivot is None:
                return 0
            a[k],a[pivot] = a[pivot],a[k]
            sign = -sign
        for i in range(k+1,len(a)):
            for j in range(k+1,len(a)):
                q,r = divmod(a[i][j]*a[k][k]-a[i][k]*a[k][j],den)
                assert r == 0
                a[i][j] = q
        den = a[k][k]
    return sign*a[-1][-1]


def check(e):
    degree = 3*e+1
    size = 2*(degree+1)
    last = size+40
    B = [sum(comb(n,j)**2*comb(n+j,j) for j in range(n+1)) for n in range(last+1)]
    rows = [[t**j*x for x in (B[t],B[t-1]) for j in range(degree+1)] for t in range(1,last+1)]
    g = 0
    for i in range(last-size+1):
        g = gcd(g,det(rows[i:i+size]))
    assert g
    mod = 0
    exceptions = []
    for p in range(2,121):
        if g%p:
            continue
        assert all(p%i for i in range(2,isqrt(p)+1))
        while g%p==0:
            g //= p
        if p>=7:
            exceptions.append(p)
            mod = p**(3*e)
            A = matrix_levels(p,e,3*e)
            for f,h in zip(A[-1],A[-2]):
                assert all(((f[i] if i<len(f) else 0)-(h[i] if i<len(h) else 0))%mod == 0
                           for i in range(max(len(f),len(h))))
    assert g==1
    print('all primes p>=7: e =',e,'degree =',degree,'direct exceptions =',exceptions,flush=True)


if __name__ == '__main__':
    for e in range(1,7):
        check(e)

