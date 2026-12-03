"""Exact reversion of the period coordinate and independent Lagrange coefficients."""
from fractions import Fraction as F
from math import comb

limit = 49
B = [sum(comb(i,j)**2*comb(i+j,j) for j in range(i+1)) for i in range(limit+1)]
for plus in (True,False):
    lam,mu = (2,-5) if plus else (F(-1,2),F(-5,2))
    c = [0]+[sum(comb(i,j)*comb(i-1,j)*comb(i+j-int(plus),j)
                 for j in range(i+1)) for i in range(1,limit+1)]
    period = [0]+[B[i]+lam*B[i-1] for i in range(1,limit+1)]
    # V(x) = Y(x)/x and x V'/V = (1+lambda*x)*B(x)-1.
    V = [F(1)]
    for k in range(1,limit+1):
        V.append(sum(period[i]*V[k-i] for i in range(1,k+1))/k)
    powers = [[F(0)]*(limit+2) for _ in range(limit+2)]
    X = powers[1]
    X[1] = 1
    for n in range(2,limit+2):
        for k in range(2,n+1):
            powers[k][n] = sum(X[i]*powers[k-1][n-i] for i in range(1,n-k+2))
        X[n] = -sum(V[k-1]*powers[k][n] for k in range(2,n+1))
    A,N = [F(0)],[F(0)]
    for n in range(1,limit+1):
        A.append(n*X[n+1]-sum(A[i]*X[n-i+1] for i in range(1,n)))
        e = [F(1)]
        for k in range(1,n+1):
            e.append(mu*n*sum(c[i]*e[k-i] for i in range(1,k+1))/k)
        assert e[-1] == A[-1]
        N.append((A[n]-sum(d**3*N[d] for d in range(1,n) if n%d==0))/n**3)
        den = N[-1].denominator
        for p in (2,3,5):
            while den % p == 0:
                den //= p
        assert den == 1, (plus,n,N[-1])
    print('inverse coordinate', '+' if plus else '-', '49 exact degree checks;',
          'N_1,...,N_4 =', ', '.join(str(v) for v in N[1:5]))

