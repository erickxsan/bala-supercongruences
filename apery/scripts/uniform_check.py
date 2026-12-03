"""Exact independent checks of the input scale and projected exponential transport."""
from functools import cache
from fractions import Fraction
from pathlib import Path
import runpy
import sys

sys.dont_write_bytecode = True
article = runpy.run_path(str(Path(__file__).resolve().parents[2] / "scripts" / "verify.py"))
primes = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43)
B = article["B_list"](max(primes)*80)

def vp(p, n):
    assert n > 0
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v

def divisible(p, e, x):
    x = Fraction(x)
    return x.denominator % p != 0 and x.numerator % p**e == 0

@cache
def c(plus, k):
    if k == 0:
        return 1
    q, rem = divmod(B[k]+2*B[k-1] if plus else 2*B[k]-B[k-1], 5)
    assert rem == 0
    return q

@cache
def series(plus, m, n):
    a = [1]
    for j in range(1, n+1):
        q, rem = divmod(m*sum(c(plus, i)*a[j-i] for i in range(1, j+1)), j)
        assert rem == 0
        a.append(q)
    return a

def check():
    count = 0
    for plus in (False, True):
        direct = article["c_plus" if plus else "c_minus"]
        assert all(c(plus,k) == direct(k) for k in range(1,46))
        for p in primes:
            for k in range(1,81):
                exp = (3 if p>=7 else 1)*(1+vp(p,k))
                assert divisible(p, exp, c(plus,p*k)-c(plus,k)), (plus,p,k)
                count += 1
    print(f"Gauss and cubic input scale: {count} exact checks.")
    bern = [Fraction(1)]
    from math import comb
    for k in range(1, max(primes)-2):
        bern.append(-sum(comb(k+1, i)*bern[i] for i in range(k))/(k+1))
    for p in primes[3:]:
        inv = [Fraction(1,j) for j in range(1,p)]
        h2 = sum(x*x for x in inv)
        z = sum(x*x*sum(inv[:j]) for j,x in enumerate(inv))
        assert divisible(p, 1, z-bern[p-3])
        assert divisible(p, 2, 3*h2-2*p*bern[p-3])
    print("Both harmonic Bernoulli congruences: 22 exact checks.")
    from math import prod
    rows = 0
    for p in primes[3:]:
        theta = Fraction(p**3,3)*bern[p-3]
        for x in (-9,-1,0,1,6):
            f = prod(1 + Fraction(p*x,j) for j in range(1,p))
            assert divisible(p,4,f-1+theta*x*(x+1))
        for n in (1,2,4,8):
            for k in range(n+1):
                for s in (0,1):
                    def row(a,b):
                        return comb(a,b)*comb(a-1,b)*comb(a+b-s,b)
                    diff = row(p*n,p*k)-(1-theta*n*k*(3*n-k))*row(n,k)
                    assert divisible(p,4,diff)
                    rows += 1
    print(f"Signed factorial blocks and scaled binomial rows: 55 and {rows} exact checks.")
    def choose(top,k):
        return comb(top,k) if top>=0 else (-1)**k*comb(k-1-top,k)
    def term(x,k):
        return choose(x,k)**2*choose(x+k,k)
    def weight(x,k):
        return choose(k-x,k)**2*choose(x+k,k)
    def edge(x,k):
        return 2*k**3*(k-x)*choose(x,k)**2*choose(x-1+k,k)
    for x in range(-14,15):
        for k in range(21):
            lhs = -x*k*(3*x-k)*term(x,k)+(2-3*x)*x*x*weight(x,k)
            lhs += x**3*(2*term(x,k)-term(x-1,k))
            assert x*lhs == edge(x,k+1)-edge(x,k)
    for p in primes[3:]:
        for n in range(1,40):
            for plus in (False,True):
                sig = B[n-1] if plus else -B[n]
                assert divisible(p,4,c(plus,p*n)-c(plus,n)-Fraction(p**3,3)*bern[p-3]*n**3*sig)
    print("Signed telescoping and the two input digits: 609 identities and 858 congruences.")
    from math import isqrt, factorial
    good = [q for q in range(7,128) if all(q % d for d in range(2,isqrt(q)+1))]
    def numerator(i):
        return (-1)**(i+1)*(2*B[i+1]**2+3*B[i+1]*B[i]-2*B[i]**2)
    for p in good:
        test = sum(Fraction(2*numerator(i)+5,(i+1)**2) for i in range(p-1))
        acc = 0
        for i in range(p-1):
            acc = (i+1)**2*acc + factorial(i)**2*(2*numerator(i)+5)
        assert acc == factorial(p-1)**2*test and divisible(p,2,test)
    print(f"Lifted scalar and cleared recurrence: {len(good)} primes below 128.")
    pairs = 0
    for p in (7,11,13,17,19):
        T = sum(Fraction(numerator(i),(i+1)**2) for i in range(p-1))
        for h in (1,2):
            N = p*p*h
            E = sum(B[t]*B[p*h-1-t] for t in range(p*h))
            for plus in (False,True):
                square = sum(Fraction(c(plus,k)*c(plus,N-k),k*(N-k))
                             for k in range(1,N) if k % p)
                assert divisible(p,2,25*square+(1 if plus else -1)*T*E)
                pairs += 1
    print(f"Paired unit-log blocks: {pairs} exact coefficients.")
    count = 0
    for p in (7,11,13,17,19):
        for plus in (False, True):
            for m in (1,2,p,2*p):
                a = vp(p,m)
                H = [Fraction()] + [Fraction(c(plus,p*j)-c(plus,j), j*j) for j in range(1,m+1)]
                L = [Fraction(c(plus,i),i) if i % p else Fraction() for i in range(p*m+1)]
                Q = [H[j]-sum(c(plus,i)*H[j-i] for i in range(1,j+1))+
                     Fraction(p*p,2)*sum(L[i]*L[p*j-i] for i in range(p*j+1)) for j in range(m+1)]
                assert all(divisible(p, 3 + int(j % p == 0), q) for j,q in enumerate(Q))
                E = series(plus, m, m)
                difference = series(plus,p*m,p*m)[-1]-E[-1]
                principal = m*m*sum(E[m-j]*Q[j] for j in range(m+1))
                assert divisible(p,min(3*(a+1),2*a+4),difference-principal)
                assert divisible(p,3*(a+1),difference)
                count += 1
    print(f"Original diagonal, quadratic transport and obstruction: {count} exact checks.")

if __name__ == "__main__":
    check()

