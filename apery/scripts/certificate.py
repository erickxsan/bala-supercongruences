"""Exact certificates for the p-adic digit transport of the Apery recurrence."""
import argparse
from math import comb, isqrt


if not __debug__:
    raise RuntimeError("Run certificates with Python assertions enabled")


def evaluate(f, x, mod):
    a = 0
    for v in reversed(f):
        a = (x * a + v) % mod
    return a


def matrix_levels(p, depth, digits):
    # Polynomial matrices in row-major order. Two guard digits per descent.
    levels = [[(3, 11, 11), (0, 0, 1), (1, 2, 1), ()]]
    for k in range(1, depth + 1):
        prec = digits + 2 * (depth - k)
        mod = p ** (prec + 2)

        def add(f, g):
            return tuple(((f[i] if i < len(f) else 0) +
                          (g[i] if i < len(g) else 0)) % mod
                         for i in range(max(len(f), len(g))))

        def mul(f, g):
            h = [0] * (len(f) + len(g))
            for i, a in enumerate(f):
                for j, b in enumerate(g):
                    h[i + j] += a * b
            while h and h[-1] % mod == 0:
                h.pop()
            return tuple(a % mod for a in h)

        def shift(f, j):
            return tuple(p**i * sum(a * comb(t, i) * j**(t-i)
                                     for t, a in enumerate(f) if t >= i) % mod
                         for i in range(min(len(f), prec+2)))

        prod = [(1,), (), (), (1,)]
        den_inv = (1,)
        for j in range(p):
            A = [shift(f, j) for f in levels[-1]]
            prod = [add(mul(A[2*r], prod[c]), mul(A[2*r+1], prod[c+2]))
                    for r in (0, 1) for c in (0, 1)]
            if j:
                u = pow(j, -1, mod)
                den_inv = mul(den_inv, tuple((i+1)*u*u*(-p*u)**i % mod
                                             for i in range(prec+2)))
        assert all(v % (p*p) == 0 for f in prod for v in f), ('transport', p, k)
        levels.append([tuple((v // (p*p)) % (p**prec) for v in mul(f, den_inv))
                       for f in prod])
    return levels


def certify(p, s):
    assert p >= 7 and all(p % j for j in range(2, isqrt(p)+1))
    prec = 3*s+1
    mod = p**prec
    levels = matrix_levels(p, s, prec)
    P, q = p**s, p**(s+1)
    nodes = range(prec)

    def blocks(t, e, initial):
        # Leaves in ascending order. Each child starts at its own scale.
        yield initial
        if not e:
            return
        vec = initial
        for j in range(p):
            start = p*t+j
            if j:
                # First child begins at t*p. Advance by M_{e-1}(start-1).
                scale = pow(start*start, -1, mod)
                a,b,c,d = (evaluate(f, start-1, mod) for f in levels[e-1])
                vec = ((scale*(a*vec[0]+b*vec[1])) % mod,
                       (scale*(c*vec[0]+d*vec[1])) % mod)
                yield vec
            sub = blocks(start, e-1, vec)
            next(sub)
            yield from sub

    def scaled(b, w, u, v):
        initial = (int(w == 0), int(w == 1))
        def array(e):
            return [(u*x+v*y) % mod for x,y in blocks(b, e, initial)]
        small, large = array(s), array(s+1)
        L, H = [0]*q, [0]*P
        for i in range(1,q):
            n = q*b+i
            f = 1
            while n % p == 0:
                n //= p
                f *= p
            scale = (P//f)*pow(n, -1, mod) % mod
            z = large[i]
            if i % p == 0:
                z -= small[i//p]
                H[i//p] = z*scale**2 % mod
            L[i] = z*scale % mod
        return L, H, small

    for u,v in ((1,2),(2,-1)):
        arrays = {}
        for t in nodes:
            for w in (0,1):
                arrays[t,w] = scaled(t,w,u,v)
        for b in nodes:
            for d in range(prec-b):
                for w in (0,1):
                    L,H,_ = arrays[b,w]
                    for z in (0,1):
                        V,_,C = arrays[d,z]
                        value = sum(x*y for x,y in zip(L[1:],V[:0:-1]))
                        value -= 2*sum(x*y for x,y in zip(H[1:],C[:0:-1]))
                        assert value % mod == 0, (p,s,b,d,w,z,u,value % mod)
    print('PASS', p, s, 'digits', prec, 'basis checks', 4*prec*(prec+1), flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('p', type=int)
    parser.add_argument('s', type=int)
    args = parser.parse_args()
    certify(args.p, args.s)

