#!/usr/bin/env python3
"""Exact-arithmetic checks of the numerical statements in the paper.

Pure Python 3 (>= 3.8), no third-party packages.

    python verify.py              # all groups except the long prime sweep
    python verify.py sweep        # the sweep over 7 <= p <= 16384
    python verify.py A B apery    # selected groups

Every group ends with an assertion; a failure raises AssertionError.
"""
import sys
from fractions import Fraction
from functools import lru_cache
from math import comb
from operator import mul as mul_


def vp(n, p):
    if n == 0:
        return 10 ** 9
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def gbin(x, k):
    """x(x-1)...(x-k+1)/k! for any integer x and k >= 0."""
    if k < 0:
        return 0
    if x >= 0:
        return comb(x, k)
    return (-1) ** k * comb(-x + k - 1, k)


def P(x, k):
    return gbin(x + k, k)


def E(x, k):
    return (-1) ** k * gbin(x, k)


def primes(lo, hi):
    s = bytearray([1]) * (hi + 1)
    s[0:2] = b"\x00\x00"
    for i in range(2, int(hi ** 0.5) + 1):
        if s[i]:
            s[i * i::i] = bytearray(len(s[i * i::i]))
    return [i for i in range(lo, hi + 1) if s[i]]


# ---------------------------------------------------------------- Theorem A
@lru_cache(maxsize=None)
def b363983(n):
    if n == 0:
        return 1
    return sum((-1) ** (n + k) * comb(n, k) * comb(n + k - 1, k) * comb(2 * k, n)
               for k in range((n + 1) // 2, n + 1))


@lru_cache(maxsize=None)
def A(u, v):
    return sum((-1) ** (u + v + k) * comb(u + v, k) * comb(u + k, k) * comb(k, v)
               * b363983(k) for k in range(v, u + v + 1))


@lru_cache(maxsize=None)
def row(x, d, j):
    """R_{x,d}(j), original form."""
    if j == 0:
        return 1 if d == 0 else 0
    return (-1) ** j * sum(
        gbin(x, k) * P(x - d, k) * comb(k, d) * comb(k, j) * comb(k + j - 1, j)
        * comb(2 * j, k) for k in range(max(j, d), 2 * j + 1))


def row_transformed_times_j(x, d, j):
    z = x - d
    s = sum(E(z, i) * E(x, i + j) * P(z, j - i) * P(x, j - i - 1) for i in range(j))
    return comb(2 * j, d) * x * P(z, j) * s


def check_A():
    # official initial values
    assert [b363983(n) for n in range(6)] == [1, 2, 14, 128, 1310, 14252]
    # row identity
    n = 0
    for x in range(-24, 25):
        for j in range(1, 15):
            for d in range(0, 2 * j + 3):
                assert j * row(x, d, j) == row_transformed_times_j(x, d, j)
                n += 1
    assert n == 12348
    print("row identity: %d exact equalities" % n)
    # the two expressions of A through rows
    for U in range(0, 7):
        for D in range(0, 7):
            H = U + D
            assert A(U, D) == (-1) ** H * sum(row(H, D, j) for j in range(H + 1))
            if U >= 1:
                assert A(U - 1, D) == (-1) ** (H - 1) * sum(row(-U, D, j) for j in range(H + 1))
    # split row checks: divisible rows, unit rows, totals
    n_rows = n_unit = 0
    for p in (5, 7, 11, 13):
        for r in (1, 2, 3):
            q = p ** r
            for (u, v) in ((1, 1), (2, 1), (1, 2), (0, 1), (1, 0)):
                U, D = u * q, v * q
                H = U + D
                if H > 460:
                    continue
                cases = [(H, H)]
                if U:
                    cases.append((-U, H))
                for x, h in cases:
                    unit = 0
                    for j in range(1, h + 1):
                        if j % p:
                            unit += row(x, D, j)
                        else:
                            diff = row(x, D, j) - row(x // p, D // p, j // p)
                            assert diff % q ** 3 == 0
                            n_rows += 1
                    assert unit % q ** 3 == 0
                    n_unit += 1
                    big = sum(row(x, D, j) for j in range(h + 1))
                    small = sum(row(x // p, D // p, j) for j in range(h // p + 1))
                    assert (big - small) % q ** 3 == 0
    print("Theorem A rows: %d divisible-row differences, %d unit-row sums" % (n_rows, n_unit))
    # prefix congruence
    n = 0
    for (x, d) in ((-2, 1), (1, 3), (3, 1), (0, 2), (-1, 0), (2, 2)):
        for h in range(5):
            for (p, r) in ((5, 1), (5, 2), (7, 1), (7, 2), (11, 1), (13, 1)):
                q = p ** r
                big = sum(row(q * x, q * d, j) for j in range(q * h + 1))
                s = q // p
                small = sum(row(s * x, s * d, j) for j in range(s * h + 1))
                assert (big - small) % q ** 3 == 0
                n += 1
    assert n == 180
    print("prefix congruence: %d cases" % n)
    # direct towers
    n = 0
    for p in (5, 7, 11, 13):
        for r in (1, 2):
            q = p ** r
            for u in range(0, 4):
                for v in range(0, 4):
                    if (u + v) * q > 180:
                        continue
                    assert (A(u * q, v * q) - A(u * q // p, v * q // p)) % q ** 3 == 0
                    n += 1
                    if u:
                        assert (A(u * q - 1, v * q) - A(u * q // p - 1, v * q // p)) % q ** 3 == 0
                        n += 1
    print("direct towers: %d congruences" % n)
    # failure of the shift in the second index
    assert A(5, 4) % 125 == 0 and A(1, 0) % 125 == 3
    assert A(0, 4) % 125 == 60 and A(0, 0) == 1
    print("A(5,4) = %d mod 125, A(1,0) = %d mod 125" % (A(5, 4) % 125, A(1, 0) % 125))
    # no Lucas congruences modulo 5
    assert A(6, 0) % 5 == 0 and A(1, 0) ** 2 % 5 == 4
    assert A(0, 6) % 5 == 3 and A(0, 1) ** 2 % 5 == 4
    # the false normalised-row lemma
    def W(x, j):
        return Fraction(row(x, 0, j), (-1) ** j * gbin(x, j) * gbin(x + j - 1, j))
    w1, w2 = W(30, 21), W(30, 22)
    assert w1 == Fraction(89234150032480461365853162336316, 1265)
    assert w2 == Fraction(38853165479294606280782504048576, 115)
    d = w2 - w1
    assert d == Fraction(67630134047952041544550876439604, 253)
    assert vp(w1.denominator, 5) == 1 and vp(w2.denominator, 5) == 1
    assert d.numerator * pow(d.denominator, -1, 5) % 5 == 3
    print("counterexample to the normalised-row lemma confirmed")


# ---------------------------------------------------------------- Theorem B
def R_power(c, T, N):
    """Coefficients 0..N of ((1+cy)/(1-y))^T."""
    f = [1]
    prev, cur = 0, 1
    for j in range(N):
        nxt, rem = divmod(((c + 1) * T - (c - 1) * j) * cur + c * (j - 1) * prev, j + 1)
        assert rem == 0
        f.append(nxt)
        prev, cur = cur, nxt
    return f


def K_coeffs(c, N):
    t = [2, 1 - c]
    while len(t) <= N:
        t.append((1 - c) * t[-1] - t[-2])
    return [1] + [-1 + t[j] for j in range(1, N + 1)]


def diag_coeff(c, N, T):
    """[y^N] K_c R_c^T."""
    f = R_power(c, T, N)
    K = K_coeffs(c, N) if c != 3 else [1] + [-1 + 2 * (-1) ** j for j in range(1, N + 1)]
    return sum(K[N - j] * f[j] for j in range(N + 1))


def G_series(c, N):
    g = [1]
    for n in range(1, N + 1):
        g.append(c * g[n - 1] + sum(g[i] * g[n - 1 - i] for i in range(n)))
    return g


def series_power(g, e, N):
    """g^e for g(0)=1 and any integer e, via g h' = e g' h."""
    h = [1]
    for n in range(1, N + 1):
        s = sum((e * k - (n - k)) * g[k] * h[n - k] for k in range(1, n + 1))
        q, rem = divmod(s, n)
        assert rem == 0
        h.append(q)
    return h


def taylor_sum(c, m, N, g):
    return sum(series_power(g, m * N, N))


def check_B():
    # representation versus definition
    n = 0
    for c in (-1, 0, 1, 2, 3):
        g = G_series(c, 20)
        for N in range(1, 21):
            for m in (-5, -2, -1, 0, 1, 2, 5):
                assert taylor_sum(c, m, N, g) == diag_coeff(c, N, (m + 1) * N)
                n += 1
    assert n == 700
    print("coefficient representation: %d cases" % n)
    g = G_series(2, 5)
    assert [taylor_sum(2, 1, N, g) for N in range(6)] == [1, 4, 40, 487, 6376, 86629]
    # two independent parameters
    n = 0
    for p in (5, 7, 11, 13):
        for r in (1, 2, 3):
            q = p ** r
            for nn in (0, 1, 2, p):
                for t in (-2, -1, 0, 1, 3):
                    for c in (-1, 0, 1, 2, 3):
                        a = diag_coeff(c, nn * q, t * q)
                        b = diag_coeff(c, nn * q // p, t * q // p)
                        assert (a - b) % q ** 3 == 0, (p, r, nn, t, c)
                        n += 1
        print("  Theorem B: p = %d done" % p, flush=True)
    assert n == 1200
    print("Theorem B: %d congruences" % n)
    # c = 4 fails
    g = G_series(4, 5)
    d = taylor_sum(4, 1, 5, g) - taylor_sum(4, 1, 1, g)
    assert d == 771995 and d % 125 == 120
    print("c = 4: difference %d = %d mod 125" % (d, d % 125))


# ---------------------------------------------------------------- Apery type
def apery_B(k):
    return sum(comb(k, j) ** 2 * comb(k + j, j) for j in range(k + 1))


def c_plus(k):
    return sum(comb(k, j) * comb(k - 1, j) * comb(k + j - 1, j) for j in range(k))


def c_minus(k):
    return sum(comb(k, j) * comb(k - 1, j) * comb(k + j, j) for j in range(k))


def B_list(N):
    B = [1, 3]
    for j in range(1, N):
        q, rem = divmod((11 * j * (j + 1) + 3) * B[j] + j * j * B[j - 1], (j + 1) ** 2)
        assert rem == 0
        B.append(q)
    return B


def diag_exp(c, N, mod=None):
    """[x^N] exp(sum c_k x^k/k)^N in exact arithmetic."""
    f = [1]
    for k in range(1, N + 1):
        q, rem = divmod(N * sum(c[i] * f[k - i] for i in range(1, k + 1)), k)
        assert rem == 0
        f.append(q)
    return f[N]


def S_T_U(p):
    """(T_p, U_p) modulo p."""
    prev, cur = 1, 3
    T = U = 0
    for j in range(1, p):
        inv = pow(j * j, -1, p)
        s = -1 if j % 2 else 1
        T = (T + s * cur * prev * inv) % p
        U = (U + s * (cur * cur - prev * prev) * inv) % p
        if j < p - 1:
            nxt = ((11 * j * (j + 1) + 3) * cur + j * j * prev) * pow((j + 1) ** 2, -1, p) % p
            prev, cur = cur, nxt
    return T, U


def pmul(a, b, p, deg=None):
    out = [0] * (len(a) + len(b) - 1)
    for i, x in enumerate(a):
        if x:
            for j, y in enumerate(b):
                out[i + j] = (out[i + j] + x * y) % p
    return out


def D_poly(p):
    h = (p - 1) // 2

    def falling(shift, k):          # C(X+shift, k) as a polynomial mod p
        poly = [1]
        for i in range(k):
            poly = pmul(poly, [(shift - i) % p, 1], p)
        inv = 1
        for i in range(1, k + 1):
            inv = inv * pow(i, -1, p) % p
        return [x * inv % p for x in poly]

    C = [0] * (3 * h + 1)
    for k in range(h + 1):
        t = pmul(pmul(falling(0, k), falling(-1, k), p), falling(k - 1, k), p)
        for i, x in enumerate(t):
            C[i] = (C[i] + x) % p
    Cm = [x if i % 2 == 0 else -x % p for i, x in enumerate(C)]
    return C, pmul(C, Cm, p)


def check_apery():
    B = B_list(520)
    assert all(B[k] == apery_B(k) for k in range(30))
    for k in range(1, 81):
        assert 5 * c_plus(k) == B[k] + 2 * B[k - 1]
        assert 5 * c_minus(k) == 2 * B[k] - B[k - 1]
    print("input identities checked for k <= 80")
    cp = [0] + [(B[k] + 2 * B[k - 1]) // 5 for k in range(1, 501)]
    cm = [0] + [(2 * B[k] - B[k - 1]) // 5 for k in range(1, 501)]
    assert [diag_exp(cp, N) for N in range(1, 6)] == [1, 7, 64, 647, 6901]
    assert [diag_exp(cm, N) for N in range(1, 6)] == [1, 9, 91, 985, 11101]
    assert (6901 - 1) % 125 == 25 and (11101 - 1) % 125 == 100
    # first-level criterion at p = 5
    p = 5
    S = [sum(c[j] * c[p - j] * pow(j * j, -1, p) for j in range(1, p)) % p for c in (cp, cm)]
    assert S == [3, 2]
    # first-level digit formula (modulo p^{2r+1})
    for p in (7, 11, 13):
        for c in (cp, cm):
            for N in (p, 2 * p, p * p):
                r = vp(N, p)
                M = N // p
                mod = p ** (2 * r + 1)
                Sp = sum(c[j] * c[p - j] * pow(j * j, -1, mod) for j in range(1, p))
                # [x^{M-1}] E^M B^2
                f = [Fraction(1)]
                for k in range(1, M):
                    f.append(sum(M * c[i] * f[k - i] for i in range(1, k + 1)) / k)
                B2 = [sum(B[i] * B[n - i] for i in range(n + 1)) for n in range(M)]
                coef = sum(f[i] * B2[M - 1 - i] for i in range(M))
                assert coef.denominator == 1
                lhs = diag_exp(c, N) - diag_exp(c, M)
                rhs = -N * N * Sp * int(coef) * pow(2, -1, mod)
                assert (lhs - rhs) % mod == 0, (p, N)
    print("first-level digit formula checked")
    # the two coefficients in the even-product reduction
    expect = {7: (6, 1), 11: (3, 8), 13: (9, 4), 17: (8, 9), 19: (11, 8)}
    for p, pair in expect.items():
        C, D = D_poly(p)
        assert (D[p + 1], D[2 * p]) == pair and sum(pair) % p == 0
        assert C[0] == 1 and C[1] == 0 and C[2] == 0
    for p in primes(7, 43):
        C, _ = D_poly(p)
        for j in range(1, p):
            assert sum(x * pow(j, i, p) for i, x in enumerate(C)) % p == cp[j] % p
    print("even-product coefficients:", expect)
    # naive lift modulo p^2 fails
    lift = []
    for p in (7, 11, 13, 17, 19):
        m = p * p
        s = sum((-1) ** j * (2 * B[j] ** 2 + 3 * B[j] * B[j - 1] - 2 * B[j - 1] ** 2)
                * pow(j * j, -1, m) for j in range(1, p)) % m
        lift.append(s)
    assert lift == [14, 88, 117, 272, 247]
    print("naive lift modulo p^2:", lift)
    # cubic input congruences alone do not suffice
    e = [0] + [1 + (3 if i % 3 == 0 else 0) for i in range(1, 8)]
    assert diag_exp(e, 7) == 3382 and diag_exp(e, 1) == 1 and (3382 - 1) % 343 == 294
    print("generic cubic-framing counterexample confirmed")


def diag_exp_mod(form, p, N, prec):
    """a(N) mod p^prec for N = n p^r with n < p (then N/k is p-integral for k <= N)."""
    exact = p == 5
    m = p ** prec
    if exact:
        B = B_list(N)
        c = [0] + [(form[0] * B[k] + form[1] * B[k - 1]) // 5 % m for k in range(1, N + 1)]
    else:
        inv5 = pow(5, -1, m)
        B = [1, 3]
        if N > 1:
            # recurrence modulo p^(prec + digits lost in the divisions)
            loss = 2 * sum(vp(k, p) for k in range(2, N + 1))
            digits = prec + loss
            mm = p ** digits
            prev, cur = 1, 3
            for j in range(1, N):
                num = ((11 * j * (j + 1) + 3) * cur + j * j * prev) % mm
                v = vp(j + 1, p)
                assert num % p ** (2 * v) == 0
                mm //= p ** (2 * v)
                nxt = (num // p ** (2 * v)) * pow(((j + 1) // p ** v) ** 2, -1, mm) % mm
                prev, cur = cur % mm, nxt
                B.append(nxt % m)
        c = [0] + [(form[0] * B[k] + form[1] * B[k - 1]) * inv5 % m for k in range(1, N + 1)]
    f = [1]
    for k in range(1, N + 1):
        v = vp(k, p)
        assert N % p ** v == 0
        s = sum(map(mul_, c[1:k + 1], f[k - 1::-1])) % m
        f.append((N // p ** v) * pow(k // p ** v, -1, m) * s % m)
    return f[N]


def check_residues():
    """Residue table of the appendix (n = 1) and the additional runs with n = 2."""
    table = {5: ([3, 3, 3], [25, 12500, 1562500], [100, 0, 0]),
             7: ([0, 0, 0], [6, 5, 6], [0, 6, 5]),
             11: ([5, 5, 5], [1, 4, 10], [3, 7, 10]),
             13: ([4, 4, 4], [6, 9, 3], [7, 0, 4])}
    for p, (w372, wplus, wminus) in table.items():
        a = [diag_coeff(2, p ** r, 2 * p ** r) for r in range(4)]
        got = []
        for r in (1, 2, 3):
            assert (a[r] - a[r - 1]) % p ** (3 * r) == 0
            got.append((a[r] - a[r - 1]) // p ** (3 * r) % p)
        assert got == w372, (p, got)
        row_ = [got]
        for form, want in (((1, 2), wplus), ((2, -1), wminus)):
            got = []
            for r in (1, 2, 3):
                prec = 3 * r + 1
                d = (diag_exp_mod(form, p, p ** r, prec)
                     - diag_exp_mod(form, p, p ** (r - 1), prec)) % p ** prec
                if p == 5:
                    got.append(d % p ** (3 * r))
                else:
                    assert d % p ** (3 * r) == 0
                    got.append(d // p ** (3 * r))
            assert got == want, (p, form, got)
            row_.append(got)
        print("  p = %2d  %s" % (p, row_), flush=True)
    # n = 2
    for p in (5, 7, 11, 13):
        for r in (1, 2, 3):
            a = diag_coeff(2, 2 * p ** r, 4 * p ** r)
            b = diag_coeff(2, 2 * p ** (r - 1), 4 * p ** (r - 1))
            assert (a - b) % p ** (3 * r) == 0
    raw = []
    for form in ((1, 2), (2, -1)):
        got = []
        for r in (1, 2, 3):
            for p in (5, 7, 11, 13):
                prec = 3 * r + 1
                d = (diag_exp_mod(form, p, 2 * p ** r, prec)
                     - diag_exp_mod(form, p, 2 * p ** (r - 1), prec)) % p ** (3 * r)
                if p == 5:
                    got.append(d)
                else:
                    assert d == 0
        raw.append(got)
    assert raw == [[50, 12500, 1562500], [75, 6250, 781250]], raw
    print("residue table and n = 2 runs confirmed")


# ---------------------------------------------------------- three-level certificate
def certificate(p):
    """Finite certificate: J_{p^s h} = 0 mod p^{s+1} for s = 0,1,2 and all h >= 1."""
    counts = []
    for s in (0, 1, 2):
        Pl, q = p ** s, p ** (s + 1)
        prec = 3 * s + 1
        mod = p ** prec

        @lru_cache(maxsize=None)
        def transport(b, ell, which):
            """B_{ell*b+i}, 0<=i<ell, from the basis vector `which` at index ell*b."""
            loss = 2 * sum(vp(i, p) for i in range(1, ell))
            digits = prec + loss
            m = p ** digits
            cur, prev = (1, 0) if which == 0 else (0, 1)
            vals = [(cur % mod, prev % mod)]
            for i in range(1, ell):
                n = ell * b + i - 1
                num = ((11 * n * (n + 1) + 3) * cur + n * n * prev) % m
                den = ell * b + i
                v = vp(i, p)
                assert num % p ** (2 * v) == 0, "non-integral transport"
                m //= p ** (2 * v)
                nxt = (num // p ** (2 * v)) * pow((den // p ** v) ** 2, -1, m) % m
                prev, cur = cur % m, nxt
                vals.append((cur % mod, prev % mod))
            assert m >= mod
            return vals

        zero = 0
        for form in ((1, 2), (2, -1)):
            inv5 = pow(5, -1, mod)

            def c_at(b, ell, which, i):
                x, y = transport(b, ell, which)[i]
                return (form[0] * x + form[1] * y) * inv5 % mod

            def scaled_L(b, w):
                out = [0] * q
                for i in range(1, q):
                    num = c_at(b, q, w, i)
                    if i % p == 0:
                        num -= c_at(b, Pl, w, i // p)
                    v = vp(i, p)
                    n = q * b + i
                    out[i] = num * p ** (s - v) * pow(n // p ** v, -1, mod) % mod
                return out

            def scaled_H(b, w):
                out = [0] * Pl
                for j in range(1, Pl):
                    num = c_at(b, q, w, p * j) - c_at(b, Pl, w, j)
                    v = 1 + vp(j, p)
                    n = p * (Pl * b + j)
                    out[j] = num * p ** (2 * (s - v)) * pow((n // p ** v) ** 2, -1, mod) % mod
                return out

            nodes = range(3 * s + 1)
            L = {(b, w): scaled_L(b, w) for b in nodes for w in (0, 1)}
            H = {(b, w): scaled_H(b, w) for b in nodes for w in (0, 1)}
            for b in nodes:
                for d in nodes:
                    for w1 in (0, 1):
                        for w2 in (0, 1):
                            val = sum(L[b, w1][i] * L[d, w2][q - i] for i in range(1, q))
                            val -= 2 * sum(H[b, w1][j] * c_at(d, Pl, w2, Pl - j)
                                           for j in range(1, Pl))
                            assert val % mod == 0, (p, s, form, b, d, w1, w2)
                            zero += 1
        assert zero == 8 * (3 * s + 1) ** 2
        counts.append(zero)
    return counts


def matrix_certificate(p):
    """(t+1)^2 (M_1(t) - M(t)) = 0 mod p^3, checked on polynomial coefficients mod p^5."""
    m = p ** 5

    def mul(a, b):
        out = [0] * (len(a) + len(b) - 1)
        for i, x in enumerate(a):
            if x:
                for j, y in enumerate(b):
                    out[i + j] = (out[i + j] + x * y) % m
        return out

    def add(a, b):
        n = max(len(a), len(b))
        return [((a[i] if i < len(a) else 0) + (b[i] if i < len(b) else 0)) % m
                for i in range(n)]

    def step(u):
        """(u+1)^2 M(u) for a polynomial u(t)."""
        u1 = add(u, [1])
        e11 = add([11 * x % m for x in mul(u, u1)], [3])
        return [[e11, mul(u, u)], [mul(u1, u1), [0]]]

    prod = [[[1], [0]], [[0], [1]]]
    D = [1]
    for i in range(p):
        S = step([i, p])
        prod = [[add(mul(S[r][0], prod[0][c]), mul(S[r][1], prod[1][c]))
                 for c in range(2)] for r in range(2)]
        if i >= 1:
            D = mul(D, mul([i, p], [i, p]))
    target = step([0, 1])
    for r in range(2):
        for c in range(2):
            t = [p * p * x % m for x in mul(D, target[r][c])]
            diff = add(prod[r][c], [-x for x in t])
            assert all(x == 0 for x in diff), (p, r, c)


def check_certificate():
    for p in (7, 11, 13, 17, 19, 23):
        matrix_certificate(p)
        print("certificate p = %d: matrix step ok, bilinear entries %s" % (p, certificate(p)),
              flush=True)


# ---------------------------------------------------------- published data
def check_data():
    """First terms of the OEIS entries, and the description of the iterates."""
    assert [b363983(n) for n in range(10)] == [1, 2, 14, 128, 1310, 14252, 161168,
                                               1872096, 22179102, 266766500]
    assert [A(n, 0) for n in range(9)] == [1, 3, 73, 2163, 75001, 2835003, 113329945,
                                           4711519347, 201638246905]
    g = G_series(2, 9)
    assert [taylor_sum(2, 1, N, g) for N in range(10)] == [1, 4, 40, 487, 6376, 86629,
                                                           1203823, 16984678, 242274280,
                                                           3484593028]
    # c^+_k = A208675(k) and c^-_k = A108628(k-1) for k >= 1
    assert [c_plus(k) for k in range(1, 12)] == [1, 5, 37, 309, 2751, 25493, 242845,
                                                 2360501, 23301307, 232834755, 2349638259]
    assert [c_minus(k) for k in range(1, 12)] == [1, 7, 55, 471, 4251, 39733, 380731,
                                                  3716695, 36808723, 368750757, 3728940249]
    cp = [0] + [c_plus(k) for k in range(1, 99)]
    cm = [0] + [c_minus(k) for k in range(1, 99)]
    assert [diag_exp(cp, N) for N in range(1, 11)] == [1, 7, 64, 647, 6901, 76120, 859216,
                                                       9863303, 114689746, 1347186307]
    assert [diag_exp(cm, N) for N in range(1, 11)] == [1, 9, 91, 985, 11101, 128475,
                                                       1515032, 18116825, 218988046,
                                                       2669804209]
    # i-th iterate = (1/i) [x^n] E^{in}
    for c in (cp, cm):
        cur = c[:9]
        for i in (1, 2, 3):
            cur = [0] + [diag_exp(cur, n) for n in range(1, 9)]
            for n in range(1, 9):
                scaled = [i * x for x in c]
                q, rem = divmod(diag_exp(scaled, n), i)
                assert rem == 0 and q == cur[n]
    # unconditional bound for the iterates, including p | m
    for c in (cp, cm):
        for m in (1, 2, 7, 14):
            for N in (7, 14, 49):
                r = vp(N, 7)
                big = diag_exp([m * x for x in c], N)
                small = diag_exp([m * x for x in c], N // 7)
                assert (big - small) % m == 0
                assert ((big - small) // m) % 7 ** (2 * r + min(r, vp(m, 7))) == 0
    # row-by-row decomposition of A372214 fails at p = 5
    def rows(N):
        f = R_power(2, 2 * N, N)
        K = K_coeffs(2, N)
        return [K[N - k] * f[k] for k in range(N + 1)]
    big, small = rows(5), rows(1)
    assert big[5] % 125 == 116 and small[1] % 125 == 6
    assert (big[0] - small[0]) % 125 == 0 and sum(big[1:5]) % 125 == 15
    print("published initial values, iterates and row remark confirmed")


# ---------------------------------------------------------- intermediate steps
def check_internal(deg=60):
    """Integrability statements used in the proof of Theorem B, up to degree `deg`."""
    def mulser(a, b):
        return [sum(a[i] * b[n - i] for i in range(n + 1)) for n in range(deg + 1)]

    def logder(z):                      # b = z'/z * X for z(0) = 1
        b = [Fraction(0)] * (deg + 1)
        for n in range(1, deg + 1):
            b[n] = n * z[n] - sum(b[i] * z[n - i] for i in range(1, n))
        return b

    def pint(x, p, v=0):
        """x lies in p^v Z_(p)."""
        if x == 0:
            return True
        return vp(x.numerator, p) - vp(x.denominator, p) >= v

    for c in (0, 1, 2, 3):
        g = G_series(c, deg)
        zX = [Fraction(0)] * (deg + 1)
        zX[0] = Fraction(1)
        for n in range(1, deg + 1):     # G(X/(1+X))
            zX[n] = Fraction(sum(g[k] * (-1) ** (n - k) * comb(n - 1, k - 1)
                                 for k in range(1, n + 1)))
        # symmetric coordinate: w = z - 1 solves w = s*phi(w)
        half = [Fraction(1)]
        for k in range(1, deg + 1):     # (1+w)^(-1/2)
            half.append(half[-1] * (Fraction(-1, 2) - k + 1) / k)
        den = [Fraction(c + 1), Fraction(c + 1), Fraction(1)] + [Fraction(0)] * (deg - 2)
        phi = mulser(den, half)
        zs = [Fraction(1)] + [Fraction(0)] * deg
        power = [Fraction(1)] + [Fraction(0)] * deg
        for n in range(1, deg + 1):
            power = mulser(power, phi)
            zs[n] = power[n - 1] / n
        bX, bs = logder(zX), logder(zs)
        b0 = [Fraction(0)] + [Fraction((-1) ** (i - 1)) for i in range(1, deg + 1)]
        for p in (5, 7, 11):
            K = deg // p

            def parts(b):
                l = [Fraction(0)] + [(b[i] - (b[i // p] if i % p == 0 else 0)) / i
                                     for i in range(1, deg + 1)]
                eta = [Fraction(0)] + [(b[p * k] - b[k]) / (p * k) ** 2
                                       for k in range(1, K + 1)]
                assert all(pint(x, p) for x in l) and all(pint(x, p) for x in eta)
                return l, eta

            def cutsq(l1, l2, k):
                return sum(l1[i] * l2[p * k - i] for i in range(p * k + 1))

            for b in (bs, bX):          # pure quadratic obstruction Q
                l, eta = parts(b)
                for k in range(1, K + 1):
                    Q = cutsq(l, l, k) / 2 - sum(b[i] * eta[k - i] for i in range(k + 1))
                    assert pint(Q / (p * k), p, 0), ("Q", c, p, k)
            (l0, e0), (l1, e1) = parts(b0), parts(bX)
            for k in range(1, K + 1):
                J00 = e0[k] - sum(b0[i] * e0[k - i] for i in range(k + 1)) + cutsq(l0, l0, k) / 2
                J01 = (e1[k] - sum(b0[i] * e1[k - i] + bX[i] * e0[k - i] for i in range(k + 1))
                       + cutsq(l0, l1, k))
                for J in (J00, J01):
                    assert pint(J / (p * k), p, 0), ("J", c, p, k)
    print("integrability of Q (both coordinates) and J_00, J_01 up to degree %d" % deg)


# ---------------------------------------------------------------- remarks
def check_remarks():
    def T(u, n):
        return sum((-1) ** (n + k) * comb(n, k) * comb(n + k, k) * u(k) for k in range(n + 1))

    alt = lambda k: (-1) ** k
    assert T(alt, 5) - T(alt, 1) == -1680 and T(alt, 4) - T(alt, 0) == 320
    assert (-1680) % 125 != 0 and 320 % 125 != 0
    cb = lambda k: comb(2 * k, k)
    assert T(cb, 5) - T(cb, 1) == 29400 and 29400 % 125 == 25
    print("binomial-transform counterexamples confirmed")


def check_sweep():
    ps = primes(7, 16384)
    assert len(ps) == 1897
    both_zero = []
    for idx, p in enumerate(ps):
        T, U = S_T_U(p)
        assert (2 * U + 3 * T) % p == 0, p
        if T == 0 and U == 0:
            both_zero.append(p)
        if idx % 400 == 0:
            print("  sweep at p = %d" % p, flush=True)
    assert both_zero == [10733]
    print("sweep: 2U_p+3T_p = 0 for all %d primes; T_p = U_p = 0 only for %s" % (len(ps), both_zero))
    # independent check of the exceptional prime via the binomial sum
    p = 10733
    half = (p - 1) // 2
    inv = [0, 1] + [0] * (p - 2)
    for i in range(2, p):
        inv[i] = -(p // i) * inv[p % i] % p
    B = []
    for j in range(half + 1):
        term, tot = 1, 1
        for k in range(j):
            term = term * (j - k) ** 2 % p * (j + k + 1) % p * pow(inv[k + 1], 3, p) % p
            tot = (tot + term) % p
        B.append(tot)
    full = B + [0] * (p - len(B))
    for j in range(half + 1):
        full[p - 1 - j] = (-1) ** j * B[j] % p
    T = sum((-1) ** j * full[j] * full[j - 1] * inv[j] ** 2 for j in range(1, p)) % p
    U = sum((-1) ** j * (full[j] ** 2 - full[j - 1] ** 2) * inv[j] ** 2 for j in range(1, p)) % p
    assert T == 0 and U == 0
    print("exceptional prime 10733 confirmed from the binomial sum")


GROUPS = {"data": check_data, "internal": check_internal, "A": check_A, "B": check_B, "apery": check_apery, "residues": check_residues,
          "certificate": check_certificate, "remarks": check_remarks, "sweep": check_sweep}

if __name__ == "__main__":
    wanted = sys.argv[1:] or [g for g in GROUPS if g != "sweep"]
    for g in wanted:
        print("== " + g, flush=True)
        GROUPS[g]()
    print("ALL SELECTED CHECKS PASSED")
