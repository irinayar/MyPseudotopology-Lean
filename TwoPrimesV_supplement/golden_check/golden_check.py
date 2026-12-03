"""Exact test of the identities behind the golden-ratio section on random real numbers.
A number is a random fraction with a huge denominator; only positions well below its precision are used.
Checks: N_i is an integer; |N_i| <= 2 G P exp(s_i); the three-term identity N_i c^a - f b^m = -N_{i+1}
when the base changes; z'_i <= z_{i-1}.  Usage: python -I golden_check.py"""
import math
import random
from fractions import Fraction
from math import floor


def digits(xi, b, n):
    out, x = [], xi - floor(xi)
    for _ in range(n):
        x *= b
        d = floor(x)
        out.append(d)
        x -= d
    return out


def run(p, q, seed, changes, kind):
    random.seed(seed)
    top = 60.0  # positions used
    size = {b: int(top / math.log(b)) + 3 for b in (p, q)}
    big = 10 ** 80
    xi = Fraction(random.randrange(big), big)
    if kind == "sparse":  # long runs, so that the bounds are tight in places
        xi = sum(Fraction(1, p ** k) for k in (3, 7, 16, 35)) + Fraction(1, q ** 30) + Fraction(1, big)
    G, P = (p - 1) * (q - 1), max(p, q)
    dig = {b: digits(xi, b, size[b] + 2) for b in (p, q)}
    ip = floor(xi)

    def alpha(b, k):
        t = ip + sum(Fraction(dig[b][j], b ** (j + 1)) for j in range(k))
        if changes:
            t += Fraction(dig[b][k], (b - 1) * b ** k)
        return t

    marks = {b: [0] + [k for k in range(1, size[b]) if alpha(b, k) != alpha(b, k - 1)] for b in (p, q)}
    order = sorted((k * math.log(b), b, k) for b in (p, q) for k in marks[b][1:] if k * math.log(b) <= top - 8)
    data = []
    for i in range(len(order) - 1):
        z, b, k = order[i]
        c = q if b == p else p
        kk = max(m for m in marks[c] if m * math.log(c) < z)
        zz = kk * math.log(c)
        assert zz <= (order[i - 1][0] if i else 0.0) + 1e-12
        al, be = alpha(b, k), alpha(c, kk)
        N = G * b ** k * c ** kk * (al - be)
        assert N.denominator == 1, "not an integer"
        s = z + zz - order[i + 1][0]
        assert abs(int(N)) <= 2 * G * P * math.exp(s) * (1 + 1e-9), ("size", p, q, i, int(N), s)
        for m in (al, be):
            assert abs(xi - m) <= P * math.exp(-order[i + 1][0]) * (1 + 1e-9)
        data.append((z, b, k, c, kk, int(N)))
    tested = 0
    for i in range(len(data) - 1):
        z, b, k, c, kk, N = data[i]
        z1, b1, k1, c1, kk1, N1 = data[i + 1]
        if b1 == b:
            continue
        assert b1 == c and c1 == b and kk1 == k
        fp = (alpha(c, k1) - alpha(c, kk)) * (c - 1) * c ** k1
        assert fp.denominator == 1 and 0 < abs(fp) <= (c - 1) ** 2
        f = (b - 1) * int(fp)
        a = k1 - kk
        assert a >= 1 and N * c ** a - f * b ** k == -N1, ("identity", p, q, i)
        tested += 1
    return len(data), tested


total = tested = 0
for p, q in ((2, 3), (3, 2), (2, 5), (3, 4), (5, 7), (6, 35)):
    for changes in (True, False):
        for seed in range(12):
            n, t = run(p, q, seed, changes, "sparse" if seed == 11 else "random")
            total += n
            tested += t
print("steps checked", total, "identities checked", tested)
