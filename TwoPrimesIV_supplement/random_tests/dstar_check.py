"""Check D* = gcd_i (p_i-1) p_i^L for pairwise coprime bases. Run with python -I."""
import itertools
from fractions import Fraction
from math import gcd


def val(n, q):
    v = 0
    while n % q == 0:
        n //= q
        v += 1
    return v


def primes_upto(n):
    return [q for q in range(2, n + 1) if all(q % d for d in range(2, int(q ** 0.5) + 1))]


def digits(x, p, n):
    out = []
    for _ in range(n):
        x = x * p
        d = x.numerator // x.denominator
        out.append(d)
        x -= d
    return out


PR = primes_upto(200)
sets = 0
points = 0
smaller = 0
for s in (2, 3, 4):
    pool = range(2, 31 if s < 4 else 20)
    for bases in itertools.combinations(pool, s):
        if any(gcd(a, b) != 1 for a, b in itertools.combinations(bases, 2)):
            continue
        sets += 1
        G = 1
        for p in bases:
            G *= p - 1
        L = G.bit_length() + 1  # L >= 1 + log2 G
        values = []
        for n in (L, L + 1, L + 7):
            g = 0
            for p in bases:
                g = gcd(g, (p - 1) * p ** n)
            values.append(g)
        assert len(set(values)) == 1, (bases, values)
        D = values[0]
        assert G % D == 0, (bases, D, G)
        # valuation description: min of v_q(p_i - 1) over the bases p_i prime to q
        formula = 1
        for q in PR:
            vs = [val(p - 1, q) for p in bases if p % q and p > 1]
            formula *= q ** min(vs)
        assert formula == D, (bases, D, formula)
        smaller += D < G
        # every j/D has no digit change at a place beyond L, in every base
        for j in range(-D, 2 * D + 1):
            x = Fraction(j, D)
            for p in bases:
                a = digits(x - (x.numerator // x.denominator), p, L + 12)
                assert len(set(a[L:])) == 1, (bases, x, p, a)
                points += 1
print("base sets", sets, "| point-base pairs", points, "| sets with D* < G", smaller)
for bases in ((2, 3), (2, 5), (3, 5), (5, 7), (2, 3, 5), (3, 5, 7), (2, 5, 7)):
    G = 1
    g = 0
    for p in bases:
        G *= p - 1
    for p in bases:
        g = gcd(g, (p - 1) * p ** 40)
    print(bases, "G =", G, "D* =", g)
