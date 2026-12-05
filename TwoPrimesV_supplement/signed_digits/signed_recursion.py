"""Test the elementary recursion for marks with signed digits, two coprime bases.

For a base l a signed expansion x = sum d_k l^-k with |d_k| < l.  The marks are the places with d_k != 0,
their positions k ln l.  With all positions listed in order z_1 <= z_2 <= ... the recursion

    z_(i+1) <= z_i + z_(i-1) + c0 ,   c0 = ln(2 P),  P = max base,

is claimed for z_(i+1) > ln(P/dist(x, Z)).  Digits: the non-adjacent form in base 2 and balanced ternary,
plus randomly re-written redundant forms of both.  Integer arithmetic only for the digits.
"""
import math
import random
from math import isqrt


def naf(m):
    """Signed binary digits of the integer m, least significant first, non-adjacent."""
    out = []
    while m:
        if m & 1:
            d = 2 - (m % 4)
            m -= d
        else:
            d = 0
        out.append(d)
        m //= 2
    return out


def balanced3(m):
    out = []
    while m:
        r = m % 3
        d = r if r < 2 else -1
        m = (m - d) // 3
        out.append(d)
    return out


def redundant(digits, base, rng, rounds):
    """Rewrite with the carry rule d_k + 1*base^k = base^(k+1), keeping |d| < base."""
    d = digits[:] + [0, 0]
    for _ in range(rounds):
        k = rng.randrange(len(d) - 1)
        for s in (1, -1):
            a, b = d[k] - s * base, d[k + 1] + s
            if abs(a) < base and abs(b) < base:
                d[k], d[k + 1] = a, b
                break
    while d and d[-1] == 0:
        d.pop()
    return d


def main():
    rng = random.Random(20261204)
    n2 = 6000
    n3 = int(n2 * math.log(2) / math.log(3))
    margin = 60
    top = (n2 - margin) * math.log(2)
    c0 = math.log(6)
    total = bad = 0
    worst = -1e9
    numbers = []
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29):
        numbers.append(("sqrt%d" % a, lambda N, a=a: isqrt(a * N * N) - isqrt(a) * N))
    for t in range(30):
        bits = rng.getrandbits(12000)
        numbers.append(("random%d" % t, lambda N, bits=bits: bits * N >> 12000))
    for name, f in numbers:
        # f(N) = floor(frac(x) * N)
        m2 = f(1 << (n2 + margin))
        m3 = f(3 ** (n3 + margin))
        x = f(10 ** 30) / 10 ** 30
        dist = min(x, 1 - x)
        for variant in range(3):
            d2 = naf(m2)
            d3 = balanced3(m3)
            if variant:
                d2 = redundant(d2, 2, rng, 20000 * variant)
                d3 = redundant(d3, 3, rng, 20000 * variant)
            z = [(n2 + margin - i) * math.log(2) for i, d in enumerate(d2) if d]
            z += [(n3 + margin - i) * math.log(3) for i, d in enumerate(d3) if d]
            z = sorted(v for v in z if v > 0 and v <= top)
            for i in range(1, len(z) - 1):
                if z[i + 1] <= math.log(3 / dist):
                    continue
                gap = z[i + 1] - z[i] - z[i - 1] - c0
                total += 1
                worst = max(worst, gap)
                if gap > 1e-9:
                    bad += 1
    print("numbers: %d, expansions per number: 3" % len(numbers))
    print("steps checked: %d, violations: %d, largest value of z(i+1)-z(i)-z(i-1)-c0: %.4f" % (total, bad, worst))


main()
