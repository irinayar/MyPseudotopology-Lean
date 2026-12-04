"""Fewest marks of a number of the common grid of the bases 6 and 10, and a test of the empty-window step.

(1) T = a / 2^h with a odd, 0 < a < 2^h: T has terminating expansions of h digits in both bases (6^h T = a 3^h,
    10^h T = a 5^h).  For each h the smallest total number of non-zero digits, and of digit changes, over all a.
(2) For bases p, q and a window (Y, R Y] with R > 2 - lambda: two cuts with denominators (p-1) p^n and (q-1) q^m,
    n = floor(Y / log p), m = floor(Y / log q), which are within (p + q) exp(-R Y) of each other must be equal.
    Checked exactly: the smallest non-zero distance 1 / lcm is compared with (p + q) exp(-R Y).
Usage: python -I grid_marks.py
"""
import math


def digits(x, base, length):
    out = []
    for _ in range(length):
        x, d = divmod(x, base)
        out.append(d)
    assert x == 0
    return out[::-1]


def counts(x, base, length):
    d = digits(x, base, length) + [0]
    nz = sum(1 for v in d if v)
    dc = sum(1 for u, v in zip(d, d[1:]) if u != v)
    return nz, dc


print("T = a/2^h, bases 6 and 10: smallest totals over all odd a")
print(" h   non-zero (a)        changes (a)        ln h")
for h in range(2, 21):
    p3, p5 = 3 ** h, 5 ** h
    best_nz = best_dc = None
    for a in range(1, 2 ** h, 2):
        n6, c6 = counts(a * p3, 6, h)
        n10, c10 = counts(a * p5, 10, h)
        if best_nz is None or n6 + n10 < best_nz[0]:
            best_nz = (n6 + n10, a)
        if best_dc is None or c6 + c10 < best_dc[0]:
            best_dc = (c6 + c10, a)
    print("%2d   %3d (%7d)      %3d (%7d)      %.2f" % (h, best_nz[0], best_nz[1], best_dc[0], best_dc[1],
                                                  math.log(h)), flush=True)


def val(x, r):
    c = 0
    while x % r == 0:
        x //= r
        c += 1
    return c


def lam(p, q):
    primes = [r for r in range(2, max(p, q) + 1)
              if all(r % s for s in range(2, r)) and (p % r == 0 or q % r == 0)]
    return sum(min(val(p, r) / math.log(p), val(q, r) / math.log(q)) * math.log(r) for r in primes)


print("empty-window step: first Y of a tested range from which on the smallest distance beats the bound")
for p, q in [(6, 10), (2, 6), (10, 20), (2, 3), (12, 18)]:
    R = 2 - lam(p, q) + 0.1
    last_bad = 0.0
    for k in range(1, 4001):
        Y = k * 0.05
        n, m = int(Y / math.log(p)), int(Y / math.log(q))
        a, b = (p - 1) * p ** n, (q - 1) * q ** m
        lc = a * b // math.gcd(a, b)
        if math.log(lc) + math.log(p + q) >= R * Y:   # 1/lcm <= (p+q) exp(-RY): equality not forced
            last_bad = Y
    print("  p=%2d q=%2d  lambda=%.3f  R=%.3f  last Y (up to 200) not forced: %.2f" % (p, q, lam(p, q), R, last_bad))
