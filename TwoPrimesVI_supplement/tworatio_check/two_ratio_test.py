"""Exact check (TwoPrimesVI, exact test with two ratios): for P1, P2 with a P1 = b P2 (a, b coprime), M = a P1, u = a th1 - b th2,
the set of xi in [0,1) with ||P1 xi - th1|| <= e1 and ||P2 xi - th2|| <= e2 (e1, e2 < 1/2) consists, for each integer k with
|u - k| < a e1 + b e2, of g' = P1/b intervals of length min(2 b e2, 2 a e1, a e1 + b e2 - |u - k|)/M.
Compared with the measure computed by intersecting the two families of intervals, in exact rational arithmetic."""
from fractions import Fraction as F
from math import gcd, floor, ceil
import random


def intervals(P, th, e):
    # intervals of xi in [0,1) (as a circle cut at 0) with ||P xi - th|| <= e: centres (th + m)/P
    out = []
    for m in range(-1, P + 1):
        lo, hi = (th + m - e) / P, (th + m + e) / P
        lo, hi = max(lo, F(0)), min(hi, F(1))
        if lo < hi:
            out.append((lo, hi))
    return out


def measure_both(P1, th1, e1, P2, th2, e2):
    A, B = intervals(P1, th1, e1), intervals(P2, th2, e2)
    i = j = 0
    tot = F(0)
    while i < len(A) and j < len(B):
        lo, hi = max(A[i][0], B[j][0]), min(A[i][1], B[j][1])
        if lo < hi:
            tot += hi - lo
        if A[i][1] < B[j][1]:
            i += 1
        else:
            j += 1
    return tot


def formula(P1, th1, e1, P2, th2, e2):
    g = gcd(P1, P2)
    a, b = P2 // g, P1 // g
    M = a * P1
    u = a * th1 - b * th2
    S = a * e1 + b * e2
    tot = F(0)
    for k in range(floor(u - S) - 1, ceil(u + S) + 2):
        d = abs(u - k)
        if d < S:
            tot += g * min(2 * b * e2, 2 * a * e1, S - d) / M
    return tot


random.seed(7)
cases = 0
bad = 0
for (p1, p2) in [(2, 6), (4, 6), (6, 12), (2, 3), (10, 15), (12, 18)]:
    for n1 in range(1, 8):
        for n2 in range(1, 6):
            P1, P2 = p1 ** n1, p2 ** n2
            if P1 * P2 > 10 ** 7 or P1 > 20000 or P2 > 20000:
                continue
            for _ in range(4):
                th1, th2 = F(random.randint(0, 999), 1000), F(random.randint(0, 999), 1000)
                e1 = F(random.randint(1, 400), 1000) / random.choice([1, 10, 100])
                e2 = F(random.randint(1, 400), 1000) / random.choice([1, 10, 100])
                m1 = measure_both(P1, th1, e1, P2, th2, e2)
                m2 = formula(P1, th1, e1, P2, th2, e2)
                cases += 1
                if m1 != m2:
                    bad += 1
                    if bad <= 5:
                        print("DIFF", p1, p2, n1, n2, th1, th2, e1, e2, float(m1), float(m2))
print("cases:", cases, " exact disagreements:", bad)
