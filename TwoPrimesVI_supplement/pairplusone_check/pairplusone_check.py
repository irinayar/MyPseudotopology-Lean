"""Finite check (TwoPrimesVI, Proposition pairplusone): bases 2, 6 (pair, lambda = ln2/ln6) and 5 (coprime third base), ratios R1, R2, R3,
fixed targets th, C = 1/2. Counts the components N(Y) of the solution set mod 1 by intersecting the three families of intervals (floating point)
and compares with the count g' P3 (l_k + l_3) summed over the admissible k of Lemma tworatio (g' = gcd(P1,P2), l_k the length of the pair's
intervals for k, l_3 = 2 e3/P3), which is the number of near-coincidences of the two coprime grids used in the proof (up to +-1 per family)."""
import math
import sys


def fam(p, th, R, Y, C):
    n = int(Y / math.log(p))
    P = p ** n
    eps = C * math.exp(-(R - 1) * Y)
    rad = eps / P
    return [((th + m) / P - rad, (th + m) / P + rad) for m in range(-1, P + 1)]


def intersect(A, B):
    out, i, j = [], 0, 0
    while i < len(A) and j < len(B):
        lo, hi = max(A[i][0], B[j][0]), min(A[i][1], B[j][1])
        if lo < hi:
            out.append((lo, hi))
        if A[i][1] < B[j][1]:
            i += 1
        else:
            j += 1
    return out


def count(Y, R, th, C=0.5):
    F = [fam(p, t, r, Y, C) for p, t, r in zip((2, 6, 5), th, R)]
    S = intersect(intersect(F[0], F[1]), F[2])
    return len([(lo, hi) for lo, hi in S if hi > 0 and lo < 1])


def pred(Y, R, th, C=0.5):
    n = [int(Y / math.log(p)) for p in (2, 6, 5)]
    P = [p ** k for p, k in zip((2, 6, 5), n)]
    g = math.gcd(P[0], P[1])
    a, b = P[1] // g, P[0] // g
    M = a * P[0]
    e = [C * math.exp(-(r - 1) * Y) for r in R]
    u, S = a * th[0] - b * th[1], a * e[0] + b * e[1]
    tot = 0.0
    for k in range(math.floor(u - S) - 1, math.ceil(u + S) + 2):
        d = abs(u - k)
        if d < S:
            tot += g * P[2] * (min(2 * a * e[0], 2 * b * e[1], S - d) / M + 2 * e[2] / P[2])
    return tot


lam = math.log(2) / math.log(6)
cases = [((1.7, 1.8, 1.05), (0.0, 0.0, 0.0)), ((1.65, 1.7, 1.2), (0.25, 0.5, 0.4)), ((1.7, 1.8, 1.05), (0.3, 0.7, 0.1))]
Ys = [int(y) for y in sys.argv[1:]] or [8, 9, 10, 11, 12, 13, 14]
for R, th in cases:
    print("R =", R, "targets =", th, "exponent lambda + 1 - min(R_A, R3) =", round(max(0.0, lam + 1 - min(max(R[0], R[1]), R[2])), 4))
    for Y in Ys:
        print("  Y = %2d  N = %4d  g'P3(l_k + l_3) = %7.1f" % (Y, count(Y, R, th), pred(Y, R, th)))
