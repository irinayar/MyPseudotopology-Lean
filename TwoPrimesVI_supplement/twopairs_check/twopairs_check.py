"""Finite check (TwoPrimesVI, Corollary coprimeblocks) for two pairs without a common prime: {2, 6} and {5, 35}, different ratios,
fixed targets, C = 1/2. N(Y) = number of components of the solution set mod 1 (intersection of the four families of intervals, floating
point), compared with sum over admissible k1, k2 of g1' g2' (l_{k1} + l_{k2}), the count of near-coincidences of the two coprime grids of
pair centres used in the proof (up to boundary effects)."""
import math
import sys


def fam(p, th, R, Y, C):
    n = int(Y / math.log(p))
    P = p ** n
    rad = C * math.exp(-(R - 1) * Y) / P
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


bases = (2, 6, 5, 35)


def count(Y, R, th, C=0.5):
    F = [fam(p, t, r, Y, C) for p, t, r in zip(bases, th, R)]
    S = intersect(intersect(F[0], F[1]), intersect(F[2], F[3]))
    return len([(lo, hi) for lo, hi in S if hi > 0 and lo < 1])


def pair_families(p1, p2, t1, t2, R1, R2, Y, C):
    P1, P2 = p1 ** int(Y / math.log(p1)), p2 ** int(Y / math.log(p2))
    g = math.gcd(P1, P2)
    a, b = P2 // g, P1 // g
    M = a * P1
    e1, e2 = C * math.exp(-(R1 - 1) * Y), C * math.exp(-(R2 - 1) * Y)
    u, S = a * t1 - b * t2, a * e1 + b * e2
    lens = []
    for k in range(math.floor(u - S) - 1, math.ceil(u + S) + 2):
        d = abs(u - k)
        if d < S:
            lens.append(min(2 * a * e1, 2 * b * e2, S - d) / M)
    return g, lens


def pred(Y, R, th, C=0.5):
    g1, l1 = pair_families(2, 6, th[0], th[1], R[0], R[1], Y, C)
    g2, l2 = pair_families(5, 35, th[2], th[3], R[2], R[3], Y, C)
    return sum(g1 * g2 * (x + y) for x in l1 for y in l2)


lam1, lam2 = math.log(2) / math.log(6), math.log(5) / math.log(35)
cases = [((1.7, 1.8, 1.6, 1.65), (0.0, 0.0, 0.0, 0.0)), ((1.65, 1.7, 1.6, 1.62), (0.2, 0.4, 0.3, 0.1))]
Ys = [int(y) for y in sys.argv[1:]] or [8, 9, 10, 11, 12, 13, 14]
print("lambda({2,6}) = %.4f, lambda({5,35}) = %.4f" % (lam1, lam2))
for R, th in cases:
    rA, rB = max(R[0], R[1]), max(R[2], R[3])
    print("R =", R, "targets =", th, "exponent lambda1 + lambda2 - min(rA, rB) (full rooms) =", round(max(0, lam1 + lam2 - min(rA, rB)), 4))
    for Y in Ys:
        print("  Y = %2d  N = %5d  predicted = %8.1f" % (Y, count(Y, R, th), pred(Y, R, th)))
