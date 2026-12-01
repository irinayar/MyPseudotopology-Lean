"""Shortest relations r1*P1 + r2*P2 + r3*P3 = 0 for three pairwise coprime bases.

P_i(Y) = p_i ** floor(Y / ln p_i).  H(Y) is the least value of max |r_i| over
the non-zero integer relations.  The program prints, for 5 < Y < YMAX:

  * a check of H against an exhaustive search for small Y,
  * for several delta: the part of the heights with H(Y) < delta * exp(Y/2), and
    the largest theta = (b - a)/a over the intervals [a, b] which hold no such
    height, for a in three ranges.

Usage: python -I short_relations.py [YMAX]      (default 2000)

H is computed in exact integers.  The relations form a lattice of rank 2.  For a
Gauss-reduced basis v, u (|v| <= |u|) a vector a*v + b*u whose largest entry is
at most that of v has |a| <= 2 and |b| <= 2, so a search over |a|, |b| <= 3
finds the least value.  The jumps k*ln(p) are ordered with 60-digit decimal
logarithms, and the printed statistics use floating point.
"""
import math
import sys
from decimal import Decimal, getcontext

getcontext().prec = 60

BASES = ((2, 3, 5), (3, 5, 7), (2, 5, 7))
DELTAS = (0.5, 0.2, 0.1, 0.05)


def shortest(P):
    """Least max |r_i| over the non-zero integer r with r.P = 0."""
    P1, P2, P3 = P
    r1 = (-P3 * pow(P1, -1, P2)) % P2
    u = [P2, -P1, 0]
    v = [r1, (-P3 - r1 * P1) // P2, 1]
    assert sum(a * b for a, b in zip(v, P)) == 0

    def norm2(a):
        return sum(x * x for x in a)

    def dot(a, b):
        return sum(x * y for x, y in zip(a, b))

    if norm2(u) < norm2(v):
        u, v = v, u
    while True:  # Gauss reduction; afterwards v is the shorter vector
        k = (2 * dot(u, v) + norm2(v)) // (2 * norm2(v))
        u = [a - k * b for a, b in zip(u, v)]
        if norm2(u) >= norm2(v):
            break
        u, v = v, u
    return min(max(abs(a * x + b * y) for x, y in zip(v, u))
               for a in range(-3, 4) for b in range(-3, 4) if a or b)


def brute(P, bound):
    """The same by exhaustive search up to `bound` (small cases only)."""
    P1, P2, P3 = P
    best = None
    for r1 in range(-bound, bound + 1):
        for r2 in range(-bound, bound + 1):
            n = -(r1 * P1 + r2 * P2)
            if n % P3 == 0 and (r1 or r2):
                h = max(abs(r1), abs(r2), abs(n // P3))
                if best is None or h < best:
                    best = h
    return best


def stretches(bases, ymax):
    """The intervals [start, end) on which all P_i are constant, with the P_i."""
    logs = [Decimal(p).ln() for p in bases]
    jumps = sorted((k * logs[i], i) for i, p in enumerate(bases)
                   for k in range(1, int(ymax / float(logs[i])) + 2))
    n = [0, 0, 0]
    start = Decimal(0)
    for x, i in jumps:
        P = [p ** n[j] for j, p in enumerate(bases)]
        if start > 5 and start < ymax:
            yield float(start), min(float(x), float(ymax)), P
        if x >= ymax:
            break
        start = x
        n[i] += 1


def main():
    ymax = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    # a stays below YMAX/2, so that the intervals are not cut off by the end
    ranges = ((ymax / 16, ymax / 8), (ymax / 8, ymax / 4), (ymax / 4, ymax / 2))
    for bases in BASES:
        checked = 0
        for start, end, P in stretches(bases, 11):
            h = shortest(P)
            assert brute(P, h) == h, (bases, P, h, brute(P, h))
            checked += 1
        data = [(start, end, math.log(shortest(P))) for start, end, P in stretches(bases, ymax)]
        total = data[-1][1] - data[0][0]
        print("bases %s: %d stretches; H agrees with exhaustive search on %d small ones"
              % (bases, len(data), checked))
        for delta in DELTAS:
            # H < delta e^(Y/2) exactly for Y > 2 ln(H/delta)
            short = []
            for start, end, logh in data:
                low = max(start, 2 * (logh - math.log(delta)))
                if low < end:
                    if short and low <= short[-1][1]:
                        short[-1][1] = end
                    else:
                        short.append([low, end])
            part = sum(b - a for a, b in short) / total
            free = []
            last = data[0][0]
            for a, b in short:
                if a > last:
                    free.append((last, a))
                last = b
            if data[-1][1] > last:
                free.append((last, data[-1][1]))
            # no interval which starts in the ranges may run to the end
            assert all(b < data[-1][1] for a, b in free if ranges[0][0] <= a < ranges[-1][1])
            thetas = []
            for lo, hi in ranges:
                thetas.append(max([(b - a) / a for a, b in free if lo <= a < hi] or [0.0]))
            print("  delta %.2f: part of the heights %.4f; largest theta for a in "
                  "[%d,%d), [%d,%d), [%d,%d): %.3f %.3f %.3f"
                  % ((delta, part) + tuple(int(t) for r in ranges for t in r) + tuple(thetas)))


if __name__ == "__main__":
    main()
