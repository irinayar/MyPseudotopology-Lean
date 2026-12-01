"""Second computation of the table of short relations, by another method. Run with python -I.

Differences from the program in the supplement: the jumps are ordered as the integers p^k (no
logarithms are needed for the order); the kernel basis comes from x*P1 + y*P2 = 1; and the lattice
of rank 2 is reduced directly in the max norm (Gauss reduction for a general norm: a basis with
|a| <= |b| <= min_k |b - k a| has |a| equal to the first minimum).  Statistics as defined there.
Usage: short_relations_second.py [YMAX]
"""
import math
import sys

BASES = ((2, 3, 5), (3, 5, 7), (2, 5, 7))
DELTAS = (0.5, 0.2, 0.1, 0.05)


def ext_gcd(a, b):
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b:
        q, (a, b) = a // b, (b, a % b)
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0


def sup(v):
    return max(abs(v[0]), abs(v[1]), abs(v[2]))


def best_multiple(a, b):
    """An integer k which minimises sup(b - k a) (a convex function of k)."""
    def f(k):
        return max(abs(b[0] - k * a[0]), abs(b[1] - k * a[1]), abs(b[2] - k * a[2]))
    bound = 2 * sup(b) // sup(a) + 2
    lo, hi = -bound, bound
    while lo < hi:
        mid = (lo + hi) // 2
        if f(mid + 1) >= f(mid):
            hi = mid
        else:
            lo = mid + 1
    return lo


def first_minimum(P):
    P1, P2, P3 = P
    g, x, y = ext_gcd(P1, P2)
    assert g == 1
    a = (P2, -P1, 0)
    b = (x * P3, y * P3, -1)
    for v in (a, b):
        assert v[0] * P1 + v[1] * P2 + v[2] * P3 == 0
    if sup(b) < sup(a):
        a, b = b, a
    while True:
        k = best_multiple(a, b)
        b = (b[0] - k * a[0], b[1] - k * a[1], b[2] - k * a[2])
        if sup(b) >= sup(a):
            return sup(a)
        a, b = b, a


def stretches(bases, ymax):
    limit = ymax + 3.0
    jumps = []
    for i, p in enumerate(bases):
        v, k = p, 1
        while k * math.log(p) <= limit:
            jumps.append((v, i))
            v, k = v * p, k + 1
    jumps.sort()
    P = [1, 1, 1]
    for j, (v, i) in enumerate(jumps[:-1]):
        P[i] = v
        start, end = math.log(v), math.log(jumps[j + 1][0])
        if 5 < start < ymax:
            yield start, min(end, float(ymax)), tuple(P)


def main():
    ymax = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
    ranges = ((ymax / 16, ymax / 8), (ymax / 8, ymax / 4), (ymax / 4, ymax / 2))
    for bases in BASES:
        data = [(s, e, math.log(first_minimum(P))) for s, e, P in stretches(bases, ymax)]
        total = data[-1][1] - data[0][0]
        print("bases %s: %d stretches" % (bases, len(data)), flush=True)
        for delta in DELTAS:
            shift = math.log(delta)
            measure = 0.0
            gap_start = data[0][0]
            thetas = [0.0, 0.0, 0.0]
            for s, e, logh in data:
                low = max(s, 2 * (logh - shift))
                if low >= e:
                    continue
                measure += e - low
                if low > gap_start:
                    for n, (r0, r1) in enumerate(ranges):
                        if r0 <= gap_start < r1:
                            thetas[n] = max(thetas[n], (low - gap_start) / gap_start)
                gap_start = e
            print("  delta %.2f: part of the heights %.4f; largest theta for a in "
                  "[%d,%d), [%d,%d), [%d,%d): %.3f %.3f %.3f"
                  % ((delta, measure / total) + tuple(int(t) for r in ranges for t in r) + tuple(thetas)),
                  flush=True)


if __name__ == "__main__":
    main()
