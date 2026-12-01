"""Shortest relations among four prime powers: exact minima, and short heights.  Run with python -I.

For four pairwise coprime bases and P_i(Y) = p_i ** floor(Y / ln p_i), H(Y) is the least max |r_i| over the
non-zero integer r with r.P(Y) = 0 (a lattice of rank 3 in Z^4).  Here H is computed EXACTLY: an LLL-reduced
basis, Gram-Schmidt in exact rationals, and an enumeration of all coefficient vectors whose Euclidean norm is
at most 2 times the best max-norm found so far (a vector of Z^4 with max-norm h has Euclidean norm <= 2h).

Printed, for Y up to YMAX: for several delta the part of the heights with H(Y) < delta * exp(Y/3), and the
largest ratio (b - a)/a over the intervals [a, b] without such a height, for a in three ranges.  Finitely many
heights; nothing is decided for large Y.
Usage: python -I four_bases.py [YMAX]       (default 300)
"""
import math
import sys
from fractions import Fraction

BASES = ((2, 3, 5, 7), (3, 4, 5, 7), (2, 3, 7, 11))
DELTAS = (0.5, 0.3, 0.2, 0.1)


def ext_gcd(a, b):
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b:
        q, (a, b) = a // b, (b, a % b)
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0


def kernel_basis(P):
    n = len(P)
    cols = [[1 if i == j else 0 for i in range(n)] for j in range(n)]
    vals = list(P)
    for j in range(1, n):
        a, b = vals[0], vals[j]
        g, x, y = ext_gcd(a, b)
        c0 = [x * u + y * v for u, v in zip(cols[0], cols[j])]
        cj = [-(b // g) * u + (a // g) * v for u, v in zip(cols[0], cols[j])]
        cols[0], cols[j] = c0, cj
        vals[0], vals[j] = g, 0
    return cols[1:]


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


def lll(B):
    B = [list(v) for v in B]
    n = len(B)

    def gso():
        star, mu, nrm = [], [[Fraction(0)] * n for _ in range(n)], []
        for i in range(n):
            v = [Fraction(x) for x in B[i]]
            for j in range(i):
                mu[i][j] = dot(B[i], star[j]) / nrm[j]
                v = [x - mu[i][j] * y for x, y in zip(v, star[j])]
            star.append(v)
            nrm.append(dot(v, v))
        return mu, nrm

    mu, nrm = gso()
    k = 1
    while k < n:
        for j in range(k - 1, -1, -1):
            q = round(mu[k][j])
            if q:
                B[k] = [x - q * y for x, y in zip(B[k], B[j])]
                for i in range(j):
                    mu[k][i] -= q * mu[j][i]
                mu[k][j] -= q
        if nrm[k] >= (Fraction(3, 4) - mu[k][k - 1] ** 2) * nrm[k - 1]:
            k += 1
        else:
            B[k], B[k - 1] = B[k - 1], B[k]
            mu, nrm = gso()
            k = max(k - 1, 1)
    return B, mu, nrm


def shortest_sup(P):
    """Exact least max-norm of a non-zero relation."""
    B, mu, nrm = lll(kernel_basis(P))
    n = len(B)
    best = min(max(abs(x) for x in b) for b in B)
    # enumerate c with |sum c_i b_i|^2 <= (2 best)^2, by Gram-Schmidt coordinates from the last one
    c = [0] * n

    def rec(i, partial):
        nonlocal best
        if i < 0:
            if any(c):
                v = [sum(c[j] * B[j][t] for j in range(n)) for t in range(len(B[0]))]
                h = max(abs(x) for x in v)
                if h < best:
                    best = h
            return
        bound2 = (2 * best) ** 2 - partial
        if bound2 < 0:
            return
        # centre of the i-th coordinate
        centre = -sum(mu[j][i] * c[j] for j in range(i + 1, n))
        r = math.isqrt(int(bound2 / nrm[i])) + 1 if nrm[i] else 0
        lo, hi = math.floor(centre - r) - 1, math.ceil(centre + r) + 1
        for ci in range(lo, hi + 1):
            d = (ci - centre)
            add = d * d * nrm[i]
            if add <= bound2:
                c[i] = ci
                rec(i - 1, partial + add)
        c[i] = 0

    rec(n - 1, Fraction(0))
    return best


def stretches(bases, ymax):
    limit = ymax + 3.0
    jumps = []
    for i, p in enumerate(bases):
        v, k = p, 1
        while k * math.log(p) <= limit:
            jumps.append((v, i))
            v, k = v * p, k + 1
    jumps.sort()
    P = [1] * len(bases)
    for j, (v, i) in enumerate(jumps[:-1]):
        P[i] = v
        start, end = math.log(v), math.log(jumps[j + 1][0])
        if 5 < start < ymax:
            yield start, min(end, float(ymax)), tuple(P)


def main():
    ymax = int(sys.argv[1]) if len(sys.argv) > 1 else 300
    ranges = ((ymax / 16, ymax / 8), (ymax / 8, ymax / 4), (ymax / 4, ymax / 2))
    for bases in BASES:
        data = [(s, e, math.log(shortest_sup(P))) for s, e, P in stretches(bases, ymax)]
        total = data[-1][1] - data[0][0]
        print("bases %s: %d stretches" % (bases, len(data)), flush=True)
        for delta in DELTAS:
            shift = math.log(delta)
            measure = 0.0
            gap_start = data[0][0]
            thetas = [0.0, 0.0, 0.0]
            for s, e, logh in data:
                low = max(s, 3 * (logh - shift))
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
