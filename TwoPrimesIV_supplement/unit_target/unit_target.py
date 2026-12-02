"""Smallest solutions of t1*P1 + t2*P2 + t3*P3 = D for three bases.  Run with python -I.

P_i(Y) = p_i ** floor(Y / ln p_i).  For every stretch of constant P_i with 5 < Y < YMAX the program computes, exactly,
the least value m(Y) of max |t_i| over the integer solutions of t.P = D (a closest vector problem in a lattice of
rank 2), and the ratio q = m / exp(Y/2).  The criterion for the closed set F to be finite asks for a D with q(Y) -> 0.
Printed for several delta: the part of the heights with q < delta; for blocks [A, 2A] with A = 8, 16, ... the
largest q in the block and the smallest q in the block.  Finitely many heights; nothing is decided for large Y.

Usage: python -I unit_target.py [YMAX] [D]        (defaults 1200, 1)
Exactness: kernel basis from extended gcd, LLL in exact rationals, enumeration of all lattice vectors whose
Euclidean distance to the target is at most sqrt(3) times the best max-norm found so far.
"""
import math
import sys
from fractions import Fraction

BASES = ((2, 3, 5), (3, 5, 7), (2, 5, 7))
DELTAS = (0.5, 0.2, 0.1, 0.05)


def ext_gcd(a, b):
    x0, x1, y0, y1 = 1, 0, 0, 1
    while b:
        q, (a, b) = a // b, (b, a % b)
        x0, x1 = x1, x0 - q * x1
        y0, y1 = y1, y0 - q * y1
    return a, x0, y0


def dot(a, b):
    return sum(x * y for x, y in zip(a, b))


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
    return cols[0], cols[1:]          # a vector with value gcd (= 1 here), and a basis of the kernel


def gauss_reduce(u, v):
    """Lagrange reduction of a rank-2 lattice with exact integers."""
    if dot(u, u) < dot(v, v):
        u, v = v, u
    while True:
        k = (2 * dot(u, v) + dot(v, v)) // (2 * dot(v, v))
        u = [a - k * b for a, b in zip(u, v)]
        if dot(u, u) >= dot(v, v):
            return v, u
        u, v = v, u


def least_solution(P, D):
    """Exact least max |t_i| over the integers t with t.P = D (gcd(P) = 1)."""
    x0, K = kernel_basis(P)
    assert dot(x0, P) == 1
    t0 = [D * a for a in x0]
    b1, b2 = gauss_reduce(K[0], K[1])
    n11, n12, n22 = dot(b1, b1), dot(b1, b2), dot(b2, b2)
    det = n11 * n22 - n12 * n12
    # real coordinates (c1, c2) of the point of the plane nearest to -t0
    r1, r2 = -dot(t0, b1), -dot(t0, b2)
    c1 = Fraction(n22 * r1 - n12 * r2, det)
    c2 = Fraction(n11 * r2 - n12 * r1, det)
    m1, m2 = round(c1), round(c2)
    best = max(abs(t0[i] + m1 * b1[i] + m2 * b2[i]) for i in range(3))
    # enumerate m2 then m1 around the centre, with Euclidean distance^2 <= 3 best^2
    h = Fraction(n12, n11)
    g22 = Fraction(det, n11)                    # squared length of the component of b2 orthogonal to b1
    # distance^2 = n11 (m1 - c1' )^2 + g22 (m2 - c2)^2 with c1' = c1 + h (c2 - m2)
    limit = 3 * best * best
    r2max = math.isqrt(int(limit / g22)) + 2
    for a2 in range(m2 - r2max, m2 + r2max + 1):
        rest = limit - g22 * (a2 - c2) ** 2
        if rest < 0:
            continue
        c1p = c1 + h * (c2 - a2)
        r1max = math.isqrt(int(rest / n11)) + 2
        for a1 in range(math.floor(c1p) - r1max, math.ceil(c1p) + r1max + 1):
            v = max(abs(t0[i] + a1 * b1[i] + a2 * b2[i]) for i in range(3))
            if v < best:
                best = v
                limit = 3 * best * best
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
    ymax = int(sys.argv[1]) if len(sys.argv) > 1 else 1200
    D = int(sys.argv[2]) if len(sys.argv) > 2 else 1
    blocks = []
    A = 8
    while 2 * A <= ymax:
        blocks.append(A)
        A *= 2
    for bases in BASES:
        data = [(s, e, math.log(least_solution(P, D))) for s, e, P in stretches(bases, ymax)]
        # q at the start of a stretch is the largest in the stretch; the stretch is short, so use the log of m minus y/2
        print("bases %s, D = %d: %d stretches" % (bases, D, len(data)), flush=True)
        total = data[-1][1] - data[0][0]
        for delta in DELTAS:
            measure = 0.0
            for s, e, logm in data:
                low = max(s, 2 * (logm - math.log(delta)))     # q < delta iff Y > 2 (ln m - ln delta)
                if low < e:
                    measure += e - low
            print("  delta %.2f: part of the heights with q < delta: %.4f" % (delta, measure / total), flush=True)
        for A in blocks:
            qs = []
            for s, e, logm in data:
                if s >= A and e <= 2 * A:
                    qs.append(math.exp(logm - e / 2))           # smallest q on the stretch (at its end)
            qmax = []
            for s, e, logm in data:
                if s >= A and e <= 2 * A:
                    qmax.append(math.exp(logm - s / 2))         # largest q on the stretch (at its start)
            print("  block [%d,%d]: %d stretches, largest q %.3f, smallest q %.5f" % (A, 2 * A, len(qs), max(qmax), min(qs)),
                  flush=True)


if __name__ == "__main__":
    main()
