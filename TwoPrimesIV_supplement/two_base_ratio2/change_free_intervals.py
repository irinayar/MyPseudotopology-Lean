"""Exact search for intervals (Y,2Y] without digit changes in two coprime bases p < q.

For a base l put n = floor(Y/ln l) and M = floor(2Y/ln l).  No digit change at the places
n+1..M means a_{n+1} = ... = a_{M+1} = d.  That is, xi lies in
    [alpha - d*L/(l-1), alpha - d*L/(l-1) + L),   L = l^-(M+1),
where alpha = ((l-1)T + d) / ((l-1) l^n) and T = floor(xi l^n).
Y runs through all pieces on which n and M are constant for both bases (n >= 2 in both),
while p^n <= LIMIT.  A piece is reported if two such intervals, one for each base, with
alpha != beta, intersect for some 0 <= xi < 1.  (alpha = beta occurs only for the
finitely many rationals with denominator dividing (p-1)(q-1).)
All comparisons of interval end points are made in integers.  The cut points in Y are
computed in floating point; each piece is represented by its midpoint.

Usage: python change_free_intervals.py [LIMIT]
"""
import math
import sys


def pieces(p, q, ymax):
    cuts = {0.0, ymax}
    for base in (p, q):
        k = 1
        while k * math.log(base) / 2 < ymax:
            cuts.add(k * math.log(base) / 2)
            k += 1
    ordered = sorted(cuts)
    return [(ordered[i] + ordered[i + 1]) / 2 for i in range(len(ordered) - 1)]


def search(p, q, n, M, m, N):
    """First pair of intersecting intervals with alpha != beta, or None."""
    gp, gq = p - 1, q - 1
    scale = gp * gq * p ** (M + 1) * q ** (N + 1)   # every end point times scale is an integer
    Lp, Lq = scale // p ** (M + 1), scale // q ** (N + 1)
    ua, ub = scale // (gp * p ** n), scale // (gq * q ** m)
    assert Lp % gp == 0 and Lq % gq == 0
    sp, sq = Lp // gp, Lq // gq
    for T in range(p ** n):
        for d in range(p):
            A = (gp * T + d) * ua
            lo, hi = A - d * sp, A - d * sp + Lp
            for b in range(max(0, (A - Lp - Lq) // ub), (A + Lp + Lq) // ub + 2):
                B = b * ub
                if B == A:
                    continue
                for f in ([0, gq] if b % gq == 0 else [b % gq]):
                    U = (b - f) // gq
                    if 0 <= U < q ** m and max(lo, B - f * sq) < min(hi, B - f * sq + Lq):
                        return (T, d, U, f)
    return None


def h_value(p, q):
    """Largest divisor of lcm(p-1, q-1) which is prime to p*q."""
    h = (p - 1) * (q - 1) // math.gcd(p - 1, q - 1)
    while math.gcd(h, p * q) > 1:
        h //= math.gcd(h, p * q)
    return h


if __name__ == "__main__":
    limit = int(sys.argv[1]) if len(sys.argv) > 1 else 300000
    for p, q in [(2, 3), (2, 5), (3, 4), (2, 9), (4, 9), (3, 5), (2, 7), (3, 7), (5, 7)]:
        found, tried, top = [], 0, 0.0
        for Y in pieces(p, q, 40.0):
            n, m = int(Y / math.log(p)), int(Y / math.log(q))
            M, N = int(2 * Y / math.log(p)), int(2 * Y / math.log(q))
            if n < 2 or m < 2:
                continue
            if p ** n > limit:
                break
            tried += 1
            top = Y
            if search(p, q, n, M, m, N) is not None:
                found.append(round(Y, 3))
        h = h_value(p, q)
        print((p, q), "h=%d" % h, "h(1+1/q)<sqrt(p):", h * (1 + 1 / q) < math.sqrt(p),
              "| pieces %d, up to Y=%.2f, with a change-free interval: %d" % (tried, top, len(found)),
              "| last such Y:", found[-3:])
