"""All possible (L, A) of a nontrivial 3x+1 cycle whose elements all exceed M0 (necessary condition):
L/A in the open interval I = (x, y), x = log2 3, y = log2(3 + 1/M0). Descend the Stern-Brocot tree to the Farey neighbours
p/q < x < y < r/s (rq - ps = 1) whose mediant lies in I. Every fraction between p/q and r/s is (a p + b r)/(a q + b s) with integers
a, b >= 1, and (ap + br)/(aq + bs) lies in I exactly when a/b lies in the open interval (alpha, beta) with
alpha = (r - y s)/(y q - p), beta = (r - x s)/(x q - p). Exact (200 digits); prints the generators and the first admissible (a, b)."""
from decimal import Decimal as D, getcontext
from fractions import Fraction

getcontext().prec = 200
LN2 = D(2).ln()
x = D(3).ln() / LN2

for e in (40, 68):
    y = (D(3) + 1 / D(2) ** e).ln() / LN2
    p, q, r, s = 1, 1, 2, 1  # 1/1 < x < 2/1
    while True:
        mp, mq = p + r, q + s
        v = D(mp) / D(mq)
        if v <= x:
            p, q = mp, mq
        elif v >= y:
            r, s = mp, mq
        else:
            break
    assert r * q - p * s == 1
    alpha = (D(r) - y * D(s)) / (y * D(q) - D(p))
    beta = (D(r) - x * D(s)) / (x * D(q) - D(p))
    print("M0 = 2^%d:" % e)
    print("  generators (L, A): (%d, %d) and (%d, %d); every cycle has L = %d a + %d b, A = %d a + %d b with a, b >= 1 and"
          % (p, q, r, s, p, r, q, s))
    print("  %.12f < a/b < %s" % (alpha, ("%.6e" % beta)))
    sols = []
    for b in range(1, 6):
        a0 = int(alpha * b) + 1
        sols.append((a0, b, a0 * p + b * r, a0 * q + b * s))
    print("  smallest a for b = 1..5 (a, b, L, A):", sols)
