"""Certified records of A*delta_-(A) for alpha = log2 q (approximations from BELOW, side of the maps (qn-1)/2^v), q odd >= 3,
over all A <= q_K, the last convergent from above among the first N partial quotients.
Adapted from records_complete.py of TwoPrimesVI (TPVI Proposition 6.1 and its proof).

delta_+(A) = ceil(A alpha) ln2 - A ln q > 0.  c_+(A) = min_{A' <= A} A' delta_+(A').
A record of A*delta_+ is a one-sided best approximation of the second kind, hence a vertex (P0 + j P1)/(Q0 + j Q1)
of a run of the Stern-Brocot path on the side above; along a run the value is a concave quadratic in j,
so with running minimum m no interior vertex is a record if the value at j = a-1 is >= m (the value at
j = 0 is a vertex already seen, hence >= m). Otherwise all interior vertices are listed.
Partial quotients are certified by expanding alpha - eps and alpha + eps and keeping the common prefix.
Usage: python -I qrecords.py q N
"""
import sys
from decimal import Decimal as D, getcontext

q, N = int(sys.argv[1]), int(sys.argv[2])
PREC = int(1.7 * N) + 120
getcontext().prec = PREC
L2, Lq = D(2).ln(), D(q).ln()
alpha = Lq / L2
eps = D(10) ** (-(PREC - 20))


def cf(x, n):
    out = []
    for _ in range(n):
        a = int(x)
        out.append(a)
        x = 1 / (x - a)
    return out


lo, hi = cf(alpha - eps, N + 5), cf(alpha + eps, N + 5)
k = 0
while k < len(lo) and lo[k] == hi[k]:
    k += 1
assert k >= N + 1, "precision too low"
a = lo[:N + 1]
p2, q2, p1, q1 = 0, 1, 1, 0
m, recs, checked, worst, last = None, [], 0, None, None
for i in range(N + 1):
    P0, Q0, P1, Q1, ai = p2, q2, p1, q1, a[i]
    p2, q2, p1, q1 = p1, q1, a[i] * p1 + p2, a[i] * q1 + q2
    if i % 2 == 1:            # keep even i: p_i/q_i below alpha
        continue

    def c(j):
        P, Q = P0 + j * P1, Q0 + j * Q1
        if Q == 0:
            return None
        e = Q * Lq - P * L2
        assert e > 0
        return (Q, P, Q * e)

    if m is None:
        for j in (range(1, ai) if Q1 >= 1 else []):
            r = c(j)
            if r and (m is None or r[2] < m):
                m = r[2]; recs.append((i, j, ai, r))
    elif ai >= 2:
        r = c(ai - 1)
        checked += 1
        ratio = r[2] / m
        if worst is None or ratio < worst[0]:
            worst = (ratio, i, ai)
        if r[2] < m:
            for j in range(1, ai):
                r = c(j)
                if r[2] < m:
                    m = r[2]; recs.append((i, j, ai, r))
    r = c(ai)
    last = (i, r[0])
    if m is None or r[2] < m:
        m = r[2]; recs.append((i, ai, ai, r))
print("q = %d: certified partial quotients %d; first ones %s" % (q, k, a[:16]))
print("runs checked by the end value:", checked, " least ratio: %s" % ("%.4f (run %d, a=%d)" % (float(worst[0]), worst[1], worst[2]) if worst else "none"))
print("coverage: all A <= q_%d (%d digits); least A*delta_- = %.10e; 1/(q c) = %.6f" % (last[0], len(str(last[1])), float(m), float(1 / (q * m))))
print("records at intermediate fractions:", sum(1 for r in recs if r[1] != r[2]))
for (i, j, ai, (Q, P, v)) in recs:
    s = str(Q)
    As = s if len(s) <= 20 else "%s...(%d digits)" % (s[:8], len(s))
    kind = "convergent %d" % i if j == ai else "intermediate j=%d of a_%d=%d" % (j, i, ai)
    nxt = a[i + 1] if j == ai and i + 1 <= N else None
    print("  A = %-26s L = %-26s %-30s next a = %-6s A*delta = %.12f" % (As, (str(P) if len(str(P)) <= 20 else str(P)[:8] + "..."), kind, nxt, float(v)))
