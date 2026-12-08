"""Complete, certified record lists of A*delta for approximations of alpha = log2 3 from above and from below.

delta_+(A) = ceil(A alpha) ln2 - A ln3 > 0   (from above; 3x+1 side),
delta_-(A) = A ln3 - floor(A alpha) ln2 > 0  (from below; 3x-1 side).
A record of c(A) = A*delta(A) is an A with c(A) < c(A') for all 1 <= A' < A.

Proof used (Research.tex of the package): a record of c is a record of delta, the records of delta on one side
are exactly the Stern-Brocot (Farey) vertices of alpha on that side, i.e. the intermediate fractions
(P0 + j P1)/(Q0 + j Q1), and along one run c is a concave quadratic in j.  Hence, inside a run 0..a with
running minimum m, no interior j can be a record if c(a-1) >= m (concave function >= m at both ends of [0,a-1]).
This program walks every run of the first N partial quotients, checks this, and otherwise lists every
interior record.  The partial quotients are certified by computing the continued fraction of a lower and an
upper bound of alpha and keeping their common prefix.
"""
import sys
from decimal import Decimal as D, getcontext, ROUND_FLOOR, ROUND_CEILING

PREC = 3300
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000
getcontext().prec = PREC
L2, L3 = D(2).ln(), D(3).ln()           # correctly rounded (Decimal ln)
alpha = L3 / L2
eps = D(10) ** (-(PREC - 20))
lo, hi = alpha - eps, alpha + eps


def cf(x, n):
    out = []
    for _ in range(n):
        q = int(x)
        out.append(q)
        x = 1 / (x - q)
    return out


A_lo, A_hi = cf(lo, N + 5), cf(hi, N + 5)
k = 0
while k < len(A_lo) and A_lo[k] == A_hi[k]:
    k += 1
print("certified partial quotients:", k, "(requested", N, ")")
assert k >= N + 1, "precision too low"
a = A_lo[:N + 1]


def walk(side):
    """side=+1: from above, side=-1: from below. Walk the Stern-Brocot path of alpha, keeping the basis
    (P0,Q0) on the wanted side and (P1,Q1) on the other side; e = P - Q alpha (scaled by ln2 at the end)."""
    # Stern-Brocot start: 1/0 above (Q=0) and 0/1 below; we need Q >= 1 for records, start from the floor/ceil at A=1
    # vertices on the path are mediants; generate the path from the certified quotients a[0..N].
    # path: a[0] steps of one kind, a[1] of the other, ...; represented through convergents and intermediate fractions.
    p_m2, q_m2, p_m1, q_m1 = 0, 1, 1, 0      # p_{-2}/q_{-2}=0/1, p_{-1}/q_{-1}=1/0
    runs = []                                  # (k, base(P,Q), step(P,Q), a_k): fractions base + j*step, j=1..a_k
    for i in range(N + 1):
        runs.append((i, (p_m2, q_m2), (p_m1, q_m1), a[i]))
        p_m2, q_m2, p_m1, q_m1 = p_m1, q_m1, a[i] * p_m1 + p_m2, a[i] * q_m1 + q_m2
    # run i produces p_i/q_i at j=a_i; it lies above alpha for odd i, below for even i (alpha=[1;1,1,2,...]);
    # its intermediate fractions lie on the same side as p_i/q_i.
    m = None
    recs, checked, interior_runs = [], 0, 0
    worst = None                               # least ratio c(a-1)/m over the checked runs
    lastQ = None
    for (i, (P0, Q0), (P1, Q1), ai) in runs:
        above = (i % 2 == 1)
        if above != (side == 1):
            continue

        def c(j):
            P, Q = P0 + j * P1, Q0 + j * Q1
            if Q == 0:
                return None
            e = (P * L2 - Q * L3) * side          # delta > 0 on the wanted side
            assert e > 0
            return Q, P, Q * e

        # j = 0 is the previous same-side vertex (already handled, or Q=0)
        if ai >= 2 and m is not None:
            interior_runs += 1
            cm = c(ai - 1)
            checked += 1
            ratio = cm[2] / m
            if worst is None or ratio < worst[0]:
                worst = (ratio, i, ai)
            if cm is not None and cm[2] < m:
                # interior records possible: list all j in 1..ai-1 (bounded: only for small ai)
                for j in range(1, ai):
                    r = c(j)
                    if r and r[2] < m:
                        m = r[2]
                        recs.append((i, j, ai, r))
        elif m is None:
            for j in range(1, ai):
                r = c(j)
                if r and (m is None or r[2] < m):
                    m = r[2]
                    recs.append((i, j, ai, r))
        r = c(ai)
        if r:
            lastQ = (i, r[0])
        if r and (m is None or r[2] < m):
            m = r[2]
            recs.append((i, ai, ai, r))
    return recs, checked, interior_runs, worst, lastQ, m


for side, name in ((1, "ABOVE (3x+1 side)"), (-1, "BELOW (3x-1 side)")):
    recs, checked, interior, worst, lastQ, m = walk(side)
    print()
    print("records of A*delta from", name, "within the first", N, "partial quotients")
    print("runs with an interior (a>=2) checked by c(a-1) >= running minimum:", checked)
    print("least ratio c(a-1)/(running minimum) over those runs: %.4f (run %d, a=%d)" % (float(worst[0]), worst[1], worst[2]))
    print("coverage: every A <= q_%d, which has %d digits; least value of A*delta there = %.10e" % (lastQ[0], len(str(lastQ[1])), float(m)))
    nint = sum(1 for r in recs if r[1] != r[2])
    print("records at intermediate (non-convergent) fractions:", nint)
    for (i, j, ai, (Q, P, v)) in recs:
        kind = "convergent p_%d/q_%d" % (i, i) if j == ai else "intermediate j=%d of a_%d=%d" % (j, i, ai)
        s = str(Q)
        Astr = s if len(s) <= 20 else "%s...(%d digits)" % (s[:8], len(s))
        print("  A = %-28s %-34s A*delta = %.12f" % (Astr, kind, float(v)))
