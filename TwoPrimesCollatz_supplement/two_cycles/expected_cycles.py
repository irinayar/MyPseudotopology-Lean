"""Heuristic expected number of cycles of T_q (U_q) with A odd elements, from the exact windows.
For a window (q, A, L) (every integer L of the window) (q^A < 2^L <= (q+1)^A for T_q; (q-1)^A <= 2^L < q^A for U_q), d = |2^L - q^A|, a cycle is given by an increasing
sequence 0 = V_0 < V_1 < ... < V_(A-1) < L (Boehm-Sontacchi): C(L-1, A-1) sequences, each rotation of the same cycle counted A times, and
n_1 = (sum q^(A-i) 2^V_(i-1)) / d must be an integer: heuristic probability 1/d.  So E(q, A) = C(L-1, A-1) / (A d)  (an expectation under a
'random residue' heuristic; the true count is an integer and can differ wildly for small cases).
Usage: python -I expected_cycles.py QMAX AMAX"""
import sys, math
from math import comb, log10

def windows(q, A, sign):
    """all (L, d) with an integer L in the window"""
    out = []
    if sign == 1:
        L = (q ** A).bit_length()
        while (1 << L) <= (q + 1) ** A:
            out.append((L, (1 << L) - q ** A)); L += 1
    else:
        L = ((q - 1) ** A - 1).bit_length()
        while (1 << L) < q ** A:
            out.append((L, q ** A - (1 << L))); L += 1
    return out

QMAX = int(sys.argv[1]); AMAX = int(sys.argv[2])
tot = {1: {}, -1: {}}
rows = []
for sign in (1, -1):
    for q in range(3, QMAX + 1, 2):
        for A in range(1, AMAX + 1):
            for (L, d) in windows(q, A, sign):
                if d == 0: continue
                lg = log10(comb(L - 1, A - 1)) - log10(A) - math.log10(d) if comb(L - 1, A - 1) > 0 else -999
                rows.append((sign, q, A, L, d.bit_length(), lg))
import collections
for sign in (1, -1):
    name = "T_q" if sign == 1 else "U_q"
    # expected total by A
    byA = collections.defaultdict(float)
    for s, q, A, L, db, lg in rows:
        if s == sign: byA[A] += 10 ** lg if lg > -300 else 0
    print(name, "expected number of cycles, summed over odd q <= %d, by A:" % QMAX)
    print("  " + "  ".join("A=%d: %.3g" % (A, byA[A]) for A in sorted(byA) if A <= 12))
    print("  A in 6..%d: %.3g;  A > 12 (up to %d): %.3g" % (AMAX, sum(byA[A] for A in byA if A >= 6), AMAX, sum(byA[A] for A in byA if A > 12)))
    top = sorted((r for r in rows if r[0] == sign and r[2] >= 6), key=lambda r: -r[5])[:8]
    print("  largest expectations with A >= 6: (q, A, L, bits(d), E):", [(r[1], r[2], r[3], r[4], "%.2g" % 10 ** r[5]) for r in top])
