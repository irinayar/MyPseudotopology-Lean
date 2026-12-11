"""Self-test of mitm_cycles.search: for small windows the number of increasing sequences 0 = V_0 < V_1 < ... < V_(A-1) < L with d | S found by the
meet in the middle equals the number found by brute force over all C(L-1, A-1) sequences.  Usage: python -I mitm_selftest.py QMAX AMIN AMAX"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from itertools import combinations
from mitm_cycles import windows, search

QMAX, AMIN, AMAX = map(int, sys.argv[1:4])
bad = tot = nwin = 0
for A in range(AMIN, AMAX + 1):
    for sign in (1, -1):
        for q in range(3, QMAX + 1, 2):
            for (L, d) in windows(q, A, sign):
                if d == 0 or L > 40: continue
                pw = [q ** (A - i) for i in range(1, A + 1)]
                brute = 0
                for Vs in combinations(range(1, L), A - 1):
                    V = (0,) + Vs
                    S = sum(pw[i] * (1 << V[i]) for i in range(A))
                    if S % d == 0: brute += 1
                c = [0]
                search(q, A, L, d, sign, c)
                nwin += 1; tot += brute
                if c[0] != brute:
                    bad += 1; print("MISMATCH", sign, q, A, L, d, "brute", brute, "mitm", c[0])
print("windows tested:", nwin, "; total divisibility hits (brute force):", tot, "; mismatches:", bad)
