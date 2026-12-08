"""Two limits with shifted ultrafilters: U2 = U + k, V2 = V + l gives (1+2^k) L_U - (1+3^l) M_V = e(t).
Test t = -2 for 0 <= k, l <= KMAX against all moduli M <= MMAX (residues: (1+2^k) A_M - (1+3^l) B_M)."""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sieve23 import cycle

t = int(sys.argv[1])
KMAX = int(sys.argv[2])
MMAX = int(sys.argv[3])
cyc = {M: (cycle(2, M), cycle(3, M)) for M in range(2, MMAX + 1)}
for k in range(KMAX + 1):
    row = []
    for l in range(KMAX + 1):
        c, d = 1 + 2 ** k, 1 + 3 ** l
        killer = None
        for M in range(2, MMAX + 1):
            A, B = cyc[M]
            Bs = set((d * y) % M for y in B)
            tm = t % M
            if not any(((c * x - tm) % M) in Bs for x in A):
                killer = M
                break
        row.append(killer if killer else "-")
    print("k=%2d:" % k, " ".join("%5s" % r for r in row), flush=True)
