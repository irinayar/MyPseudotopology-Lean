"""Two limits on each side: which integers t with |t| <= T are NOT excluded by
any modulus M <= MMAX (t mod M in A_M + A_M - B_M - B_M)?
Prints the survivors and, for each excluded t, the least excluding modulus.
Usage: python -I two_limits_survivors.py T MMAX
"""
import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from two_limits_cover_lib import cycle, sumset_mask, rot

T = int(sys.argv[1]); MMAX = int(sys.argv[2])
first = {}
for M in range(2, MMAX + 1):
    A = cycle(2, M); B = cycle(3, M)
    AA, full = sumset_mask(A, M); BB, _ = sumset_mask(B, M)
    D = 0
    for k in range(M):
        if (BB >> k) & 1:
            D |= rot(AA, -k, M, full)
            if D == full:
                break
    if D == full:
        continue
    for t in range(-T, T + 1):
        if t not in first and not (D >> (t % M)) & 1:
            first[t] = M
surv = [t for t in range(-T, T + 1) if t not in first]
print("survivors |t| <=", T, "M <=", MMAX, ":", len(surv))
print(surv)
from collections import Counter
print("least excluding moduli:", sorted(Counter(first.values()).items()))
