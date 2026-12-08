"""Two limits on each side: residues t mod M with t != a1+a2-b1-b2 (mod M)
(a's in the eventual cycle of 2^n mod M, b's in that of 3^m mod M) that are
NOT explained by a proper divisor d of M (i.e. t mod d is already uncovered).
Prints each M with new (primitive) uncovered residues.
Usage: python -I two_limits_primitive.py MMAX
"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from two_limits_cover_lib import cycle, sumset_mask, rot

MMAX = int(sys.argv[1])
unc = {1: set()}
prim = 0
for M in range(2, MMAX + 1):
    A = cycle(2, M); B = cycle(3, M)
    AA, full = sumset_mask(A, M); BB, _ = sumset_mask(B, M)
    D = 0
    for k in range(M):
        if (BB >> k) & 1:
            D |= rot(AA, -k, M, full)
            if D == full:
                break
    U = {r for r in range(M) if not (D >> r) & 1}
    unc[M] = U
    divs = [M // p for p in range(2, M + 1) if M % p == 0 and all(p % q for q in range(2, int(p ** .5) + 1))]
    expl = {r for r in U if any((r % d) in unc[d] for d in divs)}
    new = U - expl
    if new:
        prim += 1
        show = sorted((r if r <= M // 2 else r - M for r in new), key=abs)
        print(M, "new uncovered:", len(new), show[:12])
print("moduli with primitive uncovered residues:", prim, "for M <=", MMAX)
