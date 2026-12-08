"""Two limits on each side: for which residues t mod M is
t = a1 + a2 - b1 - b2 (mod M) unsolvable, where a1, a2 run over the eventual
cycle of 2^n mod M and b1, b2 over the eventual cycle of 3^m mod M?

Prints every M <= MMAX with an uncovered residue, and the uncovered residues
(as integers in (-M/2, M/2]).  If no M is printed, rational characters with
modulus <= MMAX cannot exclude ANY integer t in the two-limit question.
Usage: python -I two_limits_cover.py MMAX
"""
import sys


def cycle(g, M):
    """Eventual cycle of g^n mod M (the residues met infinitely often)."""
    seen = {}
    x = 1 % M
    n = 0
    while x not in seen:
        seen[x] = n
        x = (x * g) % M
        n += 1
    start = seen[x]
    return [r for r, k in seen.items() if k >= start]


def sumset_mask(S, M):
    full = (1 << M) - 1
    mask = 0
    for x in S:
        for y in S:
            mask |= 1 << ((x + y) % M)
    return mask, full


def rot(mask, k, M, full):
    k %= M
    return ((mask << k) | (mask >> (M - k))) & full


MMAX = int(sys.argv[1])
bad = 0
for M in range(2, MMAX + 1):
    A = cycle(2, M)
    B = cycle(3, M)
    AA, full = sumset_mask(A, M)
    BB, _ = sumset_mask(B, M)
    bb = [k for k in range(M) if (BB >> k) & 1]
    D = 0
    for k in bb:
        D |= rot(AA, -k, M, full)  # AA - k
        if D == full:
            break
    if D != full:
        bad += 1
        miss = [r if r <= M // 2 else r - M for r in range(M) if not (D >> r) & 1]
        print(M, "uncovered:", len(miss), sorted(miss, key=abs)[:12])
print("moduli with an uncovered residue:", bad, "for M <=", MMAX)
