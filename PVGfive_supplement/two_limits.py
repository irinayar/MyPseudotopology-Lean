"""Two limits on each side: residues t mod M reachable as a1 + a2 - b1 - b2 (also with all sign patterns),
a_i in the eventual cycle of 2^n mod M, b_i in that of 3^m mod M.  Print the moduli M <= MMAX for which some residue
is NOT reachable (for the pattern a1 + a2 - b1 - b2), with the number of missing residues."""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sieve23 import cycle

MMAX = int(sys.argv[1])
bad = []
for M in range(2, MMAX + 1):
    A = cycle(2, M)
    B = cycle(3, M)
    AA = set((x + y) % M for x in A for y in A)
    BB = set((x + y) % M for x in B for y in B)
    full = set()
    for x in AA:
        for y in BB:
            full.add((x - y) % M)
        if len(full) == M:
            break
    if len(full) < M:
        bad.append((M, M - len(full)))
print("moduli with missing residues (a1+a2-b1-b2):", len(bad))
print(bad[:60])
