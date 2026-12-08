"""Check that for a1+a2-b1-b2 the reachable residues mod M are exactly those whose residue mod the 2-part of M is
reachable (so only the power of 2 in M obstructs), for all M <= MMAX; and list the reachable classes mod 2^j."""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sieve23 import cycle


def reach(M):
    A = cycle(2, M)
    B = cycle(3, M)
    AA = set((x + y) % M for x in A for y in A)
    BB = set((x + y) % M for x in B for y in B)
    return set((x - y) % M for x in AA for y in BB)


MMAX = int(sys.argv[1])
ok = True
cache = {}
for M in range(2, MMAX + 1):
    q = M & -M  # 2-part
    if q not in cache:
        cache[q] = reach(q) if q > 1 else {0}
    r = reach(M)
    expect = set(t for t in range(M) if (t % q) in cache[q])
    if r != expect:
        ok = False
        print("differs at M =", M)
print("only the 2-part obstructs for all M <=", MMAX, ":", ok)
for j in range(1, 8):
    q = 2 ** j
    print(q, sorted(cache.get(q, reach(q))))
print("t = -2 reachable mod every M <=", MMAX, ":", all((-2) % M in reach(M) for M in range(2, MMAX + 1)))
