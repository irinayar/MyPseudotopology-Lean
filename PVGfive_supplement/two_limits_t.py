"""Is t = a1 + a2 - b1 - b2 mod M solvable (a in the eventual cycle of 2^n, b in that of 3^m) for all M <= MMAX?"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sieve23 import cycle

t = int(sys.argv[1])
MMAX = int(sys.argv[2])
fails = []
for M in range(2, MMAX + 1):
    A = cycle(2, M)
    B = cycle(3, M)
    BB = bytearray(M)
    for x in B:
        for y in B:
            BB[(x + y) % M] = 1
    tm = t % M
    ok = False
    for x in A:
        for y in A:
            if BB[(x + y - tm) % M]:
                ok = True
                break
        if ok:
            break
    if not ok:
        fails.append(M)
print("t =", t, "fails at", fails[:20], "count", len(fails), "for M <=", MMAX)
