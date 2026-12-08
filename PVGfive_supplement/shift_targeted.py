"""Targeted moduli M = 2^j 3^i p for c*2^n - d*3^m = t (c odd and prime to 3, d prime to 6... checked by brute
force of the eventual cycles modulo M when lambda(M) is small; here we use the full cycles directly).
Usage: python shift_targeted.py c d t PMAX"""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sieve23 import cycle
from sieve23_targeted import primes_upto, v

c, d, t, PMAX = (int(a) for a in sys.argv[1:5])
for p in [q for q in primes_upto(PMAX) if q > 3]:
    j = v(p - 1, 2) + 4
    i = v(p - 1, 3) + 3
    M = 2 ** j * 3 ** i * p
    A = cycle(2, M)
    B = set((d * y) % M for y in cycle(3, M))
    tm = t % M
    if not any(((c * x - tm) % M) in B for x in A):
        print("excluded by p=%d, M=2^%d 3^%d p=%d" % (p, j, i, M), flush=True)
        break
else:
    print("survives all p <=", PMAX)
