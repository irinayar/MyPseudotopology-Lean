"""Independent check of the exclusions found by two_limits_reduced.py.

For each pair (t, M') it forms the full modulus M = 2^(w+2) 3^(v+1) M' of the lemma and tests directly,
with the eventual cycles of 2^n and 3^m modulo M (exponents from 64 on, one full period), whether
t = a1 + a2 - b1 - b2 (mod M).  Input: a file with lines "t M'".  Prints one line per pair.
Usage: python -I two_limits_reduced_verify.py PAIRS.txt
"""
import sys
from math import gcd


def order(g, m):
    if m == 1:
        return 1
    x, k = g % m, 1
    while x != 1:
        x = x * g % m
        k += 1
    return k


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def cycle(g, M):
    start = pow(g, 64, M)
    vals, x = [start], start * g % M
    while x != start:
        vals.append(x)
        x = x * g % M
    return vals


bad = 0
for line in open(sys.argv[1]):
    if not line.strip():
        continue
    t, Mp = map(int, line.split())
    L = order(2, Mp) * order(3, Mp) // gcd(order(2, Mp), order(3, Mp))
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    M = 2 ** (w + 2) * 3 ** (v + 1) * Mp
    A, B = cycle(2, M), cycle(3, M)
    AA = {(x + y) % M for x in A for y in A}
    ok = any((t + x + y) % M in AA for x in B for y in B)
    print(t, Mp, M, "solvable" if ok else "EXCLUDED")
    bad += ok
print("pairs where the direct test does NOT exclude:", bad)
