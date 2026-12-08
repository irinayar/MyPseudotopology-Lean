"""Direct check of two-limit exclusions modulo the full modulus M = 2^(w+2) 3^(v+1) M' (Lemma IV.5.26).

Independent of the reduction: uses the eventual cycles of 2^n and 3^m modulo M (exponents from 64 on,
one full period) and an indicator array of A + A modulo M, and tests whether t + b1 + b2 lies in A + A.
Input: lines "t M'".  Usage: python -I two_limits_verify_full.py PAIRS.txt
"""
import sys
from math import gcd


def order(g, m):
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


pairs = {}
for line in open(sys.argv[1]):
    if line.strip():
        t, Mp = map(int, line.split())
        pairs.setdefault(Mp, []).append(t)
bad = 0
for Mp in sorted(pairs):
    L = order(2, Mp) * order(3, Mp) // gcd(order(2, Mp), order(3, Mp))
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    M = 2 ** (w + 2) * 3 ** (v + 1) * Mp
    A, B = cycle(2, M), cycle(3, M)
    AA = bytearray(M)
    for x in A:
        for y in A:
            s = x + y
            AA[s - M if s >= M else s] = 1
    BB = {(x + y) % M for x in B for y in B}
    for t in pairs[Mp]:
        ok = any(AA[(t + z) % M] for z in BB)
        print(t, Mp, M, "|A|=%d |B|=%d" % (len(A), len(B)), "solvable" if ok else "EXCLUDED", flush=True)
        bad += ok
print("pairs where the direct test does NOT exclude:", bad)
