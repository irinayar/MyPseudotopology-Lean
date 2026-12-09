"""Check of kl12_deep.py: its class-restricted (1,2) test agrees with limits_kl.test on small primes.
Usage: python -I kl12_deep_check.py   (prints the number of (prime, t) pairs compared and of disagreements)
"""
import os, sys
from math import gcd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from limits_kl import test
from two_limits_fast import pairsums, rot


def order(g, m):
    x, k = g % m, 1
    while x != 1:
        x = x * g % m; k += 1
    return k


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p; k += 1
    return k


bad = n = 0
for p in [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109,
          113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 257, 641, 769]:
    o2, o3 = order(2, p), order(3, p); L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2); q3, q2 = 3 ** (v + 1), 2 ** (w + 2); full = (1 << p) - 1
    for T in range(-60, 61, 2):
        A = 0
        for r in range(L):
            if pow(2, r, q3) == T % q3:
                A |= 1 << pow(2, r, p)
        B = pairsums(3, L, p, q2, {(-T) % q2}, full)[(-T) % q2]
        mine = not (A & rot(B, T, p, full))
        ref = T in test(p, [T], 1, 2)
        n += 1; bad += (mine != ref)
print("compared", n, "disagreements", bad)
