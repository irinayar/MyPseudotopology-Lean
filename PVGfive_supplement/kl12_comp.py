"""(k,l) = (1,2), one t: composite moduli M' = p*r, p a deep prime (w>=15 or v>=8 for p), r prime to 6, r <= RMAX
(r prime or prime power; squarefree products only here).  Reduced test of Remark IV.5.28.
Usage: python -I kl12_comp.py T RMAX p1,p2,...
"""
import sys, os
from math import gcd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from two_limits_fast import pairsums, rot, order, vp

T, RMAX = int(sys.argv[1]), int(sys.argv[2])
PS = [int(x) for x in sys.argv[3].split(',')]

def isprime(n):
    if n < 2: return False
    i = 2
    while i * i <= n:
        if n % i == 0: return False
        i += 1
    return True

def lcm(a, b): return a * b // gcd(a, b)

def passes(Mp, T, o2, o3):
    L = lcm(lcm(o2, o3), 2)
    v, w = vp(L, 3), vp(L, 2)
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    full = (1 << Mp) - 1
    A = 0
    for r in range(L):
        if pow(2, r, q3) == T % q3:
            A |= 1 << pow(2, r, Mp)
    B = pairsums(3, L, Mp, q2, {(-T) % q2}, full)[(-T) % q2]
    return bool(A & rot(B, T, Mp, full)), v, w

for p in PS:
    op2, op3 = order(2, p), order(3, p)
    for r in range(5, RMAX + 1):
        if r % 2 == 0 or r % 3 == 0 or r == p or not isprime(r):
            continue
        Mp = p * r
        o2, o3 = lcm(op2, order(2, r)), lcm(op3, order(3, r))
        ok, v, w = passes(Mp, T, o2, o3)
        print(p, r, Mp, "v", v, "w", w, "passes" if ok else "EXCLUDES", flush=True)
        if not ok:
            break
