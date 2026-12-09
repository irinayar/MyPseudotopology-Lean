"""(k,l) = (1,2): test one t against the primes p <= PMAX (p > 3) whose L = lcm(2, ord_p 2, ord_p 3) has
w = v_2(L) >= WMIN or v = v_3(L) >= VMIN (the only primes that can beat the representation, by Prop. IV.5.27 in the
form of Remark IV.5.28).  Reduced test (Remark IV.5.28): 2^r - 3^{s1} - 3^{s2} = t (mod p), 2^r = t (mod 3^{v+1}),
3^{s1} + 3^{s2} = -t (mod 2^{w+2}); only the needed classes are built.
Usage: python -I kl12_deep.py T PMAX WMIN VMIN
"""
import sys, os
from math import gcd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from two_limits_fast import pairsums, rot

T, PMAX, WMIN, VMIN = map(int, sys.argv[1:5])
sieve = bytearray([1]) * (PMAX + 1)
sieve[0] = sieve[1] = 0
for i in range(2, int(PMAX ** 0.5) + 1):
    if sieve[i]:
        sieve[i * i::i] = bytearray(len(sieve[i * i::i]))


def factor(n):
    f, p = [], 2
    while p * p <= n:
        if n % p == 0:
            f.append(p)
            while n % p == 0:
                n //= p
        p += 1
    if n > 1:
        f.append(n)
    return f


def order(g, p):
    o = p - 1
    for q in factor(p - 1):
        while o % q == 0 and pow(g, o // q, p) == 1:
            o //= q
    return o


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p; k += 1
    return k


tested = []
for p in range(5, PMAX + 1):
    if not sieve[p]:
        continue
    if vp(p - 1, 2) < WMIN and vp(p - 1, 3) < VMIN:
        continue
    o2, o3 = order(2, p), order(3, p)
    L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    if w < WMIN and v < VMIN:
        continue
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    full = (1 << p) - 1
    A = 0
    for r in range(L):
        if pow(2, r, q3) == T % q3:
            A |= 1 << pow(2, r, p)
    B = pairsums(3, L, p, q2, {(-T) % q2}, full)[(-T) % q2]
    # need 2^r - (3^s1 + 3^s2) = T, i.e. 2^r in T + B
    passes = bool(A & rot(B, T, p, full))
    tested.append((p, v, w, passes))
    print(p, "v", v, "w", w, "passes" if passes else "EXCLUDES", flush=True)
    if not passes:
        break
print("tested", len(tested))
