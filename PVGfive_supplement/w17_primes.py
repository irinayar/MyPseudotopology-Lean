"""Primes p = k * 2^E + 1 (E = 17..19) with ord_p(2) <= AMAX and v2(ord_p(3)) = E: such a prime lies in g(ord_p 2 * j, ord_p 3) with w >= E.  Arguments: E, KMAX, AMAX."""
import sys
E, KMAX, AMAX = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
def isprime(n):
    if n < 2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n % q == 0: return n == q
    d = n - 1; s = 0
    while d % 2 == 0: d //= 2; s += 1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x = pow(a, d, n)
        if x in (1, n - 1): continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1: break
        else: return False
    return True
def factor(n):
    f = {}; p = 2
    while p * p <= n:
        while n % p == 0: f[p] = f.get(p, 0) + 1; n //= p
        p += 1 if p == 2 else 2
    if n > 1: f[n] = f.get(n, 0) + 1
    return f
def order(a, p, fac):
    o = p - 1
    for q in fac:
        while o % q == 0 and pow(a, o // q, p) == 1: o //= q
    return o
found = 0
for k in range(1, KMAX + 1, 2):
    p = k * (1 << E) + 1
    if not isprime(p): continue
    if pow(3, (p - 1) // 2, p) != p - 1: continue         # v2(ord 3) = E
    fac = dict(factor(k)); fac[2] = E
    o2 = order(2, p, fac)
    if o2 <= AMAX:
        o3 = order(3, p, fac)
        found += 1
        print("p", p, "k", k, "ord2", o2, "ord3", o3, flush=True)
print("done E", E, "found", found)
