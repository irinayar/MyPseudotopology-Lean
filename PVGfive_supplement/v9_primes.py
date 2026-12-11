"""Primes p = k * 3^E + 1 with 3^E | ord_p(2) and small ord_p(3) (<= B3): sources of v >= E with a small cycle of 3.  Arguments: E, KMAX, B3."""
import sys
E, KMAX, B3 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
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
for k in range(1, KMAX + 1):
    p = k * 3 ** E + 1
    if p % 2 == 0 or not isprime(p): continue
    if pow(2, (p - 1) // 3, p) == 1: continue       # 3^E divides ord_p 2 needs 2 not a cube
    fac = dict(factor(k)); fac[3] = fac.get(3, 0) + E; fac[2] = fac.get(2, 0) + 1
    o3 = order(3, p, fac)
    if o3 <= B3:
        o2 = order(2, p, fac)
        if o2 % 3 ** E == 0:
            found += 1
            print("p", p, "k", k, "ord2", o2, "ord3", o3, flush=True)
print("done E", E, "found", found)
