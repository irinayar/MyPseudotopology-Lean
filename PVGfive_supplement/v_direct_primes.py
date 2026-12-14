"""Primes p = 1 + 2 * 3^E * k (3 does not divide k, so v_3(p-1) = E) with 3^E | ord_p(2) (2 is not a cube mod p) and ord_p(3) <= O3MAX.
Such a prime lies in g(a, b) with a = ord_p(2) * j, b = ord_p(3) and has v' >= E.  Prints p, k, ord2, ord3.
Arguments: E, KMAX, O3MAX."""
import sys
E, KMAX, O3MAX = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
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
T = 3 ** E
found = 0
for k in range(1, KMAX + 1):
    if k % 3 == 0: continue
    p = 1 + 2 * T * k
    if not isprime(p): continue
    if pow(2, (p - 1) // 3, p) == 1: continue          # 3^E | ord_p 2 needs 2 not a cube
    fac = factor(k); fac[2] = fac.get(2, 0) + 1; fac[3] = E
    o3 = order(3, p, fac)
    if o3 <= O3MAX:
        o2 = order(2, p, fac)
        found += 1
        print("p", p, "k", k, "ord2", o2, "ord3", o3, flush=True)
print("done E", E, "KMAX", KMAX, "found", found)
