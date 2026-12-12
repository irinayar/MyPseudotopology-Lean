"""Primes p with ord_p(2) = 3^E * d EXACTLY (d <= DMAX, so that v' = v_3(ord_p 2) >= E and the binary cycle is short) and p = j * n + 1, n = 3^E d, j <= J; prints ord_p(3).
Arguments: E, DMAX, J."""
import sys
E, DMAX, J = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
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
def prime_factors(n):
    f = []; p = 2
    while p * p <= n:
        if n % p == 0:
            f.append(p)
            while n % p == 0: n //= p
        p += 1 if p == 2 else 2
    if n > 1: f.append(n)
    return f
def order(a, p, mult, fac):
    o = mult
    for q in fac:
        while o % q == 0 and pow(a, o // q, p) == 1: o //= q
    return o
found = []
for d in range(1, DMAX + 1):
    n = 3 ** E * d
    fn = prime_factors(n)
    for j in range(1, J + 1):
        p = j * n + 1
        if pow(2, n, p) != 1: continue
        if not isprime(p): continue
        if order(2, p, n, fn) != n: continue
        fac = prime_factors(p - 1)
        o3 = order(3, p, p - 1, fac)
        found.append((n, p, o3))
        print("p", p, "ord2", n, "=3^%d*%d" % (E, d), "ord3", o3, "j", j, flush=True)
print("done", len(found))
