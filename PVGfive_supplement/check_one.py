"""Independent check that t fails modulo M = 2^j 3^i p (sign -1: 2^n - 3^m = t; sign +1: 2^n + 3^m = t),
for n >= j, m >= i.  Lists the classes of m modulo the order of 3 mod 2^j and of n modulo the order of 2 mod 3^i,
then the residues modulo p.  Usage: python check_one.py t p j i sign"""
import sys
from math import gcd

t, p, j, i, sign = (int(a) for a in sys.argv[1:6])
m2 = 2 ** j
m3 = 3 ** i
per3 = 2 ** (j - 2)        # order of 3 mod 2^j (j >= 3)
per2 = 2 * 3 ** (i - 1)    # order of 2 mod 3^i
# mod 2^j: 2^n = 0, so sign*3^m = t
ms = [m for m in range(per3) if (sign * pow(3, m, m2) - t) % m2 == 0]
# mod 3^i: 3^m = 0, so 2^n = t
ns = [n for n in range(per2) if (pow(2, n, m3) - t) % m3 == 0]


def order(g):
    o = p - 1
    q = 2
    n = o
    fac = []
    while q * q <= n:
        while n % q == 0:
            fac.append(q)
            n //= q
        q += 1
    if n > 1:
        fac.append(n)
    for r in set(fac):
        while o % r == 0 and pow(g, o // r, p) == 1:
            o //= r
    return o


o2, o3 = order(2), order(3)
A = set()
for n0 in ns:
    st = pow(2, per2, p)
    y = pow(2, n0, p)
    for _ in range(o2 // gcd(o2, per2)):
        A.add(y)
        y = y * st % p
B = set()
for m0 in ms:
    st = pow(3, per3, p)
    y = pow(3, m0, p)
    for _ in range(o3 // gcd(o3, per3)):
        B.add(y)
        y = y * st % p
hits = [a for a in A if ((a - t) * (-sign)) % p in B] if sign < 0 else [a for a in A if (t - a) % p in B]
print("t=%d p=%d j=%d i=%d sign=%d: m classes %s, n classes %s, |A|=%d |B|=%d, solutions mod p: %d"
      % (t, p, j, i, sign, ms[:4], ns[:4], len(A), len(B), len(hits)))
