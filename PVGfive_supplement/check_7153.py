"""Independent check that t = -7153 fails modulo M = 2^22 * 3^5 * p, p = 14155777.

For n >= 22 and m >= 5:  2^n = 0 mod 2^22, 3^m = 0 mod 3^5.
Need 2^n - 3^m = t mod M, i.e.
  3^m = -t mod 2^22,   2^n = t mod 3^5,   2^n - 3^m = t mod p.
"""
t = -7153
p = 14155777
assert pow(2, 22) * pow(3, 5) * p == 14427792598892544
# all m mod 2^20 (the order of 3 mod 2^22) with 3^m = -t mod 2^22
mod2 = 2 ** 22
ms = []
x = 1
for m in range(2 ** 20):
    if x == (-t) % mod2:
        ms.append(m)
    x = x * 3 % mod2
# all n mod 162 (the order of 2 mod 3^5) with 2^n = t mod 3^5
mod3 = 3 ** 5
ns = [n for n in range(162) if pow(2, n, mod3) == t % mod3]
print("m classes mod 2^20:", ms, " n classes mod 162:", ns)
# orders mod p
q = p - 1
def order(g):
    o = q
    for r in (2, 3):
        while o % r == 0 and pow(g, o // r, p) == 1:
            o //= r
    return o
o2, o3 = order(2), order(3)
print("ord_p 2 =", o2, " ord_p 3 =", o3, " p-1 =", q, "=", "2^19*27" if q == 2 ** 19 * 27 else q)
# residues of 3^m mod p with m = m0 mod 2^20: m runs over m0 + 2^20 k, period o3/gcd
from math import gcd
B = set()
for m0 in ms:
    step = pow(3, 2 ** 20, p)
    y = pow(3, m0, p)
    for _ in range(o3 // gcd(o3, 2 ** 20) + 1):
        B.add(y)
        y = y * step % p
A = set()
for n0 in ns:
    step = pow(2, 162, p)
    y = pow(2, n0, p)
    for _ in range(o2 // gcd(o2, 162) + 1):
        A.add(y)
        y = y * step % p
print("sizes", len(A), len(B))
hits = [a for a in A if (a - t) % p in B]
print("solutions mod p:", len(hits))
