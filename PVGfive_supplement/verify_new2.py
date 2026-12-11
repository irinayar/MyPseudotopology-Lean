"""Independent check (different code from gcdtest.py): t is excluded by M' = g iff there are no n1,n2,m1,m2 >= 64 with 2^n1+2^n2-3^m1-3^m2 = t (mod M),
M = 2^(w+2) 3^(v+1) g, (v,w) from L = lcm(2, ord2, ord3) by brute-force orders. Exponents run over one full period starting at 64."""
import sys
from math import gcd, gcd as G
def brute_order(base, m):
    x = base % m; k = 1
    while x != 1:
        x = x * base % m; k += 1
    return k
def vpp(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k
def period_from(base, M, start):
    x0 = pow(base, start, M); x = x0 * base % M; P = 1
    while x != x0:
        x = x * base % M; P += 1
    return P
cases = [(-278, 1297440085), (68, 1297440085), (-278, 53195043485), (68, 53195043485)]
for t, g in cases:
    o2, o3 = brute_order(2, g), brute_order(3, g)
    L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
    v, w = vpp(L, 3), vpp(L, 2)
    M = 2 ** (w + 2) * 3 ** (v + 1) * g
    P2, P3 = period_from(2, M, 64), period_from(3, M, 64)
    r2 = [pow(2, 64 + i, M) for i in range(P2)]
    r3 = [pow(3, 64 + i, M) for i in range(P3)]
    A = set()
    for i in range(P2):
        for j in range(i, P2):
            A.add((r2[i] + r2[j]) % M)
    hits = 0
    for i in range(P3):
        for j in range(i, P3):
            if ((r3[i] + r3[j] + t) % M) in A:
                hits += 1
    print("t", t, "g", g, "ord", o2, o3, "v", v, "w", w, "M", M, "periods", P2, P3, "|A|", len(A), "hits", hits, flush=True)
