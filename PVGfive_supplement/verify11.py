"""Own check of the ChatGPT audit: full eventual cycles of 2^n and 3^m modulo the full modulus M = 2^(w+2) 3^(v+1) M', all unordered pairs with repetition, hits of A and t + B."""
import sys
from math import gcd
def cycle(p, M):
    x = 1; seen = {}; a = []
    while x not in seen:
        seen[x] = len(a); a.append(x); x = x * p % M
    return a[seen[x]:]
def order(p, m):
    x = p % m; k = 1
    while x != 1: x = x * p % m; k += 1
    return k
def vp(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k
rows = [(-142,217613),(-98,337573),(60,248005),(-214,722591),(30,657379),(-220,1296991),(276,613273),(252,1616797),(-166,10557673),(52,10557673),(90,10557673)]
cache = {}
for t, Mp in rows:
    if Mp not in cache:
        o2, o3 = order(2, Mp), order(3, Mp)
        L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
        v, w = vp(L, 3), vp(L, 2)
        M = 2 ** (w + 2) * 3 ** (v + 1) * Mp
        ca, cb = cycle(2, M), cycle(3, M)
        A = {(ca[i] + ca[j]) % M for i in range(len(ca)) for j in range(i, len(ca))}
        B = {(cb[i] + cb[j]) % M for i in range(len(cb)) for j in range(i, len(cb))}
        cache[Mp] = (v, w, M, len(ca), len(cb), A, B)
    v, w, M, na, nb, A, B = cache[Mp]
    hits = sum(1 for b in B if (b + t) % M in A)
    print(t, Mp, "v", v, "w", w, "M", M, "cycles", [na, nb], "sums", [len(A), len(B)], "hits", hits, flush=True)
