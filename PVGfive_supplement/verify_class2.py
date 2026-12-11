"""Second implementation (different from gcdclass.py) of the class-restricted direct test of a full gcd.
t is excluded iff there are no n1,n2,m1,m2 >= 64 with 2^n1+2^n2-3^m1-3^m2 = t (mod M), M = 2^(w+2) 3^(v+1) g.
(v,w) from brute-force orders of 2 and 3 modulo g; exponents run over one period starting at 64.
For each i (exponent index of the 2-cycle) the partner index j with 2^j = t - 2^i mod 3^(v+1) is looked up in a table; A-sums are tested against t+B."""
import sys
from math import gcd
def brute_order(base, m, limit):
    x = base % m; k = 1
    while x != 1:
        x = x * base % m; k += 1
        assert k <= limit
    return k
def vpp(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k
def period_from(base, M, start, limit):
    x0 = pow(base, start, M); x = x0 * base % M; P = 1
    while x != x0:
        x = x * base % M; P += 1
        assert P <= limit
    return P
for spec in sys.argv[1:]:
    t, a, b = [int(z) for z in spec.split(",")]
    g = gcd((1 << a) - 1, 3 ** b - 1)
    o2, o3 = brute_order(2, g, a), brute_order(3, g, b)
    L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
    v, w = vpp(L, 3), vpp(L, 2)
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    M = q2 * q3 * g
    P2, P3 = period_from(2, M, 64, 10 ** 6), period_from(3, M, 64, 10 ** 6)
    r2 = [pow(2, 64 + i, M) for i in range(P2)]
    r3 = [pow(3, 64 + i, M) for i in range(P3)]
    tab2 = {}
    for j, x in enumerate(r2): tab2.setdefault(x % q3, []).append(j)
    A = set()
    for i, x in enumerate(r2):
        for j in tab2.get((t - x) % q3, []):
            if j >= i: A.add((x + r2[j]) % M)
    tab3 = {}
    for j, y in enumerate(r3): tab3.setdefault(y % q2, []).append(j)
    hits = 0; nb = 0
    for i, y in enumerate(r3):
        for j in tab3.get((-t - y) % q2, []):
            if j >= i:
                nb += 1
                if ((y + r3[j] + t) % M) in A: hits += 1
    print("t", t, "a,b", a, b, "g", g, "ord", o2, o3, "v,w", v, w, "M", M, "periods", P2, P3, "|A_t|", len(A), "pairs in B class", nb, "hits", hits, "EXCLUDED" if hits == 0 else "passes", flush=True)
