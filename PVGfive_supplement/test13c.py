"""Second implementation of the (1,3) test (different structure): pair sums stored as value -> bitmask of classes modulo 2^(w+2); loop over the third term.
Usage: test13b.py g o2 o3 t"""
import sys
from math import gcd
def vp(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k
g, o2, o3 = [int(z) for z in sys.argv[1:4]]
TS = [int(z) for z in sys.argv[4:]]
L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
v, w = vp(L, 3), vp(L, 2)
q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
P2 = o2 * (2 * 3 ** v) // gcd(o2, 2 * 3 ** v)
P3 = o3 * 2 ** w // gcd(o3, 2 ** w)
# exponents n = 64 + i with 2^n = t mod q3
ys = [pow(3, 64 + i, g) for i in range(P3)]
ds = [pow(3, 64 + i, q2) for i in range(P3)]
pairs = {}
for i in range(P3):
    yi, di = ys[i], ds[i]
    for j in range(i, P3):
        s = (yi + ys[j]) % g
        pairs[s] = pairs.get(s, 0) | (1 << ((di + ds[j]) % q2))
print("g", g, "v,w", v, w, "pair table", len(pairs), flush=True)

for t in TS:
    Xs = [pow(2, 64 + i, g) for i in range(P2) if pow(2, 64 + i, q3) == t % q3]
    hit = False
    for x in Xs:
        for k in range(P3):
            s_ = (x - t - ys[k]) % g
            m = pairs.get(s_)
            if m is not None and (m >> ((-t - ds[k]) % q2)) & 1:
                hit = True
                break
        if hit: break
    print("t", t, "|X|", len(Xs), "->", "passes" if hit else "EXCLUDED", flush=True)
