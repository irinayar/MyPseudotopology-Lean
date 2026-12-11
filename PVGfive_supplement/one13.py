"""All odd t with |t| <= TM tested on ONE gcd for (1,3): the pair table is built once.  Usage: one13.py g o2 o3 TM"""
import sys, time
from math import gcd
def vp(n, p):
    k = 0
    while n % p == 0: n //= p; k += 1
    return k
g, o2, o3, TM = [int(z) for z in sys.argv[1:5]]
L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
v, w = vp(L, 3), vp(L, 2)
q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
P2 = o2 * (2 * 3 ** v) // gcd(o2, 2 * 3 ** v)
P3 = o3 * 2 ** w // gcd(o3, 2 ** w)
xs = {}
for i in range(P2):
    xs.setdefault(pow(2, 64 + i, q3), []).append(pow(2, 64 + i, g))
ys = [pow(3, 64 + i, g) for i in range(P3)]
ds = [pow(3, 64 + i, q2) for i in range(P3)]
pairs = {}
for i in range(P3):
    yi, di = ys[i], ds[i]
    for j in range(i, P3):
        s = (yi + ys[j]) % g
        pairs[s] = pairs.get(s, 0) | (1 << ((di + ds[j]) % q2))
print("g", g, "v,w", v, w, "pair table", len(pairs), flush=True)
passing = []
T0 = time.time()
for t in range(-TM, TM + 1):
    if t % 2 == 0: continue
    Xs = xs.get(t % q3, [])
    hit = False
    for x in Xs:
        for k in range(P3):
            m = pairs.get((x - t - ys[k]) % g)
            if m is not None and (m >> ((-t - ds[k]) % q2)) & 1:
                hit = True
                break
        if hit: break
    if hit: passing.append(t)
print("odd |t| <=", TM, ": passing", len(passing), "min |t|", min(abs(z) for z in passing), "list", passing, round(time.time() - T0), "s")
