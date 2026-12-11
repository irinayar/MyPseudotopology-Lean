"""(1,3), all odd |t| <= TM on one gcd g = gcd(2^a-1, 3^b-1) with a LONG cycle of 2^n (v large) and a SHORT cycle of 3^m.
The elements 2^n of the class t mod 3^(v+1) are n = n0 + 2*3^v * k (k < P2 / (2*3^v)); the triple sums of the 3-cycle are tabulated once (value -> bit mask of classes mod 2^(w+2)).
Usage: one13v.py a b TM"""
import sys, time
sys.path.insert(0, ".")
from math import gcd
from gcdclass import order_dividing, vp
a, b, TM = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
m = 3 ** b - 1
r = (pow(2, a, m) - 1) % m
g = gcd(m, r) if r else m
o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
v, w = vp(L, 3), vp(L, 2)
q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
O = 2 * 3 ** v
P2 = o2 * O // gcd(o2, O)
P3 = o3 * 2 ** w // gcd(o3, 2 ** w)
print("g", g, "bits", g.bit_length(), "o2", o2, "o3", o3, "v,w", v, w, "P2", P2, "P3", P3, "elements per class", P2 // O, flush=True)
T0 = time.time()
dlog = {}
x = 1
for e in range(O):
    dlog[x] = e
    x = x * 2 % q3
ys = [pow(3, 64 + i, g) for i in range(P3)]
ds = [pow(3, 64 + i, q2) for i in range(P3)]
tab = {}
for i in range(P3):
    for j in range(i, P3):
        s2 = (ys[i] + ys[j]) % g
        d2 = (ds[i] + ds[j]) % q2
        for k in range(j, P3):
            s3 = (s2 + ys[k]) % g
            tab[s3] = tab.get(s3, 0) | (1 << ((d2 + ds[k]) % q2))
print("triple table", len(tab), round(time.time() - T0), "s", flush=True)
step = pow(2, O, g)
nel = P2 // O
passing = []
cache = {}
for t in range(-TM, TM + 1):
    if t % 2 == 0: continue
    rr = t % q3
    if rr % 3 == 0: continue
    e0 = dlog[rr]
    n0 = 64 + ((e0 - 64) % O)
    if rr not in cache:
        xs = []
        x = pow(2, n0, g)
        for k in range(nel):
            xs.append(x)
            x = x * step % g
        cache[rr] = xs
    hit = False
    cls = (-t) % q2
    for x in cache[rr]:
        mk = tab.get((x - t) % g)
        if mk is not None and (mk >> cls) & 1:
            hit = True
            break
    if hit: passing.append(t)
print("odd |t| <=", TM, ": passing", len(passing), "min |t|", min((abs(z) for z in passing), default=None), "list", passing[:60], round(time.time() - T0), "s")
