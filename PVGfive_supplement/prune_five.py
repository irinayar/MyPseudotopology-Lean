"""Which gcds g(a,b), a,b <= 4096, can exclude each of the five open integers at all?  Proposition 5.27 of IV: if t = 2^a1 + 2^a2 - 3^c1 - 3^c2 with a1,a2 >= w+2 and
c1,c2 >= v+1 then t passes every modulus with these (v,w).  So a gcd with (v,w) can exclude t only if NO such exact representation exists.
Exact representations are enumerated with exponents <= 70 (missing representations beyond that only make the pruning weaker, never wrong)."""
import sys, pickle
sys.path.insert(0, ".")
from math import gcd
from gcdclass import order_dividing, vp

TS = [-28612, -26836, -14306, -6114, 25948]
AMAX, CMAX = 70, 44
sums2 = {}
for a1 in range(0, AMAX + 1):
    for a2 in range(a1, AMAX + 1):
        sums2.setdefault((1 << a1) + (1 << a2), []).append((a1, a2))
reps = {}
for t in TS:
    r = []
    for c1 in range(0, CMAX + 1):
        for c2 in range(c1, CMAX + 1):
            s = t + 3 ** c1 + 3 ** c2
            for (a1, a2) in sums2.get(s, ()):
                r.append((a1, c1))            # (min a, min c)
    reps[t] = r
for t in TS:
    print(t, "exact reps (min a, min c):", sorted(set(reps[t]))[:12], "count", len(reps[t]))

g = pickle.load(open("gcd4096.pkl", "rb"))
can = {t: [] for t in TS}
for x, (a, b) in g.items():
    o2, o3 = order_dividing(2, x, a), order_dividing(3, x, b)
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    for t in TS:
        if not any(ma >= w + 2 and mc >= v + 1 for (ma, mc) in reps[t]):
            can[t].append((x, a, b, v, w, o2, o3))
for t in TS:
    print(t, "gcds that can exclude it:", len(can[t]), "of", len(g))
pickle.dump(can, open("can_five.pkl", "wb"))
