"""Certificate for (k,l) = (1,3): every odd t with |t| <= TM is excluded by one of the gcds g(a,b) (cheapest first), class-restricted test of test13.py with the pair-sum table of the 3-cycle
built once per gcd.  Arguments: TM, cost limit (o3^2 / 2), time cap, part, nparts.  Lines: CERT t a b g."""
import sys, time, pickle
from math import gcd
sys.path.insert(0, ".")
from gcdclass import order_dividing, vp

TM, COSTMAX, TMAX, part, nparts = int(sys.argv[1]), float(sys.argv[2]), float(sys.argv[3]), int(sys.argv[4]), int(sys.argv[5])
T0 = time.time()
VALUES = [t for t in range(-TM, TM + 1) if t % 2 != 0]
pairs = {}
for fn in ("gcd1000.pkl",):
    for g, ab in pickle.load(open(fn, "rb")).items():
        pairs[g] = ab
for g, ab in [(1, (1, 1)), (14146707990909081931, (13122, 4374)), (1431655765, (32, 65536))]:
    pairs[g] = ab
items = []
for g, (a, b) in pairs.items():
    o2, o3 = (1, 1) if g == 1 else (order_dividing(2, g, a), order_dividing(3, g, b))
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    P3 = o3 * 2 ** w // gcd(o3, 2 ** w)
    items.append((P3 * P3 / 2.0, g, a, b, o2, o3, v, w))
items.sort()
items = items[part::nparts]
cert = {}
for est, g, a, b, o2, o3, v, w in items:
    if time.time() - T0 > TMAX:
        print("TIMEOUT at est", int(est), flush=True)
        break
    if est > COSTMAX:
        continue
    todo = [t for t in VALUES if t not in cert]
    if not todo:
        break
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    P2 = o2 * (2 * 3 ** v) // gcd(o2, 2 * 3 ** v)
    P3 = o3 * 2 ** w // gcd(o3, 2 ** w)
    x = pow(2, 64, g); c = pow(2, 64, q3)
    Xc = {}
    for _ in range(P2):
        Xc.setdefault(c, set()).add(x)
        x = x * 2 % g; c = c * 2 % q3
    y = pow(3, 64, g); d = pow(3, 64, q2)
    Y = []
    bycls = {}
    for _ in range(P3):
        Y.append((y, d))
        bycls.setdefault(d, []).append(y)
        y = y * 3 % g; d = d * 3 % q2
    tab = {}
    keys = list(bycls)
    for d1 in keys:
        for d2 in keys:
            if d2 < d1:
                continue
            S = tab.setdefault((d1 + d2) % q2, set())
            for p_ in bycls[d1]:
                for r_ in bycls[d2]:
                    S.add((p_ + r_) % g)
    for t in todo:
        A = Xc.get(t % q3, ())
        hit = False
        if A:
            for (yv, dv) in Y:
                S = tab.get((-t - dv) % q2)
                if not S:
                    continue
                for xv in A:
                    if (xv - t - yv) % g in S:
                        hit = True
                        break
                if hit:
                    break
        if not hit:
            cert[t] = (a, b, g)
            print("CERT", t, a, b, g, "v,w", v, w, flush=True)
print("done certified", len(cert), "of", len(VALUES), "time", round(time.time() - T0), flush=True)
