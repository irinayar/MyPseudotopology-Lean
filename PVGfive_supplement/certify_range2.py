"""Certificate for the 226 values t (|t| <= 300, t even, t mod 8 in {2,4,6}) by FULL GCDs, independent of the census of the previous article:
for each gcd g(a,b) (cheapest first) the class-restricted direct test (gcdclass logic, with A_t cached by t mod 3^(v+1) and B_t by -t mod 2^(w+2)) is applied to all
values not yet certified; the first excluding gcd is recorded. Arguments: cost limit, time cap (seconds), part, nparts.  Lines: 'CERT t a b g' and a final summary."""
import sys, time, pickle
from math import gcd
sys.path.insert(0, ".")
from gcdclass import order_dividing, vp, cycle, pair_sums_in_class

COSTMAX, TMAX, part, nparts = float(sys.argv[1]), float(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
T0 = time.time()
TM = int(sys.argv[5]); VALUES = list(range(-TM, TM + 1))

pairs = {}
for fn in ("gcd1000.pkl", "gcdsel2400.pkl", "gcdsel512_2400.pkl"):
    try:
        for g, ab in pickle.load(open(fn, "rb")).items():
            pairs[g] = ab
    except FileNotFoundError:
        pass
for g, ab in [(1, (1, 1)), (269517574937779, (4374, 13122)), (14146707990909081931, (13122, 4374)), (1431655765, (32, 65536)), (51811468565, (6144, 16384)), (85030330850645, (928, 65536)), (16410853854174485, (2784, 131072)), (3486243564876445, (4640, 65536))]:
    pairs[g] = ab
items = []
for g, (a, b) in pairs.items():
    o2, o3 = order_dividing(2, g, a), order_dividing(3, g, b)
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    est = o2 * o2 / (2.0 * q3) * 3 + o3 * o3 / (2.0 * q2) * 3 + o2 + o3
    items.append((est, g, a, b, o2, o3, v, w))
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
    M = q2 * q3 * g
    ca, cb = cycle(2, M), cycle(3, M)
    Acache, Bcache = {}, {}
    for t in todo:
        ka, kb = t % q3, (-t) % q2
        if ka not in Acache:
            Acache[ka] = pair_sums_in_class(ca, q3, ka, M)
        if kb not in Bcache:
            Bcache[kb] = pair_sums_in_class(cb, q2, kb, M)
        A, B = Acache[ka], Bcache[kb]
        if not any(((y + t) % M) in A for y in B):
            cert[t] = (a, b, g)
            print("CERT", t, a, b, g, "v,w", v, w, flush=True)
print("done certified", len(cert), "of", len(VALUES), "time", round(time.time() - T0), flush=True)
