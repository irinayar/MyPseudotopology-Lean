"""Composite moduli M' = p*r: p a prime from hv_search_out.txt (v>=6) or hw_search_out.txt (w>=10), r a prime 5 <= r <= 47.
Class-restricted (2,2) test on the eight values. Arguments: part (0/1), number of parts, time cap in seconds."""
import sys, os, time
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from test22_fast import excluded22
from two_limits_fast import order, vp
from math import gcd
part, nparts, TMAX = int(sys.argv[1]), int(sys.argv[2]), float(sys.argv[3])
T0 = time.time()
TS = [-300, -278, -222, -74, 68, 84, 156, 182]
ps = set()
for fn in ("hv_search_out.txt", "hw_search_out.txt"):
    for line in open(fn):
        if line[0].isdigit(): ps.add(int(line.split()[0]))
ps = sorted(ps)
rs = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
jobs = [(p, r) for p in ps for r in rs if p * r <= 6_000_000]
jobs.sort(key=lambda x: x[0] * x[1])
n = 0
for i, (p, r) in enumerate(jobs):
    if i % nparts != part: continue
    if time.time() - T0 > TMAX: print("TIMEOUT at", p * r, "(p, r) =", p, r, flush=True); break
    M = p * r
    ex = excluded22(M, TS)
    n += 1
    o2, o3 = order(2, M), order(3, M)
    L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
    print(M, "=", p, "*", r, "v", vp(L, 3), "w", vp(L, 2), "excluded", ex, flush=True)
print("done tested", n, "of", len(jobs), "time", round(time.time() - T0), flush=True)
