"""Products M' = p*r not yet tested by pr_search.py (p from hv/hw outputs, r prime 5..47, p*r <= 6e6), cheapest first
(cost = max(ord2, ord3) * M'), class-restricted (2,2) test on the eight values. Arguments: part, nparts, time cap (s)."""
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
done = set()
for k in range(3):
    for line in open("pr_out_%d.txt" % k):
        if line[0].isdigit() and "=" in line.split()[:2]: done.add(int(line.split()[0]))
rs = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47]
jobs = []
for p in sorted(ps):
    for r in rs:
        M = p * r
        if M > 6_000_000 or M in done: continue
        o2, o3 = order(2, M), order(3, M)
        jobs.append((max(o2, o3) * M, M, p, r, o2, o3))
jobs.sort()
print("jobs", len(jobs), flush=True)
n = 0
for i, (cost, M, p, r, o2, o3) in enumerate(jobs):
    if i % nparts != part: continue
    if time.time() - T0 > TMAX: print("TIMEOUT at cost", cost, "M", M, flush=True); break
    ex = excluded22(M, TS)
    n += 1
    L = o2 * o3 // gcd(o2, o3); L = L * 2 // gcd(L, 2)
    print(M, "=", p, "*", r, "v", vp(L, 3), "w", vp(L, 2), "ord", o2, o3, "excluded", ex, flush=True)
print("done tested", n, "of", len(jobs), "time", round(time.time() - T0), flush=True)
