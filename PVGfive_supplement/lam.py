import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from two_limits_fast import order, vp
from math import gcd
def lam(M):
    o2, o3 = order(2, M), order(3, M)
    L = o2*o3//gcd(o2, o3); L = L*2//gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    q3, q2 = 3**(v+1), 2**(w+2)
    NA = o2*o2/(2*q3); NB = o3*o3/(2*q2)
    return NA*NB/M, v, w, o2, o3
ex = [1296991, 722591, 10557673, 217613, 337573, 657379, 248005, 1616797, 613273, 4292911, 21845, 85]
print("known excluding moduli:")
for M in ex:
    l, v, w, o2, o3 = lam(M); print(M, "lambda %.3g" % l, "v", v, "w", w, "ord", o2, o3)
ps = set()
for fn in ("hv_search_out.txt", "hw_search_out.txt"):
    for line in open(fn):
        if line[0].isdigit(): ps.add(int(line.split()[0]))
rs = [5,7,11,13,17,19,23,29,31,37,41,43,47]
tested = set()
for k in range(3):
    for fn in ("pr_out_%d.txt" % k, "pr2_out_%d.txt" % k):
        for line in open(fn):
            if line[0].isdigit() and line.split()[1] == "=": tested.add(int(line.split()[0]))
rows = []
for p in sorted(ps):
    l, v, w, o2, o3 = lam(p); rows.append((l, p, 'prime', p in tested or True))
for p in sorted(ps):
    for r in rs:
        M = p*r
        if M > 6_000_000: continue
        l, v, w, o2, o3 = lam(M); rows.append((l, M, 'prod', M in tested))
pr = [x for x in rows if x[2] == 'prime']; pd = [x for x in rows if x[2] == 'prod']
print("primes: n", len(pr), "min lambda %.3g" % min(x[0] for x in pr), "median %.3g" % sorted(x[0] for x in pr)[len(pr)//2])
print("products: n", len(pd), "tested", sum(x[3] for x in pd))
print("untested: min lambda %.3g" % min(x[0] for x in pd if not x[3]), "median %.3g" % sorted(x[0] for x in pd if not x[3])[sum(1 for x in pd if not x[3])//2])
print("tested:   min lambda %.3g" % min(x[0] for x in pd if x[3]))
print("smallest 5 lambda among untested:", [("%.3g" % x[0], x[1]) for x in sorted(x for x in pd if not x[3])[:5]])
print("smallest 5 lambda among primes:", [("%.3g" % x[0], x[1]) for x in sorted(pr)[:5]])
