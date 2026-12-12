"""Check of the corollary of Proposition 3.17 (max formula): for A_min >= 2,  A_min = max { k(zeta) : zeta = p/s rational in lowest terms, I on one side of zeta,
zeta not in I, k(zeta) > s },  and the maximum is attained at the two Stern-Brocot parents p1/s1 < I < p2/s2 of the fraction of least denominator in I (s1 + s2 = A_min).
k(zeta) is defined as in amin_rational_check.py.  For each odd q <= Q (A_min from the exact file) and both maps the program takes, for each denominator s = 1 .. A_min - 1,
the two fractions p/s nearest to I on each side (the only ones that can give the maximum), computes k, and reports: max k == A_min (failures), maximum attained at a parent
(failures), and violations of k <= A_min.  Usage: python -I amin_duality_check.py FILE Q"""
import re, sys
from decimal import Decimal, getcontext
from math import gcd, floor, ceil
getcontext().prec = 50
LN2 = Decimal(2).ln()
def lg(n): return Decimal(n).ln() / LN2
EPS = Decimal(10) ** -35
data = {}
for l in open(sys.argv[1]).read().splitlines()[1:]:
    q, aT, LT, aU, LU = map(int, re.match(r"(\d+) \((\d+), (\d+)\) \| \((\d+), (\d+)\)", l).groups()); data[q] = (aT, aU)
Q = int(sys.argv[2])
def kzeta(p, s, lo, hi, lo_closed, hi_closed):
    z = Decimal(p) / Decimal(s)
    if z < lo - EPS: sigma = 1
    elif z > hi + EPS: sigma = -1
    elif abs(z - lo) <= EPS: sigma = 1
    elif abs(z - hi) <= EPS: sigma = -1
    else: return None
    if abs(z - lo) <= EPS and lo_closed: return None
    if abs(z - hi) <= EPS and hi_closed: return None
    if sigma == 1: dn, df, nc, fc = lo - z, hi - z, lo_closed, hi_closed
    else: dn, df, nc, fc = z - hi, z - lo, hi_closed, lo_closed
    if dn < 0: dn = Decimal(0)
    if s == 1: c = 1
    else:
        c = ((-sigma * pow(p % s, -1, s)) % s) or s
    k = max(1, int(floor(1 / (Decimal(s) * df))) - 2 * s)
    while True:
        if k % s == c % s:
            v = Decimal(1) / (Decimal(s) * k)
            if (v <= df + EPS) if fc else (v < df - EPS): break
        k += 1
    if k <= s: return None
    return k
tested = badmax = badpar = viol = 0
for q in sorted(data):
    if q > Q: break
    for kind in ("T", "U"):
        a = data[q][0 if kind == "T" else 1]
        if a < 2: continue
        if kind == "T": lo, hi, lc, hc = lg(q), lg(q + 1), False, True
        else: lo, hi, lc, hc = lg(q - 1), lg(q), True, False
        best = 0; bestz = []
        for s in range(1, a):
            ps = set()
            for x in (lo, hi):
                p0 = int(floor(x * s)); ps.update([p0 - 1, p0, p0 + 1, p0 + 2])
            for p in ps:
                if p <= 0 or (s > 1 and gcd(p, s) != 1): continue
                k = kzeta(p, s, lo, hi, lc, hc)
                if k is None: continue
                if k > a: viol += 1; print("VIOLATION", kind, q, s, p, k, a)
                if k > best: best = k; bestz = [(p, s)]
                elif k == best: bestz.append((p, s))
        tested += 1
        if best != a: badmax += 1; print("MAX != A_min", kind, q, a, best)
        else:
            # parents: the two attaining zeta with s1 + s2 = a, one below, one above I
            ok = any(s1 + s2 == a and p2 * s1 - p1 * s2 == 1 for (p1, s1) in bestz for (p2, s2) in bestz)
            if not ok: badpar += 1; print("no parent pair", kind, q, a, bestz[:4])
print("cases (A_min >= 2):", tested, "; k > A_min violations:", viol, "; max != A_min:", badmax, "; parent pair missing:", badpar)
