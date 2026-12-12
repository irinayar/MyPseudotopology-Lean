"""General form of the half-integer proposition: zeta = p/s (lowest terms) a rational with denominator s, I the window interval
(I_T = (log2 q, log2(q+1)], I_U = [log2(q-1), log2 q)) lying on one side of zeta (sigma = +1: above, -1: below), d_f, d_n the distances of the far and
near endpoint from zeta.  c = (-sigma * p^{-1}) mod s in 1..s (c = 1 for s = 1): the fractions p'/j adjacent to zeta on the side sigma
(sigma (p' s - p j) = 1) are those with j = c (mod s), at distance 1/(s j).  k = least integer = c (mod s) with 1/(s k) < d_f (far endpoint open) or <= d_f (closed).
CLAIM (k > s): A_min >= k, and A_min = k iff zeta + sigma/(s k) lies in I, i.e. d_n < 1/(s k) (near endpoint open) or d_n <= 1/(s k) (near endpoint closed).
Checks all odd q <= 20001 (A_min of amin_out_Q20001.txt), both maps, all zeta = p/s, s <= S (the two fractions of denominator s nearest to I), and counts
how many q with A_min > 0.1 q are explained by some zeta with s <= 6, <= 12 (A_min = k with k > s).  Usage: python -I amin_rational_check.py FILE S"""
import re, sys
from decimal import Decimal, getcontext
from fractions import Fraction
from math import gcd, floor, ceil
getcontext().prec = 34
LN2 = Decimal(2).ln()
def lg(n): return Decimal(n).ln() / LN2
data = {}
for l in open(sys.argv[1]).read().splitlines()[1:]:
    q, aT, LT, aU, LU = map(int, re.match(r"(\d+) \((\d+), (\d+)\) \| \((\d+), (\d+)\)", l).groups()); data[q] = (aT, aU)
S = int(sys.argv[2])
EPS = Decimal(10) ** -25
total = viol = eqn = eqbad = 0
explained = {}   # (kind,q) -> min s explaining
for q in data:
    for kind in ("T", "U"):
        a = data[q][0 if kind == "T" else 1]
        if kind == "T": lo, hi, lo_closed, hi_closed = lg(q), lg(q + 1), False, True
        else: lo, hi, lo_closed, hi_closed = lg(q - 1), lg(q), True, False
        for s in range(1, S + 1):
            cands = set()
            for x in (lo, hi):
                p0 = int(floor(x * s))
                cands.update([p0, p0 + 1])
            for p in cands:
                if gcd(p, s) != 1 and not (s == 1): continue
                if s == 1 and gcd(p, 1) != 1: continue
                z = Decimal(p) / Decimal(s)
                # position of zeta relative to I (exact for s >= 2, tolerance for s = 1)
                if z < lo - EPS: sigma = +1
                elif z > hi + EPS: sigma = -1
                elif abs(z - lo) <= EPS: sigma = +1 if True else 0
                elif abs(z - hi) <= EPS: sigma = -1
                else: continue   # zeta strictly inside I
                if abs(z - lo) <= EPS and not lo_closed or abs(z - hi) <= EPS and not hi_closed:
                    pass
                elif abs(z - lo) <= EPS and lo_closed or abs(z - hi) <= EPS and hi_closed:
                    continue   # zeta in I
                if sigma == +1:   # I above zeta: near = lo, far = hi
                    dn, df, near_closed, far_closed = lo - z, hi - z, lo_closed, hi_closed
                else:
                    dn, df, near_closed, far_closed = z - hi, z - lo, hi_closed, lo_closed
                if dn < 0: dn = Decimal(0)
                inv = pow(p % s, -1, s) if s > 1 else 0
                c = ((-sigma * inv) % s) if s > 1 else 0
                if c == 0: c = s
                # least k = c mod s with 1/(s k) < df (open far) or <= df (closed far)
                kmin = (1 / (Decimal(s) * df))
                k = int(floor(kmin)) - 2 * s
                if k < 1: k = 1
                while True:
                    if k % s == c % s:
                        v = Decimal(1) / (Decimal(s) * k)
                        if (v <= df + EPS) if far_closed else (v < df - EPS) : break
                    k += 1
                if k <= s: continue
                total += 1
                if a < k:
                    viol += 1; print("VIOLATION", kind, q, s, p, a, k)
                v = Decimal(1) / (Decimal(s) * k)
                crit = (dn <= v + EPS) if near_closed else (dn < v - EPS)
                if abs(dn - v) <= EPS: crit = near_closed
                if crit: eqn += 1
                if (a == k) != crit:
                    eqbad += 1; print("BAD", kind, q, s, p, a, k, crit)
                if a == k:
                    key = (kind, q)
                    if key not in explained or explained[key] > s: explained[key] = s
print("configurations (k > s):", total, "; A_min >= k violated:", viol, "; criterion true:", eqn, "; A_min = k iff criterion, failures:", eqbad)
for kind, idx in (("T", 0), ("U", 1)):
    big = [q for q in data if q >= 100 and data[q][idx] > 0.1 * q]
    for smax in (1, 2, 3, 4, 6, 12, 40):
        if smax > S: continue
        n = sum(1 for q in big if explained.get((kind, q), 99) <= smax)
        print(kind, "A_min > 0.1 q (q>=100):", len(big), "explained with denominator <=", smax, ":", n)
    un = [q for q in big if explained.get((kind, q), 99) > S]
    print(kind, "not explained with denominator <=", S, ":", un[:30])
