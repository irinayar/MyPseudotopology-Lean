"""Breakdown of the heuristic expected numbers of cycles (see expected_cycles.py): (1) by multiplier for A >= 9 (odd q <= 2001, A <= 120);
(2) for T_3, T_5, U_3 by ranges of A up to 220.  Usage: python -I expected_breakdown.py"""
import math, collections, json
from math import comb
exec(open("expected_cycles.py", encoding="utf-8").read().split("QMAX = int")[0])
byq = {1: collections.defaultdict(float), -1: collections.defaultdict(float)}
byA = {1: collections.defaultdict(float), -1: collections.defaultdict(float)}
for sign in (1, -1):
    for q in range(3, 2002, 2):
        for A in range(1, 121):
            for (L, d) in windows(q, A, sign):
                if d == 0: continue
                e = comb(L - 1, A - 1) / (A * d)
                byA[sign][A] += e
                if A >= 9: byq[sign][q] += e
for sign in (1, -1):
    tot = sum(byq[sign].values()); top = sorted(byq[sign].items(), key=lambda x: -x[1])[:6]
    print(("T" if sign == 1 else "U"), "A>=9 (A<=120), odd q<=2001: total %.2f" % tot, [(q, round(v, 2)) for q, v in top], "q>=11 total %.3f" % sum(v for q, v in byq[sign].items() if q >= 11))
json.dump({"T": {A: byA[1][A] for A in range(1, 41)}, "U": {A: byA[-1][A] for A in range(1, 41)}}, open("expected_byA.json", "w"))
for q, sign in ((3, 1), (5, 1), (3, -1)):
    tot = {}
    for lo, hi in ((1, 8), (9, 90), (91, 150), (151, 220)):
        s = 0.0
        for A in range(lo, hi + 1):
            for (L, d) in windows(q, A, sign):
                if d == 0: continue
                s += math.exp(math.log(comb(L - 1, A - 1)) - math.log(A) - math.log(d))
        tot["%d-%d" % (lo, hi)] = round(s, 3)
    print(("T" if sign == 1 else "U") + "_%d" % q, tot, flush=True)
