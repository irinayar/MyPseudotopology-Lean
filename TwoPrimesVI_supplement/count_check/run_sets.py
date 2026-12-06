"""Run count_check2 on given sets: python count_check3.py "6;12;18" "1.3,1.1,1.5" 10 12 14"""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import count_check as cc

sets = [[int(x) for x in part.split(",") if x] for part in sys.argv[1].split(";")]
r = [float(x) for x in sys.argv[2].split(",")]
ys = [float(x) for x in sys.argv[3:]]
print("sets", sets, "r", r)
print("lambdas", [round(cc.lam(s), 4) for s in sets])
best, arg = cc.predicted(sets, r)
vals = []
for Q in cc.partitions(list(range(len(sets)))):
    v = sum(cc.lam(sum((sets[j] for j in G), [])) - max(r[j] for j in G) for G in Q) + max(r)
    vals.append((round(v, 4), Q))
print("partition values", sorted(vals, reverse=True))
prev = None
for Y in ys:
    N, g = cc.count(Y, sets, r)
    l = math.log(N) if N > 0 else float("-inf")
    print(Y, "N", N, "g", g, "lnN/Y %.3f" % (l / Y), "" if prev is None else "slope %.3f" % ((l - prev[1]) / (Y - prev[0])))
    prev = (Y, l)
