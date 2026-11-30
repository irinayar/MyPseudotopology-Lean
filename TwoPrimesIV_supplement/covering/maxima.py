"""Largest C_w - 1/lambda over the grid values X >= 30000 with lambda >= 1, from the output of the program.

Usage: python maxima.py run.txt"""
import re
import sys

best = {}
for line in open(sys.argv[1], encoding="utf-8-sig"):
    m = re.match(r"D=(\d+) X=(\d+) .*lambda_eff=([\d.]+) .*Cwin=([\d.]+)", line)
    if not m:
        continue
    D, X, lam, cw = int(m[1]), int(m[2]), float(m[3]), float(m[4])
    if X >= 30000 and lam >= 1:
        value = cw - 1 / lam
        if D not in best or value > best[D][0]:
            best[D] = (value, X, lam)
for D, (value, X, lam) in sorted(best.items()):
    print(f"D={D} max C_w - 1/lambda = {value:.2f} at X={X} lambda={lam:.2f}")
