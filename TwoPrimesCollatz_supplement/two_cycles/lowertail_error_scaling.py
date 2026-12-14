"""Observed error of the lower-tail count: for the octaves 2^k and the values of x of amin_parity_octaves_out.txt the difference d = n - (3 x^2 / (pi^2 ln 2)) 2^k between the number n of
lower-tail fractions and the closed form of the proposition, and the ratios |d| / Q^(1/4), |d| / Q^(1/2).  Usage: python -I lowertail_error_scaling.py FILE"""
import re, sys
rows = []
for l in open(sys.argv[1]):
    m = re.match(r"x = ([\d.]+)  k = +(\d+)  n = +(\d+) \(formula ([\d.]+)\)", l)
    if m: rows.append((float(m.group(1)), int(m.group(2)), int(m.group(3)) - float(m.group(4))))
for kmin in (8, 12, 16, 20):
    sel = [(x, k, d) for x, k, d in rows if k >= kmin]
    r4 = max(abs(d) / 2 ** (k / 4) for x, k, d in sel); r2 = max(abs(d) / 2 ** (k / 2) for x, k, d in sel)
    print("k >= %2d: %2d values; max |d| / Q^(1/4) = %.2f   max |d| / Q^(1/2) = %.4f   max |d| = %.1f" % (kmin, len(sel), r4, r2, max(abs(d) for x, k, d in sel)))
