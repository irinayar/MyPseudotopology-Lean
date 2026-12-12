"""Check of the condition a*b <= ln2*(b-a) of the Lemma used for the closed formulas of A_min near a power of 2 (see the draft, Proposition on the
multipliers 2^m +- r), for the four pairs (a, b), y = 2^(-m), over m = 3..MMAX and odd r with (r+1)^2 <= 2^(m-1) (all r for small m, otherwise
r in a grid containing the boundary):
  T+ : a = ln(1+ry),        b = ln(1+(r+1)y)
  T- : a = -ln(1-(r-1)y),   b = -ln(1-ry)       (r >= 3)
  U+ : a = ln(1+(r-1)y),    b = ln(1+ry)        (r >= 3)
  U- : a = -ln(1-ry),       b = -ln(1-(r+1)y)
Reports the largest value of a*b/(ln2*(b-a)) (must be <= 1).  Usage: python -I amin_lemma_check.py MMAX"""
import sys, math
MMAX = int(sys.argv[1]); ln2 = math.log(2)
worst = {"T+": 0, "T-": 0, "U+": 0, "U-": 0}; arg = {}
n = 0
for m in range(3, MMAX + 1):
    y = 2.0 ** (-m)
    rmax = int(math.isqrt(2 ** (m - 1))) - 1
    rs = set(range(1, min(rmax, 400) + 1, 2)) | {r for r in range(max(1, rmax - 400), rmax + 1) if r % 2 == 1}
    k = 1
    while k <= rmax:
        rs.add(k | 1); k = k * 2 + 1
    for r in sorted(rs):
        if r % 2 == 0 or (r + 1) ** 2 > 2 ** (m - 1): continue
        pairs = {"T+": (math.log1p(r * y), math.log1p((r + 1) * y)),
                 "U-": (-math.log1p(-r * y), -math.log1p(-(r + 1) * y))}
        if r >= 3:
            pairs["T-"] = (-math.log1p(-(r - 1) * y), -math.log1p(-r * y))
            pairs["U+"] = (math.log1p((r - 1) * y), math.log1p(r * y))
        for name, (a, b) in pairs.items():
            v = a * b / (ln2 * (b - a)); n += 1
            if v > worst[name]: worst[name] = v; arg[name] = (m, r)
print("pairs checked:", n)
for name in worst: print(name, "largest a*b/(ln2*(b-a)) = %.4f at (m, r) = %s" % (worst[name], arg[name]))
