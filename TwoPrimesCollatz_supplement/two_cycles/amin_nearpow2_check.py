"""Check, against the exact windows of amin.py, of closed formulas for A_min at multipliers near a power of 2: q = 2^m +- r, r odd, y = 2^(-m),
under (r+1)^2 <= 2^(m-1):
  T_q, q = 2^m + r :  ceil(ln 2 / ln(1 + (r+1) y))
  T_q, q = 2^m - r :  floor(ln 2 / (-ln(1 - r y))) + 1                     (r >= 3)
  U_q, q = 2^m + r :  ceil(ln 2 / ln(1 + r y))                              (r >= 3)
  U_q, q = 2^m - r :  ceil(ln 2 / (-ln(1 - (r+1) y)))
Usage: python -I amin_nearpow2_check.py MMAX"""
import sys, os, math
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from amin import amin_T, amin_U
MMAX = int(sys.argv[1]); n = bad = 0
ln2 = math.log(2)
for m in range(4, MMAX + 1):
    y = 2.0 ** (-m)
    r = 1
    while (r + 1) ** 2 <= 2 ** (m - 1):
        cases = []
        cases.append(("T+", 2 ** m + r, amin_T, math.ceil(ln2 / math.log(1 + (r + 1) * y))))
        if r >= 3:
            cases.append(("T-", 2 ** m - r, amin_T, math.floor(ln2 / (-math.log(1 - r * y))) + 1))
            cases.append(("U+", 2 ** m + r, amin_U, math.ceil(ln2 / math.log(1 + r * y))))
        cases.append(("U-", 2 ** m - r, amin_U, math.ceil(ln2 / (-math.log(1 - (r + 1) * y)))))
        for name, q, f, form in cases:
            a = f(q, 10 ** 7)[0]; n += 1
            if a != form: bad += 1; print("DIFFERENT", name, "m", m, "r", r, "q", q, "exact", a, "formula", form)
        r += 2
print("cases checked:", n, "; differences:", bad)
