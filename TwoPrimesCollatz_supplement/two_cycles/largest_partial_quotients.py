"""
Finds the largest partial quotients among the first 10000 terms of the
continued fraction of log_2(3) (same computation as cf_log3_log2_extended.py
and rhin_bound_tightness.py's one-time high-precision step), for Remark
rem:largepq of TwoPrimesCollatzII.tex (relevant to Open Questions item 5:
whether the partial quotients of log_2(3) are bounded).
"""
from decimal import Decimal, getcontext
import time

NDIG = 12000
NTERMS = 10000
t0 = time.time()
getcontext().prec = NDIG + 60
ln2 = Decimal(2).ln()
ln3 = Decimal(3).ln()
alpha = ln3 / ln2
num = int(alpha * Decimal(10) ** NDIG)
den = 10 ** NDIG

a_terms = []
x_n, x_d = num, den
while len(a_terms) < NTERMS + 5:
    c = x_n // x_d
    a_terms.append(c)
    x_n, x_d = x_d, x_n - c * x_d
    if x_d == 0:
        break

terms = a_terms[:NTERMS]
print("terms computed:", len(terms), " time", round(time.time() - t0, 1))

idxs = sorted(range(len(terms)), key=lambda i: -terms[i])[:6]
print("six largest partial quotients (index, value):")
for i in idxs:
    print(f"  a_{i} = {terms[i]}")

for thresh in (100, 1000, 10000):
    c = sum(1 for t in terms if t > thresh)
    print(f"terms > {thresh}: {c}")
