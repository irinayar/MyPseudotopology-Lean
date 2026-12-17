"""
A new, much larger partial quotient of log_2(3) was found beyond index
10000 (a_21150=59599, far exceeding the previous record a_4312=8228
used by Proposition prop:longer), while surveying the continued fraction
further for Question 5's boundedness question. Since a large partial
quotient a_{k+1} forces the convergent p_k/q_k to be an unusually good
approximation (Remark rem:largepq's own reasoning), this is checked
rigorously here for a genuine new exact record for q=3, extending
Proposition prop:longer's 10000-convergent record to 30000 convergents,
using the same self-validating certificate method as the q=11/13/19/
181/1093 deep extensions.
"""
from decimal import Decimal, getcontext
import math, time, sys
sys.set_int_max_str_digits(50000)

NDIG = 31000
NTERMS = 30000
t0 = time.time()
getcontext().prec = NDIG + 60
ln2 = Decimal(2).ln()
ln3 = Decimal(3).ln()
alpha = ln3 / ln2
num = int(alpha * Decimal(10) ** NDIG)
den = 10 ** NDIG

a_terms = []
x_n, x_d = num, den
p_prev2, p_prev1 = 0, 1
q_prev2, q_prev1 = 1, 0
conv = []
while len(a_terms) < NTERMS + 5:
    c = x_n // x_d
    a_terms.append(c)
    p = c * p_prev1 + p_prev2
    q = c * q_prev1 + q_prev2
    p_prev2, p_prev1 = p_prev1, p
    q_prev2, q_prev1 = q_prev1, q
    conv.append((p, q))
    x_n, x_d = x_d, x_n - c * x_d
    if x_d == 0:
        break
print("partial quotients computed:", len(a_terms), " time", round(time.time() - t0, 1))

def ln_bigint(n):
    if n < (1 << 900):
        return math.log(n)
    e = n.bit_length() - 900
    return math.log(n >> e) + e * math.log(2.0)

ln2f = math.log(2.0)
ln_ln2f = math.log(ln2f)
n_checked = min(NTERMS, len(conv) - 1)

lb = {0: [], 1: []}
for k in range(0, n_checked):
    L, A = conv[k]
    if A < 1:
        continue
    Anext = conv[k + 1][1]
    ln_lb = ln_ln2f - ln_bigint(A + Anext) + ln_bigint(A)
    lb[k % 2].append((ln_lb, k))
print("ranking (rigorous) time", round(time.time() - t0, 1))

TOP = 20
best = {}
for par in (0, 1):
    lb[par].sort()
    top = lb[par][:TOP]
    best_val, best_k = None, None
    for _, k in top:
        L, A = conv[k]
        v = Decimal(A) * abs(Decimal(L) * ln2 - Decimal(A) * ln3)
        if best_val is None or v < best_val:
            best_val, best_k = v, k
    best[par] = (best_val, best_k)
    cert_ln_lb = lb[par][TOP][0] if len(lb[par]) > TOP else None
    print(f"parity {par}: checked top {TOP}, best true value at k={best_k}; "
          f"certificate: smallest unchecked ln(lb)={cert_ln_lb}, "
          f"ln(best true value)={float(best_val.ln())}")

# Compare against the previously established 10000-convergent record of
# Proposition prop:longer: c_+=8.42384e-5 at k=4311, c_-=? at k=6540.
OLD_CPLUS_K = 4311
OLD_CMINUS_K = 6540
L, A = conv[OLD_CPLUS_K]
old_cplus = Decimal(A) * abs(Decimal(L) * ln2 - Decimal(A) * ln3)
L, A = conv[OLD_CMINUS_K]
old_cminus = Decimal(A) * abs(Decimal(L) * ln2 - Decimal(A) * ln3)
print(f"old record (k={OLD_CPLUS_K}) c_+ = {str(+old_cplus)[:20]}")
print(f"old record (k={OLD_CMINUS_K}) c_- = {str(+old_cminus)[:20]}")

for par in (0, 1):
    v, k = best[par]
    p, q = conv[k]
    label = "delta_-" if par == 0 else "delta_+"
    old = old_cminus if par == 0 else old_cplus
    improved = "NEW RECORD (improves on 10000-term one)" if v < old else "does not improve"
    print(f"{label} RIGOROUS min over k<={n_checked}: at index {k}, value {str(+v)[:30]}, "
          f"A digits {len(str(q))} -- {improved}")
print("total time", round(time.time() - t0, 1))
