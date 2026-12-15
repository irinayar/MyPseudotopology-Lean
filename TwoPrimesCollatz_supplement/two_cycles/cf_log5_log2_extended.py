"""
Extends cf_log5_log2.py (2010 terms) to 10000 terms, matching the depth
already reached for log_2(3) (cf_log3_log2_extended.py / Proposition
prop:longer), for TwoPrimesCollatzII.tex's Proposition prop:q5 (q=5).

Resource-bounded method (learned earlier the same day, from a timed-out
attempt to evaluate all 10000 convergents in full Decimal precision): one
high-precision Decimal division gives alpha=log_2(5) as an integer fraction,
then pure-integer continued-fraction extraction gives all convergents fast;
finding the true minimum of A*|L ln2-A ln5| at full precision is only done
for a short list of candidates, ranked first by a cheap bit-length-based
upper-bound proxy on ln(A*delta(A)) (via 1/(q_k+q_{k+1}) < |q_k*alpha-p_k| <
1/q_{k+1}), expanded generously (top 40 per parity) for safety.
"""
from decimal import Decimal, getcontext
import math, time, sys

NDIG = 12000
NTERMS = 10000
t0 = time.time()
getcontext().prec = NDIG + 60
ln2 = Decimal(2).ln()
ln5 = Decimal(5).ln()
alpha = ln5 / ln2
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
sys.stdout.flush()

def ln_bigint(n):
    if n < (1 << 900):
        return math.log(n)
    e = n.bit_length() - 900
    return math.log(n >> e) + e * math.log(2.0)

ln2f = math.log(2.0)
n_checked = min(NTERMS, len(conv) - 1)

cands = {0: [], 1: []}
for k in range(0, n_checked):
    L, A = conv[k]
    if A < 1:
        continue
    Anext = conv[k + 1][1]
    proxy = math.log(A) + math.log(ln2f) - ln_bigint(Anext)
    cands[k % 2].append((proxy, k))
print("ranking time", round(time.time() - t0, 1))
sys.stdout.flush()

TOP = 40
best = {}
for par in (0, 1):
    cands[par].sort()
    top = cands[par][:TOP]
    best_val, best_k = None, None
    for _, k in top:
        L, A = conv[k]
        v = Decimal(A) * abs(Decimal(L) * ln2 - Decimal(A) * ln5)
        if best_val is None or v < best_val:
            best_val, best_k = v, k
    best[par] = (best_val, best_k)
    print(f"checked top {TOP} candidates for parity {par}, time {round(time.time()-t0,1)}")
    sys.stdout.flush()

for par in (0, 1):
    v, k = best[par]
    p, q = conv[k]
    label = "delta_-" if par == 0 else "delta_+"
    print(f"{label} min over k<={n_checked}: at index {k}, value {str(+v)[:30]}, "
          f"A digits {len(str(q))}")
print("total time", round(time.time() - t0, 1))
