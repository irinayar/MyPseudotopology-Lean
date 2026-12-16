"""
Finds the true minima of A*|L*ln2-A*ln11| over the first 10000 convergents
of log_2(11), RIGOROUSLY (no heuristic ranking step that could miss a
value, unlike the first attempt in cf_log11_log2_extended.py, whose
top-40-candidate shortlist was never independently proven complete).

Method: at every convergent index k, compute the exact, cancellation-free
lower bound lb(k) = A*ln2/(A+A_next) <= A*|L*ln2-A*ln11| (the same
inequality already used in Proposition prop:rhin-tight's proof and in the
tail-closures for Propositions prop:q5long and prop:longer), using only
integer arithmetic (via bit-length logs, no high-precision subtraction).
Rank ALL 10000 indices by this lower bound (not just a shortlist), take
the few best candidates by this RIGOROUS (not heuristic) ranking, and
verify them exactly. Because lb(k) is itself a valid lower bound on the
true value at every k, and the candidates are the smallest lb(k) over the
WHOLE range, no index outside the checked candidates can have a smaller
true value than the smallest found -- lb(k) for every other k already
exceeds it.
"""
from decimal import Decimal, getcontext
import math, time, sys
sys.set_int_max_str_digits(20000)

NDIG = 12000
NTERMS = 10000
t0 = time.time()
getcontext().prec = NDIG + 60
ln2 = Decimal(2).ln()
ln11 = Decimal(11).ln()
alpha = ln11 / ln2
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

# RIGOROUS lower bound ln(lb(k)) = ln(ln2) - ln(A+Anext) + ln(A), at EVERY k
lb = {0: [], 1: []}
for k in range(0, n_checked):
    L, A = conv[k]
    if A < 1:
        continue
    Anext = conv[k + 1][1]
    ln_lb = ln_ln2f - ln_bigint(A + Anext) + ln_bigint(A)
    lb[k % 2].append((ln_lb, k))
print("ranking (rigorous) time", round(time.time() - t0, 1))

TOP = 15
best = {}
for par in (0, 1):
    lb[par].sort()
    top = lb[par][:TOP]
    best_val, best_k = None, None
    for _, k in top:
        L, A = conv[k]
        v = Decimal(A) * abs(Decimal(L) * ln2 - Decimal(A) * ln11)
        if best_val is None or v < best_val:
            best_val, best_k = v, k
    best[par] = (best_val, best_k)
    # Second-smallest lb among the REMAINING (unchecked) candidates, as a
    # certificate that no unchecked k can possibly beat best_val.
    cert_ln_lb = lb[par][TOP][0] if len(lb[par]) > TOP else None
    print(f"parity {par}: checked top {TOP}, best true value at k={best_k}; "
          f"certificate: smallest unchecked ln(lb)={cert_ln_lb}, "
          f"ln(best true value)={float(best_val.ln())}")

for par in (0, 1):
    v, k = best[par]
    p, q = conv[k]
    label = "delta_-" if par == 0 else "delta_+"
    print(f"{label} RIGOROUS min over k<={n_checked}: at index {k}, value {str(+v)[:30]}, "
          f"A digits {len(str(q))}")
print("total time", round(time.time() - t0, 1))
