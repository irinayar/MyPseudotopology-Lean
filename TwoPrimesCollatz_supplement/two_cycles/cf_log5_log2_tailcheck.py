"""
Closes the gap the referee found in Proposition prop:q5long's proof: the
top-40-candidate ranking (cf_log5_log2_extended.py) agreeing with an
exhaustive check over the first 3000 convergents does not, by itself,
rigorously rule out a smaller value hiding among indices 3000..9999 (where
only the heuristic ranking was used). This script closes that gap directly
and cheaply: for every convergent of log_2(5) with index k from 3000 to
9999, it computes the cancellation-free, exact lower bound
    A*ln2/(A+A_next) <= A*|L*ln2 - A*ln5|
(the same inequality already used in Proposition prop:rhin-tight's proof,
1/(q_k+q_{k+1}) < |q_k*alpha-p_k| < 1/q_{k+1}, multiplied by A*ln2), using
only integer arithmetic for A, A_next and a short-precision ln2 -- no
high-precision subtraction, no cancellation, hence no risk of the kind of
precision loss that would make this check unreliable. If this lower bound
exceeds the claimed record at every such k, no smaller true value can exist
anywhere in 3000..9999, for either parity.
"""
from decimal import Decimal, getcontext
import time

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

getcontext().prec = 60
ln2_short = Decimal(2).ln()

RECORD_PLUS = Decimal("1.62674206842337388198314e-5")
RECORD_MINUS = Decimal("2.8401906230600331522015e-6")

worst_margin_plus = None
worst_margin_minus = None
for k in range(3000, min(NTERMS, len(conv) - 1)):
    L, A = conv[k]
    if A < 1:
        continue
    Anext = conv[k + 1][1]
    lb = Decimal(A) * ln2_short / Decimal(A + Anext)
    if k % 2 == 1:  # delta_+
        margin = lb / RECORD_PLUS
        if worst_margin_plus is None or margin < worst_margin_plus:
            worst_margin_plus = margin
    else:  # delta_-
        margin = lb / RECORD_MINUS
        if worst_margin_minus is None or margin < worst_margin_minus:
            worst_margin_minus = margin

print("tail scan time", round(time.time() - t0, 1))
print(f"delta_+ tail (k=3000..9999): smallest ratio lower_bound/claimed_record = {worst_margin_plus}")
print(f"delta_- tail (k=3000..9999): smallest ratio lower_bound/claimed_record = {worst_margin_minus}")
print("both > 1 means no k in 3000..9999 can beat the claimed record for that parity")
