"""
Closes the residual gap the referee flagged for Proposition prop:longer
(q=3): its rigorous cancellation-free sweep (the same method already used
to close an analogous gap for Proposition prop:q5long, q=5) covered indices
0..6698 of log_2(3)'s continued fraction, not the full 0..9999 Proposition
prop:longer actually claims. This script closes the remaining range,
6699..9999, using the same inequality already used in Proposition
prop:rhin-tight's proof: 1/(q_k+q_{k+1}) < |q_k*alpha-p_k| < 1/q_{k+1}, so
A*ln2/(A+A_next) <= A*|L*ln2-A*ln3| exactly, with no high-precision
cancellation needed.
"""
from decimal import Decimal, getcontext
import math, time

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
RECORD_PLUS = math.log(8.423846182767888e-5)   # ln of the claimed c_+ record
RECORD_MINUS = math.log(2.987161253356107e-4)  # ln of the claimed c_- record

START, END = 6699, 9999
worst_plus = None
worst_minus = None
for k in range(START, min(NTERMS, len(conv) - 1, END + 1)):
    L, A = conv[k]
    if A < 1:
        continue
    Anext = conv[k + 1][1]
    ln_lb = ln_ln2f - ln_bigint(A + Anext) + ln_bigint(A)  # ln(A*ln2/(A+Anext))
    if k % 2 == 1:
        margin = ln_lb - RECORD_PLUS
        if worst_plus is None or margin < worst_plus:
            worst_plus = margin
    else:
        margin = ln_lb - RECORD_MINUS
        if worst_minus is None or margin < worst_minus:
            worst_minus = margin

print(f"tail scan {START}..{END}, time {round(time.time()-t0,1)}s")
print(f"delta_+ tail: smallest ln(lower_bound)-ln(claimed record) = {worst_plus}")
print(f"delta_- tail: smallest ln(lower_bound)-ln(claimed record) = {worst_minus}")
print("both > 0 means no k in this range can beat the claimed record for that parity")
