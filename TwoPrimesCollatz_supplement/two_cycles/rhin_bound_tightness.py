"""
Tightness check for Theorem thm:rhin (TwoPrimesCollatzII.tex) over every
convergent of log_2(3) up to index 10000 (the range of Proposition
prop:longer). Resource-bounded version: the continued-fraction terms are
obtained once via a single high-precision Decimal division (same method as
cf_log3_log2_extended.py), then everything else is pure-integer arithmetic
plus a bit-length-based ln() for huge integers -- no per-step Decimal calls,
so it runs in seconds rather than minutes.

Method for the delta bound (standard continued-fraction fact): if alpha has
convergents p_k/q_k, and p_{k+1}/q_{k+1} is the next convergent, then
    1/(q_k+q_{k+1}) < |q_k*alpha - p_k| < 1/q_{k+1}.
With alpha = log_2(3) = ln3/ln2, p_k = L, q_k = A, this gives an EXACT,
provable two-sided bound on delta(A) = ln2*|q_k*alpha - p_k| = |L ln2 - A ln3|
using only the integers q_k, q_{k+1} -- no cancellation, no extra precision
needed for this step. We use the exact LOWER bound (ln2/(q_k+q_{k+1})) to
check the Theorem conservatively: if even this guaranteed lower bound clears
the claimed Rhin bound, the Theorem certainly holds there.
"""
from decimal import Decimal, getcontext
import math, time, sys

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
conv = []  # (p=L, q=A)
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
    """ln(n) for a positive python int of any size, via bit-length shifting."""
    if n < (1 << 900):
        return math.log(n)
    e = n.bit_length() - 900
    return math.log(n >> e) + e * math.log(2.0)

ln2f = math.log(2.0)
ln_ln2f = math.log(ln2f)  # delta_lower = ln2/(A+Anext), so ln(delta_lower) = ln(ln2) - ln(A+Anext)
K = 13.3
C0 = 0.46057

worst_plus = (None, None)   # (ln-ratio, A) smallest ln(delta_lower) - ln(rhin_bound)
worst_minus = (None, None)
count_plus = count_minus = 0
n_checked = min(NTERMS, len(conv) - 1)

for k in range(0, n_checked):  # need q_{k+1}, so stop one short; k=0 included for full coverage
    L, A = conv[k]
    if A < 1:
        continue
    Lnext, Anext = conv[k + 1]
    # exact lower bound: delta(A) > ln2 / (A + Anext)
    ln_delta_lower = ln_ln2f - ln_bigint(A + Anext)
    ln_rhin_bound = -K * (C0 + ln_bigint(A))
    margin = ln_delta_lower - ln_rhin_bound   # want > 0 (log of the ratio, lower-bounded)
    # parity by k: convergents alternate sides of alpha=log_2(3); odd k has
    # p_k/q_k > alpha, i.e. L ln2 > A ln3, which is the delta_+ case (L the
    # ceiling); even k is the delta_- case (L the floor). See the article's
    # definition of delta_+(A), delta_-(A) (L=ceil resp. floor of A log_2 3).
    if k % 2 == 1:
        count_plus += 1
        if worst_plus[0] is None or margin < worst_plus[0]:
            worst_plus = (margin, A)
    else:
        count_minus += 1
        if worst_minus[0] is None or margin < worst_minus[0]:
            worst_minus = (margin, A)

print(f"convergents checked: + {count_plus}, - {count_minus}, time {round(time.time()-t0,1)}s")
for label, w in (("+", worst_plus), ("-", worst_minus)):
    margin, A = w
    print(f"parity {label}: smallest ln(delta_lower)-ln(rhin_bound) = {margin:.3f}  "
          f"(A has {len(str(A))} digits);  theorem holds here iff this is > 0")
print("Theorem thm:rhin holds throughout iff BOTH margins above are > 0.")
