"""
For each odd q with a deep (10000-convergent) exact record in
TwoPrimesCollatzII.tex, compare the generic explicit bound of Theorem
thm:lmn (after Laurent-Mignotte-Nesterenko, M(q,L,A) formula) against
the exact record's own delta_+(A), at the exact A of that record's
own delta_+ champion index -- extending the single-q (q=3) comparison
of Remark rem:weak to all seven multipliers now that comparable deep
ranges exist for each.

ln|delta| >= -24.34*M(q,L,A)^2*ln2*lnq,  M(q,L,A) = max(ln(L/lnq+A/ln2)+0.14, 21)

L, A are read off EXACTLY from the convergent itself (no need to
recompute ceil(A log_2 q): the convergent's own numerator IS L).
"""
from decimal import Decimal, getcontext
import math, time, sys
sys.set_int_max_str_digits(20000)

NDIG = 12000
t0 = time.time()
getcontext().prec = NDIG + 60

def cf_convergents(q_val, nterms):
    ln2 = Decimal(2).ln()
    lnq = Decimal(q_val).ln()
    alpha = lnq / ln2
    num = int(alpha * Decimal(10) ** NDIG)
    den = 10 ** NDIG
    x_n, x_d = num, den
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0
    conv = []
    while len(conv) < nterms + 5:
        c = x_n // x_d
        p = c * p_prev1 + p_prev2
        qd = c * q_prev1 + q_prev2
        p_prev2, p_prev1 = p_prev1, p
        q_prev2, q_prev1 = q_prev1, qd
        conv.append((p, qd))
        x_n, x_d = x_d, x_n - c * x_d
        if x_d == 0:
            break
    return conv

def ln_bigint(n):
    if n < (1 << 900):
        return math.log(n)
    e = n.bit_length() - 900
    return math.log(n >> e) + e * math.log(2.0)

# (q, delta_+ champion index of its OWN deepest record, as already archived)
TARGETS = [
    (3, 4311),       # Proposition prop:longer
    (5, 2239),        # Proposition prop:q5long
    (11, 7677),       # Proposition prop:q11long
    (13, 8769),       # Proposition prop:q13long
    (19, 8519),       # Proposition prop:q19long
    (181, 6133),      # Proposition prop:q181long
    (1093, 1023),     # Proposition prop:q1093 (unchanged, still the champion at depth 10000)
]

ln2f = math.log(2.0)
for q_val, k in TARGETS:
    conv = cf_convergents(q_val, k + 5)
    L, A = conv[k]
    lnq_f = math.log(q_val)
    lnL = ln_bigint(L)
    lnA = ln_bigint(A)
    # L/lnq + A/ln2, in log-space: ln(L/lnq) = lnL - ln(lnq); same scale as lnA - ln(ln2)
    # Since L/lnq and A/ln2 are both ~ same huge order, and lnq, ln2 are O(1),
    # ln(L/lnq + A/ln2) = ln(A/ln2) + ln(1 + (L/lnq)/(A/ln2))  (A/ln2 is the larger or comparable term)
    term_A = lnA - math.log(ln2f)
    term_L = lnL - math.log(lnq_f)
    # ln(exp(term_L)+exp(term_A)) via log-sum-exp
    mx = max(term_L, term_A)
    ln_sum = mx + math.log(math.exp(term_L - mx) + math.exp(term_A - mx))
    M = max(ln_sum + 0.14, 21.0)
    g = 24.34 * M * M * ln2f * lnq_f
    # exact record's own ln(delta_+(A)) = ln(c_+(A)) - ln(A), where c_+(A) = A*delta_+(A)
    # Need c_+(A) itself: recompute exactly at this one index (cheap, one evaluation)
    ln2 = Decimal(2).ln()
    lnq_dec = Decimal(q_val).ln()
    cplus = Decimal(A) * abs(Decimal(L) * ln2 - Decimal(A) * lnq_dec)
    ln_cplus = float(cplus.ln())
    ln_delta_exact = ln_cplus - lnA
    ln_delta_generic = -g
    factor = ln_delta_exact / ln_delta_generic if ln_delta_generic != 0 else float('nan')
    print(f"q={q_val:5d}  k={k:5d}  A digits={len(str(A)):5d}  "
          f"ln(delta_exact)={ln_delta_exact:12.2f}  ln(delta_generic)=-g={ln_delta_generic:14.2f}  "
          f"weaker by factor {1/factor:.1f}x  M={M:.3f}  g={g:.4e}")

print("total time", round(time.time() - t0, 1))
