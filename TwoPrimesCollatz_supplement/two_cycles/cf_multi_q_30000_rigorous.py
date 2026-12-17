"""
Following the q=3 discovery (Proposition prop:longer30000), a survey
(cf_allq_30000_survey.py) found that FOUR of the other six multipliers
(q=11,13,19,1093) also have a partial quotient in the range 10000-29999
exceeding anything in their own first 10000 terms:
  q=11:  a_28476 = 179400  (old max in first 10000: 86143)
  q=13:  a_25717 =  57672  (old max in first 10000:  5147)
  q=19:  a_17371 = 110369  (old max in first 10000: 64343)
  q=1093: a_19534 = 23649  (old max in first 10000: 14860)
(q=5 and q=181 did NOT show this pattern and are not re-checked here.)

For each of these four, this checks rigorously whether the deeper
search (to 30000 convergents) produces a genuine new record beating
each multiplier's own already-published 10000-convergent deep record
(prop:q11long, prop:q13long, prop:q19long, prop:q1093long), using the
same self-validating certificate method as those propositions and as
Proposition prop:longer30000 for q=3.
"""
from decimal import Decimal, getcontext
import math, time, sys
sys.set_int_max_str_digits(50000)

NDIG = 31000
NTERMS = 30000

# Existing 10000-convergent deep records, for comparison (from the
# already-published, already-reviewed Propositions).
OLD_RECORDS = {
    11: (4.46318358973699228713190e-5, 8.04641539796682140663030e-6),
    13: (3.82005918787182881195452738244e-4, 1.3464013192358833697e-4),
    19: (1.5636657311012824e-5, 1.0772441276598039e-5),
    1093: (3.1213422532607660194e-4, 4.663913971081454760591319e-5),
}

def ln_bigint(n):
    if n < (1 << 900):
        return math.log(n)
    e = n.bit_length() - 900
    return math.log(n >> e) + e * math.log(2.0)

ln2f = math.log(2.0)
ln_ln2f = math.log(ln2f)

def check(q_val):
    t0 = time.time()
    getcontext().prec = NDIG + 60
    ln2 = Decimal(2).ln()
    lnq = Decimal(q_val).ln()
    alpha = lnq / ln2
    num = int(alpha * Decimal(10) ** NDIG)
    den = 10 ** NDIG
    x_n, x_d = num, den
    p_prev2, p_prev1 = 0, 1
    q_prev2, q_prev1 = 1, 0
    conv = []
    while len(conv) < NTERMS + 5:
        c = x_n // x_d
        p = c * p_prev1 + p_prev2
        qd = c * q_prev1 + q_prev2
        p_prev2, p_prev1 = p_prev1, p
        q_prev2, q_prev1 = q_prev1, qd
        conv.append((p, qd))
        x_n, x_d = x_d, x_n - c * x_d
        if x_d == 0:
            break
    n_checked = min(NTERMS, len(conv) - 1)
    lb = {0: [], 1: []}
    for k in range(0, n_checked):
        L, A = conv[k]
        if A < 1:
            continue
        Anext = conv[k + 1][1]
        ln_lb = ln_ln2f - ln_bigint(A + Anext) + ln_bigint(A)
        lb[k % 2].append((ln_lb, k))
    TOP = 20
    best = {}
    for par in (0, 1):
        lb[par].sort()
        top = lb[par][:TOP]
        best_val, best_k = None, None
        for _, k in top:
            L, A = conv[k]
            v = Decimal(A) * abs(Decimal(L) * ln2 - Decimal(A) * lnq)
            if best_val is None or v < best_val:
                best_val, best_k = v, k
        best[par] = (best_val, best_k)
        cert_ln_lb = lb[par][TOP][0] if len(lb[par]) > TOP else None
        ratio = math.exp(cert_ln_lb - float(best_val.ln())) if cert_ln_lb is not None else None
        print(f"q={q_val} parity {par}: best at k={best_k}, certificate ratio={ratio}")
    old_cplus, old_cminus = OLD_RECORDS[q_val]
    for par in (0, 1):
        v, k = best[par]
        p, qd = conv[k]
        label = "delta_-" if par == 0 else "delta_+"
        old = old_cminus if par == 0 else old_cplus
        improved = v < Decimal(str(old))
        print(f"q={q_val} {label} RIGOROUS min over k<={n_checked}: at index {k}, "
              f"value {str(+v)[:30]}, A digits {len(str(qd))} -- "
              f"{'NEW RECORD' if improved else 'does not improve'} (old={old})")
    print(f"q={q_val} total time {round(time.time()-t0,1)}s")
    print()

for q_val in (11, 13, 19, 1093):
    check(q_val)
