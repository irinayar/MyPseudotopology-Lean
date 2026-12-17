"""
Completes today's deepening campaign: q=5 and q=181 are the only two
of the seven multipliers not checked with the full rigorous certificate
method at 30000 convergents (their partial-quotient survey showed
nothing exceeding the first-10000-terms largest, unlike q=3,11,13,19,
1093, but that survey alone does not rigorously rule out a smaller
delta value arising some other way). This runs the same
self-validating certificate check used for all five of those, for
completeness, so every multiplier in this article has been checked to
the same depth with the same method.
"""
from decimal import Decimal, getcontext
import math, time, sys
sys.set_int_max_str_digits(50000)

NDIG = 31000
NTERMS = 30000

# Old (10000-convergent) champion INDICES, from the already-archived
# Propositions prop:q5long (k=2239 delta_+, k=2834 delta_-) and
# prop:q181long (k=6133 delta_+, k=6458 delta_-). The exact old value at
# each index is recomputed directly below, rather than hardcoded, to
# avoid any risk of a transcription error in a stale constant.
OLD_INDEX = {
    5: (2239, 2834),      # (delta_+ index, delta_- index)
    181: (6133, 6458),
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
    old_plus_idx, old_minus_idx = OLD_INDEX[q_val]
    for par in (0, 1):
        v, k = best[par]
        p, qd = conv[k]
        label = "delta_-" if par == 0 else "delta_+"
        old_idx = old_minus_idx if par == 0 else old_plus_idx
        Lold, Aold = conv[old_idx]
        old_v = Decimal(Aold) * abs(Decimal(Lold) * ln2 - Decimal(Aold) * lnq)
        improved = v < old_v
        print(f"q={q_val} {label} RIGOROUS min over k<={n_checked}: at index {k}, "
              f"value {str(+v)[:30]}, A digits {len(str(qd))} -- "
              f"{'SAME INDEX as old, unchanged' if k == old_idx else ('NEW RECORD' if improved else 'does not improve, old smaller??')} "
              f"(old index {old_idx}, old value {str(+old_v)[:30]})")
    print(f"q={q_val} total time {round(time.time()-t0,1)}s")
    print()

for q_val in (5, 181):
    check(q_val)
