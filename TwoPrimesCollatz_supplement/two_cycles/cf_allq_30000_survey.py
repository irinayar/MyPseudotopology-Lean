"""
Following today's discovery for q=3 (a partial quotient of 59599 at index
21150, beyond the already-computed 10000 terms, giving a genuinely better
exact record, Proposition prop:longer30000), this surveys the continued
fractions of the other six multipliers (q=5,11,13,19,181,1093) to 30000
terms too, to see whether any of them has a similarly dramatic jump
beyond what each one's own 10000-term deep record (Propositions
prop:q5long, prop:q11long, etc.) already covers.

Only partial quotients are computed here (cheap); full convergent
reconstruction and the rigorous certificate check are deferred to a
follow-up script, only for whichever multiplier (if any) shows a
partial quotient clearly exceeding its own already-known record-area
largest value.
"""
from decimal import Decimal, getcontext
import time, sys
sys.set_int_max_str_digits(50000)

NDIG = 31000
NTERMS = 30000

def survey(q_val):
    t0 = time.time()
    getcontext().prec = NDIG + 60
    ln2 = Decimal(2).ln()
    lnq = Decimal(q_val).ln()
    alpha = lnq / ln2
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
    elapsed = round(time.time() - t0, 1)
    old_range = a_terms[0:10000]
    new_range = a_terms[10000:30000]
    old_largest = max(old_range) if old_range else 0
    ranked = sorted(range(len(new_range)), key=lambda i: -new_range[i])
    top5 = [(10000 + i, new_range[i]) for i in ranked[:5]]
    biggest_new = max(new_range) if new_range else 0
    print(f"q={q_val}: computed {len(a_terms)} terms in {elapsed}s; "
          f"largest in first 10000: {old_largest}; "
          f"largest in new range (10000-29999): {biggest_new} "
          f"({'EXCEEDS' if biggest_new > old_largest else 'does not exceed'} "
          f"the first-10000 largest); top5 new: {top5}")
    return biggest_new, old_largest, top5

TARGETS = [5, 11, 13, 19, 181, 1093]

for q_val in TARGETS:
    survey(q_val)
    print()
