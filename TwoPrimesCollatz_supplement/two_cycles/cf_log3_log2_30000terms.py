"""
Extends the partial-quotient survey of log_2(3) (Remark rem:largepq, which
covered the first 10000 terms) to 30000 terms, directly relevant to
Question 5's own wording: are the partial quotients of log_2(3) bounded?

Uses 31000 decimal digits of precision (Lochs' theorem gives about 0.97
CF terms per decimal digit for almost all numbers; the referee's own
scaling experiment for Proposition prop:longer found 12000 digits carries
roughly 20-24% further than 10000 terms, consistent with this ratio;
31000 digits should comfortably cover 30000 terms with margin to spare).

Reports: the five largest partial quotients found among terms 10000-29999
(the NEW range beyond what Remark rem:largepq already covered), how many
exceed 100 and 1000 in that new range, and whether any exceeds the
previous record (a_4312=8228) -- a direct, honest answer either way to
"is there anything bigger further out", not a proof of boundedness or
unboundedness either way.
"""
from decimal import Decimal, getcontext
import time, sys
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
while len(a_terms) < NTERMS + 5:
    c = x_n // x_d
    a_terms.append(c)
    x_n, x_d = x_d, x_n - c * x_d
    if x_d == 0:
        break
print("partial quotients computed:", len(a_terms), " time", round(time.time() - t0, 1))

# Already known (Remark rem:largepq): largest among first 10000 terms is
# a_4312 = 8228. Survey the NEW range, terms 10000 to 29999.
new_range = a_terms[10000:30000]
ranked = sorted(range(len(new_range)), key=lambda i: -new_range[i])
print("five largest partial quotients in the NEW range (indices 10000-29999):")
for i in ranked[:5]:
    print(f"  a_{10000+i} = {new_range[i]}")

over100 = sum(1 for v in new_range if v > 100)
over1000 = sum(1 for v in new_range if v > 1000)
print(f"in the new range: {over100} of {len(new_range)} exceed 100, {over1000} exceed 1000")

prev_record = 8228
biggest_new = max(new_range)
print(f"previous record (first 10000 terms): a_4312 = {prev_record}")
print(f"largest in new range: {biggest_new} ({'EXCEEDS' if biggest_new > prev_record else 'does not exceed'} the previous record)")
print(f"largest over all 30000 terms: {max(a_terms[:30000])}")

print("total time", round(time.time() - t0, 1))
