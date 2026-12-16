"""
Extends the exact continued-fraction method (log_2(3,5,11,13,19)) to
log_2(181), completing Table tab:gq, for TwoPrimesCollatzII.tex: the exact
minima c_+(A), c_-(A) of A*|L ln2 - A ln181| over the first 2010
convergents, giving a first exact quadratic cycle bound for T_181, U_181
(q=181, the special multiplier for which T_181 is cited in Question 1, and
the last multiplier of Table tab:gq). Same scale (NDIG=2500, 2010 terms).
"""
from decimal import Decimal, getcontext
import time
t0 = time.time()
getcontext().prec = 2500
ln2 = Decimal(2).ln()
ln181 = Decimal(181).ln()
alpha = ln181 / ln2
num = int(alpha * Decimal(10) ** 2450)
den = 10 ** 2450
a = []
x_n, x_d = num, den
p_prev, q_prev, p, q = 0, 1, 1, 0
conv = []
while len(a) < 2010:
    c = x_n // x_d
    a.append(c)
    p_prev, p = p, c * p + p_prev
    q_prev, q = q, c * q + q_prev
    conv.append((p, q))
    x_n, x_d = x_d, x_n - c * x_d
    if x_d == 0:
        break
print('partial quotients', len(a), 'first 24:', a[:24], 'time', round(time.time() - t0, 1))

def val_hp(k):
    p, q = conv[k]
    return Decimal(q) * abs(Decimal(p) * ln2 - Decimal(q) * ln181)

vals = {}
for k in range(0, 2001):
    vals[k] = val_hp(k)
print('evaluation done, time', round(time.time() - t0, 1))

best = {0: (None, -1), 1: (None, -1)}
for k in range(0, 2001):
    par = k % 2
    v = vals[k]
    if best[par][0] is None or v < best[par][0]:
        best[par] = (v, k)

for par in (0, 1):
    v, k = best[par]
    p, q = conv[k]
    label = 'delta_-' if par == 0 else 'delta_+'
    print(f'{label} min over k<=2000: at index {k}, value {str(+v)[:30]}, A digits {len(str(q))}')
print('total time', round(time.time() - t0, 1))
