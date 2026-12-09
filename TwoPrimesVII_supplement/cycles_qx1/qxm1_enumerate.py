"""Complete list of the cycles of U_q(n) = (q n - 1)/2^v(q n - 1) on the positive odd integers with at most
A0 odd elements, q odd >= 3 (the maps whose cycles lie below log2 q).

A cycle n_1..n_A (least m), L halvings: 2^L = prod (q - 1/n_i), so 0 < |delta| = A ln q - L ln2
= sum -ln(1 - 1/(q n_i)) <= sum 1/(q n_i - 1) <= A/(q m - 1)   (-ln(1-x) <= x/(1-x)).
L < A log2 q, so |delta| >= delta_-(A) = A ln q - floor(A log2 q) ln2, and q m - 1 <= A/delta_-(A),
i.e. m <= (A/delta_-(A) + 1)/q =: b(A). Every odd m <= max_{A<=A0} b(A) is followed for at most A0 steps,
stopping below m or on return. delta_- from 60-digit Decimal logarithms lowered by 1e-50.
The fixed point needs q n - 1 = 2^v n, i.e. n = 1 when q - 1 is a power of 2.
Usage: python -I qxm1_enumerate.py q A0
"""
import sys
from decimal import Decimal, getcontext
getcontext().prec = 60
q, A0 = int(sys.argv[1]), int(sys.argv[2])
ln2, lnq = Decimal(2).ln(), Decimal(q).ln()
alpha = lnq / ln2
eps = Decimal("1e-50")
B, best = Decimal(0), None
for A in range(1, A0 + 1):
    L = int((A * alpha).to_integral_value(rounding="ROUND_FLOOR"))
    d = A * lnq - L * ln2 - eps
    assert d > 0
    b = (A / d + 1) / q
    if b > B:
        B, best = b, A
Bint = int(B)          # all odd m <= floor(B)
print("q =", q, " A0 =", A0, " bound floor(B) =", Bint, " least A at max =", best)
cycles = []
for m in range(1, Bint + 1, 2):
    n, j = m, 0
    while j < A0:
        t = q * n - 1
        if t == 0:
            break
        n = t >> ((t & -t).bit_length() - 1)
        j += 1
        if n == m:
            cycles.append((m, j)); break
        if n < m:
            break
for m, A in cycles:
    x, L, cyc = m, 0, []
    for _ in range(A):
        cyc.append(x)
        t = q * x - 1
        v = (t & -t).bit_length() - 1
        L += v
        x = t >> v
    print("cycle: least", m, " A =", A, " L =", L, " q^A - 2^L =", q**A - 2**L, " elements", cyc if len(cyc) <= 12 else (cyc[:12], "..."))
print("number of cycles with A <=", A0, ":", len(cycles))
