"""Complete list of the cycles of n -> (q n + 1)/2^v(q n + 1) on the positive odd integers
with at most A0 odd elements, for odd q >= 3.

Bound: a cycle with A odd elements n_1..n_A (least m) and L halvings has
2^L = prod (q + 1/n_i), so 0 < delta = L ln2 - A ln q = sum ln(1 + 1/(q n_i)) < A/(q m).
With delta >= delta_+(A) = ceil(A log2 q) ln2 - A ln q this gives m < A/(q delta_+(A)).
So every cycle with A <= A0 has least element m < B(A0) = max_{A<=A0} A/(q delta_+(A)).
Enumeration: for every odd m < B, follow the odd-state orbit for at most A0 odd steps,
stopping as soon as a value < m appears (then m is not the least element of a cycle);
a return to m is a cycle with least element m.
Arithmetic: delta_+(A) from Decimal logarithms at 60 digits, lowered by 1e-50 (a lower
bound for delta_+, hence an upper bound for B); orbits in exact integers.
Usage: python -I qx1_enumerate.py q A0
"""
import sys
from decimal import Decimal, getcontext
getcontext().prec = 60
q, A0 = int(sys.argv[1]), int(sys.argv[2])
ln2, lnq = Decimal(2).ln(), Decimal(q).ln()
alpha = lnq / ln2
eps = Decimal("1e-50")
best = None
B = Decimal(0)
for A in range(1, A0 + 1):
    L = int((A * alpha).to_integral_value(rounding="ROUND_CEILING"))
    d = L * ln2 - A * lnq - eps
    assert d > 0
    b = A / (q * d)
    if b > B:
        B, best = b, (A, L, d)
Bint = int(B) + 1
print("q =", q, " A0 =", A0, " max bound B =", B, "at (A,L) =", best[:2], " delta_+ =", best[2])
cycles = []
for m in range(1, Bint, 2):
    n, steps, L = m, 0, 0
    while steps < A0:
        t = q * n + 1
        v = (t & -t).bit_length() - 1
        n = t >> v
        steps += 1
        L += v
        if n == m:
            cyc = [m]
            x = m
            for _ in range(steps - 1):
                t = q * x + 1
                x = t >> ((t & -t).bit_length() - 1)
                cyc.append(x)
            cycles.append((m, steps, L, cyc))
            break
        if n < m:
            break
print("odd m checked:", (Bint + 1) // 2)
for m, A, L, cyc in cycles:
    print("cycle: least", m, " A =", A, " L =", L, " 2^L - q^A =", 2**L - q**A, " elements", cyc if len(cyc) <= 12 else (cyc[:12], "..."))
print("number of cycles with A <=", A0, ":", len(cycles))
