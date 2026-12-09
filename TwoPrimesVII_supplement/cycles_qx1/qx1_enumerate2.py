"""Complete list of the cycles of T_q(n) = (q n + 1)/2^v(q n + 1) on the positive odd integers
with at most A0 odd elements, for odd q >= 3 (second version, with pruning by the step).

By Proposition prop:qxbound of TwoPrimesVII, a cycle with A odd elements has least element
m < b(A) = A/(q delta_+(A)), delta_+(A) = ceil(A log2 q) ln2 - A ln q.
Let S(j) = max_{j <= A <= A0} b(A) (suffix maximum). Follow each odd m < S(1) by T_q; after j steps
the cycle through m, if any, has A >= j+1 odd elements, so it needs m < S(j+1); stop as soon as
m >= S(j+1), or the orbit falls below m, or returns to m (a cycle with least element m; it is
kept only if m < b(A) for its A, which always holds for a true cycle by the proposition).
b(A) is computed with 60-digit Decimal logarithms and delta_+ lowered by 1e-50 (so b is an upper bound);
S is rounded up to an integer bound. Orbits in exact integers.
Usage: python -I qx1_enumerate2.py q A0
"""
import sys
from decimal import Decimal, getcontext
getcontext().prec = 60
q, A0 = int(sys.argv[1]), int(sys.argv[2])
ln2, lnq = Decimal(2).ln(), Decimal(q).ln()
alpha = lnq / ln2
eps = Decimal("1e-50")
b = [0] * (A0 + 2)
for A in range(1, A0 + 1):
    L = int((A * alpha).to_integral_value(rounding="ROUND_CEILING"))
    d = L * ln2 - A * lnq - eps
    assert d > 0
    b[A] = int(A / (q * d)) + 1          # integer upper bound for b(A)
S = [0] * (A0 + 2)
for A in range(A0, 0, -1):
    S[A] = max(b[A], S[A + 1])
argmax = max(range(1, A0 + 1), key=lambda A: b[A])
print("q =", q, " A0 =", A0, " bound S(1) =", S[1], " at A =", argmax)
cycles, steps_total = [], 0
for m in range(1, S[1], 2):
    n, j = m, 0
    while j < A0 and m < S[j + 1]:
        t = q * n + 1
        n = t >> ((t & -t).bit_length() - 1)
        j += 1
        if n == m:
            cycles.append((m, j))
            break
        if n < m:
            break
    steps_total += j
out = []
for m, A in cycles:
    x, L, cyc = m, 0, []
    for _ in range(A):
        cyc.append(x)
        t = q * x + 1
        v = (t & -t).bit_length() - 1
        L += v
        x = t >> v
    out.append((m, A, L, cyc))
print("odd m checked:", S[1] // 2, " total steps:", steps_total)
for m, A, L, cyc in out:
    print("cycle: least", m, " A =", A, " L =", L, " 2^L - q^A =", 2**L - q**A, " elements", cyc if len(cyc) <= 12 else (cyc[:12], "..."))
print("number of cycles with A <=", A0, ":", len(out))
