"""Complete lists of the cycles of T_q(n) = (q n + 1)/2^v and U_q(n) = (q n - 1)/2^v on the positive odd integers with at most A0
odd elements, for every odd q with qlo <= q <= qhi (both maps in one run).

Bounds (as in TwoPrimesVII, Propositions qxbound and qxminus, with 60-digit decimal logarithms lowered by 1e-50):
  T_q: a cycle with A odd elements and least element m has 0 < delta = L ln2 - A ln q < A/(q m) with L >= ceil(A log2 q),
       so m < A/(q delta_+(A)),  delta_+(A) = ceil(A log2 q) ln2 - A ln q.
  U_q: 0 < |delta| = A ln q - L ln2 <= A/(q m - 1) with L <= floor(A log2 q), so m <= (A/delta_-(A) + 1)/q,
       delta_-(A) = A ln q - floor(A log2 q) ln2.
Every odd m below the ceiling B(A0) = max over A <= A0 is followed for at most A0 odd steps, stopping when the orbit falls below m
(m is then not the least element of a cycle) or when it first returns to m (a cycle with least element m; A = number of steps = its
primitive length). Orbits use exact integers. The fixed point 1 occurs for T_q when q + 1 is a power of 2 and for U_q when q - 1 is.
Output line per q and map: ceiling, number of odd m checked, list of (least element, A, L).
Usage: python -I qall_enumerate.py A0 qlo qhi
"""
import sys
from decimal import Decimal, getcontext
getcontext().prec = 60
A0, qlo, qhi = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
ln2 = Decimal(2).ln()
eps = Decimal("1e-50")

def run(q, sign):
    lnq = Decimal(q).ln()
    al = lnq / ln2
    B = Decimal(0)
    for A in range(1, A0 + 1):
        if sign == 1:
            L = int((A * al).to_integral_value(rounding="ROUND_CEILING"))
            d = L * ln2 - A * lnq - eps
            b = A / (q * d)
        else:
            L = int((A * al).to_integral_value(rounding="ROUND_FLOOR"))
            d = A * lnq - L * ln2 - eps
            b = (A / d + 1) / q
        assert d > 0
        if b > B:
            B = b
    top = int(B) + 1
    found = []
    for m in range(1, top + 1, 2):
        n = m
        for j in range(1, A0 + 1):
            t = q * n + sign
            n = t >> ((t & -t).bit_length() - 1)
            if n == m:
                found.append((m, j)); break
            if n < m:
                break
    res = []
    for m, A in found:
        x, L = m, 0
        for _ in range(A):
            t = q * x + sign
            v = (t & -t).bit_length() - 1
            L += v; x = t >> v
        res.append((m, A, L))
    return top, (top + 1) // 2, res

for q in range(qlo, qhi + 1):
    if q % 2 == 0:
        continue
    for sign, name in ((1, "T"), (-1, "U")):
        top, cnt, res = run(q, sign)
        print(f"q={q} {name}: ceiling {top}, odd m checked {cnt}, cycles (least, A, L) {res}")
