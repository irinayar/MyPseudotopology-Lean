"""Check of the half-integer proposition: for z = 2^(m+1/2) and odd q, the four configurations (T or U; interval below or above z) give a lower bound
k0 (a least odd integer, defined by the endpoints) for A_min, with equality iff an odd integer lies in the stated range.
  T below  (q+1 < z): x0 = 1/(2 log2(z/q)),  x1 = 1/(2 log2(z/(q+1))); k0 = least odd integer > x0;   exact iff k0 <= x1.
  T above  (q > z):   y0 = 1/(2 log2((q+1)/z)), y1 = 1/(2 log2(q/z)); k0 = least odd integer >= y0;   exact iff k0 < y1.
  U below  (q < z):   u0 = 1/(2 log2(z/(q-1))), u1 = 1/(2 log2(z/q)); k0 = least odd integer >= u0;   exact iff k0 < u1.
  U above  (q-1 > z): v0 = 1/(2 log2(q/z)),  v1 = 1/(2 log2((q-1)/z)); k0 = least odd integer > v0;   exact iff k0 <= v1.
Claim tested (corrected after ChatGPT's audit of 11 Dec 2026): always A_min >= k; for k >= 3, A_min = k iff the stated inequality holds;
for k = 1, A_min = 1 iff q+1 (T) resp. q-1 (U) is a power of 2 (the inequality is then sufficient but not necessary).
Compared with the exact A_min of amin.py (amin_out_Q20001.txt).  Usage: python -I amin_halfint_check.py FILE"""
import re, sys, math
data = {}
for l in open(sys.argv[1]).read().splitlines()[1:]:
    q, aT, LT, aU, LU = map(int, re.match(r"(\d+) \((\d+), (\d+)\) \| \((\d+), (\d+)\)", l).groups()); data[q] = (aT, aU)
def lo_odd_gt(x):
    k = math.floor(x) + 1
    return k if k % 2 == 1 else k + 1
def lo_odd_ge(x):
    k = math.ceil(x)
    return k if k % 2 == 1 else k + 1
def pow2(n):
    return n > 0 and n & (n - 1) == 0
n = viol = k1 = k1bad = k3 = k3bad = k3eq = 0
def test(kind, q, a, k0, crit):
    global n, viol, k1, k1bad, k3, k3bad, k3eq
    n += 1
    if a < k0:
        viol += 1; print("VIOLATION", kind, q, a, k0)
    if k0 == 1:
        k1 += 1
        p = pow2(q + 1) if kind.startswith("T") else pow2(q - 1)
        if (a == 1) != p: k1bad += 1; print("BAD k=1", kind, q, a)
    else:
        k3 += 1
        if crit: k3eq += 1
        if (a == k0) != crit: k3bad += 1; print("BAD k>=3", kind, q, a, k0, crit)
for m in range(0, 40):
    z = 2 ** (m + 0.5); lz = m + 0.5
    for q, (aT, aU) in data.items():
        lq, lq1, lqm = math.log2(q), math.log2(q + 1), math.log2(q - 1)
        if q + 1 < z:
            x0 = 1 / (2 * (lz - lq)); x1 = 1 / (2 * (lz - lq1)); k0 = lo_odd_gt(x0); test("T below", q, aT, k0, k0 <= x1)
        if q > z:
            y0 = 1 / (2 * (lq1 - lz)); y1 = 1 / (2 * (lq - lz)); k0 = lo_odd_ge(y0); test("T above", q, aT, k0, k0 < y1)
        if q < z:
            u0 = 1 / (2 * (lz - lqm)); u1 = 1 / (2 * (lz - lq)); k0 = lo_odd_ge(u0); test("U below", q, aU, k0, k0 < u1)
        if q - 1 > z:
            v0 = 1 / (2 * (lq - lz)); v1 = 1 / (2 * (lqm - lz)); k0 = lo_odd_gt(v0); test("U above", q, aU, k0, k0 <= v1)
print("configurations tested:", n, "; lower bound A_min >= k violated:", viol)
print("k = 1:", k1, "configurations; A_min = 1 iff q+1 (T) / q-1 (U) is a power of 2: failures", k1bad)
print("k >= 3:", k3, "configurations; of which the criterion holds:", k3eq, "; A_min = k iff criterion: failures", k3bad)
