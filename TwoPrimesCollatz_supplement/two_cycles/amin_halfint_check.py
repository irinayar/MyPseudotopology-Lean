"""Check of the half-integer proposition: for z = 2^(m+1/2) and odd q, the four configurations (T or U; interval below or above z) give a lower bound
k0 (a least odd integer, defined by the endpoints) for A_min, with equality iff an odd integer lies in the stated range.
  T below  (q+1 < z): x0 = 1/(2 log2(z/q)),  x1 = 1/(2 log2(z/(q+1))); k0 = least odd integer > x0;   exact iff k0 <= x1.
  T above  (q > z):   y0 = 1/(2 log2((q+1)/z)), y1 = 1/(2 log2(q/z)); k0 = least odd integer >= y0;   exact iff k0 < y1.
  U below  (q < z):   u0 = 1/(2 log2(z/(q-1))), u1 = 1/(2 log2(z/q)); k0 = least odd integer >= u0;   exact iff k0 < u1.
  U above  (q-1 > z): v0 = 1/(2 log2(q/z)),  v1 = 1/(2 log2((q-1)/z)); k0 = least odd integer > v0;   exact iff k0 <= v1.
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
n = viol = exact = notexact = bad = 0
for m in range(0, 40):
    z = 2 ** (m + 0.5); lz = m + 0.5
    for q, (aT, aU) in data.items():
        lq, lq1, lqm = math.log2(q), math.log2(q + 1), math.log2(q - 1)
        # T below
        if q + 1 < z and abs(lz - lq1) > 1e-12:
            x0 = 1 / (2 * (lz - lq)); x1 = 1 / (2 * (lz - lq1)); k0 = lo_odd_gt(x0)
            n += 1
            if aT < k0: viol += 1; print("VIOLATION T below", q, m, aT, k0)
            if k0 <= x1:
                exact += 1
                if aT != k0: bad += 1; print("NOT EQUAL T below", q, m, aT, k0)
            else: notexact += 1
        # T above
        if q > z:
            y0 = 1 / (2 * (lq1 - lz)); y1 = 1 / (2 * (lq - lz)); k0 = lo_odd_ge(y0)
            n += 1
            if aT < k0: viol += 1; print("VIOLATION T above", q, m, aT, k0)
            if k0 < y1:
                exact += 1
                if aT != k0: bad += 1; print("NOT EQUAL T above", q, m, aT, k0)
            else: notexact += 1
        # U below
        if q < z and q > 3:
            u0 = 1 / (2 * (lz - lqm)); u1 = 1 / (2 * (lz - lq)); k0 = lo_odd_ge(u0)
            n += 1
            if aU < k0: viol += 1; print("VIOLATION U below", q, m, aU, k0)
            if k0 < u1:
                exact += 1
                if aU != k0: bad += 1; print("NOT EQUAL U below", q, m, aU, k0)
            else: notexact += 1
        # U above
        if q - 1 > z:
            v0 = 1 / (2 * (lq - lz)); v1 = 1 / (2 * (lqm - lz)); k0 = lo_odd_gt(v0)
            n += 1
            if aU < k0: viol += 1; print("VIOLATION U above", q, m, aU, k0)
            if k0 <= v1:
                exact += 1
                if aU != k0: bad += 1; print("NOT EQUAL U above", q, m, aU, k0)
            else: notexact += 1
print("configurations tested:", n, "; lower bound violated:", viol, "; cases with k0 in range (exact claimed):", exact, "; of which A_min != k0:", bad, "; cases without the odd integer:", notexact)
