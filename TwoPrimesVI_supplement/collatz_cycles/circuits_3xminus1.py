"""Circuits of the 3x-1 map (k odd steps n -> (3n-1)/2 in a row, then l >= 0 halvings back to n) and 2^L - 3^A from below.

x -> (3x-1)/2 gives x_k - 1 = (3/2)^k (n - 1); with x_k = 2^l n: n (3^k - 2^(k+l)) = 3^k - 2^k. The odd D = 3^k - 2^(k+l) > 0 divides 3^k - 2^k,
hence 2^k (2^l - 1), hence 2^l - 1, so 0 < D <= 2^l - 1 (l >= 1; l = 0 is the fixed point n = 1, i.e. the cycle of 1 itself) and
delta' = k ln3 - (k+l) ln2 = ln(1 + D/2^(k+l)) < 2^(-k).
For k <= 10^12 the least value of k delta' over approximations from below is computed here (best approximations from below of log2 3),
which leaves only small k; k <= 2000 is checked exactly with integers."""
from decimal import Decimal as D, getcontext

getcontext().prec = 150
LN2, LN3 = D(2).ln(), D(3).ln()
x = LN3 / LN2
a, y = [], x
for _ in range(60):
    q = int(y)
    a.append(q)
    y = 1 / (y - q)
conv = []
h0, h1, k0, k1 = 0, 1, 1, 0
for q in a:
    h0, h1 = h1, q * h1 + h0
    k0, k1 = k1, q * k1 + k0
    conv.append((h1, k1))
below = set()
for i in range(1, len(conv) - 1):
    hp, kp = conv[i - 1]
    hc, kc = conv[i]
    for j in range(0, a[i + 1] + 1):
        L, A = hc * j + hp, kc * j + kp
        if A > 0 and D(L) / D(A) < x:
            below.add((A, L))
below.add((1, 1))
recs, best = [], None
for A, L in sorted(below):
    d = A * LN3 - L * LN2
    if best is None or d < best:
        best = d
        recs.append((A, L, d))
rs = [r for r in recs if r[0] <= 10 ** 12]
mn = min(rs, key=lambda r: r[0] * r[2])
c = mn[0] * mn[2]
print("best approximations from below up to 10^12:", len(rs), "; least A*delta' = %.6f at A = %d, L = %d" % (c, mn[0], mn[1]))
first = min(k for k in range(2, 400) if all(float(c) / j >= 2.0 ** (-j) for j in range(k, 400)))
print("c/k >= 2^(-k) for all k >=", first)
found = []
for k in range(1, 2001):
    t3, t2k = 3 ** k, 2 ** k
    for l in range(1, 4000):
        Dd = t3 - 2 ** (k + l)
        if Dd <= 0:
            break
        if (t3 - t2k) % Dd == 0:
            found.append((k, l, (t3 - t2k) // Dd))
print("circuits (k, l, n) with k <= 2000:", found)
