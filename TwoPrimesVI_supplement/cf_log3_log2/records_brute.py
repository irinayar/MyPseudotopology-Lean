"""Brute-force cross-check: records of A*delta from above and from below for every A <= N, exact integer arithmetic
with ln2, ln3 to 60 digits (error < A*10^-58, far below every gap met)."""
import sys
from decimal import Decimal as D, getcontext
getcontext().prec = 80
S = 10 ** 60
l2 = int(D(2).ln() * S); l3 = int(D(3).ln() * S)
N = int(sys.argv[1]) if len(sys.argv) > 1 else 2000000
up = lo = None; ru = []; rl = []
for A in range(1, N + 1):
    L = (A * l3) // l2          # floor(A alpha) (alpha irrational, no ties at this precision)
    dl = A * l3 - L * l2        # below: A ln3 - L ln2 > 0
    du = (L + 1) * l2 - A * l3  # above
    if up is None or A * du < up: up = A * du; ru.append((A, A * du / S))
    if lo is None or A * dl < lo: lo = A * dl; rl.append((A, A * dl / S))
print("N =", N)
print("above:", [(A, round(v, 12)) for A, v in ru])
print("below:", [(A, round(v, 12)) for A, v in rl])
