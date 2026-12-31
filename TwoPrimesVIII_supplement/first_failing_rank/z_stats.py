import sys
import numpy as np
J = np.load(sys.argv[1]).astype(np.float64)
N = len(J) - 2
B = 2 * 2 ** 0.5 / 3
cs = (0.25, 0.5, 1.0, 1.5, 2.0, 3.0, 4.0)
print("window            mean   max@D   max_Z   P(Z<=c) for c=", cs)
k = 14
while 2 ** (k + 1) <= N:
    lo, hi = 2 ** k, 2 ** (k + 1)
    D = np.arange(lo + 1, hi + 1, dtype=np.float64)
    Z = (J[lo + 1:hi + 1] - np.sqrt(D)) / D ** (1 / 6)
    am = int(np.argmax(Z))
    print("(2^%d,2^%d]  %.3f  %d  %.3f  %s" % (k, k + 1, Z.mean(), lo + 1 + am, Z.max(),
          [round(float((Z <= c).mean()), 3) for c in cs]))
    k += 1
# Poisson-overlap heuristic: P(Z<=c) ~ 1 - exp(-B (c + a)^{3/2}), fit a on the last window for c=1
lo, hi = 2 ** (k - 1), 2 ** k
D = np.arange(lo + 1, hi + 1, dtype=np.float64)
Z = (J[lo + 1:hi + 1] - np.sqrt(D)) / D ** (1 / 6)
print("\nPoisson-overlap check on window (2^%d,2^%d]" % (k - 1, k))
print("c    observed   Poisson(shift 0)   effective shift a s.t. 1-exp(-B(c+a)^1.5)=obs")
for c in (0.25, 0.5, 0.75, 1.0, 1.5, 2.0, 3.0):
    p = float((Z <= c).mean())
    x = ((-np.log(1 - p)) / B) ** (2 / 3)
    print("%.2f  %.4f   %.4f   %.3f" % (c, p, 1 - np.exp(-B * c ** 1.5), x - c))
# tail: P(Z>c) vs exp(-B c^1.5)
print("\ntail c, P(Z>c) observed, exp(-B c^1.5)")
for c in (2, 3, 4, 5, 6):
    print(c, round(float((Z > c).mean()), 6), round(float(np.exp(-B * c ** 1.5)), 6))
