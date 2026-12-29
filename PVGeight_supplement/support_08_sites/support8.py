"""Smallest support of a fair law on n sites with all pair correlations -1/(n-1), n = 8.
Search for sparse solutions (upper bound), then exact rational verification."""
import itertools, sys, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
n = int(sys.argv[1]); T = float(sys.argv[2]); t0 = time.time(); rng = np.random.default_rng(int(sys.argv[3]))
rows = np.array([[1 if i in c else -1 for i in range(n)] for c in itertools.combinations(range(n), n // 2)])
pairs = list(itertools.combinations(range(n), 2))
A = np.vstack([np.ones(len(rows)), rows.T, np.array([rows[:, i] * rows[:, j] for i, j in pairs])]).astype(float)
b = np.array([1.0] + [0] * n + [-1 / (n - 1)] * len(pairs))
print("rank of the linear conditions", np.linalg.matrix_rank(A), "patterns", len(rows))
best = 99; sol = None; hist = {}
while time.time() - t0 < T:
    w = rng.random(len(rows)) ** rng.integers(1, 6)
    x = None
    for it in range(25):
        r = linprog(w, A_eq=A, b_eq=b, method="highs-ds")
        y = r.x; s = int((y > 1e-9).sum())
        if x is not None and np.abs(y - x).max() < 1e-9: break
        x = y; w = 1 / (y + 10.0 ** -rng.uniform(1.5, 4)) * (1 + .05 * rng.random(len(rows)))
    hist[s] = hist.get(s, 0) + 1
    if s < best: best, sol = s, y; print(f"{time.time()-t0:5.1f}s support {s}", flush=True)
S = np.nonzero(sol > 1e-9)[0]; q = [F(float(sol[k])).limit_denominator(5000) for k in S]
ok = sum(q) == 1 and all(sum(a * int(rows[k][i]) for a, k in zip(q, S)) == 0 for i in range(n)) and all(sum(a * int(rows[k][i] * rows[k][j]) for a, k in zip(q, S)) == F(-1, n - 1) for i, j in pairs)
print("best", best, "exact check", ok, "frequencies", dict(sorted(hist.items())))
for a, k in zip(q, S): print(a, "".join("+" if v > 0 else "-" for v in rows[k]))
