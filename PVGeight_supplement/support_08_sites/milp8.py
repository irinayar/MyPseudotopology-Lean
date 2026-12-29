"""Is there a law on 8 sites with support <= K?  Mixed-integer program (floating point, HiGHS).
If the support has s <= K rows, the largest probability is >= 1/K; by symmetry that row is ++++----.
Case split on how the largest row's complement is used."""
import itertools, sys, time
import numpy as np
from scipy.optimize import milp, LinearConstraint, Bounds
from scipy.sparse import csr_matrix, hstack, vstack, eye
n = 8; K = int(sys.argv[1]); case = sys.argv[2]; TL = float(sys.argv[3]); t0 = time.time()
rows = np.array([[1 if i in c else -1 for i in range(n)] for c in itertools.combinations(range(n), 4)]); m = len(rows)
G = rows @ rows.T; pairs = list(itertools.combinations(range(n), 2)); top = 0; anti = int(np.nonzero(G[0] == -8)[0][0]); cap = 2 / 21
A = np.vstack([np.ones(m), rows.T, np.array([rows[:, i] * rows[:, j] for i, j in pairs])]).astype(float)
b = np.array([1.0] + [0] * n + [-1 / 7] * len(pairs)); Z = np.zeros
cons = [LinearConstraint(np.hstack([A, Z((len(A), m))]), b, b),
        LinearConstraint(np.hstack([np.eye(m), -cap * np.eye(m)]), -np.inf, 0),                     # p <= cap z
        LinearConstraint(np.hstack([Z((1, m)), np.ones((1, m))]), 11, K)]
D = np.eye(m); D[:, top] -= 1; cons.append(LinearConstraint(np.hstack([D, Z((m, m))]), -np.inf, 0))    # row 0 is largest
opp = [(k, int(np.nonzero(G[k] == -8)[0][0])) for k in range(m)]; opp = [(a, c) for a, c in opp if a < c]
E = Z((len(opp), 2 * m))
for r, (a, c) in enumerate(opp): E[r, a] = E[r, c] = 1
cons.append(LinearConstraint(E, 0, 1 / 7))                                                             # a pair of complements has mass <= 1/7
lb = Z(2 * m); ub = np.r_[np.full(m, cap), np.ones(m)]; lb[top] = 1 / K; lb[m + top] = 1
if case == "with": lb[m + anti] = 1
else: ub[m + anti] = ub[anti] = 0
r = milp(np.r_[Z(m), np.ones(m)], constraints=cons, bounds=Bounds(lb, ub), integrality=np.r_[Z(m), np.ones(m)], options=dict(time_limit=TL))
print(f"K={K} complement {case}: status {r.status} ({r.message.strip()[:70]}) value {r.fun} bound {getattr(r,'mip_dual_bound',None)} nodes {getattr(r,'mip_node_count',None)} time {time.time()-t0:.1f}s", flush=True)
