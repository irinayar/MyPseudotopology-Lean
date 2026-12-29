"""Exact proof that no boundary law on 8 sites has support of size <= K = 13.

Conditions: rows balanced in {+1,-1}^8, sum p = 1, sum p x = 0, sum p x_i x_j = -1/7.
Lemma used (proved in Research.tex): if the support has at most 13 rows, at least three rows x
have p = 2/21 and inner product 0 or -4 with every other row of the support.  Take two of them.
By symmetry x0 = ++++----, and x1 = ++--++-- (inner product 0) or +---+++- (inner product -4):
the permutations fixing x0 act transitively on the 36 rows of the first kind and the 16 of the second.
Every row has p <= 2/21, so a set of rows with total mass q needs at least 21q/2 rows.

Branch and bound over (used, unused).  A node is closed only by a certificate (y, mu >= 0):
  A_k.y + mu*c_k >= 0 for every remaining row k,  and  b.y + mu*d < 0,
where the node's conditions are A p = b, c.p <= d, p >= 0.  LP solutions only suggest y, mu;
the inequalities are checked in exact integer arithmetic.
"""
import itertools, sys, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
K = int(sys.argv[1]) if len(sys.argv) > 1 else 13
case = sys.argv[2]; n = 8; x0 = (1,) * 4 + (-1,) * 4; t0 = time.time()
x1 = (1, 1, -1, -1, 1, 1, -1, -1) if case == "0" else (1, -1, -1, -1, 1, 1, 1, -1)
rows = [tuple(1 if i in c else -1 for i in range(n)) for c in itertools.combinations(range(n), 4)]
ip = lambda x, y: sum(a * b for a, b in zip(x, y))
assert ip(x0, x1) == int(case)
assert [sum(ip(r, x0) == z for r in rows) for z in (0, -4)] == [36, 16]
C = [r for r in rows if ip(r, x0) in (0, -4) and ip(r, x1) in (0, -4)]
pairs = list(itertools.combinations(range(n), 2))
col = lambda r: [1] + list(r) + [r[i] * r[j] for i, j in pairs]
Ai = [col(r) for r in C]
bF = [t - F(2, 21) * (a + c) for t, a, c in zip([F(1)] + [F(0)] * n + [F(-1, 7)] * len(pairs), col(x0), col(x1))]
A = np.array(Ai, float); bf = np.array([float(v) for v in bF]); q = len(bF); M = len(C); S = 10 ** 7
stats = dict(nodes=0, certificates=0, count=0, depth=0)

def certificate(free, used):
    """free: rows allowed (used is a subset). Returns True if an exact certificate closes the node."""
    d = F(K - 2 - len(used))
    c = [0 if k in used else 1 for k in free]                      # rows needed: |used| + (21/2) mass of the rest
    G = np.hstack([-A[free], -10.5 * np.array(c, float)[:, None]])
    r = linprog(np.r_[bf, float(d)], A_ub=G, b_ub=np.zeros(len(free)), bounds=[(-1, 1)] * q + [(0, 1)], method="highs")
    if r.status != 0 or r.fun > -1e-7: return False
    y = [round(v * S) for v in r.x[:q]]; mu = max(0, round(r.x[q] * S))
    slack = min(2 * sum(a * v for a, v in zip(Ai[k], y)) + 21 * mu * ck for k, ck in zip(free, c))
    if slack < 0: y[0] += (-slack + 1) // 2                          # the first condition is sum p, coefficient 1
    assert min(2 * sum(a * v for a, v in zip(Ai[k], y)) + 21 * mu * ck for k, ck in zip(free, c)) >= 0
    return sum(b * v for b, v in zip(bF, y)) + mu * d < 0

found = []
def solve(free, used, depth):
    stats["nodes"] += 1; stats["depth"] = max(stats["depth"], depth)
    if len(used) > K - 2: stats["count"] += 1; return
    if certificate(free, used): stats["certificates"] += 1; return
    c = np.array([0 if k in used else 10.5 for k in free])
    r = linprog(c, A_eq=A[free].T, b_eq=bf, bounds=(0, None), method="highs")
    assert r.status == 0, "no certificate found although the LP looks infeasible"
    supp = [k for k, v in zip(free, r.x) if v > 1e-9]
    if len(set(supp)) <= K - 2: found.append([C[k] for k in supp]); return
    cand = [(v, k) for k, v in zip(free, r.x) if v > 1e-9 and k not in used]
    k = max(cand)[1]
    solve([j for j in free if j != k], used, depth + 1)
    solve(free, used | {k}, depth + 1)

solve(list(range(M)), frozenset(), 0)
print(f"K={K}, inner product of the two fixed rows {case}, {M} candidates: laws found {len(found)}; {stats}; {time.time() - t0:.1f}s")
print("PROVED: no such law" if not found and stats["certificates"] + stats["count"] else f"a law with {2 + len(found[0])} rows exists")
