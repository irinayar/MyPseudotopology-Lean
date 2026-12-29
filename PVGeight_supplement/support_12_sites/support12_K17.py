"""Exact test: can a boundary law on 12 sites have support at most K = 16?

p_x + sum over y in N(x) of w(x.y) p_y = 3/44, w = 1/6 for x.y in {4,-8}, 1/2 for {8,-12}, 0 for {0,-4}.
With s used patterns, i of them without neighbours:  1 - 3i/44 <= 6(3s/44 - 1),  so i >= 7 for s <= 16.
Fix k = 4 of them (mass 3/44 each, inner products 0 or -4 with all other used patterns).  Up to permutations of
sites, order of the four rows and a global sign change they are given by the numbers of sites of each column type.
Every pattern has mass <= 3/44, so patterns of total mass q number at least 44q/3.
Nodes are closed only by certificates checked in exact integer arithmetic."""
import glob, itertools, os, pickle, sys, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
n, k, K = 12, 4, int(sys.argv[1]); mode, part, parts, TL = sys.argv[2], int(sys.argv[3]), int(sys.argv[4]), float(sys.argv[5]); t0 = time.time()
rows = np.array([[1 if i in c else -1 for i in range(n)] for c in itertools.combinations(range(n), 6)])
pairs = np.array(list(itertools.combinations(range(n), 2))); S = 10 ** 7
def types(M):                                    # canonical form of a k x n sign matrix
    best = None
    for perm in itertools.permutations(range(len(M))):
        for sg in (1, -1):
            t = tuple(sorted(tuple(c) for c in (sg * M[list(perm)]).T))
            if best is None or t < best: best = t
    return best
def orbits():
    lev = {types(rows[:1]): rows[:1]}
    for _ in range(k - 1):
        new = {}
        for M in lev.values():
            G = rows @ M.T; seen = set()
            for r in rows[np.all((G == 0) | (G == -4), axis=1)]:
                q = tuple(sorted(map(tuple, np.vstack([M, r]).T)))
                if q in seen: continue
                seen.add(q); new.setdefault(types(np.vstack([M, r])), np.vstack([M, r]))
        lev = new; print("orbits of", len(next(iter(lev.values()))), "special rows:", len(lev), flush=True)
    return [lev[t] for t in sorted(lev)]
col = lambda r: [1] + [int(v) for v in r] + [int(r[i] * r[j]) for i, j in pairs]
class Case:
    def __init__(s, M):
        G = rows @ M.T; s.C = rows[np.all((G == 0) | (G == -4), axis=1)]; s.Ai = [col(r) for r in s.C]; f = [col(r) for r in M]
        s.bF = [t - F(3, 44) * sum(g[a] for g in f) for a, t in enumerate([F(1)] + [F(0)] * n + [F(-1, 11)] * len(pairs))]
        s.A = np.array(s.Ai, dtype=float).reshape(len(s.C), len(s.bF)); s.N = np.array(s.Ai, dtype=object).reshape(len(s.C), len(s.bF)); s.b = np.array([float(v) for v in s.bF])
    def cert(s, free, used, L):
        d = F(L - len(used)); c = np.array([0 if a in used else 1 for a in free]); q = len(s.b)
        r = linprog(np.r_[s.b, float(d)], A_ub=np.hstack([-s.A[free], -(44 / 3) * c[:, None]]), b_ub=np.zeros(len(free)), bounds=[(-1, 1)] * q + [(0, 1)], method="highs")
        if r.status != 0 or r.fun > -1e-7: return False
        y = [round(v * S) for v in r.x[:q]]; mu = max(0, round(r.x[q] * S)); v = 3 * s.N[free].dot(np.array(y, dtype=object)) + 44 * mu * c.astype(object)
        m = min(v)
        if m < 0: y[0] += (-m + 2) // 3; v = 3 * s.N[free].dot(np.array(y, dtype=object)) + 44 * mu * c.astype(object)
        assert min(v) >= 0
        return sum(b * a for b, a in zip(s.bF, y)) + mu * d < 0
if mode == "orbits":
    O = orbits(); W = [(a, None, frozenset()) for a in range(len(O))]
    for p in range(parts): pickle.dump((O, W[p::parts]), open(f"t17_{p}.pkl", "wb"))
    sys.exit()
O, todo = pickle.load(open(f"t17_{part}.pkl", "rb")); L = K - k; st = dict(nodes=0, certificates=0, trivial=0); found = []; cur = None; ca = -1
while todo and time.time() - t0 < TL:
    a, free, used = todo.pop()
    if a != ca: cur = Case(O[a]); ca = a
    if free is None: free = list(range(len(cur.C)))
    st["nodes"] += 1
    if len(used) > L or not free: st["trivial"] += 1; continue
    if cur.cert(free, used, L): st["certificates"] += 1; continue
    r = linprog([0 if z in used else 44 / 3 for z in free], A_eq=cur.A[free].T, b_eq=cur.b, bounds=(0, None), method="highs"); assert r.status == 0, "looks infeasible, no certificate"
    sup = [z for z, v in zip(free, r.x) if v > 1e-9]
    if len(sup) <= L: found.append((a, sup)); print("FOUND", k + len(sup), flush=True); continue
    z = max((v, z) for z, v in zip(free, r.x) if v > 1e-9 and z not in used)[1]
    todo += [(a, free, used | {z}), (a, [u for u in free if u != z], used)]
pickle.dump((O, todo), open(f"t17_{part}.new", "wb")); os.replace(f"t17_{part}.new", f"t17_{part}.pkl")
print(f"part {part}: {st} found {len(found)} still open {len(todo)} (cases {len({t[0] for t in todo})}) {time.time()-t0:.0f}s")
