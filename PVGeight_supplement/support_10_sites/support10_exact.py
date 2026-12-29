"""Exact test: can a boundary law on 10 sites use at most R = 17 classes {x,-x}?

Classes of balanced rows, class masses P_x = p_x + p_-x.  Only sum P = 1 and
sum P x_i x_j = -1/9 are used (the bits' means are ignored), so impossibility here is stronger.
Lemma (Research.tex): P_x + (1/3) * mass{y : |x.y| = 6} = 2/27 for every used class x; hence with r used
classes at least 3(18 - r) of them have P = 2/27 and |x.y| = 2 with every other used class.
For r <= 17 fix three of them.  Up to permutations x0 = +++++-----, x1 = +++--++--- (cells 3,2,2,3),
and x2 is determined by its numbers of + in the four cells, up to sign and the symmetries of (x0,x1).
Every class has P <= 2/27, so classes of total mass q number at least 27q/2.
Nodes are closed only by certificates checked in exact integer arithmetic.
"""
import itertools, sys, time
from fractions import Fraction as F
import numpy as np
from scipy.optimize import linprog
R = int(sys.argv[1]); part, parts, TL = int(sys.argv[2]), int(sys.argv[3]), float(sys.argv[4]); n = 10; t0 = time.time()
rows = [tuple(1 if i in c else -1 for i in range(n)) for c in itertools.combinations(range(n), 5) if 0 in c]
ip = lambda x, y: sum(a * b for a, b in zip(x, y)); assert len(rows) == 126
x0 = (1,) * 5 + (-1,) * 5; x1 = (1, 1, 1, -1, -1, 1, 1, -1, -1, -1); assert ip(x0, x1) == 2
cells = [(0, 1, 2), (3, 4), (5, 6), (7, 8, 9)]; size = (3, 2, 2, 3)
def canon(k):
    im = []
    for v in (k, tuple(s - a for s, a in zip(size, k))):
        for w in (v, (v[0], v[2], v[1], v[3])):
            im += [w, w[::-1]]
    return min(im)
reps = {}
for x in rows:
    if abs(ip(x, x0)) == 2 and abs(ip(x, x1)) == 2:
        reps.setdefault(canon(tuple(sum(x[i] == 1 for i in c) for c in cells)), x)
pairs = list(itertools.combinations(range(n), 2)); col = lambda r: [1] + [r[i] * r[j] for i, j in pairs]; S = 10 ** 7
print("cases for x2:", len(reps), list(reps), flush=True) if part == 0 else None

def run(x2):
    fixed = [x0, x1, x2]; C = [r for r in rows if all(abs(ip(r, f)) == 2 for f in fixed)]
    Ai = [col(r) for r in C]; f = [col(r) for r in fixed]
    bF = [t - F(2, 27) * (f[0][k] + f[1][k] + f[2][k]) for k, t in enumerate([F(1)] + [F(-1, 9)] * len(pairs))]
    A = np.array(Ai, float); bf = np.array([float(v) for v in bF]); q = len(bF); L = R - 3
    st = dict(candidates=len(C), nodes=0, certificates=0, count=0); found = []
    def cert(free, used):
        d = F(L - len(used)); c = [0 if k in used else 1 for k in free]
        G = np.hstack([-A[free], -13.5 * np.array(c, float)[:, None]])
        r = linprog(np.r_[bf, float(d)], A_ub=G, b_ub=np.zeros(len(free)), bounds=[(-1, 1)] * q + [(0, 1)], method="highs")
        if r.status != 0 or r.fun > -1e-7: return False
        y = [round(v * S) for v in r.x[:q]]; mu = max(0, round(r.x[q] * S))
        sl = min(2 * sum(a * v for a, v in zip(Ai[k], y)) + 27 * mu * ck for k, ck in zip(free, c))
        if sl < 0: y[0] += (-sl + 1) // 2
        assert min(2 * sum(a * v for a, v in zip(Ai[k], y)) + 27 * mu * ck for k, ck in zip(free, c)) >= 0
        return sum(b * v for b, v in zip(bF, y)) + mu * d < 0
    # work list: nodes are (rows allowed, rows marked used); it can be split, saved and resumed
    def step(free, used):
        st["nodes"] += 1
        if len(used) > L or not free: st["count"] += 1; return []
        if cert(free, used): st["certificates"] += 1; return []
        c = np.array([0 if k in used else 13.5 for k in free])
        r = linprog(c, A_eq=A[free].T, b_eq=bf, bounds=(0, None), method="highs"); assert r.status == 0, "looks infeasible, no certificate"
        s = [k for k, v in zip(free, r.x) if v > 1e-9]
        if len(s) <= L: found.append(s); return []
        k = max((v, k) for k, v in zip(free, r.x) if v > 1e-9 and k not in used)[1]
        return [(free, used | {k}), ([j for j in free if j != k], used)]
    if mode == "split":
        todo = [(list(range(len(C))), frozenset())]
        while todo and len(todo) < 600 and time.time() - t0 < TL: todo += step(*todo.pop(0))
    else:
        todo = work
        while todo and time.time() - t0 < TL: todo += step(*todo.pop())
    return ("FOUND %d classes" % (3 + len(found[0])) if found else "closed" if not todo else "open"), st, todo
import pickle, os
mode, name = sys.argv[5], sys.argv[6]
cases = sorted(reps.items()); (c, x2) = cases[int(sys.argv[7])]; work = None
if mode == "split":
    res, st, todo = run(x2)
    for p in range(parts): pickle.dump(todo[p::parts], open(f"{name}_{p}.pkl", "wb"))
else:
    fn = f"{name}_{part}.pkl"; work = pickle.load(open(fn, "rb")); a = len(work); res, st, todo = run(x2)
    pickle.dump(todo, open(fn + ".new", "wb")); os.replace(fn + ".new", fn)
print("x2 cells", c, "products", ip(x2, x0), ip(x2, x1), mode, part, res, st, "still open", len(todo), f"{time.time()-t0:.1f}s", flush=True)
