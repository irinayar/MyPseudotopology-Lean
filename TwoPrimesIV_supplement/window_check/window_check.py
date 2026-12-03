"""Sanity checks for the window proposition on short relations.  Usage: python -I window_check.py PATH_OF_unit_target_four.py

(1) transport: for random heights y <= z and a relation r at y, r'_i = r_i * prod_{k != i} Q_k (Q_k = P_k(z)/P_k(y)) is a
    relation at z, r'_i P_i(z) = (prod Q_k) r_i P_i(y), and max|r'| <= max|r| P^(s-1) e^((s-1)(z-y)).
(2) independence bound: s - 1 independent relations at a height Y have a product of maxima > e^Y / ((s-1)! P).
All checks in exact integers except the two comparisons with exponentials (floating point with a margin of 1e-9).
"""
import importlib.util
import itertools
import math
import random
import sys

spec = importlib.util.spec_from_file_location("unit_target", sys.argv[1])
ut = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ut)

SETS = ((2, 3, 5), (3, 5, 7), (2, 3, 5, 7), (2, 3, 7, 11), (2, 3, 5, 7, 11))


def powers(bases, y):
    return [p ** int(y // math.log(p)) for p in bases]


def rank(rows):
    rows = [list(r) for r in rows]
    rk, n = 0, len(rows[0])
    for col in range(n):
        piv = next((i for i in range(rk, len(rows)) if rows[i][col] != 0), None)
        if piv is None:
            continue
        rows[rk], rows[piv] = rows[piv], rows[rk]
        for i in range(rk + 1, len(rows)):
            a, b = rows[rk][col], rows[i][col]
            rows[i] = [a * x - b * y for x, y in zip(rows[i], rows[rk])]
        rk += 1
    return rk


random.seed(1)
t = u = 0
for bases in SETS:
    s, P = len(bases), max(bases)
    for _ in range(300):
        y = random.uniform(8, 60)
        z = y + random.uniform(0, 6)
        Py, Pz = powers(bases, y), powers(bases, z)
        basis = ut.lll(ut.kernel_basis(Py)[1])[0]
        coeff = [random.randint(-3, 3) for _ in basis]
        r = [sum(c * b[i] for c, b in zip(coeff, basis)) for i in range(s)]
        if not any(r):
            continue
        Q = [Pz[k] // Py[k] for k in range(s)]
        U = math.prod(Q)
        r2 = [r[i] * (U // Q[i]) for i in range(s)]
        assert sum(r[i] * Py[i] for i in range(s)) == 0
        assert sum(r2[i] * Pz[i] for i in range(s)) == 0
        assert all(r2[i] * Pz[i] == U * r[i] * Py[i] for i in range(s))
        assert math.log(max(map(abs, r2))) <= math.log(max(map(abs, r))) + (s - 1) * (math.log(P) + z - y) + 1e-9
        t += 1
        # independence bound with s - 1 independent small relations at z
        zb = ut.lll(ut.kernel_basis(Pz)[1])[0]
        assert rank(zb) == s - 1
        lhs = sum(math.log(max(map(abs, b))) for b in zb)
        assert lhs > z - math.log(math.factorial(s - 1) * P) - 1e-9, (bases, z)
        u += 1
print("transport checks", t, "independence checks", u, "all passed")
