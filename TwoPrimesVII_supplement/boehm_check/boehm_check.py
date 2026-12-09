"""Independent cross-check of the cycle tables of TwoPrimesVII for small A, by the exponent-vector method.

A cycle of T_q (resp. U_q) with A odd elements has halving exponents v_1..v_A >= 1, L = sum v_i, and
n_1 * (2^L - q^A) = sum_{i=1..A} q^(A-i) 2^(V_{i-1})          (T_q, needs 2^L > q^A)
n_1 * (q^A - 2^L) = sum_{i=1..A} q^(A-i) 2^(V_{i-1})          (U_q, needs 2^L < q^A)
with V_i = v_1 + ... + v_i, V_0 = 0 (Bohm-Sontacchi). For each odd q and A <= Amax(q) all L with a positive denominator
that can give n_1 >= 1 are taken (D = |2^L - q^A| < sum <= ... is not needed: every L with the denominator positive and
L - A log2 q within the window forced by m < A/(q delta) is tested), all compositions of L into A positive parts are
generated, n_1 is computed, and each candidate is verified by running the map A steps (odd values, exact exponents).
Output: the set of cycles (least element, A, L) found, to compare with the enumerations of the paper.
Usage: python -I boehm_check.py q Amax
"""
import sys, math
from itertools import combinations
q, Amax = int(sys.argv[1]), int(sys.argv[2])
def valid(n, A, sign, vs):
    x = n
    for v in vs:
        if x % 2 == 0: return False
        t = q * x + sign
        if t % (1 << v) or (t >> v) % 2 == 0 and False: return False
        x = t >> v
        if x % 2 == 0 or x < 1: return False
    return x == n
def valuation(t): return (t & -t).bit_length() - 1
found = {}
for sign, name in ((+1, "T"), (-1, "U")):
    cyc = set()
    for A in range(1, Amax + 1):
        a = A * math.log2(q)
        # window: delta = |L ln2 - A ln q| < A/(q*m) <= A/q  (T), A/(q-1)-ish (U): L within A/(q ln2)*1.01 + 1 of A log2 q
        w = A / (q * math.log(2)) * 1.05 + 1.0
        if sign == 1:
            Ls = [L for L in range(math.ceil(a - 1e-9), int(a + w) + 1) if 2 ** L > q ** A]
        else:
            Ls = [L for L in range(max(A, int(a - w)), math.floor(a + 1e-9) + 1) if 2 ** L < q ** A]
        for L in Ls:
            D = abs(2 ** L - q ** A)
            for cuts in combinations(range(1, L), A - 1):
                parts = [b - a_ for a_, b in zip((0,) + cuts, cuts + (L,))]
                V = 0; s = 0
                for i, v in enumerate(parts):
                    s += q ** (A - 1 - i) * (1 << V)
                    V += v
                if s % D: continue
                n = s // D
                if n < 1 or n % 2 == 0: continue
                # verify by the map itself
                x = n; ok = True; exps = []
                for _ in range(A):
                    t = q * x + sign
                    v = valuation(t)
                    exps.append(v)
                    x = t >> v
                    if x % 2 == 0: ok = False; break
                if ok and x == n and sum(exps) == L:
                    # least element of the cycle
                    y = n; els = [n]
                    for _ in range(A - 1):
                        t = q * y + sign; y = t >> valuation(t); els.append(y)
                    cyc.add((min(els), A, L))
    found[name] = sorted(cyc)
print("q =", q, "Amax =", Amax, " T:", found["T"], " U:", found["U"])
