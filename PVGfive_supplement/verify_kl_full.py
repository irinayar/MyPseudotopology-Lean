"""Direct check of exclusions for k limits of 2^n and l limits of 3^m, modulo the full modulus
M = 2^(w+2) 3^(v+1) M', independent of the reduction: eventual cycles of 2^n and 3^m modulo M (exponents from 64
on, one full period), all sums of k residues of the first and of l residues of the second, and the test
t + (sum of l) in (sum of k) modulo M.
Input: a run output of limits_kl.py (its 'excluded: [...]' line).  Usage: python -I verify_kl_full.py K L RUNFILE
"""
import ast, re, sys
from math import gcd

K, L_ = int(sys.argv[1]), int(sys.argv[2])
pairs = ast.literal_eval(re.search(r"excluded: (\[.*\])", open(sys.argv[3]).read()).group(1))


def order(g, m):
    if m == 1:
        return 1
    x, k = g % m, 1
    while x != 1:
        x = x * g % m
        k += 1
    return k


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def cycle(g, M):
    start = pow(g, 64, M)
    vals, x = [start], start * g % M
    while x != start:
        vals.append(x)
        x = x * g % M
    return vals


def sums(vals, k, M):
    cur = {0}
    for _ in range(k):
        cur = {(c + x) % M for c in cur for x in vals}
    return cur


by = {}
for t, Mp in pairs:
    by.setdefault(Mp, []).append(t)
bad = 0
for Mp in sorted(by):
    o2, o3 = order(2, Mp), order(3, Mp)
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    M = 2 ** (w + 2) * 3 ** (v + 1) * Mp
    SA, SB = sums(cycle(2, M), K, M), sums(cycle(3, M), L_, M)
    for t in by[Mp]:
        ok = any((t + y) % M in SA for y in SB)
        bad += ok
        if ok:
            print("NOT EXCLUDED", t, Mp, M)
    print("M'", Mp, "M", M, "|sum_k A|", len(SA), "|sum_l B|", len(SB), "pairs", len(by[Mp]), flush=True)
print("k=%d l=%d: pairs %d, not excluded by the direct test: %d" % (K, L_, len(pairs), bad))
