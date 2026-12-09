"""Sufficient condition for passing (Lemma IV.5.26): if t = 2^a + 2^b - 3^c - 3^d with min(a,b) >= w+2 and
min(c,d) >= v+1, then t passes M'. Check: no exclusion (t, M') found so far contradicts it, and list for each
survivor the exact representations and the thresholds W(t) = max min(a,b), V(t) = max min(c,d).
Usage: python -I two_limits_exact_check.py SURVIVORS_FILE PAIRS_FILE... (pairs: lines "t M'"; or the
'excluded: [(t, M'), ...]' line of a run output)
"""
import sys, ast, re
from math import gcd


def order(g, m):
    if m == 1:
        return 1
    x, k = g % m, 1
    while x != 1:
        x = x * g % m; k += 1
    return k


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p; k += 1
    return k


def vw(Mp):
    L = order(2, Mp) * order(3, Mp) // gcd(order(2, Mp), order(3, Mp)); L = L * 2 // gcd(L, 2)
    return vp(L, 3), vp(L, 2)


reps = {}
for a in range(61):
    for b in range(a, 61):
        s = 2**a + 2**b
        for c in range(40):
            for d in range(c, 40):
                t = s - 3**c - 3**d
                if -300 <= t <= 300:
                    reps.setdefault(t, []).append((a, b, c, d))
pairs = []
for f in sys.argv[2:]:
    txt = open(f).read()
    m = re.search(r"excluded: (\[.*\])", txt)
    if m:
        pairs += ast.literal_eval(m.group(1))
    else:
        pairs += [tuple(map(int, l.split())) for l in txt.splitlines() if l.strip() and len(l.split()) == 2]
bad = 0
for t, Mp in pairs:
    v, w = vw(Mp)
    for (a, b, c, d) in reps.get(t, []):
        if a >= w + 2 and c >= v + 1:
            bad += 1; print("CONTRADICTION", t, Mp, (a, b, c, d), v, w)
print("pairs checked", len(pairs), "contradictions", bad)
lines = open(sys.argv[1]).read().splitlines()
surv = ast.literal_eval(lines[[i for i, l in enumerate(lines) if "survivors" in l][0] + 1])
for t in surv:
    R = reps[t]
    W = max(r[0] for r in R); V = max(r[2] for r in R)
    print(t, "reps", len(R), "W", W, "V", V, "rep with max min(a,b):", max(R, key=lambda r: (r[0], r[2])))
