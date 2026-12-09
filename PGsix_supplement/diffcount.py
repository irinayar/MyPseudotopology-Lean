# PGsix: check for the example after Proposition prop:subplussparse. T = {+-3^n : 0 <= n <= N}: every d != 0 with |d| <= D has finitely many
# representations d = t - t' (t, t' in T), all with max(|t|,|t'|) <= 3|d|/2, and
# T contains only odd numbers (so T is disjoint from H = 2Z).
# Exact integer arithmetic; N = 40 gives 3^40 > 10^19, far beyond 3*D/2.
N, D = 40, 100000
T = sorted({s * 3**n for n in range(N + 1) for s in (1, -1)})
assert all(t % 2 != 0 for t in T)
reps = {}
for t in T:
    for u in T:
        d = t - u
        if d != 0 and abs(d) <= D:
            reps.setdefault(d, []).append((t, u))
worst = 0
for d, lst in reps.items():
    for t, u in lst:
        assert 2 * max(abs(t), abs(u)) <= 3 * abs(d), (d, t, u)
    worst = max(worst, len(lst))
print("T = {+-3^n : n <=", N, "}, |d| <=", D)
print("differences d with a representation:", len(reps))
print("largest number of representations of one d:", worst)
print("bound max(|t|,|t'|) <= 3|d|/2: holds for all", sum(len(v) for v in reps.values()), "representations")
print("all elements of T odd: True")
