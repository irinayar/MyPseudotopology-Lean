"""For each of the 11 values (k,l)=(2,2): among the moduli M' of the family (a,b <= AB, 120000 < M' <= 3e7) not listed as done,
count those whose (v,w) satisfy the condition of Proposition IV.5.27 (every exact representation has min a <= w+1 or min c <= v)."""
import itertools, os, re, sys
from math import gcd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
sys.argv = ["x", "520", "1"] + sys.argv[1:]
src = open("t156_w9.py", encoding="utf-8").read().split('if __name__')[0]
ns = {"__file__": os.path.abspath("t156_w9.py")}
exec(src, ns)
AB = 520
VALS = [-300, -278, -222, -166, -74, 52, 68, 84, 90, 156, 182]
P2 = [2 ** a for a in range(61)]; P3 = [3 ** c for c in range(40)]
sum2 = {}
for comb in itertools.combinations_with_replacement(range(61), 2):
    sum2.setdefault(sum(P2[a] for a in comb), []).append(min(comb))
REPS = {}
for T in VALS:
    R = set()
    for comb in itertools.combinations_with_replacement(range(40), 2):
        s3 = sum(P3[c] for c in comb)
        for ma in sum2.get(T + s3, []):
            R.add((ma, min(comb)))
    REPS[T] = R
def can(T, v, w):
    return all(a < w + 2 or c < v + 1 for (a, c) in REPS[T])
done = set()
for fn in ("smooth22_a.txt", "smooth22_b.txt", "smooth22_c.txt", "smooth22_d.txt", "smooth22_e.txt"):
    for line in open(fn, encoding="utf-8"):
        m = re.match(r"^(\d+) excludes", line)
        if m: done.add(int(m.group(1)))
gs = set()
for a in range(1, AB + 1):
    A = 2 ** a - 1
    for b in range(1, AB + 1):
        g = ns["strip"](gcd(A, 3 ** b - 1))
        if g > 120000: gs.add(g)
cand = set()
for g in gs:
    for d in ns["divisors"](g):
        if 120000 < d <= 30000000: cand.add(d)
rest = sorted(cand - done)
cnt = {T: [] for T in VALS}
for M in rest:
    v, w = ns["vw"](M)
    for T in VALS:
        if can(T, v, w): cnt[T].append(M)
print("unfinished", len(rest))
for T in VALS:
    print(T, "unfinished moduli able to exclude it:", len(cnt[T]), cnt[T][:3])
