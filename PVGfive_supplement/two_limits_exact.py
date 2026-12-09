"""Which t with |t| <= 300 (t = 2, 4, 6 mod 8) are exact values 2^a + 2^b - 3^c - 3^d, and with which exponents?
Compares with the survivors of the two-limit test (file with the survivor list on its second line).
Usage: python -I two_limits_exact.py SURVIVORS_FILE AMAX CMAX
"""
import sys, ast
surv_file, AMAX, CMAX = sys.argv[1], int(sys.argv[2]), int(sys.argv[3])
lines = open(surv_file).read().splitlines()
surv = None
for i, l in enumerate(lines):
    if "survivors" in l:
        surv = ast.literal_eval(lines[i + 1]); break
allowed = [t for t in range(-300, 301) if t % 8 in (2, 4, 6)]
rep = {}
for a in range(AMAX + 1):
    for b in range(a, AMAX + 1):
        for c in range(CMAX + 1):
            for d in range(c, CMAX + 1):
                t = 2**a + 2**b - 3**c - 3**d
                if -300 <= t <= 300 and t % 8 in (2, 4, 6):
                    key = (min(a, b), min(c, d))
                    if t not in rep or key > rep[t][0]:
                        rep[t] = (key, (a, b, c, d))
S = set(surv)
print("allowed", len(allowed), "survivors", len(S))
print("survivors with an exact representation:", sum(1 for t in S if t in rep), "without:", sorted(t for t in S if t not in rep))
print("excluded values with an exact representation:", sum(1 for t in allowed if t not in S and t in rep))
for t in sorted(S):
    print(t, rep.get(t, ("none",))[-1] if t in rep else "none", "min exps", rep[t][0] if t in rep else "-")
print("--- excluded with representation (t, best exps):")
print([(t, rep[t][1]) for t in allowed if t not in S and t in rep][:60])
