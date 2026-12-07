"""Finite check (TwoPrimesVI, Corollary perbase): for s pairwise coprime bases (lambda = 1 for a single base, 0 for a set of
two or more) and ratios R_i > 1, the largest value over all partitions of
    v(Q) = sum_G lambda(G) - sum_G max_{i in G} R_i + max_i R_i
is max(s - sum R_i + max R_i, 0). Random R_i in (1, 2.5), s = 2..7, all partitions (Bell numbers up to 877)."""
import random


def partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for p in partitions(rest):
        for i in range(len(p)):
            yield p[:i] + [[first] + p[i]] + p[i + 1:]
        yield [[first]] + p


random.seed(20261206)
worst = 0.0
trials = 0
for s in range(2, 8):
    parts = list(partitions(list(range(s))))
    for _ in range(300 if s < 7 else 60):
        R = [1 + 1.5 * random.random() for _ in range(s)]
        Rs = max(R)
        best = max(sum(1 if len(G) == 1 else 0 for G in P) - sum(max(R[i] for i in G) for G in P) + Rs for P in parts)
        formula = max(s - sum(R) + Rs, 0.0)
        worst = max(worst, abs(best - formula))
        trials += 1
    print("s =", s, "partitions:", len(parts))
print("trials:", trials, " largest difference between the maximum and the formula:", worst)
