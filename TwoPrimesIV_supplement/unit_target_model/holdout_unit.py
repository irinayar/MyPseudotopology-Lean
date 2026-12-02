"""Out-of-sample test of the heuristic for q (three bases, D = 1) on the block [1024, 2048].  Run with python -I.

Usage: python -I holdout_unit.py UNIT_TARGET_PATH

The constants c of the tail "part of the stretches with q > Q is about c/Q^2" were taken from the data with Y < 1200
(tail_unit.py): c = 0.083, 0.059, 0.071 for the bases (2,3,5), (3,5,7), (2,5,7).  For N stretches of the block [1024, 2048]
the heuristic with independent stretches says: P(largest q <= x) = exp(-c N / x^2), so the median of the largest q is
sqrt(c N / ln 2) and 80 per cent of the values lie between sqrt(c N / ln 10) and sqrt(c N / ln(10/9)).  These predictions are
printed first, then the stretches of [1024, 2048] are computed with the functions of unit_target.py, unchanged, and for each
set of bases: N, the largest q at the start of a stretch, Q^2 times the part with q > Q for Q = 1, 2, 3, 4, 6, and the part of
the heights with q < delta.  Finitely many heights; nothing is proved.
"""
import importlib.util
import math
import sys

C = {(2, 3, 5): 0.083, (3, 5, 7): 0.059, (2, 5, 7): 0.071}
LO, HI = 1024, 2048


def load(path):
    spec = importlib.util.spec_from_file_location("unit_target", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    ut = load(sys.argv[1])
    blocks = {b: [(s, e, P) for s, e, P in ut.stretches(b, HI) if s >= LO and e <= HI] for b in ut.BASES}
    print("predictions for the block [%d, %d] (made before the computation of the block)" % (LO, HI))
    for b in ut.BASES:
        n, c = len(blocks[b]), C[b]
        print("  bases %s: N = %d, median of largest q %.1f, 80 per cent range %.1f to %.1f"
              % (b, n, math.sqrt(c * n / math.log(2)), math.sqrt(c * n / math.log(10)), math.sqrt(c * n / math.log(10 / 9))),
              flush=True)
    for b in ut.BASES:
        data = []
        for s, e, P in blocks[b]:
            logm = math.log(ut.least_solution(P, 1))
            data.append((s, e, logm, math.exp(logm - s / 2)))
        n = len(data)
        print("bases %s: N = %d, largest q %.3f" % (b, n, max(d[3] for d in data)), flush=True)
        for Q in (1, 2, 3, 4, 6):
            k = sum(1 for d in data if d[3] > Q)
            print("  Q = %d: Q^2 * part with q > Q = %.3f (%d)" % (Q, Q * Q * k / n, k), flush=True)
        total = sum(e - s for s, e, _, _ in data)
        for delta in ut.DELTAS:
            m = 0.0
            for s, e, logm, _ in data:
                low = max(s, 2 * (logm - math.log(delta)))
                if low < e:
                    m += e - low
            print("  delta %.2f: part of the heights with q < delta: %.4f" % (delta, m / total), flush=True)


main()
