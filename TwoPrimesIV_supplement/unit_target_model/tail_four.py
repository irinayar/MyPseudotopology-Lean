"""Upper tail of q at the start of each stretch, four bases, D = 1.  Run with python -I tail_four.py UNIT_TARGET_FOUR_PATH [YMAX].

UNIT_TARGET_FOUR_PATH is the path of unit_target_four.py; its functions stretches() and least_solution() are used
unchanged.  For every stretch of constant P_i with 5 < Y < YMAX the value q = m e^{-s/3} at the start s of the stretch (the
largest q on the stretch) is computed.  Printed for each set of bases: the number N of stretches, and for Q = 0.5, 1, 1.5,
2, 3, 4 the part of the stretches with q > Q.  Finitely many heights; no exponent is claimed.
"""
import importlib.util
import math
import sys


def load(path):
    spec = importlib.util.spec_from_file_location("unit_target_four", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    ut = load(sys.argv[1])
    ymax = int(sys.argv[2]) if len(sys.argv) > 2 else 400
    for bases in ut.BASES:
        qs = []
        for s, e, P in ut.stretches(bases, ymax):
            qs.append(math.exp(math.log(ut.least_solution(P, 1)) - s / 3))
        n = len(qs)
        print("bases %s: %d stretches, largest q %.3f" % (bases, n, max(qs)), flush=True)
        for Q in (0.5, 1, 1.5, 2, 3, 4):
            k = sum(1 for q in qs if q > Q)
            print("  Q = %.1f: part with q > Q = %.4f (%d)" % (Q, k / n, k), flush=True)


main()
