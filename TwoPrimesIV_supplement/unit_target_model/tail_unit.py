"""Upper tail of q at the start of each stretch, three bases, D = 1.  Run with python -I tail_unit.py UNIT_TARGET_PATH [YMAX].

UNIT_TARGET_PATH is the path of unit_target.py (the program of the three-base criterion computation, in the same
directory of the supplement); its functions stretches() and least_solution() are used unchanged.  For every stretch of
constant P_i with 5 < Y < YMAX the value q = m e^{-s/2} at the start s of the stretch (the largest q on the stretch)
is computed.  Printed: the number N of stretches, the part of them with q > Q for Q = 1, 2, 3, 4, 6, 8, and Q^2 times
that part.  If a large q comes from a lattice of relations with a very short vector, the part with q > Q is about
c / Q^2 with a constant c (a heuristic; nothing is proved).  Also the largest q in blocks [A,2A] against sqrt(c_hat N), with c_hat = 4 * (part with q > 2) pooled over all stretches.
"""
import importlib.util
import math
import sys


def load(path):
    spec = importlib.util.spec_from_file_location("unit_target", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    return mod


def main():
    ut = load(sys.argv[1])
    ymax = int(sys.argv[2]) if len(sys.argv) > 2 else 1200
    QS = (1, 2, 3, 4, 6, 8)
    for bases in ut.BASES:
        data = []
        for s, e, P in ut.stretches(bases, ymax):
            logm = math.log(ut.least_solution(P, 1))
            data.append((s, e, math.exp(logm - s / 2)))
        n = len(data)
        print("bases %s: %d stretches" % (bases, n), flush=True)
        for Q in QS:
            k = sum(1 for _, _, q in data if q > Q)
            print("  Q = %d: part with q > Q = %.4f (%d), Q^2 * part = %.3f" % (Q, k / n, k, Q * Q * k / n), flush=True)
        c = 4.0 * sum(1 for _, _, q in data if q > 2) / n          # pooled c_hat from the part with q > 2
        print("  pooled c_hat = 4 * part with q > 2 = %.3f" % c, flush=True)
        A = 8
        while 2 * A <= ymax:
            qs = [q for s, e, q in data if s >= A and e <= 2 * A]
            if qs:
                print("  block [%d,%d]: N = %d, largest q %.3f, sqrt(c_hat N) %.2f"
                      % (A, 2 * A, len(qs), max(qs), math.sqrt(c * len(qs))), flush=True)
            A *= 2


main()
