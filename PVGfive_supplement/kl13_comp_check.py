"""Check kl13_comp.passes against limits_kl.test for (1,3) on small moduli and several t."""
import sys, os
sys.argv = ["x", "0", "1", "1", "1", "100000", "1"]
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import kl13_comp
from limits_kl import test
bad = n = 0
for M in [5, 7, 11, 13, 17, 19, 85, 73, 247, 365, 511, 949, 1897, 2981, 5299, 6481, 9841]:
    for t in range(-99, 100, 2):
        kl13_comp.T = t
        res, v, w = kl13_comp.passes(M)
        ex = bool(test(M, [t], 1, 3))
        n += 1
        if res is None or (res is False) != ex:
            bad += 1
            print("DISAGREE", M, t, res, ex)
print("pairs", n, "disagreements", bad)
