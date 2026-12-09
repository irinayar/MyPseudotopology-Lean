import sys, os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from limits_kl import test
from multiprocessing import Pool
K, L_, LO, HI, W = map(int, sys.argv[1:6]); TS = [int(x) for x in sys.argv[6].split(",")]
def work(m): return m, test(m, TS, K, L_)
if __name__ == "__main__":
    first = {}
    with Pool(W) as p:
        for m, ex in p.imap(work, [m for m in range(LO + 1, HI + 1) if m % 2 and m % 3], chunksize=4):
            for t in ex:
                if t not in first: first[t] = m
    print("k=%d l=%d, M' in (%d, %d]: survivors" % (K, L_, LO, HI), [t for t in TS if t not in first])
    print("excluded:", sorted(first.items()))
