"""For odd q, cycles of T_q (odd n -> (q n + 1)/2^v) found by orbit search: all odd starts n <= N0, at most MAXSTEP odd steps,
abandoned when the value exceeds CAP.  A repeated value is a cycle (reported by its least element, with the number A of odd elements and the
number L of halvings).  This finds only cycles which are reached from a small start (all cycles with an element <= N0 are found, provided
the orbit stays below CAP and MAXSTEP on the way to the cycle; cycles whose elements are all larger are not seen).
Usage: python -I cycles_by_q.py QMAX N0 [workers] [SIGN]   (SIGN = 1: T_q, qn+1 (default); SIGN = -1: U_q, qn-1)"""
import sys
from multiprocessing import Pool
CAP = 10 ** 30
MAXSTEP = 400
N0 = int(sys.argv[2])
SIGN = int(sys.argv[4]) if len(sys.argv) > 4 else 1

def one(q):
    found = {}
    seen_global = {}
    for n0 in range(1, N0 + 1, 2):
        n = n0; path = {}; k = 0
        while n <= CAP and k < MAXSTEP:
            if n in path:
                # cycle: from path[n] on
                cyc = []
                m = n
                L = 0
                while True:
                    x = q * m + SIGN
                    v = (x & -x).bit_length() - 1
                    cyc.append(m); L += v
                    m = x >> v
                    if m == n: break
                key = min(cyc)
                found[key] = (len(cyc), L)
                break
            path[n] = k; k += 1
            x = q * n + SIGN
            n = x >> ((x & -x).bit_length() - 1)
    return q, found

if __name__ == "__main__":
    QMAX = int(sys.argv[1]); W = int(sys.argv[3]) if len(sys.argv) > 3 else 4
    with Pool(W) as p:
        res = sorted(p.imap_unordered(one, range(3, QMAX + 1, 2), chunksize=1))
    for q, f in res:
        print(("U" if SIGN == -1 else "T") + "_q=%d: %s" % (q, "no cycle found" if not f else "; ".join("min %d (A=%d, L=%d)" % (m, a, L) for m, (a, L) in sorted(f.items()))))
