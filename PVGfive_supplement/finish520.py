"""Finish the exponent-520 family for (k,l)=(2,2): test each unfinished modulus only on the values that it can exclude
(condition of Proposition IV.5.27).  Usage: python -I finish520.py WORKERS RUNFILE ...   (environment variable FINISH_FAST=1 uses the class-restricted test of test22_fast.py; FINISH_SKIP = files of earlier finish520 output whose moduli are skipped, separated by ;)"""
import os, sys, time
W = int(sys.argv[1])
RUNS = sys.argv[2:]
sys.argv = ["x"] + RUNS
src = open("complete520.py", encoding="utf-8").read()
# reuse the setup of complete520.py (everything before the final printing)
head = src.split('print("unfinished"')[0]
ns = {"__file__": os.path.abspath("complete520.py"), "__name__": "setup"}
exec(head, ns)
from multiprocessing import Pool
from limits_kl import test
if os.environ.get('FINISH_FAST'):
    from test22_fast import excluded22 as test2
else:
    test2 = lambda M, ts: test(M, ts, 2, 2)
need = {}
import re as _re
SKIPDONE = set()
for _fn in os.environ.get("FINISH_SKIP", "").split(";"):
    if _fn:
        for _line in open(_fn, encoding="utf-8"):
            _m = _re.match(r"^(\d+) tested", _line)
            if _m:
                SKIPDONE.add(int(_m.group(1)))
for T in ns["VALS"]:
    pass
cnt = ns["cnt"]
for T, Ms in cnt.items():
    for M in Ms:
        if M not in SKIPDONE:
            need.setdefault(M, []).append(T)

def work(item):
    M, ts = item
    t0 = time.time()
    return M, ts, test2(M, ts), time.time() - t0

if __name__ == "__main__":
    print("moduli to test:", len(need), "pairs:", sum(len(v) for v in need.values()), flush=True)
    with Pool(W) as pool:
        for M, ts, ex, dt in pool.imap_unordered(work, sorted(need.items())):
            print(M, "tested", ts, "excludes", ex, "%.0fs" % dt, flush=True)
    print("finished")
