"""Recheck every exclusion of a full_pipeline.py run: for each stage-1 survivor find the first p <= 20000 that
excludes it, or take the excluding prime from the given stage-3 output files; then confirm with check_one.py.
Usage: python recheck2.py PIPE_OUT SIGN STAGE3_FILE [STAGE3_FILE ...]"""
import ast
import os
import re
import subprocess
import sys
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sieve23_targeted import primes_upto
import sieve23_targeted as td
import sieve23_sums as ts

out, sign = sys.argv[1], int(sys.argv[2])
known = {}
for f in sys.argv[3:]:
    for line in open(f, encoding="utf-8"):
        m = re.match(r"(-?\d+) .*excluded by p=(\d+)", line)
        if m:
            known[int(m.group(1))] = int(m.group(2))
txt = open(out, encoding="utf-8").read()
surv = ast.literal_eval(re.search(r"stage 1 survivors: \d+ (\[.*?\])", txt).group(1))
test = td.test if sign < 0 else ts.test
ps = [p for p in primes_upto(20000) if p > 3]
here = os.path.dirname(os.path.abspath(__file__))
bad = 0
missing = []
for t in surv:
    cand = ps + ([known[t]] if t in known else [])
    for p in cand:
        ok, (j, i) = test(t, p)
        if not ok:
            r = subprocess.run([sys.executable, os.path.join(here, "check_one.py"), str(t), str(p), str(j), str(i), str(sign)],
                               capture_output=True, text=True).stdout.strip()
            good = r.endswith("solutions mod p: 0")
            bad += not good
            print(("OK  " if good else "BAD ") + r, flush=True)
            break
    else:
        missing.append(t)
        print("NOT EXCLUDED", t, flush=True)
print("survivors:", len(surv), "bad:", bad, "not excluded:", missing)
