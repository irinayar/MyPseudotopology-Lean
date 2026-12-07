"""For every stage-1 survivor in a full_pipeline.py output, find the first excluding modulus 2^j 3^i p and recheck
it with the independent computation of check_one.py.  Usage: python recheck_all.py OUT SIGN P2 P3"""
import ast
import re
import subprocess
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from sieve23_targeted import primes_upto
import sieve23_targeted as td
import sieve23_sums as ts
from full_pipeline import is_prime

out, sign, P2, P3 = sys.argv[1], int(sys.argv[2]), int(sys.argv[3]), int(sys.argv[4])
txt = open(out, encoding="utf-8").read()
surv = ast.literal_eval(re.search(r"stage 1 survivors: \d+ (\[.*?\])", txt).group(1))
test = td.test if sign < 0 else ts.test
ps = [p for p in primes_upto(P2) if p > 3]
cands = set()
for step in (2 ** 9, 3 ** 7):
    k = 1
    while k * step + 1 <= P3:
        if is_prime(k * step + 1):
            cands.add(k * step + 1)
        k += 1
ps = ps + sorted(c for c in cands if c > P2)
here = os.path.dirname(os.path.abspath(__file__))
bad = 0
for t in surv:
    for p in ps:
        ok, (j, i) = test(t, p)
        if not ok:
            r = subprocess.run([sys.executable, os.path.join(here, "check_one.py"), str(t), str(p), str(j), str(i), str(sign)],
                               capture_output=True, text=True).stdout.strip()
            good = r.endswith("solutions mod p: 0")
            bad += not good
            print(("OK  " if good else "BAD ") + r, flush=True)
            break
    else:
        print("NOT EXCLUDED", t, flush=True)
print("bad:", bad)
