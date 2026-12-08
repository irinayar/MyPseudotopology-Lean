"""Stage 3 for exact t = 2^a + sign*3^b: test primes p (ascending, up to PMAX) with v2(p-1) >= a-2 or v3(p-1) >= b-1,
generated as p = k*2^(a-2)+1 and p = k*3^(b-1)+1.  Usage: python stage3_exact.py SIGN PMAX t1 t2 ..."""
import sys
import os
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
import sieve23_targeted as td
import sieve23_sums as ts
from full_pipeline import is_prime

sign = int(sys.argv[1])
PMAX = int(sys.argv[2])
test = td.test if sign < 0 else ts.test
for t in (int(x) for x in sys.argv[3:]):
    rep = [(a, b) for a in range(1, 70) for b in range(0, 45) if 2 ** a + sign * 3 ** b == t]
    if not rep:
        print(t, "not exact", flush=True)
        continue
    a, b = rep[0]
    cands = set()
    for step in (2 ** max(a - 2, 1), 3 ** max(b - 1, 1)):
        k = 1
        while k * step + 1 <= PMAX:
            if is_prime(k * step + 1) and k * step + 1 > 3:
                cands.add(k * step + 1)
            k += 1
    for p in sorted(cands):
        ok, (j, i) = test(t, p)
        if not ok:
            print(t, "= 2^%d %s 3^%d excluded by p=%d j=%d i=%d" % (a, "-" if sign < 0 else "+", b, p, j, i), flush=True)
            break
    else:
        print(t, "= 2^%d %s 3^%d survives primes up to %d" % (a, "-" if sign < 0 else "+", b, PMAX), flush=True)
