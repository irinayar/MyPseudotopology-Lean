"""Check each exclusion (t, M) of sieve23_targeted.py directly with the eventual cycles of sieve23.py."""
import re
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from sieve23 import cycle

cache = {}
bad = 0
for line in open(sys.argv[1], encoding="utf-8"):
    m = re.match(r"(-?\d+) excluded by .* M=(\d+)", line)
    if not m:
        continue
    t, M = int(m.group(1)), int(m.group(2))
    if M not in cache:
        A = cycle(2, M)
        Bs = set(cycle(3, M))
        cache[M] = (A, Bs)
    A, Bs = cache[M]
    tm = t % M
    hit = any(((x - tm) % M) in Bs for x in A)
    print(t, M, "len A", len(A), "len B", len(Bs), "EXCLUDED" if not hit else "NOT EXCLUDED (error)", flush=True)
    bad += hit
print("errors:", bad)
