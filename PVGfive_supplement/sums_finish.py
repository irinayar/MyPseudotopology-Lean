"""Finish the sums sieve: (1) recheck every exclusion of sums_out.txt with full cycles mod M;
(2) test the remaining t against primes p with p-1 divisible by 2^9 or 3^7, p <= PMAX."""
import re
import sys
sys.path.insert(0, __import__("os").path.dirname(__import__("os").path.abspath(__file__)))
from sieve23 import cycle
from sieve23_sums import test


def is_prime(n):
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True

out, PMAX = sys.argv[1], int(sys.argv[2])
errors = 0
left = []
for line in open(out, encoding="utf-8"):
    m = re.match(r"(-?\d+) excluded by .* M=(\d+)", line)
    if m:
        t, M = int(m.group(1)), int(m.group(2))
        A = cycle(2, M)
        B = set(cycle(3, M))
        hit = any(((t - x) % M) in B for x in A)
        errors += hit
        continue
    m = re.match(r"(-?\d+) survives", line)
    if m:
        left.append(int(m.group(1)))
print("rechecked exclusions, errors:", errors, flush=True)
cands = set()
for step in (2 ** 9, 3 ** 7):
    k = 1
    while k * step + 1 <= PMAX:
        if is_prime(k * step + 1):
            cands.add(k * step + 1)
        k += 1
cands = sorted(cands)
print("candidate primes:", len(cands), flush=True)
for t in left:
    for p in cands:
        ok, (j, i) = test(t, p)
        if not ok:
            print(t, "excluded by p=%d j=%d i=%d M=%d" % (p, j, i, (2 ** j) * (3 ** i) * p), flush=True)
            break
    else:
        print(t, "survives these primes", flush=True)
