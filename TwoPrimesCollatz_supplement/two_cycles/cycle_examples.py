"""Examples of cycles of the maps n -> q n + e (n odd), n -> n/2 (n even), written out in full; and a check that no n < N0 lies on a cycle
other than 1 -> 4 -> 2 -> 1 for q = 3, e = +1 (n -> 3n+1).  Usage: python -I cycle_examples.py N0"""
import sys
def full(q, e, start):
    seq = [start]; n = start
    while True:
        n = q * n + e if n % 2 else n // 2
        if n == start: return seq
        seq.append(n)
for q, e, s in ((3, 1, 1), (5, 1, 13), (5, 1, 17), (3, -1, 5), (3, -1, 17), (181, 1, 35), (181, 1, 27)):
    c = full(q, e, s)
    print("q=%d e=%+d start %d: length %d, odd elements %s" % (q, e, s, len(c), [x for x in c if x % 2]))
    if len(c) <= 40: print("   ", " -> ".join(map(str, c + [s])))
N0 = int(sys.argv[1])
bad = []
for n in range(2, N0):
    m = n
    while m >= n:
        m = 3 * m + 1 if m % 2 else m // 2
        if m == n: bad.append(n); break
print("n <", N0, ": cycles of n -> 3n+1 other than the one through 1 found:", bad)
