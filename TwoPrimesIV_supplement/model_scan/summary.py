"""Summary of the model scan: one line per D and base; D which is a power of 2 or of the other prime is left out.
Usage: python -I summary.py run.txt"""
import re, sys

rows = {3: [], 7: []}
bad = []
for line in open(sys.argv[1], encoding="utf-8", errors="replace"):
    m = re.match(r"D=(\d+) l=(\d+) .*combos=(\d+) .*C>2: (\d+), best C=([\d.]+) WORST C=([\d.]+)", line)
    if not m:
        bad.append(line.strip())
        continue
    D, l, combos, above2 = int(m[1]), int(m[2]), int(m[3]), int(m[4])

    def is_power(n, p):
        while n % p == 0:
            n //= p
        return n == 1

    if is_power(D, 2) or is_power(D, l):
        continue
    rows[l].append((float(m[6]), D, combos, above2))
for l, r in rows.items():
    worst = max(r)
    print("pair {2,%d}: regular D %d, with a combination %d, combinations %d, above 2: %d, largest C %.3f at D=%d, fewest combinations %d"
          % (l, len(r), sum(1 for x in r if x[2] > 0), sum(x[2] for x in r), sum(x[3] for x in r), worst[0], worst[1], min(x[2] for x in r)))
print("unparsed lines:", len(bad), bad[:3])
