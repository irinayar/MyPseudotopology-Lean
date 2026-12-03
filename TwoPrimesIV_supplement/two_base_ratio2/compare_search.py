"""Compare the exact criterion with the exact search for change-free intervals, pair by pair."""
import math
import os
import sys

sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from change_free_intervals import pieces, search          # noqa: E402
from exact_criterion import violation, h_value             # noqa: E402

LIMIT = int(sys.argv[1])
pairs = [(p, q) for p in range(2, 8) for q in range(p + 1, 14) if math.gcd(p, q) == 1]
pairs += [(7, 15), (7, 50), (13, 14)]
for p, q in pairs:
    found, tried, top = [], 0, 0.0
    for Y in pieces(p, q, 40.0):
        n, m = int(Y / math.log(p)), int(Y / math.log(q))
        M, N = int(2 * Y / math.log(p)), int(2 * Y / math.log(q))
        if n < 2 or m < 1:
            continue
        if p ** n > LIMIT:
            break
        tried += 1
        top = Y
        if search(p, q, n, M, m, N) is not None:
            found.append(round(Y, 2))
    sat = violation(p, q) is None
    flag = "" if sat != bool(found) else ("   <-- criterion holds, intervals found" if sat else "   <-- criterion fails, none found")
    print((p, q), "h=%d" % h_value(p, q), "criterion holds" if sat else "criterion fails",
          "| pieces %d to Y=%.2f, change-free %d, last %s" % (tried, top, len(found), found[-2:]), flag)
