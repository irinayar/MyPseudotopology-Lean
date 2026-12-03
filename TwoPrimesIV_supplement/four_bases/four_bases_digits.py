"""Shares of short heights to more digits, and where the last interval without one begins.
Usage: python -I four_bases_digits.py PATH_TO_four_bases.py"""
import importlib.util
import math
import sys

spec = importlib.util.spec_from_file_location("fb", sys.argv[1])
fb = importlib.util.module_from_spec(spec)
spec.loader.exec_module(fb)

for bases in fb.BASES:
    data = [(s, e, math.log(fb.shortest_sup(P))) for s, e, P in fb.stretches(bases, 600)]
    total = data[-1][1] - data[0][0]
    for delta in fb.DELTAS:
        shift = math.log(delta)
        measure, last_end = 0.0, data[0][0]
        for s, e, logh in data:
            low = max(s, 3 * (logh - shift))
            if low >= e:
                continue
            measure += e - low
            last_end = e
        part = measure / total
        print(bases, delta, "share %.7f share/delta^3 %.5f first %.4f last interval begins %.3f"
              % (part, part / delta ** 3, data[0][0], last_end), flush=True)
