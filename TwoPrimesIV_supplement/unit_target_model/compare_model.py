"""Compare the random-coset model with the computed parts of the heights with q < delta, all D.  Run with python -I.

Usage: python -I compare_model.py random_model_unit_output.txt ../unit_target/output_D1.txt ../unit_target/output_D2.txt ...

The first file is the output of random_model_unit.py or random_model_general.py (model part of the heights with q < delta
for the sets of bases); the others are outputs of unit_target.py (three bases) or unit_target_four.py (four bases) for
D = 1, 2, 3, 6, 30 or D = 1, 2, 6.  The sets of bases of the outputs must occur in the model file.  For each delta the
program prints the computed part divided by the model part for every (bases, D), and the smallest, the largest and the
mean of these ratios.  A comparison only; nothing is proved.
"""
import re
import sys


def parse_model(path):
    out, cur = {}, None
    for line in open(path):
        m = re.match(r"bases \(([0-9, ]+)\): model", line)
        if m:
            cur = m.group(1)
            out[cur] = {}
            continue
        m = re.match(r"\s+delta ([0-9.]+): ([0-9.]+)", line)
        if m and cur:
            out[cur][m.group(1)] = float(m.group(2))
    return out


def parse_computed(path):
    out, cur = {}, None
    for line in open(path):
        m = re.match(r"bases \(([0-9, ]+)\), D = (\d+):", line)
        if m:
            cur = (m.group(1), int(m.group(2)))
            out[cur] = {}
            continue
        m = re.match(r"\s+delta ([0-9.]+): part of the heights with q < delta: ([0-9.]+)", line)
        if m and cur:
            out[cur][m.group(1)] = float(m.group(2))
    return out


def main():
    model = parse_model(sys.argv[1])
    computed = {}
    for p in sys.argv[2:]:
        computed.update(parse_computed(p))
    deltas = sorted({d for v in model.values() for d in v}, key=float, reverse=True)
    print("cases:", len(computed))
    for d in deltas:
        ratios = []
        for (b, D), v in sorted(computed.items(), key=lambda kv: (kv[0][1], kv[0][0])):
            if d in v and b in model:
                ratios.append(v[d] / model[b][d])
        print("delta %s: ratio computed/model: min %.3f, max %.3f, mean %.3f (%d cases)"
              % (d, min(ratios), max(ratios), sum(ratios) / len(ratios), len(ratios)))
    for (b, D), v in sorted(computed.items(), key=lambda kv: (kv[0][1], kv[0][0])):
        print("  bases (%s), D = %d: %s" % (b, D, ", ".join("%s: %.3f" % (d, v[d] / model[b][d]) for d in deltas)))


main()
