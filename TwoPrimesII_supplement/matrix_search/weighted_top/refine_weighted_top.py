"""Improve a saved top-digit basis by exact row additions chosen numerically."""
from pathlib import Path
from fractions import Fraction as F
from math import prod
import hashlib
import json
import sys
import time
import numpy as np
from verify_weighted_identity import exact_mixture_bound

sys.set_int_max_str_digits(0)
HERE = Path(__file__).resolve().parent
JOINT = HERE.parent / "joint_lattice"
path = Path(sys.argv[1]) if len(sys.argv) > 1 else HERE / "weighted_top_D1000000000000_J333333333333_h100.json"
raw = path.read_bytes()
c = json.loads(raw)
B = [row[:] for row in c["basis"]]
lengths = c["lengths"]
h = len(lengths)
normalized = np.array(B, dtype=float) / np.array(lengths, dtype=float)[None, :]
operations = []
start = time.monotonic()
for sweep in range(100):
    changed = False
    for i in range(h):
        best = (float(np.abs(normalized[i]).sum()), None, None)
        for sign in (-1, 1):
            scores = np.abs(normalized[i][None, :] + sign * normalized).sum(axis=1)
            scores[i] = np.inf
            j = int(np.argmin(scores))
            if float(scores[j]) < best[0] - 1e-14:
                best = (float(scores[j]), j, sign)
        if best[1] is not None:
            _, j, sign = best
            B[i] = [x + sign * y for x, y in zip(B[i], B[j])]
            normalized[i] = np.array(B[i], dtype=float) / np.array(lengths, dtype=float)
            operations.append([i, j, sign])
            changed = True
    if not changed:
        break
widths = [sum(abs(B[i][j]) for i in range(h)) for j in range(h)]
alpha = [F(r - 1, n) for r, n in zip(widths, lengths)]
lower = prod(max(F(0), 1 - x) for x in alpha)
upper = prod(1 + x for x in alpha)
EJ = (upper - 1) * (1 - lower)
assert EJ <= F(*c["E_J"])
base_path = JOINT / "joint_gmp_float_D1000000000000_s64_t81_h99_l1.json"
base_bytes = base_path.read_bytes()
base = json.loads(base_bytes)
E0 = F(*base["E"])
Ustar = prod(1 + x for x in alpha[:-1])
Lstar = prod(max(F(0), 1 - x) for x in alpha[:-1])
a = widths[-1] - 1
weighted, threshold = exact_mixture_bound(c["D"], E0, Ustar, Lstar, a)
beta = F(*c["beta"])
threshold_bound = beta * E0 + (1 - beta) * min(E0, EJ)
assert weighted <= threshold_bound
pair = lambda x: [x.numerator, x.denominator]
c.update(basis=B, widths=widths, alpha=[pair(x) for x in alpha], lower=pair(lower), upper=pair(upper),
         E_J=pair(EJ), E_0=pair(E0), E_J_approx=float(EJ), weighted_excess_upper=pair(weighted),
         weighted_excess_approx=float(weighted), threshold_weighted_upper=pair(threshold_bound),
         Ustar=pair(Ustar), Lstar=pair(Lstar), top_width_minus_one=a, first_improving_length=threshold,
         parent_certificate=path.name, parent_sha256=hashlib.sha256(raw).hexdigest(),
         exact_row_additions=operations, base_certificate=base_path.name,
         base_sha256=hashlib.sha256(base_bytes).hexdigest(),
         refinement_seconds=time.monotonic() - start,
         status="PENDING independent exact determinant and scope verification; no energy conclusion yet")
destination = path.with_name(path.stem + "_l1.json")
destination.write_text(json.dumps(c, indent=2) + "\n")
print(destination.name, "row additions", len(operations), "EJ", float(EJ), "E0", float(E0),
      "weighted excess", float(weighted), "threshold", threshold, "epsilon", float(sum(alpha)))
