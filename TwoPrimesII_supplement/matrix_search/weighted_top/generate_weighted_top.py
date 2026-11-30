"""Try an actual top-digit lattice certificate, using the shared backend read-only."""
from pathlib import Path
from fractions import Fraction as F
from math import prod
import hashlib
import json
import subprocess
import sys
import time

sys.set_int_max_str_digits(0)
HERE = Path(__file__).resolve().parent
JOINT = HERE.parent / "joint_lattice"


def main():
    divisor = int(sys.argv[1]) if len(sys.argv) > 1 else 3
    old_path = JOINT / "joint_gmp_float_D1000000000000_s64_t81_h99.json"
    old_bytes = old_path.read_bytes()
    old = json.loads(old_bytes)
    D, s, t, Q = (old[k] for k in ("D", "s", "t", "Q"))
    J = D // divisor
    assert 1 <= J <= D
    v = 2 ** (t * t)
    lower_digits = old["selected_digits"]
    lengths = [d["N"] for d in lower_digits] + [J]
    weights = [pow(d["prime"], (d["j"] - 1) ** 2, Q) for d in lower_digits] + [v % Q]
    h = len(lengths)
    inv = pow(weights[0], -1, Q)
    original = [[Q] + [0] * (h - 1)] + [
        [(-weights[i] * inv) % Q] + [int(i == j) for j in range(1, h)]
        for i in range(1, h)]
    scales = [(max(lengths) + n - 1) // n for n in lengths]
    scaled = [[row[j] * scales[j] for j in range(h)] for row in original]
    source = f"{h} 3 4\n" + "\n".join(" ".join(map(str, row)) for row in scaled) + "\n"
    stem = f"weighted_top_D{D}_J{J}_h{h}"
    print("starting", stem, "modulus bits", Q.bit_length(), flush=True)
    start = time.monotonic()
    with (HERE / (stem + ".log")).open("w") as log:
        result = subprocess.run([str(JOINT / "gmp_float_lll")], input=source, text=True,
                                stdout=subprocess.PIPE, stderr=log, check=True)
    lines = result.stdout.splitlines()
    assert int(lines[0]) == h and len(lines) == h + 1
    reduced = [list(map(int, line.split())) for line in lines[1:]]
    assert all(len(row) == h for row in reduced)
    assert all(reduced[i][j] % scales[j] == 0 for i in range(h) for j in range(h))
    basis = [[reduced[i][j] // scales[j] for j in range(h)] for i in range(h)]
    assert all(sum(x * w for x, w in zip(row, weights)) % Q == 0 for row in basis)
    widths = [sum(abs(basis[i][j]) for i in range(h)) for j in range(h)]
    alpha = [F(r - 1, n) for r, n in zip(widths, lengths)]
    lower = prod(max(F(0), 1 - x) for x in alpha)
    upper = prod(1 + x for x in alpha)
    E_J = (upper - 1) * (1 - lower)
    E_0 = F(*old["E"])
    K_0 = D * (2 * D * D + 1) // 3
    beta = F((J - 1) * J * (2 * J - 1), 3 * K_0)
    weighted = beta * E_0 + (1 - beta) * min(E_0, E_J)
    pair = lambda x: [x.numerator, x.denominator]
    out = {"D": D, "s": s, "t": t, "Q": Q, "J": J, "h": h,
           "lower_selected_digits": lower_digits, "weights": weights, "lengths": lengths,
           "scales": scales, "basis": basis, "widths": widths,
           "alpha": [pair(x) for x in alpha], "lower": pair(lower), "upper": pair(upper),
           "E_J": pair(E_J), "E_0": pair(E_0), "beta": pair(beta), "weighted_excess_upper": pair(weighted),
           "E_J_approx": float(E_J), "weighted_excess_approx": float(weighted),
           "base_certificate": old_path.name, "base_sha256": hashlib.sha256(old_bytes).hexdigest(),
           "generator_seconds": time.monotonic() - start,
           "status": "PENDING independent exact determinant and scope verification",
           "generator": "Read-only invocation of shared C++ GMP backend; high-precision floating GSO, exact integer row operations"}
    (HERE / (stem + ".json")).write_text(json.dumps(out, indent=2) + "\n")
    print("done", stem, "E_J", float(E_J), "weighted excess", float(weighted),
          "epsilon", float(sum(alpha)), "seconds", out["generator_seconds"], flush=True)


if __name__ == "__main__":
    main()
