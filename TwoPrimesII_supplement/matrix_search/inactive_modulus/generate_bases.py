"""Discover short congruence-lattice bases; certificate verification is independent.

Requires SymPy. This generator does not establish the theorem: verify_bases.py
checks the resulting integer data using only the Python standard library.
"""
from pathlib import Path
from fractions import Fraction
from math import prod
import json
import time

from sympy import Matrix, Rational
import sympy
import sympy.polys.matrices.lll as lll_module

# This SymPy version uses math.floor on its rational backend inside LLL.
# On large rationals that conversion lost precision and raised a final size-
# reduction assertion. Replace only the process-local floor function by exact
# numerator/denominator division. No installed library file is changed.
lll_module.mfloor = lambda value: value.numerator // value.denominator

ROOT = Path(__file__).resolve().parent


def pair(value):
    return [value.numerator, value.denominator]


def first_active(prime, D):
    j = 1
    while prime ** (2 * j - 1) < D:
        j += 1
    return j


def make_case(name, D, s, t, digit_prime, modulus_prime, exponent, h, purpose):
    Q = modulus_prime ** exponent
    top = t if digit_prime == 2 else s
    indices = list(range(top - h + 1, top + 1))
    lengths = [2 * (digit_prime ** (2 * j - 1) // D) + 1 for j in indices]
    weights = [pow(digit_prime, (j - 1) ** 2, Q) for j in indices]
    inverse = pow(weights[0], -1, Q)
    initial = [[Q] + [0] * (h - 1)]
    for i in range(1, h):
        initial.append([(-weights[i] * inverse) % Q] + [int(i == j) for j in range(1, h)])
    scale = [(max(lengths) + n - 1) // n for n in lengths]
    scaled = Matrix([[row[j] * scale[j] for j in range(h)] for row in initial])
    start = time.perf_counter()
    reduced, transform = scaled.lll_transform(delta=Rational(3, 4))
    elapsed = time.perf_counter() - start
    assert transform * scaled == reduced
    assert abs(int(transform.det())) == 1
    assert all(int(reduced[i, j]) % scale[j] == 0 for i in range(h) for j in range(h))
    basis = [[int(reduced[i, j]) // scale[j] for j in range(h)] for i in range(h)]
    assert abs(int(Matrix(basis).det())) == Q
    assert all(sum(a * w for a, w in zip(row, weights)) % Q == 0 for row in basis)
    widths = [sum(abs(basis[i][j]) for i in range(h)) for j in range(h)]
    alpha = [Fraction(r - 1, n) for r, n in zip(widths, lengths)]
    lower = prod(max(Fraction(0), 1 - a) for a in alpha)
    upper = prod(1 + a for a in alpha)
    excess = (upper - 1) * (1 - lower)
    return {
        "name": name, "purpose": purpose, "D": D, "p": 2, "q": 3,
        "s": s, "t": t, "digit_prime": digit_prime,
        "modulus_prime": modulus_prime, "modulus_exponent": exponent,
        "Q": Q, "selected_indices": indices, "digit_lengths": lengths,
        "residue_weights": weights, "integer_column_scales": scale,
        "basis_rows": basis, "coordinate_widths": widths,
        "alpha": [pair(a) for a in alpha], "epsilon": pair(sum(alpha)),
        "lower": pair(lower), "upper": pair(upper), "excess_upper": pair(excess),
        "excess_approximation": float(excess), "generator_seconds": elapsed,
    }


def main():
    cases = []
    settings = [(10**4, 17, 22, 2), (10**6, 25, 32, 3), (10**8, 33, 42, 4)]
    for D, s, t, h in settings:
        aq = first_active(3, D) - 1
        ap = first_active(2, D) - 1
        cases.append(make_case(f"D{D}_p_mod_inactive_q", D, s, t, 2, 3, aq * aq, h,
                               "Controls all actual characters of conductor dividing g_q."))
        cases.append(make_case(f"D{D}_q_mod_inactive_p", D, s, t, 3, 2, ap * ap, h,
                               "Controls q marginal modulo g_p; input for parent's inverse-g_p band theorem."))
    for D, s, t, a, h in [(10**4, 17, 22, 60, 12), (10**6, 25, 32, 200, 20),
                           (10**8, 33, 42, 300, 14), (10**8, 33, 42, 350, 24)]:
        cases.append(make_case(f"D{D}_p_mod_3pow{a}", D, s, t, 2, 3, a, h,
                               "Controls an enlarged actual conductor sector beyond the inactive q subgroup."))
    output = {
        "status": "EXACT FINITE CERTIFICATES; NOT AN ALL-SCALE PROOF",
        "generator": "SymPy exact scaled LLL, process-local exact-floor correction",
        "sympy_version": sympy.__version__,
        "verification": "Run verify_bases.py; verifier has no SymPy dependency.",
        "cases": cases,
    }
    (ROOT / "basis_certificates.json").write_text(json.dumps(output, indent=2) + "\n")
    for c in cases:
        print(c["name"], "h=", len(c["selected_indices"]), "Qbits=", c["Q"].bit_length(),
              "excess<=", c["excess_approximation"])


if __name__ == "__main__":
    main()
