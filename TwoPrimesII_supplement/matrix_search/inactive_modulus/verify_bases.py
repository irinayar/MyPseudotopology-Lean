"""Independent exact verification of the lattice-box certificates (stdlib only)."""
from pathlib import Path
from fractions import Fraction as F
from itertools import product
from math import prod, gcd
import json

ROOT = Path(__file__).resolve().parent

DISPLAY_BOUNDS = {
    "D10000_p_mod_inactive_q": F("7.418e-10"),
    "D10000_q_mod_inactive_p": F("5.679e-8"),
    "D1000000_p_mod_inactive_q": F("3.176e-13"),
    "D1000000_q_mod_inactive_p": F("8.797e-13"),
    "D100000000_p_mod_inactive_q": F("1.842e-16"),
    "D100000000_q_mod_inactive_p": F("2.233e-17"),
    "D10000_p_mod_3pow60": F("0.000045301"),
    "D1000000_p_mod_3pow200": F("0.017746"),
    "D100000000_p_mod_3pow300": F("0.001693"),
    "D100000000_p_mod_3pow350": F("0.004392"),
}


def determinant(rows):
    """Fraction-free Bareiss elimination, including exact-division checks."""
    a = [list(row) for row in rows]
    n = len(a)
    assert n and all(len(row) == n for row in a)
    if n == 1:
        return a[0][0]
    previous, sign = 1, 1
    for k in range(n - 1):
        if not a[k][k]:
            pivot_row = next((i for i in range(k + 1, n) if a[i][k]), None)
            if pivot_row is None:
                return 0
            a[k], a[pivot_row] = a[pivot_row], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                numerator = pivot * a[i][j] - a[i][k] * a[k][j]
                assert numerator % previous == 0
                a[i][j] = numerator // previous
            a[i][k] = 0
        previous = pivot
    return sign * a[-1][-1]


def bounds(basis, lengths):
    h = len(lengths)
    widths = [sum(abs(basis[i][j]) for i in range(h)) for j in range(h)]
    alpha = [F(r - 1, n) for r, n in zip(widths, lengths)]
    assert all(a >= 0 for a in alpha)
    lower = prod(max(F(0), 1 - a) for a in alpha)
    upper = prod(1 + a for a in alpha)
    excess = (upper - 1) * (1 - lower)
    return widths, alpha, lower, upper, excess


def log_interval_fraction(x, terms=80):
    """Exact atanh-series enclosure for positive rational x >= 1."""
    x = F(x)
    assert x >= 1
    z = (x - 1) / (x + 1)
    lower = 2 * sum((z ** (2 * k + 1) / (2 * k + 1) for k in range(terms)), F(0))
    tail = 2 * z ** (2 * terms + 1) / ((2 * terms + 1) * (1 - z * z))
    return lower, lower + tail


def log_integer(n):
    k = n.bit_length() - 1
    a, b = log_interval_fraction(F(2))
    c, d = log_interval_fraction(F(n, 2 ** k))
    return k * a + c, k * b + d


def interval_extension(c):
    """Check the two inactive moduli and the whole height window at endpoints."""
    high = c["D"]
    inactive = {}
    for prime in (2, 3):
        k = 1
        while prime ** (2 * k - 1) < high:
            k += 1
        inactive[prime] = k - 1
    low = max(prime ** (2 * a - 1) for prime, a in inactive.items()) + 1
    for prime, a in inactive.items():
        assert prime ** (2 * a - 1) < low <= high < prime ** (2 * a + 1)
    Llo, Lhi = log_integer(low)
    a, b = log_interval_fraction(F(2))
    Xhi = Lhi + c["t"] ** 2 * b
    assert Xhi < 6 * Llo * Llo
    excluded = set()
    for prime in (2, 3):
        power = prime
        while power <= high:
            if power >= low:
                excluded.add(power)
            power *= prime
    return {"D_min": low, "D_max": high,
            "excluded_prime_powers": sorted(excluded),
            "regular_radius_count": high - low + 1 - len(excluded),
            "basis_bound_monotonicity": "Theorem: every digit length increases as D decreases",
            "height_window_endpoint_check": "PASS: rational logarithm enclosures"}


def check_height(c):
    D, s, t = c["D"], c["s"], c["t"]
    u, v = 3 ** (s * s), 2 ** (t * t)
    assert v >= 20 * D * u
    assert D * D * v < min(3 ** ((s + 1) ** 2), 2 ** ((t + 1) ** 2))
    assert D >= 100
    for prime in (2, 3):
        d = D
        while d % prime == 0:
            d //= prime
        assert d != 1
    e = 0
    n = D
    while n % 10 == 0:
        e += 1
        n //= 10
    assert n == 1
    a, b = log_interval_fraction(F(2))
    c0, d0 = log_interval_fraction(F(5, 4))
    # log 10 = 3 log 2 + log(5/4).
    Llo, Lhi = e * (3 * a + c0), e * (3 * b + d0)
    Xlo, Xhi = Llo + t * t * a, Lhi + t * t * b
    assert F(17, 5) * Lhi * Lhi < Xlo
    assert Xhi < 6 * Llo * Llo
    return {"far_apart": True, "next_levels": True, "regular": True,
            "height_window_3_4_to_6": "PASS: rational logarithm enclosures"}


def brute_checks():
    count = 0
    # Test all translated residue fibres, including short intervals and end cases.
    for Q in (2, 3, 4, 5, 7, 8, 9, 11, 13):
        for a in range(1, Q):
            if gcd(a, Q) != 1:
                continue
            basis = [[Q, 0], [-a, 1]]
            # Row operations preserve the lattice but alter parallelepiped widths.
            variants = [basis, [[Q - 2 * a, 2], [-a, 1]], [[Q, 0], [Q - a, 1]]]
            for N1, N2 in product((1, 3, 5, 9, 15), repeat=2):
                counts = [0] * Q
                for x, y in product(range(-(N1 // 2), N1 // 2 + 1),
                                    range(-(N2 // 2), N2 // 2 + 1)):
                    counts[(x + a * y) % Q] += 1
                actual = F(Q * sum(v * v for v in counts), (N1 * N2) ** 2) - 1
                for B in variants:
                    assert abs(determinant(B)) == Q
                    assert all((row[0] + a * row[1]) % Q == 0 for row in B)
                    _, _, lower, upper, excess = bounds(B, [N1, N2])
                    assert all(lower <= F(Q * v, N1 * N2) <= upper for v in counts)
                    assert 0 <= actual <= excess
                    count += 1
    # Determinant row-swap and zero-pivot cases.
    assert determinant([[0, 3], [2, 1]]) == -6
    assert determinant([[2, 4], [1, 2]]) == 0
    return count


def main():
    data = json.loads((ROOT / "basis_certificates.json").read_text())
    rows = []
    for c in data["cases"]:
        Q, prime = c["Q"], c["digit_prime"]
        assert Q == c["modulus_prime"] ** c["modulus_exponent"]
        assert gcd(prime, Q) == 1
        indices = c["selected_indices"]
        top = c["t"] if prime == 2 else c["s"]
        assert indices == list(range(top - len(indices) + 1, top + 1))
        lengths = [2 * (prime ** (2 * j - 1) // c["D"]) + 1 for j in indices]
        weights = [pow(prime, (j - 1) ** 2, Q) for j in indices]
        assert lengths == c["digit_lengths"]
        assert weights == c["residue_weights"]
        assert abs(determinant(c["basis_rows"])) == Q
        assert all(sum(x * w for x, w in zip(row, weights)) % Q == 0
                   for row in c["basis_rows"])
        widths, alpha, lower, upper, excess = bounds(c["basis_rows"], lengths)
        assert widths == c["coordinate_widths"]
        assert alpha == [F(*x) for x in c["alpha"]]
        assert sum(alpha) == F(*c["epsilon"])
        assert lower == F(*c["lower"]) and upper == F(*c["upper"])
        assert excess == F(*c["excess_upper"])
        assert excess < DISPLAY_BOUNDS[c["name"]]
        h = check_height(c)
        if "inactive" in c["name"]:
            other = c["modulus_prime"]
            k = 1
            while other ** (2 * k - 1) < c["D"]:
                k += 1
            assert c["modulus_exponent"] == (k - 1) ** 2
        if prime == 2:
            assert c["modulus_prime"] == 3 and c["modulus_exponent"] <= c["s"] ** 2
        rows.append({"name": c["name"], "determinant_and_membership": "PASS",
                     "basis_dimension": len(indices), "Q": Q,
                     "excess_upper": c["excess_upper"], "height": h,
                     "uniform_finite_interval": interval_extension(c)})
    brute = brute_checks()
    joint = json.loads((ROOT / "joint_D10000_attempt.json").read_text())
    Q = 3 ** (joint["s"] ** 2)
    assert Q == joint["Q"]
    lengths = [2 * (ell ** (2 * j - 1) // joint["D"]) + 1
               for ell, j in joint["coordinates"]]
    weights = [pow(ell, (j - 1) ** 2, Q) for ell, j in joint["coordinates"]]
    assert lengths == joint["N"] and weights == joint["weights"]
    assert abs(determinant(joint["basis_rows"])) == Q
    assert all(sum(x * w for x, w in zip(row, weights)) % Q == 0
               for row in joint["basis_rows"])
    widths, alpha, lower, upper, excess = bounds(joint["basis_rows"], lengths)
    assert widths == joint["widths"] and sum(alpha) == F(*joint["epsilon"])
    assert lower == F(*joint["lower"]) and upper == F(*joint["upper"])
    assert excess == F(*joint["E"]) and excess > 10**11
    joint_summary = {"basis_dimension": len(lengths), "determinant_and_membership": "PASS",
                     "E": joint["E"], "status": "Valid but uninformative sufficient bound; actual energy not computed"}
    result = {"status": "PASS", "certificate_cases": len(rows),
              "translated_fibre_and_variance_checks": brute,
              "arithmetic": "Python integers and fractions only; no SymPy or LLL",
              "cases": rows, "joint_attempt": joint_summary}
    (ROOT / "basis_verification.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k not in ("cases", "joint_attempt")}, indent=2))


if __name__ == "__main__":
    main()
