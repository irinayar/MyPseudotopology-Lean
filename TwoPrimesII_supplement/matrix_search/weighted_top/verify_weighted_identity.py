"""Exact checks of the weighted top-digit theorem and closed-form bound."""
from fractions import Fraction as F
from pathlib import Path
import json

HERE = Path(__file__).resolve().parent


def sum1(n):
    return n * (n + 1) // 2 if n >= 0 else 0


def sum2(n):
    return n * (n + 1) * (2 * n + 1) // 6 if n >= 0 else 0


def box_excess(j, U, L, a):
    return (U * (1 + F(a, j)) - 1) * (1 - L * max(F(0), 1 - F(a, j)))


def weighted_polynomial_sum(start, end, U, L, a):
    """Sum j² E(j), inclusive, by two exact polynomial branches."""
    if end < start:
        return F(0)
    answer = F(0)
    low_end = min(end, a)
    if start <= low_end:
        answer += (U - 1) * (sum2(low_end) - sum2(start - 1))
        answer += U * a * (sum1(low_end) - sum1(start - 1))
    high_start = max(start, a + 1)
    if high_start <= end:
        A = (U - 1) * (1 - L)
        B = a * (U - L)
        C = a * a * U * L
        answer += A * (sum2(end) - sum2(high_start - 1))
        answer += B * (sum1(end) - sum1(high_start - 1))
        answer += C * (end - high_start + 1)
    return answer


def exact_mixture_bound(D, E0, U, L, a):
    """Evaluate sum of kernel weights times min(E0,E(j)) without O(D) work."""
    assert D >= 1 and E0 >= 0 and U >= 1 and 0 <= L <= 1 and a >= 0
    lo, hi = 1, D + 1
    while lo < hi:
        mid = (lo + hi) // 2
        if mid <= D and box_excess(mid, U, L, a) <= E0:
            hi = mid
        else:
            lo = mid + 1
    threshold = lo
    K0 = D * (2 * D * D + 1) // 3
    numerator = 2 * E0 * sum2(min(threshold - 1, D - 1))
    numerator += 2 * weighted_polynomial_sum(threshold, D - 1, U, L, a)
    numerator += D * D * min(E0, box_excess(D, U, L, a))
    return numerator / K0, threshold


def main():
    identity_count = 0
    coefficient_count = 0
    for D in range(1, 31):
        K0 = D * (2 * D * D + 1) // 3
        assert 2 * sum2(D - 1) + D * D == K0
        for m in range(-D - 2, D + 3):
            coefficient = 2 * sum(max(j - abs(m), 0) for j in range(1, D)) + max(D - abs(m), 0)
            assert coefficient == max(D - abs(m), 0) ** 2
            coefficient_count += 1
    for Q in range(2, 15):
        for v in range(Q):
            for mode in range(3):
                masses = [1 + ((r + 1) ** (mode + 1) + 2 * mode * r) % 7 for r in range(Q)]
                total = sum(masses)
                E0 = F(Q * sum(x * x for x in masses), total * total) - 1
                for D in range(1, 10):
                    K0 = D * (2 * D * D + 1) // 3
                    kappa = {}
                    for j in range(1, D + 1):
                        counts = [sum(masses[(r - k * v) % Q] for k in range(j)) for r in range(Q)]
                        kappa[j] = F(Q * sum(x * x for x in counts), (j * total) ** 2)
                        assert 0 <= kappa[j] - 1 <= E0
                    actual = F(Q * sum((D - abs(m)) ** 2 * sum(masses[r] * masses[(r + m * v) % Q]
                                     for r in range(Q)) for m in range(1 - D, D)), K0 * total * total)
                    mixture = (2 * sum(j * j * kappa[j] for j in range(1, D)) + D * D * kappa[D]) / K0
                    assert actual == mixture
                    for J in range(1, D + 1):
                        # This max is a valid artificial uniform bound on the entire tail.
                        EJ = max(kappa[j] - 1 for j in range(J, D + 1))
                        beta = F((J - 1) * J * (2 * J - 1), 3 * K0)
                        assert actual - 1 <= beta * E0 + (1 - beta) * EJ
                    identity_count += 1
    polynomial_count = 0
    for D in range(1, 35):
        for a in (0, 1, 2, 7, 20, 40):
            for U, L in ((F(1), F(1)), (F(6, 5), F(4, 5)), (F(3), F(0)), (F(2), F(1, 2))):
                for E0 in (F(0), F(1, 10), F(7, 10), F(2), F(20)):
                    values = [box_excess(j, U, L, a) for j in range(1, D + 1)]
                    assert all(values[j] >= values[j + 1] for j in range(len(values) - 1))
                    for first in (1, max(1, D // 2), D):
                        direct = sum((j * j * box_excess(j, U, L, a) for j in range(first, D + 1)), F(0))
                        assert direct == weighted_polynomial_sum(first, D, U, L, a)
                    bound, threshold = exact_mixture_bound(D, E0, U, L, a)
                    K0 = D * (2 * D * D + 1) // 3
                    direct = (2 * sum(j * j * min(E0, values[j - 1]) for j in range(1, D))
                              + D * D * min(E0, values[-1])) / K0
                    assert bound == direct
                    assert threshold == next((j for j in range(1, D + 1) if values[j - 1] <= E0), D + 1)
                    polynomial_count += 1
    # Actual smoothed collision norms need not decrease with j.
    # A point mass on Z/3Z has kappa^(3)=1, kappa^(4)=9/8.
    assert F(3 * (2 * 2 + 1 + 1), 4 * 4) == F(9, 8) > 1
    # The Fejer-mixture length laws become stochastically larger with D.
    stochastic_checks = 0
    for D in range(1, 50):
        K = D * (2 * D * D + 1) // 3
        K_next = (D + 1) * (2 * (D + 1) ** 2 + 1) // 3
        for k in range(0, D + 2):
            cdf = F(2 * sum2(k), K) if k < D else F(1)
            cdf_next = F(2 * sum2(k), K_next) if k < D + 1 else F(1)
            assert cdf_next <= cdf
            stochastic_checks += 1
    out = {"status": "PASS", "Fejer_coefficient_checks": coefficient_count,
           "exact_weighted_collision_and_threshold_cases": identity_count,
           "closed_form_and_binary_search_cases": polynomial_count,
           "length_law_stochastic_order_checks": stochastic_checks,
           "nonmonotonic_actual_smoothing_example": {"Q": 3, "kappa_at_3": "1", "kappa_at_4": "9/8"},
           "scope": "Finite exact implementation checks; general statements have complete hand proofs."}
    (HERE / "weighted_identity_verification.json").write_text(json.dumps(out, indent=2) + "\n")
    print(json.dumps(out, indent=2))


if __name__ == "__main__":
    main()
