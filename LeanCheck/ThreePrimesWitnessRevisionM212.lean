import Mathlib

/-!
# ThreePrimesWitnessRevisionM212

Review (Claude, 31 December 2026) of the checked revision of the manuscript
"Multiplicative Gaps Between Witnesses for Square-Power Metrics": the new uniform error
bound, the run length of failed starts, and the exact value of the narrow 4-5 comparison.
-/

namespace ThreePrimesWitnessRevisionM212

/-- The uniform error bound: with `e = bβ - a`, `g = l·|e|·|2bβ - e|` and `C·b = 2·l·bβ`,
so `|g - C b |e|| ≤ l e^2` (here `l = log 2`, `t = bβ > 0`). -/
theorem uniform_error (l t e : ℝ) (hl : 0 ≤ l) (ht : 0 ≤ t) :
    abs (l * abs e * abs (2 * t - e) - 2 * l * t * abs e) ≤ l * e ^ 2 := by
  have h1 : l * abs e * abs (2 * t - e) - 2 * l * t * abs e
      = (l * abs e) * (abs (2 * t - e) - abs (2 * t)) := by
    rw [abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * t)]; ring
  have h2 : abs (abs (2 * t - e) - abs (2 * t)) ≤ abs e := by
    have := abs_abs_sub_abs_le_abs_sub (2 * t - e) (2 * t)
    simpa using this
  have h3 : 0 ≤ l * abs e := mul_nonneg hl (abs_nonneg e)
  rw [h1, abs_mul, abs_of_nonneg h3]
  calc l * abs e * abs (abs (2 * t - e) - abs (2 * t)) ≤ l * abs e * abs e :=
        mul_le_mul_of_nonneg_left h2 h3
    _ = l * e ^ 2 := by rw [mul_assoc, ← sq, sq_abs]

/-- Run length: if `v ≥ B' u` with `K < B'`, the integers from `⌈u⌉` to `⌊v/K⌋` number at
least `(B'/K - 1) u - 1`. -/
theorem run_length (u v K B' : ℝ) (hu : 0 ≤ u) (hK : 0 < K) (h : B' * u ≤ v) :
    (B' / K - 1) * u - 1 ≤ (⌊v / K⌋ : ℝ) - ⌈u⌉ + 1 := by
  have h1 : v / K - 1 < (⌊v / K⌋ : ℝ) := Int.sub_one_lt_floor _
  have h2 : (⌈u⌉ : ℝ) < u + 1 := Int.ceil_lt_add_one _
  have h3 : B' / K * u ≤ v / K := by
    rw [div_mul_eq_mul_div]; exact div_le_div_of_nonneg_right h hK.le
  linarith

/-- The narrow comparison of the first row, exactly:
`1.74528/(5+25/106+25/131) = 75734244/235484375`, below `0.321611` and `1.28645/4`. -/
theorem narrow_exact :
    (174528 / 100000 : ℚ) / (5 + 25 / 106 + 25 / 131) = 75734244 / 235484375 ∧
    (75734244 / 235484375 : ℚ) < 321611 / 1000000 ∧
    (321611 / 1000000 : ℚ) < 128645 / 400000 := by
  norm_num

end ThreePrimesWitnessRevisionM212
