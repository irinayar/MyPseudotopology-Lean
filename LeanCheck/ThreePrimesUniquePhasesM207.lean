import Mathlib

/-!
# ThreePrimesUniquePhasesM207

Claude, Wednesday 2026-12-30 (Phoenix). Review of Codex's UniquePhases (22:47): uniqueness or a
continuum of minimizing phases for the sets with `1 ∈ C`, `2 ∉ C` (M200, M206).

Formalized here: the dimension `log 9 / log 81 = 1/2` of the signed-digit set `K`, the digit
constants `1/20` and `82/18 < 5`, the mass bound `2·9^{-n} ≤ 18 √r` of the dimension argument,
the
equality cases of the record comparisons, and the flat segment of `H` for `C = {1,4,5,12}`.
The classification counts (`classify.py`) and the phase-set analysis are not formalized.
-/

namespace ThreePrimesUniquePhasesM207

/-- Nine digits in base 81: similarity dimension `1/2`. -/
theorem dimension : Real.logb 81 9 = 1 / 2 := by
  rw [show (81 : ℝ) = 9 ^ (2 : ℕ) by norm_num, Real.logb, Real.log_pow]
  have h : Real.log 9 ≠ 0 := by positivity
  field_simp
  ring

/-- Digit tails are at most `4/80 = 1/20`. -/
theorem digit_tail : (4 / 81 : ℝ) * ∑' j : ℕ, (1 / 81 : ℝ) ^ j = 1 / 20 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- Signed digits: `|81 r - r'| ≤ 81/18 + 1/18 < 5`, so the digits lie in `{-4,…,4}`. -/
theorem digit_bound : (81 / 18 + 1 / 18 : ℚ) = 82 / 18 ∧ (82 / 18 : ℚ) < 5 := by norm_num

/-- Mass bound: if `81^{-(n+1)} < r` then `2·9^{-n} ≤ 18 √r`. -/
theorem mass_bound (n : ℕ) (r : ℝ) (hr : (1 / 81 : ℝ) ^ (n + 1) < r) :
    2 * (1 / 9 : ℝ) ^ n ≤ 18 * Real.sqrt r := by
  have h1 : (1 / 81 : ℝ) ^ (n + 1) = ((1 / 9 : ℝ) ^ (n + 1)) ^ 2 := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h2 : (1 / 9 : ℝ) ^ (n + 1) < Real.sqrt r := by
    have := Real.sqrt_lt_sqrt (by positivity) hr
    rwa [h1, Real.sqrt_sq (by positivity)] at this
  have h3 : 2 * (1 / 9 : ℝ) ^ n = 18 * (1 / 9 : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
  rw [h3]; linarith

/-- Types B, N near `y = 1`: the lower bounds are minimal exactly at `u = 1/20`. -/
theorem record_BN (c β u : ℝ) (hc : -1 < c) (hb : 2 < β) (hu : u < 1 / 20) :
    c + 1 - (1 + c) * (1 / 20) - 3 / 80 = 19 / 20 * c + 73 / 80 ∧
    19 / 20 * c + 73 / 80 < c + 1 - (1 + c) * u - 3 / 80 ∧
    β - 1 - (β - 2) * (1 / 20) - 1 / 80 = 19 / 20 * β - 73 / 80 ∧
    19 / 20 * β - 73 / 80 < β - 1 - (β - 2) * u - 1 / 80 := by
  refine ⟨by ring, by nlinarith, by ring, by nlinarith⟩

/-- Type A, small `y`: strictly below both benchmarks. -/
theorem record_A_small (c : ℝ) (h1 : 1 / 2 ≤ c) :
    7 / 2 * c + 81 / 80 < 4 * c + 1 - (59 / 20 * (2 + c) - 1 / 80) / 81 := by
  linarith

/-- Type A near `z = 2`: `2a - 1 + (a+1) w + 3/80 ≤ 41/20 a - 73/80`,
equality only at `w = 1/20`. -/
theorem record_A_two (a w : ℝ) (ha : 0 < a) (hw : w ≤ 1 / 20) :
    2 * a - 1 + (a + 1) * w + 3 / 80 ≤ 41 / 20 * a - 73 / 80 ∧
    (2 * a - 1 + (a + 1) * w + 3 / 80 = 41 / 20 * a - 73 / 80 → w = 1 / 20) := by
  constructor
  · nlinarith
  · intro h
    have : (a + 1) * (w - 1 / 20) = 0 := by linarith
    rcases mul_eq_zero.mp this with h0 | h0
    · linarith
    · linarith

/-- Type A, `z ≥ 3.95`: `3.95 a - 1.0125 > 2.95 a - 0.0125` for `a > 1`. -/
theorem record_A_far (a : ℝ) (ha : 1 < a) :
    59 / 20 * a - 1 / 80 < 79 / 20 * a - 81 / 80 := by linarith

/-- `H` for `C = {1,4,5,12}`. -/
noncomputable def H4 (d : ℝ) : ℝ :=
  3 / 2 + max 0 (-d - 1 / 162) + max 0 (1 / 162 + d / 81) + max 0 (-d / 81 - 1 / 1062882)
    + 1 / 1062882

/-- The flat minimum: `H = 122/81` on the whole segment `[-1/162, -1/13122]`. -/
theorem flat_segment (d : ℝ) (h1 : -1 / 162 ≤ d) (h2 : d ≤ -1 / 13122) : H4 d = 122 / 81 := by
  unfold H4
  rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
  ring

/-- The segment contains the right end `-9/12964` of gap N1 and the left end `-117/1049836`
of gap N2, and meets both gaps. -/
theorem flat_contains :
    (-1 / 162 : ℚ) < -9 / 12964 ∧ (-9 / 12964 : ℚ) < -117 / 1049836 ∧
    (-117 / 1049836 : ℚ) < -1 / 13122 ∧ (-1 / 13122 : ℚ) < -9 / 1049764 ∧
    (-117 / 13036 : ℚ) < -1 / 162 := by norm_num

/-- Outside the segment `H` is larger: left slope `-1 + 1/81 - 1/81 < 0`, right slope `1/81`. -/
theorem flat_strict (d : ℝ) (h : d < -1 / 162 ∨ -1 / 13122 < d) (h3 : -1 / 81 < d)
    : 122 / 81 < H4 d := by
  unfold H4
  rcases h with h | h
  · rw [max_eq_right (by linarith), max_eq_right (by linarith), max_eq_right (by linarith)]
    linarith
  · rw [max_eq_left (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]
    linarith

end ThreePrimesUniquePhasesM207
