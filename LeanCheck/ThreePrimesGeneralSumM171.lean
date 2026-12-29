import Mathlib

/-!
# ThreePrimesGeneralSumM171: the level sum of the rate for every b > 1 and real a

Claude, Monday 2026-12-28 (Phoenix). For `b > 1`, `x = 1/b`, real `a ≥ 1` (`a² = log_p N`) and `c₀ = #{a ≤ j ≤ m}`:
`∑_{a≤j≤m} b^{j-⌊√(j²-a²)⌋} ≤ b c₀ + b·b^a + (b-1)(1+x)/(1-x)³·b^a/a + b·min(c₀, a²/2)·b^{a/2}` (paper proof: Abel
form, level count, the split at `e = a/2`). Its main constant `b` replaces `b/(1-b^{-1/2})` of the earlier explicit bound.

* `count_iff_real` (the level count for real `a²`), `nonzero_range_real` (`e² + 2e < a²`);
* `partial_sum_general`, `partial_le_general` (`∑_{i<M} (i+1)² x^i ≤ (1+x)/(1-x)³`, `0 ≤ x < 1`), `geom_le`
  (`(b-1)∑_{i<M} b^{-i} ≤ b`), `main_constant_better` (`b < b/(1 - b^{-1/2})`), `middle_constants`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesGeneralSumM171

open Finset

/-- The level count for a real `a² = n ≤ j²`: `j - ⌊√(j² - n)⌋ ≥ e + 1` iff `e < j` and `2je < n + e²`. -/
theorem count_iff_real (n : ℝ) (j e : ℕ) (_hn : n ≤ (j : ℝ) ^ 2) :
    (e : ℤ) + 1 + ⌊Real.sqrt ((j : ℝ) ^ 2 - n)⌋ ≤ j ↔ e < j ∧ 2 * (j : ℝ) * e < n + (e : ℝ) ^ 2 := by
  have key : (e : ℤ) + 1 + ⌊Real.sqrt ((j : ℝ) ^ 2 - n)⌋ ≤ j ↔
      Real.sqrt ((j : ℝ) ^ 2 - n) < ((j : ℤ) - e : ℤ) := by
    rw [← Int.floor_lt]; omega
  rw [key]
  push_cast
  constructor
  · intro h
    have hpos : (0 : ℝ) < (j : ℝ) - e := lt_of_le_of_lt (Real.sqrt_nonneg _) h
    have hej : e < j := by exact_mod_cast (sub_pos.mp hpos)
    refine ⟨hej, ?_⟩
    have := (Real.sqrt_lt' hpos).mp h
    nlinarith
  · rintro ⟨hej, h2⟩
    have hpos : (0 : ℝ) < (j : ℝ) - e := sub_pos.mpr (by exact_mod_cast hej)
    rw [Real.sqrt_lt' hpos]
    nlinarith

/-- A nonzero count needs `e² + 2e < n` (real `n`). -/
theorem nonzero_range_real (n : ℝ) (j e : ℕ) (hej : e < j) (h2 : 2 * (j : ℝ) * e < n + (e : ℝ) ^ 2) :
    (e : ℝ) ^ 2 + 2 * e < n := by
  have : (e : ℝ) + 1 ≤ j := by exact_mod_cast hej
  have he : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  nlinarith

/-- Closed form of the partial sums of `∑ (i+1)² x^i`, multiplied by `(1-x)³`. -/
theorem partial_sum_general (x : ℝ) (M : ℕ) :
    (1 - x) ^ 3 * ∑ i ∈ range M, ((i : ℝ) + 1) ^ 2 * x ^ i
      = (1 + x) - x ^ M * ((M + 1 : ℝ) ^ 2 * (1 - x) ^ 2 + 2 * (M + 1) * x * (1 - x) + x * (1 + x)) := by
  induction M with
  | zero => simp; ring
  | succ M ih =>
    rw [sum_range_succ, mul_add, ih, pow_succ]
    push_cast
    ring

/-- For `0 ≤ x < 1`: `∑_{i<M} (i+1)² x^i ≤ (1+x)/(1-x)³`. -/
theorem partial_le_general (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (M : ℕ) :
    ∑ i ∈ range M, ((i : ℝ) + 1) ^ 2 * x ^ i ≤ (1 + x) / (1 - x) ^ 3 := by
  have h3 : 0 < (1 - x) ^ 3 := by have : 0 < 1 - x := by linarith
                                  positivity
  rw [le_div_iff₀ h3, mul_comm]
  rw [partial_sum_general]
  have : 0 ≤ x ^ M * ((M + 1 : ℝ) ^ 2 * (1 - x) ^ 2 + 2 * (M + 1) * x * (1 - x) + x * (1 + x)) := by
    have : 0 ≤ 1 - x := by linarith
    positivity
  linarith

/-- The geometric bound: for `b > 1`, `(b-1) ∑_{i<M} b^{-i} ≤ b`. -/
theorem geom_le (b : ℝ) (hb : 1 < b) (M : ℕ) : (b - 1) * ∑ i ∈ range M, (b⁻¹) ^ i ≤ b := by
  have hx0 : 0 < b⁻¹ := inv_pos.mpr (by linarith)
  have hx1 : b⁻¹ < 1 := inv_lt_one_of_one_lt₀ hb
  have hne : b⁻¹ ≠ 1 := ne_of_lt hx1
  rw [geom_sum_eq hne]
  have hpow : 0 ≤ (b⁻¹) ^ M := by positivity
  have hb0 : 0 < b := by linarith
  have hbb : b * b⁻¹ = 1 := mul_inv_cancel₀ (ne_of_gt hb0)
  have key : (b - 1) * ((b⁻¹ ^ M - 1) / (b⁻¹ - 1)) = b * (1 - b⁻¹ ^ M) := by
    rw [mul_div_assoc', div_eq_iff (sub_ne_zero.mpr hne)]
    linear_combination (b⁻¹ ^ M - 1) * hbb
  rw [key]
  nlinarith

/-- The new main constant `b` is below the old one `b/(1 - b^{-1/2})` for every `b > 1`. -/
theorem main_constant_better (b : ℝ) (hb : 1 < b) : b < b / (1 - (Real.sqrt b)⁻¹) := by
  have hs : 1 < Real.sqrt b := by rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) hb
  have h1 : 0 < (Real.sqrt b)⁻¹ := by positivity
  have h2 : (Real.sqrt b)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hs
  rw [lt_div_iff₀ (by linarith)]
  nlinarith

/-- The constant of the middle term `(b-1)(1+x)/(1-x)³`, `x = 1/b`, at `b = 3/2, 2, 5/2, 3, 5`. -/
theorem middle_constants :
    (1 / 2 : ℚ) * (1 + 2 / 3) / (1 - 2 / 3) ^ 3 = 45 / 2 ∧ (1 : ℚ) * (1 + 1 / 2) / (1 - 1 / 2) ^ 3 = 12 ∧
    (3 / 2 : ℚ) * (1 + 2 / 5) / (1 - 2 / 5) ^ 3 = 175 / 18 ∧ (2 : ℚ) * (1 + 1 / 3) / (1 - 1 / 3) ^ 3 = 9 ∧
    (4 : ℚ) * (1 + 1 / 5) / (1 - 1 / 5) ^ 3 = 75 / 8 := by
  norm_num

end ThreePrimesGeneralSumM171
