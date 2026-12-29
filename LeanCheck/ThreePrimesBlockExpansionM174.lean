import Mathlib

/-!
# ThreePrimesBlockExpansionM174: the block moments of the active sum to second order

Claude, Tuesday 2026-12-29 (Phoenix), checking ChatGPT's audits Manual290039 R01, R02 and Hourly290101 R17. Over the
square block `n = k² - d`, `1 ≤ d ≤ 2k-1`, the excess `u = k - √n` satisfies `2ku - u² = d`, `d/(2k) ≤ u ≤ d/k`,
`u ≤ 1` (equality at the left square); the first three moments of `d` over `[j², (j+1)²)` are exact polynomials, which give
the coefficients `x(3-x)/(1-x)²`, `3s x(1+x)/(1-x)⁴`, `s² x(1+x)(7x²+46x+7)/(4(1-x)⁶)` of `1, 1/k, 1/k²`
(`x = b^{-p}`, `s = p ln b`). For `n ≥ 1` every level has `d_j ≥ 1`; at `n = 0`, `d_j = 0`.

* `lin_sum`, `sq_sum`, `cube_sum`, `block_len`, `block_first`, `block_second`, `block_third`, `u_identity`, `u_bounds`,
  `u_le_one`, `u_at_left_square`, `gen_values`, `second_coeff_pos`, `level_pos`, `level_zero`.

No `sorry`, no new axiom.
-/

open Finset

namespace ThreePrimesBlockExpansionM174

/-- Sum of a shifted range, first power. -/
theorem lin_sum (A : ℚ) (m : ℕ) :
    ∑ i ∈ range m, (A + i) = m * A + m * (m - 1) / 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Sum of a shifted range, second power. -/
theorem sq_sum (A : ℚ) (m : ℕ) :
    ∑ i ∈ range m, (A + i) ^ 2 = m * A ^ 2 + A * m * (m - 1) + (m - 1) * m * (2 * m - 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

/-- Sum of a shifted range, third power. -/
theorem cube_sum (A : ℚ) (m : ℕ) :
    ∑ i ∈ range m, (A + i) ^ 3 = m * A ^ 3 + 3 * A ^ 2 * (m * (m - 1) / 2)
      + 3 * A * ((m - 1) * m * (2 * m - 1) / 6) + (m * (m - 1) / 2) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih => rw [sum_range_succ, ih]; push_cast; ring

theorem block_len (j : ℕ) : (j + 1) ^ 2 - j ^ 2 = 2 * j + 1 := by
  rw [show (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) by ring]; omega

/-- First moment of a square block: `∑_{j² ≤ d < (j+1)²} d = j(j+1)(2j+1)`. -/
theorem block_first (j : ℕ) :
    ∑ d ∈ Ico (j ^ 2) ((j + 1) ^ 2), (d : ℚ) = j * (j + 1) * (2 * j + 1) := by
  rw [sum_Ico_eq_sum_range, block_len]
  simp only [Nat.cast_add, Nat.cast_pow]
  rw [lin_sum]; push_cast; ring

/-- Second moment: `∑ d² = j(j+1)(2j+1)(3j²+3j+1)/3`. -/
theorem block_second (j : ℕ) :
    ∑ d ∈ Ico (j ^ 2) ((j + 1) ^ 2), (d : ℚ) ^ 2
      = j * (j + 1) * (2 * j + 1) * (3 * j ^ 2 + 3 * j + 1) / 3 := by
  rw [sum_Ico_eq_sum_range, block_len]
  simp only [Nat.cast_add, Nat.cast_pow]
  rw [sq_sum]; push_cast; ring

/-- Third moment: `∑ d³ = j²(j+1)²(2j+1)(j²+j+1)`. -/
theorem block_third (j : ℕ) :
    ∑ d ∈ Ico (j ^ 2) ((j + 1) ^ 2), (d : ℚ) ^ 3
      = j ^ 2 * (j + 1) ^ 2 * (2 * j + 1) * (j ^ 2 + j + 1) := by
  rw [sum_Ico_eq_sum_range, block_len]
  simp only [Nat.cast_add, Nat.cast_pow]
  rw [cube_sum]; push_cast; ring

/-- The excess `u = k - √(k²-d)` satisfies `2ku - u² = d`, i.e. `u = d/(2k) + u²/(2k)`. -/
theorem u_identity (k d : ℝ) (hd : d ≤ k ^ 2) :
    2 * k * (k - √(k ^ 2 - d)) - (k - √(k ^ 2 - d)) ^ 2 = d := by
  have h := Real.sq_sqrt (by linarith : (0:ℝ) ≤ k ^ 2 - d)
  linear_combination (-1:ℝ) * h

/-- `d/(2k) ≤ u ≤ d/k`, written without division. -/
theorem u_bounds (k d : ℝ) (hk : 0 < k) (hd0 : 0 ≤ d) (hd : d ≤ k ^ 2) :
    d ≤ 2 * k * (k - √(k ^ 2 - d)) ∧ k * (k - √(k ^ 2 - d)) ≤ d := by
  set r := √(k ^ 2 - d) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrk : r ≤ k := by
    have := Real.sqrt_le_sqrt (by linarith : k ^ 2 - d ≤ k ^ 2)
    rwa [Real.sqrt_sq hk.le] at this
  have hsq : r ^ 2 = k ^ 2 - d := Real.sq_sqrt (by linarith)
  constructor
  · nlinarith [mul_self_nonneg (k - r)]
  · nlinarith [mul_nonneg (sub_nonneg.2 hrk) hr0]

/-- On a block, `u ≤ 1`, with equality at `d = 2k-1` (the left square). -/
theorem u_le_one (k d : ℝ) (hk : 1 ≤ k) (hd : d ≤ 2 * k - 1) : k - √(k ^ 2 - d) ≤ 1 := by
  have h1 : (k - 1) ^ 2 ≤ k ^ 2 - d := by nlinarith
  have := Real.sqrt_le_sqrt h1
  rw [Real.sqrt_sq (by linarith)] at this
  linarith

theorem u_at_left_square (k : ℝ) (hk : 1 ≤ k) : k - √(k ^ 2 - (2 * k - 1)) = 1 := by
  have : k ^ 2 - (2 * k - 1) = (k - 1) ^ 2 := by ring
  rw [this, Real.sqrt_sq (by linarith)]; ring

/-- Values of the generating functions `G₁ = 6x(1+x)/(1-x)⁴`, `G₂ = 2x(1+x)(7x²+46x+7)/(1-x)⁶`,
`G₃ = 36x(1+x)(x⁴+26x³+86x²+26x+1)/(1-x)⁸` at `x = 2/3` and `x = 4/9`. -/
theorem gen_values :
    (6 * (2/3:ℚ) * (1 + 2/3)) / (1 - 2/3) ^ 4 = 540 ∧
    (2 * (2/3:ℚ) * (1 + 2/3) * (7 * (2/3) ^ 2 + 46 * (2/3) + 7)) / (1 - 2/3) ^ 6 = 66060 ∧
    (2 * (4/9:ℚ) * (1 + 4/9) * (7 * (4/9) ^ 2 + 46 * (4/9) + 7)) / (1 - 4/9) ^ 6 = 3934008 / 3125 := by
  norm_num

/-- The second-order coefficient is positive: `x(1+x)(7x²+46x+7)/(1-x)⁶ > 0` on `0 < x < 1`. -/
theorem second_coeff_pos (x : ℝ) (h0 : 0 < x) (h1 : x < 1) :
    0 < x * (1 + x) * (7 * x ^ 2 + 46 * x + 7) / (1 - x) ^ 6 := by
  have : 0 < 1 - x := by linarith
  positivity

/-- R02: for `n ≥ 1` every level has `d_j = j - ⌊√(j²-n)⌋ ≥ 1`. -/
theorem level_pos (n j : ℕ) (hn : 1 ≤ n) (hj : 1 ≤ j) : Nat.sqrt (j * j - n) < j := by
  rw [Nat.sqrt_lt]
  have : 0 < j * j := Nat.mul_pos hj hj
  omega

/-- R02: at `n = 0` every level has `d_j = 0`, so the tail formula needs `n ≥ 1`. -/
theorem level_zero (j : ℕ) : Nat.sqrt (j * j - 0) = j := by
  simp [Nat.sqrt_eq]

end ThreePrimesBlockExpansionM174
