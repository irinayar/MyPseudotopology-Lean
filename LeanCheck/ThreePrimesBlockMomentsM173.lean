import Mathlib

/-!
# ThreePrimesBlockMomentsM173: block moments of the active sum, the exact slope threshold, the strict tail count

Claude, Tuesday 2026-12-29 (Phoenix), checking ChatGPT's audits Hourly282359 R01, R07, R09. The slope parameter of M172 is
positive exactly for `a > 4` (`(ca+2)² - 4(1+a) = (1-c)a(a-4)`, `c = (√5-1)/2`); over a square block the normalised active
sum has `p`-th moment tending to `∑_{j≥1}(2j+1)x^j = x(3-x)/(1-x)²`, `x = b^{-p}` (`14` at `p = 1`); the tail of the sum is
counted exactly by `j ≤ (n+e²-1)/(2e)`.

* `sigma_identity`, `sigma_pos`, `sigma_zero`, `block_card`, `block_sqrt`, `block_partial`, `block_le`, `block_values`,
  `strict_count`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesBlockMomentsM173

open Finset

/-- The exact threshold of the slope parameter of M172: with `c = (√5-1)/2`,
`(ca+2)² - 4(1+a) = (1-c)·a·(a-4)`. -/
theorem sigma_identity (a : ℝ) :
    ((Real.sqrt 5 - 1) / 2 * a + 2) ^ 2 - 4 * (1 + a) = (1 - (Real.sqrt 5 - 1) / 2) * a * (a - 4) := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  linear_combination (a ^ 2 / 4) * h5

/-- For `a > 4` the numerator `ca - 2√(1+a) + 2` of the slope parameter is positive. -/
theorem sigma_pos (a : ℝ) (ha : 4 < a) : 0 < (Real.sqrt 5 - 1) / 2 * a - 2 * Real.sqrt (1 + a) + 2 := by
  have h5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have s5 : Real.sqrt 5 < 3 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have s5' : 2 < Real.sqrt 5 := by
    rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hc : 0 < 1 - (Real.sqrt 5 - 1) / 2 := by linarith
  have hid := sigma_identity a
  have hpos : 0 < ((Real.sqrt 5 - 1) / 2 * a + 2) ^ 2 - 4 * (1 + a) := by
    rw [hid]; have : 0 < a - 4 := by linarith
    have : 0 < a := by linarith
    positivity
  have hq : 0 ≤ (Real.sqrt 5 - 1) / 2 * a + 2 := by
    have : 0 ≤ (Real.sqrt 5 - 1) / 2 := by linarith
    have : 0 ≤ a := by linarith
    positivity
  have hs : Real.sqrt (1 + a) < ((Real.sqrt 5 - 1) / 2 * a + 2) / 2 := by
    have hca : 0 ≤ (Real.sqrt 5 - 1) / 2 * a := by
      have : 0 ≤ (Real.sqrt 5 - 1) / 2 := by linarith
      have : 0 ≤ a := by linarith
      positivity
    rw [Real.sqrt_lt' (by linarith)]
    nlinarith
  linarith

/-- At `a = 4` the numerator vanishes: `c·4 - 2√5 + 2 = 0`. -/
theorem sigma_zero : (Real.sqrt 5 - 1) / 2 * 4 - 2 * Real.sqrt (1 + 4) + 2 = 0 := by
  norm_num
  ring

/-- Exactly `2j+1` gaps `d` have `⌊√d⌋ = j`: those in `[j², (j+1)²)`. -/
theorem block_card (j : ℕ) : (Ico (j ^ 2) ((j + 1) ^ 2)).card = 2 * j + 1 := by
  rw [Nat.card_Ico]
  have : (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) := by ring
  omega

theorem block_sqrt (j d : ℕ) (hd : d ∈ Ico (j ^ 2) ((j + 1) ^ 2)) : Nat.sqrt d = j := by
  rw [mem_Ico] at hd
  symm
  rw [Nat.eq_sqrt]
  constructor <;> nlinarith [hd.1, hd.2]

/-- Partial sums of the block series: `(1-x)² ∑_{j=1}^{M} (2j+1)x^j = x(3-x) - x^{M+1}((2M+3)-(2M+1)x)`. -/
theorem block_partial (x : ℝ) (M : ℕ) :
    (1 - x) ^ 2 * ∑ j ∈ range M, (2 * ((j : ℝ) + 1) + 1) * x ^ (j + 1)
      = x * (3 - x) - x ^ (M + 1) * ((2 * M + 3) - (2 * M + 1) * x) := by
  induction M with
  | zero => simp
  | succ M ih =>
    rw [sum_range_succ, mul_add, ih]
    push_cast
    ring

/-- For `0 ≤ x < 1`: `∑_{j=1}^{M} (2j+1)x^j ≤ x(3-x)/(1-x)²`. -/
theorem block_le (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) (M : ℕ) :
    ∑ j ∈ range M, (2 * ((j : ℝ) + 1) + 1) * x ^ (j + 1) ≤ x * (3 - x) / (1 - x) ^ 2 := by
  have h2 : 0 < (1 - x) ^ 2 := by have : 0 < 1 - x := by linarith
                                  positivity
  rw [le_div_iff₀ h2, mul_comm, block_partial]
  have : 0 ≤ x ^ (M + 1) * ((2 * M + 3) - (2 * M + 1) * x) := by
    have : 0 ≤ (2 * (M : ℝ) + 3) - (2 * M + 1) * x := by
      have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
      nlinarith
    positivity
  linarith

/-- The block limits at `p = 1, 2` (`x = 2/3, 4/9`) and the first-order sums `∑ x^j (2j+1)(j²+j) = 6x(1+x)/(1-x)⁴`. -/
theorem block_values :
    (2 / 3 : ℚ) * (3 - 2 / 3) / (1 - 2 / 3) ^ 2 = 14 ∧ (4 / 9 : ℚ) * (3 - 4 / 9) / (1 - 4 / 9) ^ 2 = 92 / 25 ∧
    6 * (2 / 3 : ℚ) * (1 + 2 / 3) / (1 - 2 / 3) ^ 4 = 540 ∧ 6 * (4 / 9 : ℚ) * (1 + 4 / 9) / (1 - 4 / 9) ^ 4 = 25272 / 625 := by
  norm_num

/-- The strict tail count (R09): for `e ≥ 1`, `2je < n + e²` iff `j ≤ (n + e² - 1)/(2e)`. -/
theorem strict_count (n j e : ℕ) (he : 1 ≤ e) : 2 * j * e < n + e ^ 2 ↔ j ≤ (n + e ^ 2 - 1) / (2 * e) := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have : 1 ≤ n + e ^ 2 := by nlinarith
  constructor <;> intro h <;> nlinarith [Nat.sub_add_cancel this]

end ThreePrimesBlockMomentsM173
