import Mathlib

/-!
# ThreePrimesRefinedConstantM168: the refined constant of the early-level part of the rate

Claude, Monday 2026-12-28 (Phoenix). The recursion `F_j ≤ F_{j-1}(B_j+1)/L_j + e_j` multiplies each early-level
term only by the factors of the later levels; at `p = 3`, `r = 1/3` every nonzero term (`W Q_j ≥ N`, `W < 1`) has
`k_j = ⌊√(j² - n)⌋ ≥ 1`, so the level-1 factor `3` and the level-1 loss `1/2` of the constants never occur.

* `rec_tail`, `rec_bound` (if every tail product over levels `≥ 2` is at most `C`, then `F_m ≤ C Σ e_j`);
* `level_facts` (`1 ≤ k_j < j`, `n + k_j² ≤ j²`), `nonzero_needs` (`W = 4/9`: a nonzero term needs `n < j²`), `gamma_one`;
* `term_bound` (`(4WY/N + 4)/P ≤ (4W+4)/(cN) b^d` when `P ≥ c Y/b^d`, `Y ≥ N`);
* `refined_constant` (`K' = (1368/1207)(73/68)(4W+4) = 144248/20519`), `refined_lt` (`< 7.03`), `improvement`
  (`5.96 K' < K = 252928/6035`), `sum_six` (the corrected `n = 6` sum `27/4`).

No `sorry`, no new axiom.
-/

namespace ThreePrimesRefinedConstantM168

open Finset

/-- The recursion `F_{j} ≤ F_{j-1} f_j + e_j`, `F_0 = 0`, gives `F_m ≤ Σ_j e_j ∏_{j<i≤m} f_i`:
each early-level term is multiplied only by the factors of the later levels. -/
theorem rec_tail (f e F : ℕ → ℝ) (hf : ∀ j, 0 ≤ f j) (h0 : F 0 = 0)
    (hrec : ∀ j, F (j + 1) ≤ F j * f (j + 1) + e (j + 1)) (m : ℕ) :
    F m ≤ ∑ j ∈ range m, e (j + 1) * ∏ i ∈ Ioc (j + 1) m, f i := by
  induction m with
  | zero => simp [h0]
  | succ m ih =>
    have key : ∑ j ∈ range (m + 1), e (j + 1) * ∏ i ∈ Ioc (j + 1) (m + 1), f i
        = (∑ j ∈ range m, e (j + 1) * ∏ i ∈ Ioc (j + 1) m, f i) * f (m + 1) + e (m + 1) := by
      rw [sum_range_succ, sum_mul]
      congr 1
      · apply sum_congr rfl
        intro j hj
        have hjm : j + 1 ≤ m := by simpa using hj
        rw [prod_Ioc_succ_top hjm]; ring
      · simp
    rw [key]
    have := hrec m
    nlinarith [hf (m + 1)]

/-- If every tail product of the later levels is at most `C`, then `F_m ≤ C Σ_j e_j`. -/
theorem rec_bound (f e F : ℕ → ℝ) (C : ℝ) (hf : ∀ j, 0 ≤ f j) (he : ∀ j, 0 ≤ e j) (h0 : F 0 = 0)
    (hrec : ∀ j, F (j + 1) ≤ F j * f (j + 1) + e (j + 1))
    (hC : ∀ a b, 1 ≤ a → ∏ i ∈ Ioc a b, f i ≤ C) (m : ℕ) :
    F m ≤ C * ∑ j ∈ range m, e (j + 1) := by
  refine (rec_tail f e F hf h0 hrec m).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro j _
  have := hC (j + 1) m (by omega)
  nlinarith [he (j + 1)]

/-- The level `k_j = ⌊√(j² - n)⌋`: if `n < j²` and `1 ≤ n` then `1 ≤ k_j`, `k_j < j`, `n ≤ j² - k_j²`. -/
theorem level_facts (j n : ℕ) (hn : 1 ≤ n) (hj : n < j * j) :
    1 ≤ Nat.sqrt (j * j - n) ∧ Nat.sqrt (j * j - n) < j ∧
      n + Nat.sqrt (j * j - n) * Nat.sqrt (j * j - n) ≤ j * j := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Nat.le_sqrt]; omega
  · rw [Nat.sqrt_lt]; omega
  · have := Nat.sqrt_le (j * j - n); omega

/-- One early-level term: if the admitted count `P` is at least `c X` with `X = Y / b^d` and `Y ≥ N`,
then `(4 W Y/N + 4)/P ≤ (4W + 4)/(c N) · b^d`. Here `Y = Q_j/Q_k`, `d = j - k`, `b = 1/(2r)`. -/
theorem term_bound (W Y N P c bd : ℝ) (hW : 0 ≤ W) (hN : 0 < N) (hY : N ≤ Y) (hc : 0 < c) (hbd : 0 < bd)
    (hP : c * (Y / bd) ≤ P) :
    (4 * W * Y / N + 4) / P ≤ (4 * W + 4) / (c * N) * bd := by
  have hY0 : 0 < Y := lt_of_lt_of_le hN hY
  have hX : 0 < c * (Y / bd) := by positivity
  have hP0 : 0 < P := lt_of_lt_of_le hX hP
  calc (4 * W * Y / N + 4) / P ≤ (4 * W * Y / N + 4) / (c * (Y / bd)) := by
        apply div_le_div_of_nonneg_left (by positivity) hX hP
    _ = (4 * W + 4 * N / Y) / (c * N) * bd := by field_simp
    _ ≤ (4 * W + 4) / (c * N) * bd := by
        have h1 : 4 * N / Y ≤ 4 := by rw [div_le_iff₀ hY0]; linarith
        have : 0 < bd / (c * N) := by positivity
        have e1 : ∀ z : ℝ, z / (c * N) * bd = z * (bd / (c * N)) := fun z => by ring
        rw [e1, e1]
        exact mul_le_mul_of_nonneg_right (by linarith) this.le

/-- The refined constant at `p = 3`, `r = 1/3`, `W = 4/9`: `K' = (1368/1207)(73/68)(4W + 4) = 144248/20519 < 7.03`. -/
theorem refined_constant : (1368 / 1207 : ℚ) * (73 / 68) * (4 * (4 / 9) + 4) = 144248 / 20519 := by norm_num

theorem refined_lt : (144248 / 20519 : ℚ) < 703 / 100 := by norm_num

/-- `K = 252928/6035` is more than `5.96` times `K'`. -/
theorem improvement : (596 / 100 : ℚ) * (144248 / 20519) < 252928 / 6035 := by norm_num

/-- At `r = 1/3` every residue `r Q_j = 3^{j²-1}` is an integer (`j ≥ 1`), so the distance `γ` is `1`. -/
theorem gamma_one (j : ℕ) (hj : 1 ≤ j) : (3 : ℕ) ∣ 3 ^ (j * j) :=
  dvd_pow_self 3 (by positivity)

/-- The nonzero early-level terms (`W Q_j ≥ N`, `W = 4/9`, `N = 3^n`) have `n < j²`. -/
theorem nonzero_needs (j n : ℕ) (h : 3 ^ n * 9 ≤ 4 * 3 ^ (j * j)) : n < j * j := by
  by_contra hc
  push Not at hc
  have : 3 ^ (j * j) ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hc
  have : 0 < 3 ^ n := by positivity
  omega

/-- Check of the M167 table correction: `⌊√(6·1)⌋`-type rounding; at `n = 6` the sum over
`j = 3..6` of `b^{j-k_j}` is `27/4` (with `m = n`), not `33/4` (which adds `j = 7`). -/
theorem sum_six : (3 / 2 : ℚ) ^ 2 + 3 / 2 + 3 / 2 + 3 / 2 = 27 / 4 := by norm_num

end ThreePrimesRefinedConstantM168
