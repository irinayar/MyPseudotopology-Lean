import Mathlib

/-!
# ThreePrimesRefinedMinimumM190: the exact minimum for every refinement of cuts one and two

Claude, Wednesday 2026-12-30 (Phoenix). Review of Codex's RefinedMinimum (29 December 2026,
23:32): the signed singleton of a bin starting at a multiple of four, the drops `d_i` at the
minimizing phase, the weight bound `1/240`, the convex-combination step, the linear forms
`D_i`, and the four tabulated minima.

No `sorry`, no new axiom.
-/

namespace ThreePrimesRefinedMinimumM190

/-- The signed singleton of a bin `(b, a]` starting at a multiple of four (`F_m = F`):
`a F - b F_n - (a - b) F + (a - b)/2 = (a - b)/2 + b (F - F_n)`. -/
theorem signed_singleton (a b F Fn : ℝ) :
    (a * F - b * Fn) - (a - b) * F + (a - b) / 2 = (a - b) / 2 + b * (F - Fn) := by ring

/-- The forms `D_i = F_0 - F_i` with `w0 = 1 - w1 - w2 - w3`. -/
theorem drop_forms (w1 w2 w3 : ℝ) :
    let w0 := 1 - w1 - w2 - w3
    (-2 + w0 - w1) - (-2 - w0 + w3) = 2 - 3 * w1 - 2 * w2 - 3 * w3 ∧
    (-2 + w0 - w1) - (-2 + w2 - w3) = 1 - 2 * w1 - 2 * w2 ∧
    (-2 + w0 - w1) - (-2 + w1 - w2) = 1 - 3 * w1 - w3 := by
  intro w0; simp only [w0]; refine ⟨by ring, by ring, by ring⟩

/-- At `w = (2187, 0, 181, 1743)/4111` the drops are `(2631, 3749, 2368)/4111`. -/
theorem drops_x0 :
    (2 : ℚ) - 3 * 0 - 2 * (181 / 4111) - 3 * (1743 / 4111) = 2631 / 4111 ∧
    (1 : ℚ) - 2 * 0 - 2 * (181 / 4111) = 3749 / 4111 ∧
    (1 : ℚ) - 3 * 0 - 1743 / 4111 = 2368 / 4111 := by norm_num

/-- The drops at the minimizing phase are nonnegative. -/
theorem drops_nonneg :
    (0 : ℚ) ≤ 2631 / 4111 ∧ (0 : ℚ) ≤ 3749 / 4111 ∧ (0 : ℚ) ≤ 2368 / 4111 := by
  norm_num

/-- The weight bound: `sum_{k ≥ 1} 3^{-(4k+1)} = 1/240`. -/
theorem weight_sum : (1 / 3 ^ 5 : ℝ) / (1 - 1 / 81) = 1 / 240 := by norm_num

/-- Finite partial sums of the weights stay below `1/240`. -/
theorem weight_partial (K : ℕ) :
    ∑ k ∈ Finset.range K, (1 / 3 ^ 5 : ℝ) * (1 / 81) ^ k ≤ 1 / 240 := by
  have h := geom_sum_eq (show (1 / 81 : ℝ) ≠ 1 by norm_num) K
  rw [← Finset.mul_sum, h]
  have hp : 0 ≤ ((1 : ℝ) / 81) ^ K := by positivity
  have : ((1 / 81 : ℝ) ^ K - 1) / (1 / 81 - 1) = (1 - (1 / 81 : ℝ) ^ K) * (81 / 80) := by
    field_simp; ring
  rw [this]; nlinarith

/-- The convex-combination step: if `g ≥ 0`, each tilted value `g + δ_i / 240` is positive and
the weights `b_i ≥ 0` add up to at most `1/240`, then `g + Σ b_i δ_i > 0` (here for three
residues). -/
theorem convex_step (g d1 d2 d3 b1 b2 b3 : ℝ) (hg : 0 ≤ g)
    (h1 : 0 < g + d1 / 240) (h2 : 0 < g + d2 / 240) (h3 : 0 < g + d3 / 240)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hs : b1 + b2 + b3 ≤ 1 / 240) :
    0 ≤ g + b1 * d1 + b2 * d2 + b3 * d3 := by
  have e : g + b1 * d1 + b2 * d2 + b3 * d3 =
      (1 - 240 * (b1 + b2 + b3)) * g + 240 * b1 * (g + d1 / 240) + 240 * b2 * (g + d2 / 240)
        + 240 * b3 * (g + d3 / 240) := by ring
  rw [e]
  have : 0 ≤ 1 - 240 * (b1 + b2 + b3) := by linarith
  have := mul_nonneg this hg
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 240) hb1) h1.le
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 240) hb2) h2.le
  have := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 240) hb3) h3.le
  linarith

/-- Strict form of the convex step when `g > 0` (away from the minimizing phase). -/
theorem convex_step_strict (g d1 d2 d3 b1 b2 b3 : ℝ) (hg : 0 < g)
    (h1 : 0 < g + d1 / 240) (h2 : 0 < g + d2 / 240) (h3 : 0 < g + d3 / 240)
    (hb1 : 0 ≤ b1) (hb2 : 0 ≤ b2) (hb3 : 0 ≤ b3) (hs : b1 + b2 + b3 ≤ 1 / 240) :
    0 < g + b1 * d1 + b2 * d2 + b3 * d3 := by
  have e : g + b1 * d1 + b2 * d2 + b3 * d3 =
      (1 - 240 * (b1 + b2 + b3)) * g + 240 * b1 * (g + d1 / 240) + 240 * b2 * (g + d2 / 240)
        + 240 * b3 * (g + d3 / 240) := by ring
  rw [e]
  rcases eq_or_lt_of_le (show 0 ≤ b1 + b2 + b3 by linarith) with h0 | hpos
  · have hb1' : b1 = 0 := by linarith
    have hb2' : b2 = 0 := by linarith
    have hb3' : b3 = 0 := by linarith
    subst hb1' hb2' hb3'; simpa using hg
  · have : 0 ≤ 1 - 240 * (b1 + b2 + b3) := by linarith
    have := mul_nonneg this hg.le
    have k1 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 240) hb1) h1.le
    have k2 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 240) hb2) h2.le
    have k3 := mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 240) hb3) h3.le
    rcases lt_or_eq_of_le hb1 with p1 | p1
    · have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 240) p1) h1; linarith
    rcases lt_or_eq_of_le hb2 with p2 | p2
    · have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 240) p2) h2; linarith
    rcases lt_or_eq_of_le hb3 with p3 | p3
    · have := mul_pos (mul_pos (by norm_num : (0 : ℝ) < 240) p3) h3; linarith
    linarith

/-- The four tabulated minima from the formula. -/
theorem table_values :
    (37361 / 24666 : ℚ) + (1 / 3 ^ 4 - 1 / 3 ^ 5) / 2 + 1 / 3 ^ 5 * (2631 / 4111)
      = 3039725 / 1997946 ∧
    (37361 / 24666 : ℚ) + (1 / 3 ^ 4 - 1 / 3 ^ 6) / 2 + 1 / 3 ^ 6 * (3749 / 4111)
      = 3039703 / 1997946 ∧
    (37361 / 24666 : ℚ) + (1 / 3 ^ 4 - 1 / 3 ^ 5) / 2 + 1 / 3 ^ 5 * (2631 / 4111)
      + (1 / 3 ^ 8 - 1 / 3 ^ 10) / 2 + 1 / 3 ^ 10 * (3749 / 4111) + 1 / 3 ^ 12 / 2
      = 3324123080 / 2184753951 ∧
    (37361 / 24666 : ℚ) + (1 / 3 ^ 4 - 1 / 3 ^ 8) / 2 + (1 / 3 ^ 8 - 1 / 3 ^ 12) / 2
      + (1 / 3 ^ 12 - 1 / 3 ^ 16) / 2 + 1 / 3 ^ 16 / 2 = 506429 / 332991 := by norm_num

/-- All multiples of four with only multiples of four after them telescope to `3^{-4}/2`. -/
theorem all_fours_value : (37361 / 24666 : ℚ) + 1 / 3 ^ 4 / 2 = 506429 / 332991 := by norm_num

/-- The weight in the worst tested set stays below `1/240`. -/
theorem tested_weight : (82 / 19683 : ℚ) ≤ 1 / 240 := by norm_num

/-- Codex's slope remark: `4111 · 3^k mod 80` for `k = 0,1,2,3` is `31, 13, 39, 37`. -/
theorem residues_mod80 :
    4111 % 80 = 31 ∧ (4111 * 3) % 80 = 13 ∧ (4111 * 9) % 80 = 39 ∧ (4111 * 27) % 80 = 37 := by
  decide

end ThreePrimesRefinedMinimumM190
