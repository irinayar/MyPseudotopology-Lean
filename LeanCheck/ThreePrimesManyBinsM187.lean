import Mathlib

/-!
# ThreePrimesManyBinsM187: review of Codex's ManyBins (many ternary bins)

Claude, Tuesday 2026-12-29 (Phoenix). The algebra behind the extrema for ternary cuts:
the four elementary band values, the fine band masses, the vanishing of totals five and more,
the lower bound with cut one, the two omitted polynomials for cuts one and two, the range of the
largest bin at `E_0`, the sign of pairs with it, the repaired margin of the supporting function,
and the numbers of the phase exclusion.

No `sorry`, no new axiom.
-/

namespace ThreePrimesManyBinsM187

/-- `Q(n) = ((n-1)^2 - n)/2`. -/
noncomputable def Q (n : ℝ) : ℝ := ((n - 1) ^ 2 - n) / 2

/-- The four elementary band values `(3(-2+s_i) - (-2+s_{i+1}))/2` with `s = (1,-1,0,0)`. -/
theorem band_values :
    (3 * (-2 + 1) - (-2 + -1)) / 2 = (0 : ℚ) ∧ (3 * (-2 + -1) - (-2 + 0)) / 2 = (-7 / 2 : ℚ) ∧
    (3 * (-2 + 0) - (-2 + 0)) / 2 = (-2 : ℚ) ∧ (3 * (-2 + 0) - (-2 + 1)) / 2 = (-5 / 2 : ℚ) := by
  norm_num

/-- The masses of the bands in one residue class mod four: `(2/3) * 81/80 = 27/40`. -/
theorem fine_mass : (2 / 3 : ℚ) * (1 / (1 - 1 / 81)) = 27 / 40 := by norm_num

/-- Totals five and more vanish: values `≤ 0` and `-F ≤ 3` give at most `3 - Q 5 < 0`. -/
theorem total_five (S F : ℝ) (hS : S ≤ 0) (hF : -3 ≤ F) : S - F - Q 5 < 0 := by
  unfold Q; nlinarith

/-- `Q(n+1) - Q(n) = n - 1`. -/
theorem q_step (n : ℝ) : Q (n + 1) - Q n = n - 1 := by unfold Q; ring

/-- The lower bound with cut one: `-F + (F - F_1 - 1/2)/3 = 3/2 + w_1 + w_2/3`. -/
theorem cut_one_bound (w0 w1 w2 w3 : ℝ) (h : w0 + w1 + w2 + w3 = 1) :
    let F := -2 + w0 - w1; let F1 := -2 - w0 + w3;
    -F + (F - F1 - 1 / 2) / 3 = 3 / 2 + w1 + w2 / 3 := by
  intro F F1
  have : w0 = 1 - w1 - w2 - w3 := by linarith
  simp only [F, F1, this]; ring

/-- The far pair for cuts one and two: `2B_big - F - Q 2 = 3/2 - 5w_1 - 3w_2 - 4w_3`. -/
theorem far_pair (w0 w1 w2 w3 : ℝ) (h : w0 + w1 + w2 + w3 = 1) :
    let F := -2 + w0 - w1; let F1 := -2 - w0 + w3;
    2 * ((3 * F - F1) / 2) - F - Q 2 = 3 / 2 - 5 * w1 - 3 * w2 - 4 * w3 := by
  intro F F1
  have : w0 = 1 - w1 - w2 - w3 := by linarith
  simp only [F, F1, this, Q]; ring

/-- The middle singleton for cuts one and two: `B_mid - F - Q 1 = -2 + 7w_1/2 + 2w_2 + 9w_3/2`. -/
theorem middle_single (w0 w1 w2 w3 : ℝ) (h : w0 + w1 + w2 + w3 = 1) :
    let F := -2 + w0 - w1; let F1 := -2 - w0 + w3; let F2 := -2 + w2 - w3;
    (3 * F1 - F2) / 2 - F - Q 1 = -2 + 7 / 2 * w1 + 2 * w2 + 9 / 2 * w3 := by
  intro F F1 F2
  have : w0 = 1 - w1 - w2 - w3 := by linarith
  simp only [F, F1, F2, this, Q]; ring

/-- At `E_0` the largest bin has value in `[-1, -3/4]` when `α ≤ 1/9`. -/
theorem big_bin_range (α G : ℝ) (ha : 0 < α) (ha9 : α ≤ 1 / 9) (hG1 : -3 ≤ G) (hG2 : G ≤ -1) :
    -1 ≤ (-1 - α * G) / (1 - α) ∧ (-1 - α * G) / (1 - α) ≤ -3 / 4 := by
  have hb : 0 < 1 - α := by linarith
  constructor
  · rw [le_div_iff₀ hb]; nlinarith
  · rw [div_le_iff₀ hb]; nlinarith

/-- A pair of the largest bin with a bin of value at most `-7/8` is negative at total two. -/
theorem pair_negative (B x : ℝ) (hB : B ≤ -3 / 4) (hx : x ≤ -7 / 8) : B + x - (-1) - Q 2 < 0 := by
  unfold Q; nlinarith

/-- The counterexample `C = {4,5}`: largest bin `-1`, isolated band `0`, pair polynomial `1/2`. -/
theorem pair_counterexample : (-1 : ℝ) + 0 - (-1) - Q 2 = 1 / 2 := by unfold Q; norm_num

/-- The change of a pair (largest bin, isolated band) between `E_0` and `E_j` is at least `-4`. -/
theorem pair_change (α d : ℝ) (ha : 0 ≤ α) (ha9 : α ≤ 1 / 9) (hd : d ≤ 2) :
    -4 ≤ -α * (2 + d) / (1 - α) - 7 / 2 := by
  have hb : 0 < 1 - α := by linarith
  have : α * (2 + d) / (1 - α) ≤ 1 / 2 := by
    rw [div_le_iff₀ hb]; nlinarith
  have h2 : -α * (2 + d) / (1 - α) = -(α * (2 + d) / (1 - α)) := by ring
  linarith

/-- The repaired margin of the supporting function stays positive for `α ≤ 1/9`. -/
theorem repaired_margin (α : ℝ) (ha : 0 ≤ α) (ha9 : α ≤ 1 / 9) :
    0 < 1 - 6 * α - 4 * α ^ 2 - 2 * α ^ 3 - α ^ 4 - 1 / 30 := by
  nlinarith [pow_le_pow_left₀ ha ha9 2, pow_le_pow_left₀ ha ha9 3, pow_le_pow_left₀ ha ha9 4]

/-- The isolated bands of index divisible by four have total mass at most `1/120`. -/
theorem isolated_mass : (2 / 3 : ℚ) * (1 / 81) * (1 / (1 - 1 / 81)) = 1 / 120 := by norm_num

/-- The numbers of the phase exclusion for cuts one and two. -/
theorem gap_numbers :
    (37 / 100 : ℚ) < (3 / 2 - 45 / 100000 - 15 / 10000) / 4 ∧
    (2 + 45 / 100000 : ℚ) / (9 / 2) < 446 / 1000 ∧
    (1 : ℚ) / (54 * (37 / 100)) < 51 / 1000 ∧
    (9997 / 10000 : ℚ) - 446 / 1000 = 5537 / 10000 ∧
    (1 : ℚ) / (1 + 5537 / 10000) < 644 / 1000 ∧
    (3 / 10000 : ℚ) < (68 / 1000 - 1 / 18) / (1932 / 1000) := by
  norm_num

/-- The relaxation point `(3/5,0,0,2/5)` for cuts one and two: `F = -7/5`, band values
`-1, -21/10, -12/5`, and the value `3/2`. -/
theorem relaxation_point :
    let F : ℚ := -2 + 3 / 5; let F1 : ℚ := -2 - 3 / 5 + 2 / 5; let F2 : ℚ := -2 + 0 - 2 / 5;
    F = -7 / 5 ∧ (3 * F - F1) / 2 = -1 ∧ (3 * F1 - F2) / 2 = -21 / 10 ∧ F2 = -12 / 5 ∧
      (-F - 1 / 2) + 2 / 3 * ((3 * F - F1) / 2 - F + 1 / 2) = 3 / 2 ∧
      2 * ((3 * F - F1) / 2) - F + 1 / 2 < 0 := by
  norm_num

end ThreePrimesManyBinsM187
