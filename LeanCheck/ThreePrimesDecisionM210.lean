import Mathlib

/-!
# ThreePrimesDecisionM210

Claude, Thursday 2026-12-31 (Phoenix). Review of Codex's Decision note (23:35): deciding the
uniqueness of the minimizing phase from an infinite cut set. Formalized: the derivative coefficient
of an odd cut, the domination constants `1/20` and `7/20` of the first mismatch, the forcing
pattern (offsets `0, 1, 4, 6, 7, 10`) with its switches `-1/162`, `1/54` and its two indicators,
the probability `2^-11` and the bound `24578`, the positive homogeneity and the geometric factor
behind the exact finite form of an eventually periodic `H`, the residues of the reduction, and the
distances of the gap-bound example.
Not formalized: the phase classification, the computability arguments, the finite checks.
-/

namespace ThreePrimesDecisionM210

/-- Odd profiles have slope `-a`, even ones slope `0`: the incoming and outgoing hinges of an odd
cut contribute `a (A_in - A_out)` to the one-sided derivative. -/
theorem odd_coefficient (a Ain Aout : ℝ) :
    Ain * (0 - (-a)) + Aout * (-a - 0) = a * (Ain - Aout) := by ring

/-- An odd-to-odd hinge splits as an outgoing term of `i` and an incoming term of `j`. -/
theorem odd_odd (ai aj A : ℝ) : A * (-ai - (-aj)) = aj * A - ai * A := by ring

/-- Later odd weights after a cut `j ≡ 1`: ratios alternate `1/27`, `1/3`. -/
theorem later_after_one : ((1 : ℚ) / 27 + 1 / 81) / (1 - 1 / 81) = 1 / 20 := by norm_num

/-- Later odd weights after a cut `j ≡ 3`: ratios alternate `1/3`, `1/27`. -/
theorem later_after_three : ((1 : ℚ) / 3 + 1 / 81) / (1 - 1 / 81) = 7 / 20 := by norm_num

/-- The first nonzero coefficient fixes the sign of the derivative. -/
theorem first_mismatch (a x : ℝ) (ha : 0 < a) (hx : |x| ≤ 7 / 20 * a) :
    0 < a + x ∧ -a + x < 0 := by
  constructor <;> cases abs_le.mp hx <;> linarith

/-- Forcing pattern, offset 1 (`j ≡ 1`): incoming edge from offset 0 active on `I`. -/
theorem incoming_one (d : ℚ) (hd : -9 / 164 ≤ d) : -3 * d / 3 < 1 / 2 := by linarith

/-- Offset 1 to offset 4: the outgoing edge is active exactly below `-1/162`. -/
theorem switch_one (d : ℚ) : 1 / 2 / 81 < -3 * d / 3 ↔ d < -1 / 162 := by
  constructor <;> intro h <;> linarith

/-- Forcing pattern, offset 7 (`j ≡ 3`): incoming edge from offset 6 inactive on `I`. -/
theorem incoming_seven (d : ℚ) (hd : d ≤ 1 / 52) : ¬ (-d / 3 < -1 / 2) := by
  intro h; linarith

/-- Offset 7 to offset 10: the outgoing edge is active exactly below `1/54`. -/
theorem switch_seven (d : ℚ) : -1 / 2 / 27 < -d ↔ d < 1 / 54 := by
  constructor <;> intro h <;> linarith

/-- On each side of every point one coefficient is nonzero: the two ranges overlap. -/
theorem overlap (d : ℚ) : -1 / 162 < d ∨ d < 1 / 54 := by
  rcases lt_or_ge d 0 with h | h
  · right; linarith
  · left; linarith

/-- Fair cuts: `ρ = 2^-11` and the expected stopping bound `2 + 12/ρ`. -/
theorem fair_block : ((1 : ℚ) / 2) ^ 6 * (1 - 1 / 2) ^ 5 = 1 / 2048 ∧
    (2 : ℚ) + 12 / (1 / 2048) = 24578 := by norm_num

/-- Hinges scale: `[c x]_+ = c [x]_+` for `c > 0`. -/
theorem hinge_scale (c x : ℝ) (hc : 0 < c) : max (c * x) 0 = c * max x 0 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right (mul_nonpos_of_nonneg_of_nonpos hc.le h), max_eq_right h, mul_zero]
  · rw [max_eq_left (mul_nonneg hc.le h), max_eq_left h]

/-- The periods sum geometrically: `∑ 3^{-nL} = 1/(1 - 3^{-L})`. -/
theorem period_sum (L : ℕ) (hL : 1 ≤ L) :
    ∑' n : ℕ, ((1 : ℝ) / 3 ^ L) ^ n = (1 - 1 / 3 ^ L)⁻¹ := by
  apply tsum_geometric_of_lt_one (by positivity)
  rw [div_lt_one (by positivity)]
  exact one_lt_pow₀ (by norm_num) (by omega)

/-- Reduction: appending `e + 1` and `e + 4h + 6` alternates the even residues. -/
theorem residues (e h : ℕ) :
    (e % 4 = 0 → (e + 4 * h + 6) % 4 = 2) ∧ (e % 4 = 2 → (e + 4 * h + 6) % 4 = 0) := by
  constructor <;> intro h' <;> omega

/-- Gap-bound example: successive distances in the pattern and back to the evens are at most 3. -/
theorem pattern_gaps : [1 - 0, 4 - 1, 6 - 4, 7 - 6, 10 - 7, 12 - 10].all (· ≤ 3) = true := by
  decide

end ThreePrimesDecisionM210
