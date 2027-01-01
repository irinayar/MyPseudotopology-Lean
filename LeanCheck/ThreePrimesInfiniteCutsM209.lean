import Mathlib

/-!
# ThreePrimesInfiniteCutsM209

Claude, Thursday 2026-12-31 (Phoenix). Review of Codex's InfiniteCuts (23:25): countably many
ternary cuts. Formalized: the exact algebra of the profile truncation (Poisson splitting of one bin,
the cost `2 h1 h2 |R1 - R2| / (h1 + h2)`, the mean absolute deviation bound for rates in an interval
of length four, the bin-rate range `[-4, 0]`), and the pair identities behind Codex's example of a
unique minimum with both one-sided derivatives zero, with the index sequence `e`.
Not formalized: the uniform estimates of the statistical truncation, the model, the series.
-/

namespace ThreePrimesInfiniteCutsM209

/-- Linear term after splitting a bin `(h1 + h2)` into `h1`, `h2`, minus the term before. -/
theorem split_linear (B1 B2 h1 h2 z1 z2 : ℝ) (h1p : 0 < h1) (h2p : 0 < h2) :
    B1 * (z1 / h1 - 1) + B2 * (z2 / h2 - 1) - (B1 + B2) * ((z1 + z2) / (h1 + h2) - 1) =
      (B1 / h1 - B2 / h2) * (h2 * z1 - h1 * z2) / (h1 + h2) := by
  field_simp
  ring

/-- Pointwise bound behind `E|h2 Z1 - h1 Z2| ≤ 2 h1 h2`. -/
theorem split_abs (h1 h2 z1 z2 : ℝ) (h1p : 0 ≤ h1) (h2p : 0 ≤ h2) (z1p : 0 ≤ z1) (z2p : 0 ≤ z2) :
    |h2 * z1 - h1 * z2| ≤ h2 * z1 + h1 * z2 := by
  rw [abs_le]; constructor <;> nlinarith [mul_nonneg h2p z1p, mul_nonneg h1p z2p]

/-- The cost factor: `h1 h2 / (h1 + h2) ≤ min h1 h2` and `≤ (h1 + h2) / 4`. -/
theorem split_factor (h1 h2 : ℝ) (h1p : 0 < h1) (h2p : 0 < h2) :
    h1 * h2 / (h1 + h2) ≤ h1 ∧ h1 * h2 / (h1 + h2) ≤ h2 ∧ h1 * h2 / (h1 + h2) ≤ (h1 + h2) / 4 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [div_le_iff₀ (by linarith)] <;> nlinarith [sq_nonneg (h1 - h2)]

/-- Chord bound: on `[a, b]` the positive part `(x - μ)⁺` lies below the chord. -/
theorem chord (a b μ x : ℝ) (hab : a < b) (hμ1 : a ≤ μ) (hμ2 : μ ≤ b) (hx1 : a ≤ x) (hx2 : x ≤ b) :
    max (x - μ) 0 ≤ (b - μ) * (x - a) / (b - a) := by
  rw [le_div_iff₀ (by linarith)]
  rcases le_total x μ with h | h
  · rw [max_eq_right (by linarith)]; nlinarith
  · rw [max_eq_left (by linarith)]; nlinarith

/-- Hence the mean absolute deviation is at most `2 (b - μ)(μ - a)/(b - a) ≤ (b - a)/2`;
for rates in `[-4, 0]` this is `2`. -/
theorem mad_bound (a b μ : ℝ) (hab : a < b) :
    2 * ((b - μ) * (μ - a) / (b - a)) ≤ (b - a) / 2 := by
  rw [mul_div_assoc', div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith [sq_nonneg (a + b - 2 * μ)]

/-- Bin rates: `-3 ≤ F ≤ -1` and `3 b ≤ a` give `-4 (a - b) ≤ a F(ax) - b F(bx) ≤ 0`. -/
theorem bin_rate (a b F1 F2 : ℝ) (hb : 0 ≤ b) (hab : 3 * b ≤ a) (h1 : -3 ≤ F1) (h2 : F1 ≤ -1)
    (h3 : -3 ≤ F2) (h4 : F2 ≤ -1) : -4 * (a - b) ≤ a * F1 - b * F2 ∧ a * F1 - b * F2 ≤ 0 := by
  have ha : 0 ≤ a := by linarith
  constructor <;> nlinarith [mul_nonneg ha (by linarith : (0 : ℝ) ≤ F1 + 3),
    mul_nonneg ha (by linarith : (0 : ℝ) ≤ -1 - F1), mul_nonneg hb (by linarith : (0 : ℝ) ≤ F2 + 3),
    mul_nonneg hb (by linarith : (0 : ℝ) ≤ -1 - F2)]

/-- Pair with incoming active hinge (`e_{i-1} ≡ 0`, `e_i ≡ 2`): with `c t = E`,
`A + c d + (E - c d)⁺ = (A + E) + c (d - t)⁺`. -/
theorem pair_up (A E c d t : ℝ) (hc : 0 < c) (ht : c * t = E) :
    A + c * d + max (E - c * d) 0 = (A + E) + c * max (d - t) 0 := by
  rcases le_total d t with h | h
  · rw [max_eq_left (by nlinarith), max_eq_right (by linarith)]; ring
  · rw [max_eq_right (by nlinarith), max_eq_left (by linarith)]; nlinarith

/-- Pair with inactive incoming hinge (`e_{i-1} ≡ 2`, `e_i ≡ 0`): with `c t = -E`,
`(-c d - E)⁺ = c (t - d)⁺`. -/
theorem pair_down (E c d t : ℝ) (hc : 0 < c) (ht : c * t = -E) :
    max (-c * d - E) 0 = c * max (t - d) 0 := by
  rw [mul_max_of_nonneg _ _ hc.le, mul_zero]; congr 1; linarith

/-- Codex's index sequence: `e_0 = 0`, `e_1 = 4`, `e_{i} = e_{i-1} + 4 i + 2`. -/
def e : ℕ → ℕ
  | 0 => 0
  | 1 => 4
  | (n + 2) => e (n + 1) + 4 * (n + 2) + 2

/-- The recursion step. -/
theorem e_succ (n : ℕ) : e (n + 2) = e (n + 1) + 4 * (n + 2) + 2 := rfl

/-- Distances from `j_i = e_{i-1} + 1` to `e_i`: `4 i + 1` for `i ≥ 2`, hence unbounded. -/
theorem distance (n : ℕ) : e (n + 2) = (e (n + 1) + 1) + (4 * (n + 2) + 1) := by
  rw [e_succ]; ring

/-- Residues alternate: `e_i ≡ 0` for odd `i` and `≡ 2` for even `i ≥ 2` (mod 4). -/
theorem residues (n : ℕ) : e (2 * n + 1) % 4 = 0 ∧ e (2 * n + 2) % 4 = 2 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ k ih =>
    have h1 : e (2 * k + 3) = e (2 * k + 2) + 4 * (2 * k + 3) + 2 := e_succ (2 * k + 1)
    have h2 : e (2 * k + 4) = e (2 * k + 3) + 4 * (2 * k + 4) + 2 := e_succ (2 * k + 2)
    show e (2 * k + 3) % 4 = 0 ∧ e (2 * k + 4) % 4 = 2
    omega

/-- First values and the first switches: `t_1 = -1/162`, `t_2 = 1/118098`, `t_3 = -1/3188646`. -/
theorem first_values : e 1 = 4 ∧ e 2 = 14 ∧ e 3 = 28 ∧ e 4 = 46 ∧
    (1 : ℚ) / (2 * 3 * 3 ^ 3) = 1 / 162 ∧ (1 : ℚ) / (2 * 3 * 3 ^ 9) = 1 / 118098 ∧
    (1 : ℚ) / (2 * 1 * 3 ^ 13) = 1 / 3188646 := by
  refine ⟨rfl, rfl, rfl, rfl, ?_, ?_, ?_⟩ <;> norm_num

/-- The variant with distance five: switches `-1/486` (`c = 1`) and `1/1458` (`c = 3`). -/
theorem variant : (1 : ℚ) / (2 * 1 * 3 ^ 5) = 1 / 486 ∧ (1 : ℚ) / (2 * 3 * 3 ^ 5) = 1 / 1458 := by
  norm_num

/-- `F` attains both bounds: partial sums of `(1,-2,1,0)` give `F(3^-5) = -1`, `F(3^-6) = -3`. -/
theorem F_extremes :
    (-2 : ℤ) + (1 - 2 + 1 + 0 + 1) = -1 ∧ (-2 : ℤ) + (1 - 2 + 1 + 0 + 1 - 2) = -3 := by
  norm_num

end ThreePrimesInfiniteCutsM209
