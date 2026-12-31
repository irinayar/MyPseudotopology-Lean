import Mathlib

/-!
# ThreePrimesSkipTwoM200: cut one without cut two

Claude, Wednesday 2026-12-30 (Phoenix). Review of Codex's SkipTwo (30 December 2026, 16:19):
sets `C` of cut indices with `1 ∈ C`, `2 ∉ C`, in the ternary setting of M186-M187. With the
phase weights `w₀, w₁, w₂, h = w₃` (summing to one), `d = 1/2 - h`,
`P = 3/2 - 5w₁ - 3w₂ - 4h`, `E = w₁ + w₂/3 + (2/9)[P]₊`, the phase constraint is
`d ≤ 1/52 + 22E`, and `W_C ≥ H(d) + 2E/3` with the convex function `H` of the note. This module
checks the algebra of the proof: the singleton identities, the steps of the phase constraint,
the supporting-line step and the constants.

No `sorry`, no new axiom.
-/

namespace ThreePrimesSkipTwoM200

/-- The singleton identities `F_i - F + 1/2 = q_i(d) + ε_i`, with `F_i = -2 + Σ_j w_j s_{i+j}`,
`s = (1,-1,0,0)`, `w₀ = 1 - w₁ - w₂ - h`, `d = 1/2 - h`, `q = (1/2, -3d, -1/2, -d)`,
`ε = (0, 3w₁ + 2w₂, 2w₁ + 2w₂, 3w₁)`. -/
theorem singleton_identities (w1 w2 h : ℝ) :
    let w0 := 1 - w1 - w2 - h
    let F0 := -2 + w0 - w1
    let d := 1 / 2 - h
    (F0 - F0 + 1 / 2 = 1 / 2) ∧
    ((-2 - w0 + h) - F0 + 1 / 2 = -3 * d + (3 * w1 + 2 * w2)) ∧
    ((-2 + w2 - h) - F0 + 1 / 2 = -1 / 2 + (2 * w1 + 2 * w2)) ∧
    ((-2 + w1 - w2) - F0 + 1 / 2 = -d + 3 * w1) := by
  intro w0 F0 d
  refine ⟨by ring, by simp only [w0, F0, d]; ring, by simp only [w0, F0]; ring,
    by simp only [w0, F0, d]; ring⟩

/-- The errors `ε_i` lie in `[0, 6E]`. -/
theorem errors_small (w1 w2 E : ℝ) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2) (hE : w1 + w2 / 3 ≤ E) :
    3 * w1 + 2 * w2 ≤ 6 * E ∧ 2 * w1 + 2 * w2 ≤ 6 * E ∧ 3 * w1 ≤ 6 * E := by
  refine ⟨by linarith, by linarith, by linarith⟩

/-- First step of the phase constraint: `P ≤ 9E/2` and `w₁ + w₂ ≤ 3E` give
`h ≥ 3/8 - 39E/8`, which suffices when `E ≥ 1/160`. -/
theorem first_step (w1 w2 h E : ℝ) (h2 : 0 ≤ w2)
    (hP : 3 / 2 - 5 * w1 - 3 * w2 - 4 * h ≤ 9 * E / 2) (hw : w1 + w2 ≤ 3 * E) :
    3 / 8 - 39 * E / 8 ≤ h ∧ (1 / 160 ≤ E → 1 / 2 - h ≤ 1 / 52 + 22 * E) := by
  refine ⟨by linarith, fun hE => by linarith⟩

/-- For `E < 1/160`: `h > 0.34`, and `1 - 3E - 25/52 > 1/2`. -/
theorem small_E (E : ℝ) (hE : E < 1 / 160) :
    (34 : ℝ) / 100 < 3 / 8 - 39 * E / 8 ∧ (1 : ℝ) / 2 < 1 - 3 * E - 25 / 52 := by
  constructor <;> linarith

/-- The elementary step: for `y ≤ 1/2` and every integer `k`, `9y ≤ 4 + |9y - k|`;
hence `9y ≤ 4 + ‖9y‖`. -/
theorem nine_step (y : ℝ) (k : ℤ) (h1 : y ≤ 1 / 2) :
    9 * y ≤ 4 + |9 * y - k| := by
  rcases le_or_gt k 4 with hk | hk
  · have : (k : ℝ) ≤ 4 := by exact_mod_cast hk
    have := le_abs_self (9 * y - k)
    linarith
  · have : (5 : ℝ) ≤ k := by exact_mod_cast hk
    have := neg_abs_le (9 * y - k)
    linarith

/-- Iterating `v_i ≤ ℓ_i + 4/81 + v_{i+1}/81` (from `81 v_i ≤ 81 ℓ_i + 4 + v_{i+1}`):
`v_0 ≤ Σ_{i<K} 81^{-i} ℓ_i + (4/81) Σ_{i<K} 81^{-i} + v_K / 81^K`. -/
theorem iterate (v l : ℕ → ℝ) (hs : ∀ i, 81 * v i ≤ 81 * l i + 4 + v (i + 1)) (K : ℕ) :
    v 0 ≤ ∑ i ∈ Finset.range K, (l i + 4 / 81) / 81 ^ i + v K / 81 ^ K := by
  induction K with
  | zero => simp
  | succ n ih =>
    have h := hs n
    have hp : (0 : ℝ) < 81 ^ n := by positivity
    rw [Finset.sum_range_succ]
    have h1 : v n ≤ (l n + 4 / 81) + v (n + 1) / 81 := by linarith
    have e : v n / 81 ^ n ≤ (l n + 4 / 81) / 81 ^ n + v (n + 1) / 81 ^ (n + 1) := by
      calc v n / 81 ^ n ≤ ((l n + 4 / 81) + v (n + 1) / 81) / 81 ^ n :=
            div_le_div_of_nonneg_right h1 hp.le
        _ = (l n + 4 / 81) / 81 ^ n + v (n + 1) / 81 ^ (n + 1) := by
            rw [pow_succ]; field_simp
    linarith

/-- The geometric constant: `(4/81) Σ_{i≥0} 81^{-i} = 1/20`. -/
theorem geometric_constant : (4 / 81 : ℚ) / (1 - 1 / 81) = 1 / 20 := by norm_num

/-- The bound on `w₀`: if `v ≤ 1/2`, `0 ≤ E` and `v ≤ 1/20 + 6E`, then
`81/(80(2 - v)) ≤ 27/52 + 3E`. -/
theorem w0_bound (v E : ℝ) (h1 : v ≤ 1 / 2) (hE : 0 ≤ E)
    (hv : v ≤ 1 / 20 + 6 * E) : 81 / (80 * (2 - v)) ≤ 27 / 52 + 3 * E := by
  rw [div_le_iff₀ (by linarith)]
  have k := mul_nonneg hE (by linarith : (0 : ℝ) ≤ 1 / 2 - v)
  have e : (27 / 52 + 3 * E) * (80 * (2 - v)) = 27 / 52 * 80 * (2 - v) + 240 * (E * (2 - v)) := by
    ring
  have k2 : 360 * E ≤ 240 * (E * (2 - v)) := by linarith [k]
  rw [e]; linarith

/-- The drops at index 4: with `z = (2 - v)/3`, `U₄ = (1 - z)/z` and `U₅ = v/(2 - v)` differ by
`1/(2 - v)`; and `(1/(2-v))(1 + 1/80) = 81/(80(2-v))`. -/
theorem first_drop (v : ℝ) (hv : v < 2) :
    (1 - (2 - v) / 3) / ((2 - v) / 3) - v / (2 - v) = 1 / (2 - v) ∧
    1 / (2 - v) * (1 + 1 / 80) = 81 / (80 * (2 - v)) := by
  have h : (2 - v) ≠ 0 := by linarith
  constructor
  · field_simp; ring
  · field_simp; ring

/-- The phase constraint closes: `h = 1 - w₀ - w₁ - w₂ ≥ 25/52 - 6E` gives
`d ≤ 1/52 + 22E`. -/
theorem constraint_closes (w0 w1 w2 h E : ℝ) (hs : w0 + w1 + w2 + h = 1) (hE : 0 ≤ E)
    (h0 : w0 ≤ 27 / 52 + 3 * E) (hw : w1 + w2 ≤ 3 * E) : 1 / 2 - h ≤ 1 / 52 + 22 * E := by
  linarith

/-- The extreme phase `13/1620`: `3⁵ x = 2 - 1/20`, `w₀ = 27/52`, `h = 25/52`, `d = 1/52`;
and at
`2/243`: `h = 1/2`, `d = 0`, `P = -1/2 < 0`. -/
theorem phases :
    (3 : ℚ) ^ 5 * (13 / 1620) = 2 - 1 / 20 ∧ (81 : ℚ) / (80 * (2 - 1 / 20)) = 27 / 52 ∧
    (1 : ℚ) - 27 / 52 = 25 / 52 ∧ (1 / 2 : ℚ) - 25 / 52 = 1 / 52 ∧
    (3 / 2 : ℚ) - 4 * (25 / 52) < 0 ∧ (3 / 2 : ℚ) - 4 * (1 / 2) = -1 / 2 := by norm_num

/-- The singleton lower bound: with `0 ≤ ε_m, ε_n ≤ 6E` and `a, b ≥ 0`,
`a(q_m + ε_m) - b(q_n + ε_n) ≥ a q_m - b q_n - 6bE`; hence the positive part too. -/
theorem singleton_bound (a b qm qn em en E : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hm : 0 ≤ em)
    (hn : en ≤ 6 * E) :
    a * qm - b * qn - 6 * b * E ≤ max (a * (qm + em) - b * (qn + en)) 0 := by
  have k1 := mul_nonneg ha hm
  have k2 := mul_le_mul_of_nonneg_left hn hb
  have : a * qm - b * qn - 6 * b * E ≤ a * (qm + em) - b * (qn + en) := by
    linarith
  exact le_trans this (le_max_left _ _)

/-- The successor weights: `Σ_{n≥3} 3^{-n} = 1/18`, so the error is at most `6E/18 = E/3`,
and `E - E/3 = 2E/3`. -/
theorem successor_weights : (1 / 27 : ℚ) / (1 - 1 / 3) = 1 / 18 ∧ (6 : ℚ) / 18 = 1 / 3 := by
  norm_num

/-- The supporting-line step: if `-1/80 ≤ g ≤ 0`, `d - 1/52 ≤ 22E`, `E ≥ 0`, then
`g(d - 1/52) + 2E/3 ≥ (2/3 - 22/80)E ≥ 0`. -/
theorem supporting_line (g d E : ℝ) (hg : g ≤ 0) (hg' : -1 / 80 ≤ g) (hE : 0 ≤ E)
    (hd : d - 1 / 52 ≤ 22 * E) :
    (2 / 3 - 22 / 80) * E ≤ g * (d - 1 / 52) + 2 * E / 3 ∧ 0 < (2 / 3 - 22 / 80 : ℝ) := by
  refine ⟨?_, by norm_num⟩
  rcases le_total d (1 / 52) with h | h
  · have k := mul_nonneg_of_nonpos_of_nonpos hg (by linarith : d - 1 / 52 ≤ 0)
    linarith
  · have k := mul_le_mul_of_nonpos_left hd hg
    have k2 := mul_nonneg (by linarith : (0 : ℝ) ≤ g + 1 / 80) hE
    linarith

/-- The constants of the slope test: the negative part is at most
`3 Σ_{j≥1} 3^{-(4j+1)} = 1/80`; the thresholds `1/54` and `1/(6·3⁵)` lie below `1/52`; an
active pair `m ≡ 1`, `m+1` contributes `a(1/6 - 3/52) = 17a/156`. -/
theorem slope_constants (a : ℝ) :
    (3 : ℚ) * ((1 / 3 ^ 5) / (1 - 1 / 81)) = 1 / 80 ∧ (1 / 54 : ℚ) < 1 / 52 ∧
    (1 : ℚ) / (6 * 3 ^ 5) < 1 / 52 ∧
    a * (-3 * (1 / 52)) - a / 3 * (-1 / 2) = a * (17 / 156) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by ring⟩

/-- The stated values: `3/2 + 17/(156·3⁵) = 56879/37908`, `122/81 = 3/2 + 1/162`,
`9842/6561 = 3/2 + 1/13122`. -/
theorem stated_values :
    (3 / 2 : ℚ) + 17 / 156 / 3 ^ 5 = 56879 / 37908 ∧ (122 / 81 : ℚ) = 3 / 2 + 1 / 162 ∧
    (9842 / 6561 : ℚ) = 3 / 2 + 1 / 13122 := by norm_num

end ThreePrimesSkipTwoM200
