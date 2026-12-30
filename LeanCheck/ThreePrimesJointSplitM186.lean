import Mathlib

/-!
# ThreePrimesJointSplitM186: review of Codex's JointPoisson (ternary split family)

Claude, Tuesday 2026-12-29 (Phoenix). The algebra behind the exact ranges of `e N TV` for the
ternary split `[0, bt) ∪ [bt, t)` with `α = 3^{-m}`, `b = 1 - α`: the two affine lower bounds,
the closeness of the far profile on the box, the signs of the polynomial at totals two and three,
the step of `Q`, the closed form at the extreme vertices, the comparison of the vertices, and the
exceptional phase `2/243` at `m = 1`.

* `sum_three`, `second_lower`, `far_close`, `far_pair_neg`, `mixed_pair_neg`, `near_triple_neg`,
  `q_step`, `max_vertex`, `min_vertex_one`, `min_vertex_two`, `other_vertices`,
  `exceptional_point`, `exceptional_value`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesJointSplitM186

/-- `Q(n) = ((n-1)^2 - n)/2`. -/
noncomputable def Q (n : ℝ) : ℝ := ((n - 1) ^ 2 - n) / 2

/-- The three terms of totals zero and one, with the weights `1, b, α`, sum to `-F`
(with `J = (F - αG)/b`, `b = 1 - α`). -/
theorem sum_three (F G α : ℝ) (hb : 1 - α ≠ 0) :
    (-F - Q 0) + (1 - α) * ((F - α * G) / (1 - α) - F - Q 1) + α * (G - F - Q 1) = -F := by
  unfold Q; field_simp; ring

/-- The total-zero term and the far singleton give `-F + α (F - G - 1/2)`. -/
theorem second_lower (F G α : ℝ) (hb : 1 - α ≠ 0) :
    (-F - Q 0) + (1 - α) * ((F - α * G) / (1 - α) - F - Q 1) = -F + α * (F - G - 1 / 2) := by
  unfold Q; field_simp; ring

/-- On the box `-3 ≤ F, G ≤ -1` with `0 < α ≤ 1/9`, `|J - F| ≤ 1/4`. -/
theorem far_close (F G α : ℝ) (ha : 0 < α) (ha9 : α ≤ 1 / 9) (hF1 : -3 ≤ F) (hF2 : F ≤ -1)
    (hG1 : -3 ≤ G) (hG2 : G ≤ -1) : |(F - α * G) / (1 - α) - F| ≤ 1 / 4 := by
  have hb : 0 < 1 - α := by linarith
  have h : (F - α * G) / (1 - α) - F = α * (F - G) / (1 - α) := by field_simp; ring
  rw [h, abs_le]
  constructor
  · rw [le_div_iff₀ hb]; nlinarith
  · rw [div_le_iff₀ hb]; nlinarith

/-- Far pair at total two: `2J - F - Q 2 ≤ F + 1 ≤ 0` once `J ≤ F + 1/4`. -/
theorem far_pair_neg (F J : ℝ) (hF : F ≤ -1) (hJ : J ≤ F + 1 / 4) : 2 * J - F - Q 2 ≤ 0 := by
  unfold Q; nlinarith

/-- Mixed pair at total two: `G + J - F - Q 2 ≤ -1/4`. -/
theorem mixed_pair_neg (F G J : ℝ) (hG : G ≤ -1) (hJ : J ≤ F + 1 / 4) :
    G + J - F - Q 2 ≤ -1 / 4 := by
  unfold Q; nlinarith

/-- All-near triple: `3G - F - Q 3 < 0` on the box. -/
theorem near_triple_neg (F G : ℝ) (hF : -3 ≤ F) (hG : G ≤ -1) : 3 * G - F - Q 3 < 0 := by
  unfold Q; nlinarith

/-- `Q(n+1) - Q(n) = n - 1`, so adding a count of value at most `-3/4` lowers the polynomial
once the total is at least two. -/
theorem q_step (n : ℝ) : Q (n + 1) - Q n = n - 1 := by
  unfold Q; ring

/-- Closed form at `F = -3`, `G = -1`: `3 + 3α²/4`. -/
theorem max_vertex (α : ℝ) :
    -(-3 : ℝ) + α * max ((-3) - (-1) - 1 / 2) 0 + α ^ 2 / 2 * max (2 * (-1) - (-3) + 1 / 2) 0
      = 3 + 3 * α ^ 2 / 4 := by
  norm_num; ring

/-- Minimum at `j = 0` for `m ≡ 1 (mod 4)`: `F = -1`, `G = -3` give `1 + 3α/2`. -/
theorem min_vertex_one (α : ℝ) :
    -(-1 : ℝ) + α * max ((-1) - (-3) - 1 / 2) 0 + α ^ 2 / 2 * max (2 * (-3) - (-1) + 1 / 2) 0
      = 1 + 3 * α / 2 := by
  norm_num; ring

/-- Minimum at `j = 0` for `m ≡ 2, 3 (mod 4)`: `F = -1`, `G = -2` give `1 + α/2`. -/
theorem min_vertex_two (α : ℝ) :
    -(-1 : ℝ) + α * max ((-1) - (-2) - 1 / 2) 0 + α ^ 2 / 2 * max (2 * (-2) - (-1) + 1 / 2) 0
      = 1 + α / 2 := by
  norm_num; ring

/-- At the vertices with `F ≥ -2` the closed form is below `3`: `2 + 3α/2 + 3α²/4 < 3`. -/
theorem other_vertices (α : ℝ) (ha : 0 < α) (ha9 : α ≤ 1 / 9) :
    2 + 3 * α / 2 + 3 * α ^ 2 / 4 < 3 := by
  nlinarith

/-- The exceptional phase `x = 2/243` at `m = 1`: the values `‖3^n x‖/(3^n x)` for `n = 4, 5` are
`1/2` and `0`, and for `n ≤ 3` the arguments are at most `1/2`. -/
theorem exceptional_point :
    (2 / 243 : ℚ) * 3 ^ 3 ≤ 1 / 2 ∧ (2 / 243 : ℚ) * 3 ^ 4 = 2 / 3 ∧ (1 / 3 : ℚ) / (2 / 3) = 1 / 2 ∧
    (2 / 243 : ℚ) * 3 ^ 5 = 2 := by
  norm_num

/-- At `m = 1`, `F = -3/2`, `G = -2`: `J = -5/4`, the near singleton vanishes, the terms of
total two are negative, and `W = q00 + b q01 = 3/2`. -/
theorem exceptional_value :
    let α : ℚ := 1 / 3; let F : ℚ := -3 / 2; let G : ℚ := -2; let J := (F - α * G) / (1 - α)
    J = -5 / 4 ∧ G - F + 1 / 2 = 0 ∧ 2 * G - F + 1 / 2 < 0 ∧ G + J - F + 1 / 2 < 0 ∧
      2 * J - F + 1 / 2 < 0 ∧ (-F - 1 / 2) + (1 - α) * (J - F + 1 / 2) = 3 / 2 := by
  norm_num

end ThreePrimesJointSplitM186
