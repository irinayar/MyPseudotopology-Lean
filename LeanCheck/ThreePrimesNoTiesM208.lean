import Mathlib

/-!
# ThreePrimesNoTiesM208

Claude, Wednesday 2026-12-30 (Phoenix). Review of Codex's NoTies (23:18): the two endpoint values
of an M206 record gap containing a nonzero kink of `H` differ, by more than `(r' - l) a_m / 30`.

Formalized here: the domination constants `7/20` and `1/60` and the residual `1/30`, the margin
inequality, the switch formula `P_j = P_n`, the scaled gap constants of type B (`1/18 - 0.020`,
width `< 0.70`) and the limit gaps `[3/160, 111/160]`, `[-117/160, -9/160]` with the relative
positions of their switches. The secant formula and the finite checks (`noties.py`) are not
formalized.
-/

namespace ThreePrimesNoTiesM208

/-- Later odd weights: ratios alternate `1/3`, `1/27`; the worst total is `7/20`. -/
theorem tail_sum : ((1 / 3 : ℝ) + 1 / 81) * ∑' j : ℕ, (1 / 81 : ℝ) ^ j = 7 / 20 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- After a switching odd cut `m`, the cut `m + 2` is absent: the tail is `(1 + 7/20)/81`. -/
theorem tail_after_switch : (1 + 7 / 20 : ℚ) / 81 = 1 / 60 := by norm_num

/-- The residual: `1/20 - 1/60 = 1/30`, and `1 - 7/20 > 1/30`. -/
theorem residual : (1 / 20 : ℚ) - 1 / 60 = 1 / 30 ∧ (1 / 30 : ℚ) < 1 - 7 / 20 := by norm_num

/-- Margin: a leading term `a b` with `|b| > 1/20` and a tail of size at most `a/60` leave
more than `a/30`, with the sign of `b`. -/
theorem margin (a b t : ℝ) (ha : 0 < a) (hb : 1 / 20 < b) (ht : |t| ≤ a / 60) :
    a / 30 < a * b + t := by
  have := (abs_le.mp ht).1
  nlinarith

theorem margin_neg (a b t : ℝ) (ha : 0 < a) (hb : b < -1 / 20) (ht : |t| ≤ a / 60) :
    a * b + t < -(a / 30) := by
  have := (abs_le.mp ht).2
  nlinarith

/-- The switch `P_j = P_n` for odd `j` (`P_j = -c 3^{-j} d`) and even `n` (`P_n = ±3^{-n}/2`). -/
theorem switch (c e d : ℝ) (hc : 0 < c) (h : -c * d = e / 2) : d = -(e / (2 * c)) := by
  field_simp
  linarith

/-- Type B: the switch `1/18` is more than `0.035` beyond the left end (below `0.020`), and the
width is below `0.70`, so the relative distance exceeds `1/20`. -/
theorem typeB : (1 / 18 : ℚ) - 20 / 1000 > 35 / 1000 ∧ (35 / 1000 : ℚ) / (70 / 100) = 1 / 20 ∧
    (1 / 54 : ℚ) < 20 / 1000 := by norm_num

/-- Limit gaps (`B → ∞`): `B l, B r' = (y/2 + b)/2` for B and `(-5y/2 + b)/2` for N, with
`(y,b) = (1/20, 1/80), (19/20, 73/80)`. -/
theorem limit_gaps :
    ((1 / 20 : ℚ) / 2 + 1 / 80) / 2 = 3 / 160 ∧ ((19 / 20 : ℚ) / 2 + 73 / 80) / 2 = 111 / 160 ∧
    (-5 / 2 * (19 / 20 : ℚ) + 73 / 80) / 2 = -117 / 160 ∧
    (-5 / 2 * (1 / 20 : ℚ) + 1 / 80) / 2 = -9 / 160 := by norm_num

/-- Relative positions of the switches in the limit gaps: `53/972`, `37/108`, `271/324`, all in
`(1/20, 19/20)`. -/
theorem limit_positions :
    ((1 / 18 : ℚ) - 3 / 160) / (111 / 160 - 3 / 160) = 53 / 972 ∧
    ((-1 / 2 : ℚ) + 117 / 160) / (-9 / 160 + 117 / 160) = 37 / 108 ∧
    ((-1 / 6 : ℚ) + 117 / 160) / (-9 / 160 + 117 / 160) = 271 / 324 ∧
    (1 / 20 : ℚ) < 53 / 972 ∧ (271 / 324 : ℚ) < 19 / 20 := by norm_num

/-- A switch at distance one is outside `I = [-9/164, 1/52]`: `1/18` and `1/6` (`|d|` for
`c = 3, 1`). -/
theorem distance_one : (1 / 52 : ℚ) < 1 / 18 ∧ (9 / 164 : ℚ) < 1 / 6 ∧ (1 / 52 : ℚ) < 1 / 2 := by
  norm_num

/-- An even predecessor dominates an odd cut on `I`: `3 |d| / 3 < 1/2`. -/
theorem even_dominates (d : ℝ) (h1 : -9 / 164 ≤ d) (h2 : d ≤ 1 / 52) : 3 * |d| / 3 < 1 / 2 := by
  rcases abs_cases d with ⟨h, _⟩ | ⟨h, _⟩ <;> rw [h] <;> linarith

end ThreePrimesNoTiesM208
