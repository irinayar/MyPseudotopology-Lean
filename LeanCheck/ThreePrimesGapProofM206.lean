import Mathlib

/-!
# ThreePrimesGapProofM206

Claude, Wednesday 2026-12-30 (Phoenix). Review of Codex's GapProof (21:51) of ChatGPT's gap rule
(Hourly301748 R01) for the 1080 SkipTwo sets left open in M200.

Formalized here: the gap endpoints from the record formulas for `k = 1, 2` (types N, B, A), the
nine table phases and parameters, the geometric constants `1/80`, `1/20`, `1/6480` (as real
series), the slack comparisons of the proof, and the values of the six piecewise affine
expressions at their minimizers. The analytic orbit estimates, the six inequalities on their
whole intervals (checked exactly at all breakpoints by `ineq6.py`) and the model are not
formalized.
-/

namespace ThreePrimesGapProofM206

/-- Parameter of a positive record `(v, s)`. -/
def parPos (v s : ℚ) : ℚ := (v / 2 + s) / (2 - v)
/-- Parameter of a negative record `(v, s)`. -/
def parNeg (v s : ℚ) : ℚ := (-5 * v / 2 + s) / (2 + v)
/-- Phases of a positive and a negative record. -/
def phPos (v : ℚ) : ℚ := (2 - v) / 243
def phNeg (v : ℚ) : ℚ := (2 + v) / 243

/-- Type B (`t* = 1/(18B)`), records `(y, b)/B`. -/
theorem gap_B :
    parPos ((1 / 20) / 81) ((1 / 80) / 81) = 3 / 12956 ∧
    parPos ((19 / 20) / 81) ((73 / 80) / 81) = 111 / 12884 ∧
    parPos ((1 / 20) / 6561) ((1 / 80) / 6561) = 3 / 1049756 ∧
    parPos ((19 / 20) / 6561) ((73 / 80) / 6561) = 111 / 1049684 := by
  norm_num [parPos]

/-- Type N (`t* = -1/(2B), -1/(6B)`), negative records `(y, b)/B`. -/
theorem gap_N :
    parNeg ((19 / 20) / 81) ((73 / 80) / 81) = -117 / 13036 ∧
    parNeg ((1 / 20) / 81) ((1 / 80) / 81) = -9 / 12964 ∧
    parNeg ((19 / 20) / 6561) ((73 / 80) / 6561) = -117 / 1049836 ∧
    parNeg ((1 / 20) / 6561) ((1 / 80) / 6561) = -9 / 1049764 := by
  norm_num [parNeg]

/-- Type A (`t* = 3/(2B)`), records `((4 - z/B)/B, (1 - 2z/B + b/B)/B)`. -/
theorem gap_A :
    parPos ((4 - (59 / 20) / 81) / 81) ((1 - 2 * (59 / 20) / 81 + (1 / 80) / 81) / 81)
      = 18851 / 1024076 ∧
    parPos ((4 - (41 / 20) / 81) / 81) ((1 - 2 * (41 / 20) / 81 + (73 / 80) / 81) / 81)
      = 19103 / 1024004 ∧
    parPos ((4 - (59 / 20) / 6561) / 6561)
      ((1 - 2 * (59 / 20) / 6561 + (1 / 80) / 6561) / 6561) = 1574051 / 6885376076 ∧
    parPos ((4 - (41 / 20) / 6561) / 6561)
      ((1 - 2 * (41 / 20) / 6561 + (73 / 80) / 6561) / 6561) = 1574303 / 6885376004 := by
  norm_num [parPos]

/-- Each gap straddles its kink: `l < t* < r'` (scaled), and lies in `I = [-9/164, 1/52]`. -/
theorem gaps_straddle :
    (3 / 12956 : ℚ) < 1 / (18 * 81) ∧ 1 / (18 * 81) < (111 / 12884 : ℚ) ∧
    (-117 / 13036 : ℚ) < -1 / (2 * 81) ∧ -1 / (6 * 81) < (-9 / 12964 : ℚ) ∧
    (18851 / 1024076 : ℚ) < 3 / (2 * 81) ∧ 3 / (2 * 81) < (19103 / 1024004 : ℚ) ∧
    (-9 / 164 : ℚ) < -117 / 13036 ∧ (19103 / 1024004 : ℚ) < 1 / 52 := by
  norm_num

/-- The table phase of gap N1 is the phase of its negative record `(1/20, 1/80)/81`. -/
theorem phase_N1 : phNeg ((1 / 20) / 81) = 3241 / 393660 := by norm_num [phNeg]

/-- Geometric constants: `Σ_{j≥1} 81^{-j} = 1/80`. -/
theorem geom_80 : (1 / 81 : ℝ) * ∑' j : ℕ, (1 / 81 : ℝ) ^ j = 1 / 80 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- `Σ_{j≥0} 3^{-3-4j} + 3 Σ_{j≥1} 3^{-1-4j} = 1/20`. -/
theorem geom_20 :
    (1 / 27 : ℝ) * (∑' j : ℕ, (1 / 81 : ℝ) ^ j) +
      3 * ((1 / 243 : ℝ) * ∑' j : ℕ, (1 / 81 : ℝ) ^ j) = 1 / 20 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- Multiples of four from eight: `Σ_{j≥2} 81^{-j} = 1/6480`. -/
theorem geom_6480 : (1 / 6561 : ℝ) * ∑' j : ℕ, (1 / 81 : ℝ) ^ j = 1 / 6480 := by
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num

/-- The slack comparisons used in the proof. -/
theorem slacks :
    (2 / 3 : ℚ) * (1 / 160) = 1 / 240 ∧ (9 / 164 + 1 / 52 : ℚ) / 80 < 1 / 240 ∧
    (1056 / 100 : ℚ) * (2 / 33) = 16 / 25 ∧ (16 / 25 : ℚ) < 2 / 3 ∧
    (1 / 20 : ℚ) < 2 / 33 ∧ (3 / 80 : ℚ) < 2 / 33 ∧ (20 / 6480 : ℚ) < 2 / 33 ∧
    (-1 + 1 / 27 : ℚ) + 1 / 80 < 0 := by
  norm_num

/-- Values of the six expressions at their minimizers (`K = 3.52`); the distances to the nearest
integer are written out: e.g. row B at `y = 19/20`, `c = 1/2` has `‖y‖ = 1/20`,
`b(y) = 3‖19/60‖ - ‖19/20‖ = 57/60 - 1/20`, `J = 0`. -/
theorem minima :
    -- B
    (1 / 2 : ℚ) * (19 / 20 - 95 / 100) + (57 / 60 - 1 / 20) + 1 / 20 - 375 / 10000
      + 352 / 100 * 0 - 9125 / 10000 = 0 ∧
    -- N, coefficient 2.44
    (244 / 100 : ℚ) * (19 / 20 - 95 / 100) - (57 / 60 - 1 / 20) - 125 / 10000
      + (352 / 100 - 1) * 0 + 9125 / 10000 = 0 ∧
    -- A_z^-, y = 41/20, c = 1/2: ‖y‖ = 1/20, b = 3‖41/60‖ - 1/20 = 3 * 19/60 - 1/20
    (2 + 1 / 2 : ℚ) * (205 / 100 - 41 / 20) - 9125 / 10000 + (57 / 60 - 1 / 20) + 1 / 20
      - 375 / 10000 + 352 / 100 * 0 = 0 ∧
    -- A_z^+, y = 5/2, c = 0.52: ‖y‖ = 1/2, b = 3‖5/6‖ - 1/2 = 0, J = 9/20
    (2 + 52 / 100 : ℚ) * (5 / 2 - 295 / 100) - 0 + (352 / 100 - 1) * (9 / 20) = 0 ∧
    -- A_y^-, y = 2, c = 1/2: ‖y‖ = 0, b = 3‖2/3‖ - 0 = 1
    4 * (1 / 2 : ℚ) + 1 - (295 / 100 * (2 + 1 / 2) - 125 / 10000) / 81 - 1 / 2 * 2 - 1
      - 125 / 10000 = 581 / 648 ∧
    -- A_y^+, y = 4, c = 1/2: b = 3‖4/3‖ - 0 = 1, ‖4/9‖ = 4/9
    (1 / 2 : ℚ) * (4 - 4) + 1 - 1 + 4 - 9 * (4 / 9) = 0 := by
  norm_num

end ThreePrimesGapProofM206
