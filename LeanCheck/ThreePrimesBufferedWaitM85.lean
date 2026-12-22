import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
Formalizes the quantitative core of Corollary "explicit wait, not asymptotic"
(ThreePrimesIIIJournal.tex), which makes Lemma "buffered integers exist" explicit.

`growth_exceeds` is the key growth estimate used in the corollary's own proof:
once a period's own logarithm exceeds `25 * W ^ 2 / (4 * log 2)`, the gap to the
next period of the same base exceeds `5 * W`. This is the inequality chain
`(2j+1) log p > 2j log p ≥ 2 sqrt(j^2 log p * log 2) > 5W` of the article's proof.

What is NOT formalized here: the combinatorial covering step (three excluded
sub-intervals of length ≤ W cannot cover a search range of length 4W, so a
surviving point exists) and the translation into statements about actual
periods `p ^ (j ^ 2)` of the bases `2, 3, 5` and the definition of "buffered
integer" itself. This matches the article's own stated practice elsewhere
(e.g. "the passage to the actual square-power levels... [is] not formalized"
for Theorem `thm:ninerad`).
-/

open Real

namespace ThreePrimesBufferedWaitM85

/-- The key growth estimate: if `p ≥ 2` and `j^2 * log p` already exceeds
`25 * W^2 / (4 * log 2)`, then `(2*j+1) * log p` exceeds `5 * W`. -/
theorem growth_exceeds {p : ℝ} {j W : ℝ} (hp : 2 ≤ p) (hj : 0 < j) (hW : 0 < W)
    (hbig : 25 * W ^ 2 / (4 * Real.log 2) < j ^ 2 * Real.log p) :
    5 * W < (2 * j + 1) * Real.log p := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogp2 : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp
  have hlogppos : 0 < Real.log p := lt_of_lt_of_le hlog2 hlogp2
  have step1 : 2 * j * Real.log p < (2 * j + 1) * Real.log p := by nlinarith
  have key : Real.sqrt (j ^ 2 * Real.log p * Real.log 2) ≤ j * Real.log p := by
    rw [show j ^ 2 * Real.log p * Real.log 2 = (j * Real.log p) * (j * Real.log 2) by ring]
    have h1 : j * Real.log 2 ≤ j * Real.log p := mul_le_mul_of_nonneg_left hlogp2 hj.le
    calc Real.sqrt ((j * Real.log p) * (j * Real.log 2))
        ≤ Real.sqrt ((j * Real.log p) * (j * Real.log p)) := by
          apply Real.sqrt_le_sqrt
          exact mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = j * Real.log p := by
          rw [← sq]; exact Real.sqrt_sq (by positivity)
  have step3 : (5:ℝ) * W < 2 * Real.sqrt (j ^ 2 * Real.log p * Real.log 2) := by
    have hprod : 25 * W ^ 2 / (4 * Real.log 2) * Real.log 2 < j ^ 2 * Real.log p * Real.log 2 :=
      mul_lt_mul_of_pos_right hbig hlog2
    have hsimpl : 25 * W ^ 2 / (4 * Real.log 2) * Real.log 2 = 25 * W ^ 2 / 4 := by
      field_simp
    rw [hsimpl] at hprod
    have h25 : Real.sqrt (25 * W ^ 2 / 4) = 5 * W / 2 := by
      rw [show (25:ℝ) * W ^ 2 / 4 = (5 * W / 2) ^ 2 by ring]
      exact Real.sqrt_sq (by positivity)
    have hlt := Real.sqrt_lt_sqrt (by positivity) hprod
    rw [h25] at hlt
    linarith
  linarith

end ThreePrimesBufferedWaitM85
