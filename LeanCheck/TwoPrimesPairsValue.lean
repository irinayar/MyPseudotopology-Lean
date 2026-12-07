import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# TwoPrimes: the value for three pairs

The arithmetic of Corollary `cor:pairs` and Corollary `cor:rates` of TwoPrimesVI (the three pairs of bases).  With
`E` the value of the partition into the three pairs and `c₁ c₂ c₃ ≥ 0` the limits for the pairs, with `M = max cⱼ`:

* the finest partition of the three pairs has the value `E - (c₁ + c₂ + c₃ - M)`;
* a partition which joins two pairs has a negative value, when `λ(A_k) ≤ 1 < R`;
* the partition into one set has the value `0`, so `V = max 0 (E - (c₁ + c₂ + c₃ - M))`;
* with `δ = E - (a₁ + a₂ + a₃ - max aⱼ) > 0` the quotient `V / (R + c)` at `c = max aⱼ` is `δ / (R + max aⱼ)`;
* the inequalities of the proof of the lemma on the maximiser: splitting a pair raises the sum, and the three
  estimates for the mixed sets.

No cited theorem is used; the logarithms `λ` of the pairs enter only through the hypotheses `λ ≤ 1`.
-/

namespace TwoPrimesFlag

/-- Value of the partition which joins the two pairs with the limits `c'` (the larger of them) and the third pair
`A_k`: negative when `λ_k ≤ 1 < R`, `0 ≤ c'`, `0 ≤ c_k`, `max ≤ c' + c_k`. -/
theorem pairs_join_two_negative (lam R c' ck M : ℝ) (hl : lam ≤ 1) (hR : 1 < R) (hM : M ≤ c' + ck) :
    lam - R - (c' + ck - M) < 0 := by
  linarith

/-- The finest partition of the three pairs: `E - (c₁ + c₂ + c₃ - max cⱼ)`, written as the sum of the values. -/
theorem pairs_finest (l1 l2 l3 R c1 c2 c3 : ℝ) :
    (l1 + l2 + l3 - 2 * R) - (c1 + c2 + c3 - max (max c1 c2) c3) =
      (l1 + l2 + l3 - 2 * R) - (c1 + c2 + c3) + max (max c1 c2) c3 := by
  ring

/-- `V = max 0 (E - (c₁ + c₂ + c₃ - M))` when the two joins are negative and the one set has the value `0`. -/
theorem pairs_value (E c1 c2 c3 j1 j2 j3 : ℝ) (hj1 : j1 < 0) (hj2 : j2 < 0) (hj3 : j3 < 0) :
    max (max (E - (c1 + c2 + c3 - max (max c1 c2) c3)) 0) (max (max j1 j2) j3) =
      max (E - (c1 + c2 + c3 - max (max c1 c2) c3)) 0 := by
  apply max_eq_left
  apply max_le
  · apply max_le
    · exact le_trans hj1.le (le_max_right _ _)
    · exact le_trans hj2.le (le_max_right _ _)
  · exact le_trans hj3.le (le_max_right _ _)

/-- Corollary on rates: at `c = max aⱼ` the quotient is `δ / (R + max aⱼ)`, and it is positive. -/
theorem rates_quotient (E R a1 a2 a3 : ℝ) (hR : 0 < R) (ha1 : 0 ≤ a1)
    (hδ : 0 < E - (a1 + a2 + a3 - max (max a1 a2) a3)) :
    max (E - (a1 + a2 + a3 - max (max a1 a2) a3)) 0 / (R + max (max a1 a2) a3) =
      (E - (a1 + a2 + a3 - max (max a1 a2) a3)) / (R + max (max a1 a2) a3) ∧
    0 < (E - (a1 + a2 + a3 - max (max a1 a2) a3)) / (R + max (max a1 a2) a3) := by
  have hM : 0 ≤ max (max a1 a2) a3 := le_trans ha1 (le_trans (le_max_left _ _) (le_max_left _ _))
  have hd : 0 < R + max (max a1 a2) a3 := by linarith
  refine ⟨?_, div_pos hδ hd⟩
  rw [max_eq_left hδ.le]

/-- Splitting a pair `A_j` into two single bases raises the sum `Σ (R - λ(B))` by `R - (2 - λ)`, positive when
`R > 2 - λ`. -/
theorem split_pair_raises (R lam : ℝ) (h : 2 - lam < R) :
    0 < (R - 1) + (R - 1) - (R - lam) := by
  linarith

/-- Two or more mixed sets: `2 (R - 0.124) - (3R - 2.627) > 0` for `R < 2.379`. -/
theorem two_mixed (R : ℝ) (h : R < 2.379) : 0 < 2 * (R - 0.124) - (3 * R - 2.627) := by
  linarith

/-- One mixed set with `λ(B) = 0`: it gives at least `R`, and `R > Σ (R - λ(A_j))` as `2 R < Σ λ(A_j)`. -/
theorem one_mixed_zero (R l1 l2 l3 : ℝ) (h : 2 * R < l1 + l2 + l3) :
    (R - l1) + (R - l2) + (R - l3) < R := by
  linarith

/-- One mixed set with `λ(B) > 0`: the final margin `1.145 - 0.124 - 3 * 0.146 > 0`. -/
theorem one_mixed_positive : (0 : ℝ) < 1.145 - 0.124 - 3 * 0.146 := by
  norm_num

end TwoPrimesFlag
