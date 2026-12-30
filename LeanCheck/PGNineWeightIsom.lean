import Mathlib

/-!
# PGnine, Remarks `rem:weightedmetric` and `rem:weightcompare`: isometries and Haar measure

* `order_identity`: `w(X) + w(X ∆ Y) = w(Y) + 2 w(X \ Y)`; so, for positive weights,
  `X ⊆ Y` iff `d(0,Y) = d(0,X) + d(X,Y)`, and pointed isometries preserve inclusion.
* `half_factor_le`: `(1 + e^{-w})/2 ≤ exp(-(1 - e^{-w})/2)`, the factor estimate showing
  that the finite-weight sets are Haar-null in the cube when `∑ w = ∞`.
-/

namespace PG
namespace NineWeightIsom

theorem order_identity (w : ℕ → ℝ) (X Y : Finset ℕ) :
    ∑ n ∈ X, w n + ∑ n ∈ symmDiff X Y, w n = ∑ n ∈ Y, w n + 2 * ∑ n ∈ X \ Y, w n := by
  have hd : Disjoint (X \ Y) (Y \ X) := disjoint_sdiff_sdiff
  have hs : symmDiff X Y = (X \ Y) ∪ (Y \ X) := by
    rw [symmDiff_def]; rfl
  rw [hs, Finset.sum_union hd]
  have h1 := Finset.sum_inter_add_sum_sdiff X Y w
  have h2 := Finset.sum_inter_add_sum_sdiff Y X w
  rw [Finset.inter_comm] at h2
  linarith

theorem half_factor_le (w : ℝ) :
    (1 + Real.exp (-w)) / 2 ≤ Real.exp (-((1 - Real.exp (-w)) / 2)) := by
  have := Real.add_one_le_exp (-((1 - Real.exp (-w)) / 2))
  linarith

end NineWeightIsom
end PG
