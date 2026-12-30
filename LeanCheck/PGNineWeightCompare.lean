import Mathlib

/-!
# PGnine, Remark `rem:weightcompare`: comparing two weights

* `excess_bound`: on a finite support, `v ≤ C·u + (positive excess)`; this is the
  sufficiency half of the comparison criteria.
* `trunc_cost`: removing the coordinates of a finite set `S` lowers the `v`-cost by at
  most the `v`-weight of `S` (used to push witnesses past every finite prefix).
-/

namespace PG
namespace NineWeightCompare

theorem excess_bound (u v : ℕ → ℝ) (C : ℝ) (x : Finset ℕ) :
    ∑ n ∈ x, v n ≤ C * ∑ n ∈ x, u n + ∑ n ∈ x, max (v n - C * u n) 0 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro n _
  have := le_max_left (v n - C * u n) 0
  linarith

theorem trunc_cost (v : ℕ → ℝ) (x S : Finset ℕ) :
    ∑ n ∈ x, v n - ∑ n ∈ x ∩ S, v n = ∑ n ∈ x \ S, v n := by
  have := Finset.sum_sdiff (s₁ := x ∩ S) (s₂ := x) (f := v) Finset.inter_subset_left
  rw [show x \ (x ∩ S) = x \ S by ext; simp] at this
  linarith

end NineWeightCompare
end PG
