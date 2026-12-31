import Mathlib

/-!
# PGnine, Remark `rem:weightcompare`(11): disjointness by small cost

If a finite set `F` has cost below the weight of every coordinate of `S`, then `F` misses `S`
(`disjoint_of_small`).  This is the step that makes the inductively chosen sets disjoint, so
their union has cost equal to the sum of their costs.
-/

namespace PG
namespace NineComplMem

theorem disjoint_of_small (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (F S : Finset ℕ)
    (h : ∀ n ∈ S, ∑ i ∈ F, u i < u n) : Disjoint F S := by
  rw [Finset.disjoint_left]
  intro n hnF hnS
  have := Finset.single_le_sum (fun i _ => hu i) hnF
  linarith [h n hnS]

theorem cost_union (u : ℕ → ℝ) (F S : Finset ℕ) (hd : Disjoint F S) :
    ∑ i ∈ F ∪ S, u i = ∑ i ∈ F, u i + ∑ i ∈ S, u i :=
  Finset.sum_union hd

end NineComplMem
end PG
