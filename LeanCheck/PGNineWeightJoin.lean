import Mathlib

/-!
# PGnine, Remark `rem:weightcompare`(8): joins and meets of weighted ideals

For a finite set `X`, the cost for `min u v` splits as the `u`-cost of the part where
`u ≤ v` plus the `v`-cost of the rest (`min_split`); the cost for `max u v` is at most the
sum of the two costs (`max_le_add`), and at least each of them.
-/

namespace PG
namespace NineWeightJoin

theorem min_split (u v : ℕ → ℝ) (X : Finset ℕ) :
    ∑ i ∈ X, min (u i) (v i)
      = ∑ i ∈ X.filter (fun i => u i ≤ v i), u i
        + ∑ i ∈ X.filter (fun i => ¬ u i ≤ v i), v i := by
  rw [← Finset.sum_filter_add_sum_filter_not X (fun i => u i ≤ v i)]
  congr 1
  · exact Finset.sum_congr rfl (fun i hi => min_eq_left (Finset.mem_filter.1 hi).2)
  · exact Finset.sum_congr rfl (fun i hi =>
      min_eq_right (le_of_lt (not_le.1 (Finset.mem_filter.1 hi).2)))

theorem max_le_add (u v : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (hv : ∀ n, 0 ≤ v n) (X : Finset ℕ) :
    ∑ i ∈ X, max (u i) (v i) ≤ ∑ i ∈ X, u i + ∑ i ∈ X, v i := by
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => max_le (by linarith [hv i]) (by linarith [hu i]))

theorem le_max_cost (u v : ℕ → ℝ) (X : Finset ℕ) :
    ∑ i ∈ X, u i ≤ ∑ i ∈ X, max (u i) (v i) :=
  Finset.sum_le_sum (fun i _ => le_max_left _ _)

end NineWeightJoin
end PG
