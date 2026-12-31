import Mathlib

/-!
# PGnine, Remark `rem:weightcompare`(7): the tail weight is one-Lipschitz

For nonnegative weights and finite sets, the weight of `X` beyond `m` is at most the
weight of `Y` beyond `m` plus the distance `∑_{X ∆ Y} w` (`tail_le`).  So the tail
functional is one-Lipschitz, and a uniform tail bound passes to closures.
-/

namespace PG
namespace NineTailLip

theorem tail_le (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (X Y : Finset ℕ) (m : ℕ) :
    ∑ i ∈ X.filter (fun i => m < i), w i
      ≤ ∑ i ∈ Y.filter (fun i => m < i), w i + ∑ i ∈ symmDiff X Y, w i := by
  have hsub : X.filter (fun i => m < i) ⊆ Y.filter (fun i => m < i) ∪ symmDiff X Y := by
    intro i hi
    rw [Finset.mem_filter] at hi
    rw [Finset.mem_union, Finset.mem_filter]
    by_cases hy : i ∈ Y
    · exact Or.inl ⟨hy, hi.2⟩
    · exact Or.inr (Finset.mem_symmDiff.2 (Or.inl ⟨hi.1, hy⟩))
  calc ∑ i ∈ X.filter (fun i => m < i), w i
      ≤ ∑ i ∈ Y.filter (fun i => m < i) ∪ symmDiff X Y, w i :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun i _ _ => hw i)
    _ ≤ ∑ i ∈ Y.filter (fun i => m < i), w i + ∑ i ∈ symmDiff X Y, w i := by
        rw [← Finset.sum_union_inter]
        have : 0 ≤ ∑ i ∈ Y.filter (fun i => m < i) ∩ symmDiff X Y, w i :=
          Finset.sum_nonneg (fun i _ => hw i)
        linarith

theorem tail_abs_le (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (X Y : Finset ℕ) (m : ℕ) :
    |∑ i ∈ X.filter (fun i => m < i), w i - ∑ i ∈ Y.filter (fun i => m < i), w i|
      ≤ ∑ i ∈ symmDiff X Y, w i := by
  have h1 := tail_le w hw X Y m
  have h2 := tail_le w hw Y X m
  rw [symmDiff_comm] at h2
  rw [abs_le]; constructor <;> linarith

end NineTailLip
end PG
