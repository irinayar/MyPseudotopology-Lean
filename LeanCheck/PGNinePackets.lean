import Mathlib

/-!
# PGnine, Remark `rem:weightcompare`(13): counting packets

Disjoint packets inside `F`, each of cost at least `c`, number at most `p(F)/c`
(`card_packets`); likewise the coordinates of `F` of weight at least `c` (`card_heavy`).
-/

namespace PG
namespace NinePackets

theorem card_packets (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (F J : Finset ℕ) (P : ℕ → Finset ℕ)
    (hd : (J : Set ℕ).PairwiseDisjoint P) (hsub : ∀ j ∈ J, P j ⊆ F) (c : ℝ)
    (hc : ∀ j ∈ J, c ≤ ∑ i ∈ P j, u i) : (J.card : ℝ) * c ≤ ∑ i ∈ F, u i := by
  calc (J.card : ℝ) * c = ∑ _j ∈ J, c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ J, ∑ i ∈ P j, u i := Finset.sum_le_sum hc
    _ = ∑ i ∈ J.biUnion P, u i := (Finset.sum_biUnion hd).symm
    _ ≤ ∑ i ∈ F, u i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.biUnion_subset.2 hsub)
          (fun i _ _ => hu i)

theorem card_heavy (u : ℕ → ℝ) (hu : ∀ n, 0 ≤ u n) (F : Finset ℕ) (c : ℝ) :
    ((F.filter (fun i => c ≤ u i)).card : ℝ) * c ≤ ∑ i ∈ F, u i := by
  calc ((F.filter (fun i => c ≤ u i)).card : ℝ) * c
        = ∑ _i ∈ F.filter (fun i => c ≤ u i), c := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ i ∈ F.filter (fun i => c ≤ u i), u i :=
        Finset.sum_le_sum (fun i hi => (Finset.mem_filter.1 hi).2)
    _ ≤ ∑ i ∈ F, u i :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun i _ _ => hu i)

end NinePackets
end PG
