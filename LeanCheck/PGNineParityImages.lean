import Mathlib

/-!
# PGnine, Remark `rem:weightcompare`(19): homomorphisms with finite columns

* `cost_symmDiff`: `p_v(A ∆ B) ≤ p_v(A) + p_v(B)` for nonnegative weights.
* `disjoint_images`: `m` pairwise disjoint images of `v`-cost at least `ε` have union of
  `v`-cost at least `m ε`.
-/

namespace PG
namespace NineParityImages

theorem cost_symmDiff (v : ℕ → ℝ) (hv : ∀ r, 0 ≤ v r) (A B : Finset ℕ) :
    ∑ r ∈ symmDiff A B, v r ≤ ∑ r ∈ A, v r + ∑ r ∈ B, v r := by
  have hs : symmDiff A B ⊆ A ∪ B := symmDiff_le_sup
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hs (fun r _ _ => hv r)
  have h2 := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := v)
  have h3 : 0 ≤ ∑ r ∈ A ∩ B, v r := Finset.sum_nonneg (fun r _ => hv r)
  linarith

theorem disjoint_images (v : ℕ → ℝ) (Y : ℕ → Finset ℕ) (m : ℕ) (ε : ℝ)
    (hd : ∀ i < m, ∀ j < m, i ≠ j → Disjoint (Y i) (Y j))
    (hε : ∀ i < m, ε ≤ ∑ r ∈ Y i, v r) :
    (m : ℝ) * ε ≤ ∑ r ∈ (Finset.range m).biUnion Y, v r := by
  rw [Finset.sum_biUnion (by
    intro i hi j hj hij
    exact hd i (Finset.mem_range.1 (Finset.mem_coe.1 hi)) j
      (Finset.mem_range.1 (Finset.mem_coe.1 hj)) hij)]
  have := Finset.card_nsmul_le_sum (Finset.range m) (fun i => ∑ r ∈ Y i, v r) ε
    (fun i hi => hε i (Finset.mem_range.1 hi))
  simpa [nsmul_eq_mul] using this

end NineParityImages
end PG
