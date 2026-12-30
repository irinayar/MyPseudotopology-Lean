import Mathlib

/-!
# PGnine, Theorem `thm:weightedsupport`: weighted support cost on the Boolean group

Elements of the Boolean group `⊕_{n} ℤ/2` are finite sets of coordinates, and the group
sum is the symmetric difference. The cost is `p s = ∑_{n ∈ s} w n` with `w ≥ 0`.
-/

namespace PG
namespace NineWeightedSupport

open Finset

/-- The weighted support cost. -/
def cost (w : ℕ → ℝ) (s : Finset ℕ) : ℝ := ∑ n ∈ s, w n

theorem cost_nonneg (w : ℕ → ℝ) (h0 : ∀ n, 0 ≤ w n) (s : Finset ℕ) : 0 ≤ cost w s :=
  Finset.sum_nonneg fun n _ => h0 n

/-- Subadditivity: `p(x+y) ≤ p(x) + p(y)`; so the sets of bounded cost form an additive ideal
and `p(x+y)` is a translation-invariant metric. -/
theorem cost_symmDiff_le (w : ℕ → ℝ) (h0 : ∀ n, 0 ≤ w n) (s t : Finset ℕ) :
    cost w (symmDiff s t) ≤ cost w s + cost w t := by
  unfold cost
  calc ∑ n ∈ symmDiff s t, w n ≤ ∑ n ∈ s ∪ t, w n :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.symmDiff_subset_union)
          (fun n _ _ => h0 n)
    _ ≤ ∑ n ∈ s, w n + ∑ n ∈ t, w n := by
        have h := Finset.sum_union_inter (s₁ := s) (s₂ := t) (f := w)
        have hi : 0 ≤ ∑ n ∈ s ∩ t, w n := Finset.sum_nonneg fun n _ => h0 n
        linarith

/-- Disjoint supports: the cost of the sum is the sum of the costs. -/
theorem cost_disjoint (w : ℕ → ℝ) (s t : Finset ℕ) (h : Disjoint s t) :
    cost w (symmDiff s t) = cost w s + cost w t := by
  unfold cost
  have e : symmDiff s t = s ∪ t := by
    rw [symmDiff_def, Finset.sdiff_eq_self_of_disjoint h, Finset.sdiff_eq_self_of_disjoint h.symm]
    rfl
  rw [e, Finset.sum_union h]

/-- `m` vectors with pairwise disjoint supports, each of cost at least `ε`, have total cost
at least `m ε` (the key step of the coarsest-topology argument). -/
theorem cost_biUnion_ge (w : ℕ → ℝ) (m : ℕ) (v : ℕ → Finset ℕ) (ε : ℝ)
    (hd : ∀ i < m, ∀ j < m, i ≠ j → Disjoint (v i) (v j))
    (hv : ∀ i < m, ε ≤ cost w (v i)) :
    (m : ℝ) * ε ≤ cost w ((range m).biUnion v) := by
  unfold cost
  rw [Finset.sum_biUnion (fun i hi j hj hij => hd i (by simpa using hi) j (by simpa using hj) hij)]
  calc (m : ℝ) * ε = ∑ _i ∈ range m, ε := by simp
    _ ≤ ∑ i ∈ range m, ∑ n ∈ v i, w n :=
        Finset.sum_le_sum fun i hi => hv i (by simpa using hi)

/-- A vector of cost at most `R` uses only coordinates of weight at most `R`. -/
theorem weight_le_of_cost_le (w : ℕ → ℝ) (h0 : ∀ n, 0 ≤ w n) (s : Finset ℕ) (R : ℝ)
    (hs : cost w s ≤ R) {n : ℕ} (hn : n ∈ s) : w n ≤ R :=
  le_trans (Finset.single_le_sum (fun k _ => h0 k) hn) hs

end NineWeightedSupport
end PG
