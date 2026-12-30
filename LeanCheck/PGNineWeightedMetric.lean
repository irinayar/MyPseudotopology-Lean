import Mathlib

/-!
# PGnine, Remark `rem:weightedmetric`: two cost lemmas for the weighted metric

* A finite support of cost below `c` avoids every coordinate of weight at least `c`
  (continuity of the characters, open coordinate subgroups).
* If two finite supports are at distance below `w n`, they agree at `n`
  (coordinates of a Cauchy sequence stabilize).
-/

namespace PG
namespace NineWeightedMetric

theorem single_le_cost (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) {x : Finset ℕ} {n : ℕ} (hn : n ∈ x) :
    w n ≤ ∑ m ∈ x, w m :=
  Finset.single_le_sum (fun m _ => hw m) hn

theorem small_cost_avoids (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (S : Set ℕ) (c : ℝ)
    (hS : ∀ n ∈ S, c ≤ w n) (x : Finset ℕ) (hx : ∑ n ∈ x, w n < c) :
    ∀ n ∈ x, n ∉ S := by
  intro n hn hnS
  have := single_le_cost w hw hn
  have := hS n hnS
  linarith

theorem coord_stable (w : ℕ → ℝ) (hw : ∀ n, 0 ≤ w n) (x y : Finset ℕ) (n : ℕ)
    (h : ∑ m ∈ symmDiff x y, w m < w n) : (n ∈ x ↔ n ∈ y) := by
  by_contra hne
  have hmem : n ∈ symmDiff x y := by
    rw [Finset.mem_symmDiff]
    tauto
  have := single_le_cost w hw hmem
  linarith

end NineWeightedMetric
end PG
