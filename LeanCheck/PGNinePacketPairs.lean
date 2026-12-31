import Mathlib

/-!
# PGnine, Remark `rem:weightcompare`(13): packets with large pairwise sums

If any two distinct packets have total cost at least `a ≥ 0`, then at most one packet costs
less than `a/2`, so `(m - 1) a/2 ≤` total cost, where `m` is the number of packets
(`card_pairs`).
-/

namespace PG
namespace NinePacketPairs

theorem card_pairs (c : ℕ → ℝ) (hc : ∀ j, 0 ≤ c j) (J : Finset ℕ) (a : ℝ) (ha : 0 ≤ a)
    (hp : ∀ i ∈ J, ∀ j ∈ J, i ≠ j → a ≤ c i + c j) :
    ((J.card : ℝ) - 1) * (a / 2) ≤ ∑ j ∈ J, c j := by
  have hB : (J.filter (fun j => c j < a / 2)).card ≤ 1 := by
    apply Finset.card_le_one.2
    intro i hi j hj
    by_contra hne
    have h1 := (Finset.mem_filter.1 hi)
    have h2 := (Finset.mem_filter.1 hj)
    have := hp i h1.1 j h2.1 hne
    linarith [h1.2, h2.2]
  have hcard : (J.card : ℝ) - 1 ≤ ((J.filter (fun j => ¬ c j < a / 2)).card : ℝ) := by
    have h := Finset.sum_filter_add_sum_filter_not J (fun j => c j < a / 2) (fun _ => (1 : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h
    have hb : ((J.filter (fun j => c j < a / 2)).card : ℝ) ≤ 1 := by exact_mod_cast hB
    linarith
  calc ((J.card : ℝ) - 1) * (a / 2)
      ≤ ((J.filter (fun j => ¬ c j < a / 2)).card : ℝ) * (a / 2) :=
        mul_le_mul_of_nonneg_right hcard (by linarith)
    _ = ∑ _j ∈ J.filter (fun j => ¬ c j < a / 2), a / 2 := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ J.filter (fun j => ¬ c j < a / 2), c j :=
        Finset.sum_le_sum (fun j hj => not_lt.1 (Finset.mem_filter.1 hj).2)
    _ ≤ ∑ j ∈ J, c j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun j _ _ => hc j)

end NinePacketPairs
end PG
