import Mathlib

/-!
# PGnine, Remark `rem:weightcompare`(20): exceptional coordinates

`avg_bound`: if every image `Y S` (`S` in a finite nonempty family) has `v`-cost at most `L`,
and every coordinate of `R` lies in at least half of the images, then `p_v(R) ≤ 2L`.
-/

namespace PG
namespace NineAveraging

theorem avg_bound {α : Type*} (v : ℕ → ℝ) (hv : ∀ r, 0 ≤ v r) (𝒮 : Finset α)
    (Y : α → Finset ℕ) (R : Finset ℕ) (L : ℝ) (hL : ∀ S ∈ 𝒮, ∑ r ∈ Y S, v r ≤ L)
    (hhalf : ∀ r ∈ R, (𝒮.card : ℝ) ≤ 2 * ((𝒮.filter (fun S => r ∈ Y S)).card : ℝ))
    (hne : 0 < 𝒮.card) : ∑ r ∈ R, v r ≤ 2 * L := by
  classical
  have h1 : ∀ S ∈ 𝒮, ∑ r ∈ R, (if r ∈ Y S then v r else 0) ≤ L := by
    intro S hS
    rw [← Finset.sum_filter]
    calc ∑ r ∈ R.filter (fun r => r ∈ Y S), v r ≤ ∑ r ∈ Y S, v r :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun r hr => (Finset.mem_filter.1 hr).2)
            (fun r _ _ => hv r)
      _ ≤ L := hL S hS
  have h2 : ∑ S ∈ 𝒮, ∑ r ∈ R, (if r ∈ Y S then v r else 0) ≤ (𝒮.card : ℝ) * L := by
    calc _ ≤ ∑ _S ∈ 𝒮, L := Finset.sum_le_sum h1
      _ = (𝒮.card : ℝ) * L := by rw [Finset.sum_const, nsmul_eq_mul]
  rw [Finset.sum_comm] at h2
  have h3 : ∀ r ∈ R, ((𝒮.card : ℝ) / 2) * v r ≤ ∑ S ∈ 𝒮, (if r ∈ Y S then v r else 0) := by
    intro r hr
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    have := hhalf r hr
    have := hv r
    nlinarith
  have h4 : ((𝒮.card : ℝ) / 2) * ∑ r ∈ R, v r ≤ (𝒮.card : ℝ) * L := by
    rw [Finset.mul_sum]; exact le_trans (Finset.sum_le_sum h3) h2
  have hpos : (0 : ℝ) < 𝒮.card := by exact_mod_cast hne
  nlinarith

end NineAveraging
end PG
