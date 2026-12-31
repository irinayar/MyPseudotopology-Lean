import Mathlib

/-!
# PGnine, Remark `rem:weightcompare`(18): the exchange bound

If `v ≤ ρ u` off `A` on `F` and `v ≥ ρ u` on `A` off `F`, then
`p_v(F) ≤ p_v(A) + ρ (p_u(F) - p_u(A))` (`exchange`).
-/

namespace PG
namespace NineExchange

theorem exchange (u v : ℕ → ℝ) (ρ : ℝ) (A F : Finset ℕ)
    (h1 : ∀ i ∈ F \ A, v i ≤ ρ * u i) (h2 : ∀ i ∈ A \ F, ρ * u i ≤ v i) :
    ∑ i ∈ F, v i ≤ ∑ i ∈ A, v i + ρ * (∑ i ∈ F, u i - ∑ i ∈ A, u i) := by
  have eFv := Finset.sum_inter_add_sum_sdiff F A v
  have eFu := Finset.sum_inter_add_sum_sdiff F A u
  have eAv := Finset.sum_inter_add_sum_sdiff A F v
  have eAu := Finset.sum_inter_add_sum_sdiff A F u
  rw [Finset.inter_comm A F] at eAv eAu
  have a1 : ∑ i ∈ F \ A, v i ≤ ρ * ∑ i ∈ F \ A, u i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum h1
  have a2 : ρ * ∑ i ∈ A \ F, u i ≤ ∑ i ∈ A \ F, v i := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum h2
  rw [← eFv, ← eFu, ← eAv, ← eAu]
  first | linarith | nlinarith [a1, a2]

end NineExchange
end PG
