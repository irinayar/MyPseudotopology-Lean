import Mathlib

/-!
# PGnine, Remark `rem:weightcompare`(10): sharp additive loss

For finite sets `F`, `v(F) ≤ C u(F) + ∑_{F} (v - C u)_+` (`dom_le`), with equality when every
coordinate of `F` has positive excess (`dom_eq`).  So the least additive loss at slope `C` is
the total positive excess.
-/

namespace PG
namespace NineLinDom

theorem dom_le (u v : ℕ → ℝ) (C : ℝ) (F : Finset ℕ) :
    ∑ i ∈ F, v i ≤ C * ∑ i ∈ F, u i + ∑ i ∈ F, max (v i - C * u i) 0 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => by linarith [le_max_left (v i - C * u i) 0])

theorem dom_eq (u v : ℕ → ℝ) (C : ℝ) (F : Finset ℕ) (hF : ∀ i ∈ F, C * u i ≤ v i) :
    ∑ i ∈ F, v i = C * ∑ i ∈ F, u i + ∑ i ∈ F, max (v i - C * u i) 0 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun i hi => by
    rw [max_eq_left (by linarith [hF i hi])]; ring)

/-- Absorbing large coordinates: if `v ≤ K u` there, a slope `C ≥ K` has no excess. -/
theorem no_excess (u v : ℕ → ℝ) (C K : ℝ) (n : ℕ) (hu : 0 ≤ u n) (hK : K ≤ C)
    (h : v n ≤ K * u n) : max (v n - C * u n) 0 = 0 := by
  apply max_eq_right
  nlinarith

end NineLinDom
end PG
