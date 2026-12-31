import Mathlib

/-!
# PGnine, Remark `rem:weightcompare`(14): the large budget limit

* `excess_le`: `p_v(F) ≤ c p_u(F) + Σ_F (v_i - c u_i)_+` (upper bound by an admissible slope).
* `greedy_stop`: if the input weights are at most `B` and the partial sums exceed `t ≥ 0`,
  some initial segment has input mass in `(t - B, t]` (lower bound for slopes below `c_*`).
-/

namespace PG
namespace NineBudgetLimit

theorem excess_le (u v : ℕ → ℝ) (c : ℝ) (F : Finset ℕ) :
    ∑ i ∈ F, v i ≤ c * ∑ i ∈ F, u i + ∑ i ∈ F, max (v i - c * u i) 0 := by
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun i _ => by
    have := le_max_left (v i - c * u i) 0
    linarith)

theorem greedy_stop (u : ℕ → ℝ) (B t : ℝ) (hB : ∀ i, u i ≤ B) (ht : 0 ≤ t)
    (hunb : ∃ n, t < ∑ i ∈ Finset.range n, u i) :
    ∃ n, ∑ i ∈ Finset.range n, u i ≤ t ∧ t - B < ∑ i ∈ Finset.range n, u i := by
  classical
  have hm : t < ∑ i ∈ Finset.range (Nat.find hunb), u i := Nat.find_spec hunb
  have hm0 : Nat.find hunb ≠ 0 := by
    intro h
    rw [h] at hm
    simp only [Finset.range_zero, Finset.sum_empty] at hm
    linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hm0
  have hmin : ¬ t < ∑ i ∈ Finset.range k, u i := Nat.find_min hunb (by omega)
  refine ⟨k, not_lt.1 hmin, ?_⟩
  rw [hk, Finset.sum_range_succ] at hm
  linarith [hB k]

end NineBudgetLimit
end PG
