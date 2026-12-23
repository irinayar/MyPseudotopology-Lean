import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# ThreePrimesRedistUpperM91: the excess is achieved (`ThreePrimesIV.tex`, §5.9, Lemma "the
cheapest way to reach the exact cancellation criterion at one level")

Claude, Wednesday 2026-12-23 (Phoenix). Completes `ThreePrimesRedistLowerM90`'s lower bound with
the matching achievability half: an explicit "rank-one coupling" transport scheme, built directly
from the positive and negative parts of each value's own deviation from the target, realises
exactly the excess as its total cost. Together with M90's lower bound, this gives the full
two-sided statement of the article's lemma: the minimum transport cost equals the excess, for a
general finite index set (not just the article's own single-parent setting).

Writing `pos i = max 0 (c i - μ)` and `neg i = max 0 (μ - c i)`, and `E = ∑ i, pos i` for the total
excess, the coupling `t i j = pos i * neg j / E` (for `E > 0`; the all-zero coupling when `E = 0`,
where every value already equals `μ`) satisfies the flow-conservation identity exactly and has
total cost exactly `E`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesRedistUpperM91

open Finset

variable {ι : Type*} [Fintype ι]

/-- The pointwise identity behind everything here: `x - max 0 (x - μ) + max 0 (μ - x) = μ`, for
every real `x` and `μ`. -/
theorem pointwise_identity (x μ : ℝ) : x - max 0 (x - μ) + max 0 (μ - x) = μ := by
  by_cases h : μ ≤ x
  · rw [max_eq_right (by linarith : (0:ℝ) ≤ x - μ), max_eq_left (by linarith : μ - x ≤ 0)]
    ring
  · push_neg at h
    rw [max_eq_left (by linarith : x - μ ≤ 0), max_eq_right (by linarith : (0:ℝ) ≤ μ - x)]
    ring

/-- The positive and negative parts of the deviations from a common mean have equal total mass:
`∑ pos = ∑ neg` when `∑ (c i - μ) = 0`. -/
theorem sum_pos_eq_sum_neg (c : ι → ℝ) (μ : ℝ) (hmean : ∑ i, (c i - μ) = 0) :
    (∑ i, max 0 (c i - μ)) = ∑ i, max 0 (μ - c i) := by
  have hterm : ∀ i, (c i - μ) = max 0 (c i - μ) - max 0 (μ - c i) := by
    intro i; linarith [pointwise_identity (c i) μ]
  have heq : (∑ i, (c i - μ)) = ∑ i, (max 0 (c i - μ) - max 0 (μ - c i)) :=
    Finset.sum_congr rfl (fun i _ => hterm i)
  rw [hmean, Finset.sum_sub_distrib] at heq
  linarith

/-- The excess is achieved: there is an explicit non-negative transport scheme reaching the common
target `μ` whose total cost equals exactly the excess `∑ i, max 0 (c i - μ)`. Together with
`ThreePrimesRedistLowerM90.excess_le_total_cost`, this gives the two-sided statement: the excess is
the exact minimum transport cost. -/
theorem excess_achieved (c : ι → ℝ) (μ : ℝ) (hmean : ∑ i, (c i - μ) = 0) :
    ∃ t : ι → ι → ℝ, (∀ i j, 0 ≤ t i j) ∧
      (∀ i, c i - (∑ j, t i j) + (∑ j, t j i) = μ) ∧
      (∑ i, ∑ j, t i j) = ∑ i, max 0 (c i - μ) := by
  have hEeq : (∑ i, max 0 (c i - μ)) = ∑ i, max 0 (μ - c i) := sum_pos_eq_sum_neg c μ hmean
  have hEnonneg : (0:ℝ) ≤ ∑ i, max 0 (c i - μ) :=
    Finset.sum_nonneg (fun i _ => le_max_left 0 (c i - μ))
  by_cases hE0 : (∑ i, max 0 (c i - μ)) = 0
  · -- degenerate case: every pos and neg part is individually zero
    have hposzero : ∀ i ∈ (univ : Finset ι), max 0 (c i - μ) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => le_max_left 0 (c i - μ))).mp hE0
    have hE0' : (∑ i, max 0 (μ - c i)) = 0 := hEeq ▸ hE0
    have hnegzero : ∀ i ∈ (univ : Finset ι), max 0 (μ - c i) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => le_max_left 0 (μ - c i))).mp hE0'
    refine ⟨fun _ _ => 0, fun _ _ => le_refl 0, ?_, ?_⟩
    · intro i
      have hpi := hposzero i (mem_univ i)
      have hni := hnegzero i (mem_univ i)
      have hid := pointwise_identity (c i) μ
      rw [hpi, hni] at hid
      simpa using hid
    · simp [hE0]
  · -- genuine case: E > 0
    set E : ℝ := ∑ i, max 0 (c i - μ) with hEdef
    have hEpos : 0 < E := lt_of_le_of_ne hEnonneg (Ne.symm hE0)
    have hEne : E ≠ 0 := ne_of_gt hEpos
    have hinner1 : ∀ i, (∑ j, max 0 (c i - μ) * max 0 (μ - c j) / E)
        = max 0 (c i - μ) * (∑ j, max 0 (μ - c j)) / E := by
      intro i; rw [← Finset.sum_div, Finset.mul_sum]
    have hinner2 : ∀ i, (∑ j, max 0 (c j - μ) * max 0 (μ - c i) / E)
        = (∑ j, max 0 (c j - μ)) * max 0 (μ - c i) / E := by
      intro i; rw [← Finset.sum_div, Finset.sum_mul]
    refine ⟨fun i j => max 0 (c i - μ) * max 0 (μ - c j) / E, ?_, ?_, ?_⟩
    · intro i j
      have h1 : 0 ≤ max 0 (c i - μ) := le_max_left 0 (c i - μ)
      have h2 : 0 ≤ max 0 (μ - c j) := le_max_left 0 (μ - c j)
      positivity
    · intro i
      show c i - (∑ j, max 0 (c i - μ) * max 0 (μ - c j) / E)
          + (∑ j, max 0 (c j - μ) * max 0 (μ - c i) / E) = μ
      rw [hinner1 i, hinner2 i, ← hEeq, ← hEdef]
      have hc1 : max 0 (c i - μ) * E / E = max 0 (c i - μ) := by field_simp
      have hc2 : E * max 0 (μ - c i) / E = max 0 (μ - c i) := by field_simp
      rw [hc1, hc2]
      exact pointwise_identity (c i) μ
    · have hstep1 : (∑ i, ∑ j, max 0 (c i - μ) * max 0 (μ - c j) / E)
          = ∑ i, max 0 (c i - μ) * (∑ j, max 0 (μ - c j)) / E :=
        Finset.sum_congr rfl (fun i _ => hinner1 i)
      have hE2 : E = ∑ i, max 0 (μ - c i) := hEdef.trans hEeq
      rw [hstep1, ← Finset.sum_div, ← Finset.sum_mul, ← hEdef, ← hE2]
      field_simp

end ThreePrimesRedistUpperM91
