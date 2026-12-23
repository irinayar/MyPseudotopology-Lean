import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# ThreePrimesRedistLowerM90: no transport scheme beats the excess (`ThreePrimesIV.tex`, §5.9,
Lemma "the cheapest way to reach the exact cancellation criterion at one level")

Claude, Wednesday 2026-12-23 (Phoenix). The article's lemma says that redistributing a parent's
children to a common value costs at least the sum of the positive deviations from that value (the
"excess"), and that this is achieved. This module formalises only the lower-bound half: for
non-negative transport amounts `t i j` (`i ≠ j`, with the convention `t i i = 0` folded in by
summing over all `j` including `i` -- harmless since `t i i` never needs to be positive to reach
the target) moving the values `c` to the common target `μ`, i.e. satisfying the flow-conservation
identity `c i - (∑ j, t i j) + (∑ j, t j i) = μ` for every `i`, the total amount moved
`∑ i, ∑ j, t i j` is at least `∑ i, max 0 (c i - μ)` (the excess). No construction achieving this
bound is given here (an explicit "rank-one coupling" achieving it is sketched in the article's own
discussion but not formalised in this module); that direction is left for a later module.

No `sorry`, no new axiom.
-/

namespace ThreePrimesRedistLowerM90

open Finset

variable {ι : Type*} [Fintype ι]

/-- No transport scheme can move less than the total excess: if non-negative amounts `t i j`
satisfy the flow-conservation identity `c i - ∑ j, t i j + ∑ j, t j i = μ` for every `i`, then the
total amount moved is at least `∑ i, max 0 (c i - μ)`. -/
theorem excess_le_total_cost (c : ι → ℝ) (μ : ℝ) (t : ι → ι → ℝ) (ht0 : ∀ i j, 0 ≤ t i j)
    (hflow : ∀ i, c i - (∑ j, t i j) + (∑ j, t j i) = μ) :
    (∑ i, max 0 (c i - μ)) ≤ ∑ i, ∑ j, t i j := by
  set S : Finset ι := univ.filter (fun i => μ ≤ c i) with hS
  have hterm : ∀ i, max 0 (c i - μ) = if μ ≤ c i then c i - μ else 0 := by
    intro i
    by_cases hi : μ ≤ c i
    · have hnn : (0:ℝ) ≤ c i - μ := by linarith
      rw [if_pos hi]
      exact max_eq_right hnn
    · have hnp : c i - μ ≤ 0 := by linarith
      rw [if_neg hi]
      exact max_eq_left hnp
  have hexcess : (∑ i, max 0 (c i - μ)) = ∑ i ∈ S, (c i - μ) := by
    rw [hS, Finset.sum_filter]
    exact Finset.sum_congr rfl (fun i _ => hterm i)
  have hci : ∀ i, c i - μ = (∑ j, t i j) - (∑ j, t j i) := by
    intro i; have := hflow i; linarith
  have hS_eq : (∑ i ∈ S, (c i - μ)) = ∑ i ∈ S, ((∑ j, t i j) - ∑ j, t j i) := by
    exact Finset.sum_congr rfl (fun i _ => hci i)
  have hsplit : (∑ i ∈ S, ((∑ j, t i j) - ∑ j, t j i))
      = (∑ i ∈ S, ∑ j, t i j) - (∑ i ∈ S, ∑ j, t j i) := by
    rw [Finset.sum_sub_distrib]
  have hneg : (0:ℝ) ≤ ∑ i ∈ S, ∑ j, t j i := by
    apply Finset.sum_nonneg; intro i _
    apply Finset.sum_nonneg; intro j _
    exact ht0 j i
  have hle1 : (∑ i ∈ S, ∑ j, t i j) - (∑ i ∈ S, ∑ j, t j i) ≤ ∑ i ∈ S, ∑ j, t i j := by linarith
  have hle2 : (∑ i ∈ S, ∑ j, t i j) ≤ ∑ i, ∑ j, t i j := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    intro i _ _
    exact Finset.sum_nonneg (fun j _ => ht0 i j)
  calc (∑ i, max 0 (c i - μ)) = ∑ i ∈ S, (c i - μ) := hexcess
  _ = (∑ i ∈ S, ∑ j, t i j) - (∑ i ∈ S, ∑ j, t j i) := by rw [hS_eq, hsplit]
  _ ≤ ∑ i ∈ S, ∑ j, t i j := hle1
  _ ≤ ∑ i, ∑ j, t i j := hle2

end ThreePrimesRedistLowerM90
