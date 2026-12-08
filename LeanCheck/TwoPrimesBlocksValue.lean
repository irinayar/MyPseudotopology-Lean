import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# TwoPrimes: the value of a partition into blocks without common primes

The case argument of Corollaries `cor:perbasecoprime`, `cor:pairplusmany` and `cor:coprimeblocks` of TwoPrimesVI.  A partition of the
blocks has single blocks `S` (each contributes `λ_i - r_i` with `λ_i ≤ 1 < r_i`) and unions of two or more blocks `G` (each contributes
`-M_g`, where `M_g > 1` is the largest number in it, as such a union has `λ = 0`); the value is
`Σ_{i ∈ S} (λ_i - r_i) - Σ_{g ∈ G} M_g + R_*`, where `R_*` is the largest number of all, attained in `S` or in `G`.

* `blocks_value_nonpos`: if `G` is nonempty, the value is `≤ 0`.

No cited theorem is used.
-/

namespace TwoPrimesFlag

open Finset

theorem blocks_value_nonpos {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (S : Finset ι) (G : Finset κ) (lam r : ι → ℝ) (M : κ → ℝ) (Rs : ℝ)
    (hlam : ∀ i ∈ S, lam i ≤ 1) (hr : ∀ i ∈ S, 1 < r i) (hM : ∀ g ∈ G, 1 < M g)
    (hG : G.Nonempty)
    (hstar : (∃ i ∈ S, r i = Rs) ∨ (∃ g ∈ G, M g = Rs)) :
    ∑ i ∈ S, (lam i - r i) - ∑ g ∈ G, M g + Rs ≤ 0 := by
  have hS : ∀ i ∈ S, lam i - r i ≤ 0 := fun i hi => by linarith [hlam i hi, hr i hi]
  have hSsum : ∑ i ∈ S, (lam i - r i) ≤ 0 := Finset.sum_nonpos hS
  rcases hstar with ⟨i0, hi0, hRs⟩ | ⟨g0, hg0, hRs⟩
  · -- the largest number is a single block: it gives at most `1`, a union gives less than `-1`
    have hsplit : ∑ i ∈ S, (lam i - r i) = (lam i0 - r i0) + ∑ i ∈ S.erase i0, (lam i - r i) := by
      exact (Finset.add_sum_erase S (fun i => lam i - r i) hi0).symm
    have hrest : ∑ i ∈ S.erase i0, (lam i - r i) ≤ 0 :=
      Finset.sum_nonpos (fun i hi => hS i (Finset.mem_of_mem_erase hi))
    obtain ⟨g1, hg1⟩ := hG
    have hMpos : ∀ g ∈ G, 0 ≤ M g := fun g hg => by linarith [hM g hg]
    have hMge : M g1 ≤ ∑ g ∈ G, M g := Finset.single_le_sum hMpos hg1
    have := hM g1 hg1
    have := hlam i0 hi0
    linarith
  · -- the largest number is in a union: its term cancels `R_*`
    have hsplit : ∑ g ∈ G, M g = M g0 + ∑ g ∈ G.erase g0, M g := by
      exact (Finset.add_sum_erase G M hg0).symm
    have hrest : 0 ≤ ∑ g ∈ G.erase g0, M g :=
      Finset.sum_nonneg (fun g hg => by linarith [hM g (Finset.mem_of_mem_erase hg)])
    linarith

end TwoPrimesFlag
