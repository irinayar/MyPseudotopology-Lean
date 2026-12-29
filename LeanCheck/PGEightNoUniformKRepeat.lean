import Mathlib

/-!
# PGeight, Theorem `thm:noUniformK`: a repeated block shape

In the proof of `thm:noUniformK`, stage `s` chooses a set `J s ⊆ [1, Y]` of offsets and a start
`n s` with `J s + n s ⊆ P`, and `n s → ∞`. If this happens at infinitely many stages, some single
`J` occurs at infinitely many of them, so `J + n ⊆ P` for infinitely many distinct `n`.
`repeated_shape` proves this pigeonhole step; `repeated_shape_card` keeps the size: if every
`J s` has `m` elements, so does the repeated set.
-/

namespace PG
namespace EightNoUniformK

theorem repeated_shape (Y : ℕ) (S : Set ℕ) (hS : S.Infinite) (J : ℕ → Finset ℕ)
    (hJ : ∀ s ∈ S, J s ⊆ Finset.Icc 1 Y) (n : ℕ → ℕ) (hn : Function.Injective n)
    (P : Set ℕ) (hP : ∀ s ∈ S, ∀ h ∈ J s, n s + h ∈ P) :
    ∃ K : Finset ℕ, K ⊆ Finset.Icc 1 Y ∧ {t : ℕ | ∀ h ∈ K, t + h ∈ P}.Infinite := by
  classical
  have hex : ∃ K ∈ ((Finset.Icc 1 Y).powerset : Set (Finset ℕ)), {s | s ∈ S ∧ J s = K}.Infinite := by
    by_contra hc
    simp only [not_exists, not_and, Set.not_infinite] at hc
    apply hS
    have hsub : S ⊆ ⋃ K ∈ ((Finset.Icc 1 Y).powerset : Set (Finset ℕ)), {s | s ∈ S ∧ J s = K} := by
      intro s hs
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.coe_powerset, Set.mem_preimage,
        Set.mem_powerset_iff, Finset.coe_subset]
      exact ⟨J s, hJ s hs, hs, rfl⟩
    exact Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun K hK => hc K hK) hsub
  obtain ⟨K, hK, hinf⟩ := hex
  refine ⟨K, Finset.mem_powerset.1 (Finset.mem_coe.1 hK), ?_⟩
  refine Set.infinite_of_injOn_mapsTo (f := n) (fun x _ y _ h => hn h) ?_ hinf
  rintro s ⟨hsS, rfl⟩ h hh
  exact hP s hsS h hh

theorem repeated_shape_card (Y m : ℕ) (S : Set ℕ) (hS : S.Infinite) (J : ℕ → Finset ℕ)
    (hJ : ∀ s ∈ S, J s ⊆ Finset.Icc 1 Y) (hm : ∀ s ∈ S, (J s).card = m) (n : ℕ → ℕ)
    (hn : Function.Injective n) (P : Set ℕ) (hP : ∀ s ∈ S, ∀ h ∈ J s, n s + h ∈ P) :
    ∃ K : Finset ℕ, K ⊆ Finset.Icc 1 Y ∧ K.card = m ∧ {t : ℕ | ∀ h ∈ K, t + h ∈ P}.Infinite := by
  classical
  have hex : ∃ K ∈ ((Finset.Icc 1 Y).powerset : Set (Finset ℕ)), {s | s ∈ S ∧ J s = K}.Infinite := by
    by_contra hc
    simp only [not_exists, not_and, Set.not_infinite] at hc
    apply hS
    have hsub : S ⊆ ⋃ K ∈ ((Finset.Icc 1 Y).powerset : Set (Finset ℕ)), {s | s ∈ S ∧ J s = K} := by
      intro s hs
      simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Finset.coe_powerset, Set.mem_preimage,
        Set.mem_powerset_iff, Finset.coe_subset]
      exact ⟨J s, hJ s hs, hs, rfl⟩
    exact Set.Finite.subset (Set.Finite.biUnion (Finset.finite_toSet _) fun K hK => hc K hK) hsub
  obtain ⟨K, hK, hinf⟩ := hex
  obtain ⟨s₀, hs₀S, hs₀K⟩ := hinf.nonempty
  refine ⟨K, Finset.mem_powerset.1 (Finset.mem_coe.1 hK), hs₀K ▸ hm s₀ hs₀S, ?_⟩
  refine Set.infinite_of_injOn_mapsTo (f := n) (fun x _ y _ h => hn h) ?_ hinf
  rintro s ⟨hsS, rfl⟩ h hh
  exact hP s hsS h hh

end EightNoUniformK
end PG
