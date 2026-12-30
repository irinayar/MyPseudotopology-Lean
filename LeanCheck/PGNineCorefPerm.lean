import Mathlib

/-!
# PGnine, Proposition `prop:corefperm` (a), (b): transfer of a coarsest member

Abstract order-theoretic core. The order `≤` is read as "is coarser than".
`K₁` plays `𝒦(β, 𝓘)` on `G`, `K₂` plays `𝒦(β_Q, 𝓘_Q)` on `Q`; `P` is the quotient
topology `π_*` and `F` is `π^†σ = β ∨ π^*σ`. The hypotheses are the facts proved in the
text: both maps are monotone and map the classes into each other, `π_* π^† σ = σ`, and
`π^† π_* τ` is coarser than `τ` (because `π⁻¹(π U) ⊇ U`). Part (a) is the case of an
order isomorphism.
-/

namespace PG
namespace NineCorefPerm

/-- A coarsest member transfers in both directions. -/
theorem least_transfer {α β : Type*} [Preorder α] [Preorder β]
    (K₁ : Set α) (K₂ : Set β) (F : β → α) (P : α → β)
    (hF : ∀ σ ∈ K₂, F σ ∈ K₁) (hP : ∀ τ ∈ K₁, P τ ∈ K₂)
    (hFm : Monotone F) (hPm : Monotone P)
    (hPF : ∀ σ ∈ K₂, P (F σ) = σ) (hFP : ∀ τ ∈ K₁, F (P τ) ≤ τ) :
    (∃ τ₀ ∈ K₁, ∀ τ ∈ K₁, τ₀ ≤ τ) ↔ (∃ σ₀ ∈ K₂, ∀ σ ∈ K₂, σ₀ ≤ σ) := by
  constructor
  · rintro ⟨τ₀, h₀, hle⟩
    refine ⟨P τ₀, hP τ₀ h₀, fun σ hσ => ?_⟩
    have := hPm (hle (F σ) (hF σ hσ))
    rwa [hPF σ hσ] at this
  · rintro ⟨σ₀, h₀, hle⟩
    refine ⟨F σ₀, hF σ₀ h₀, fun τ hτ => ?_⟩
    exact le_trans (hFm (hle (P τ) (hP τ hτ))) (hFP τ hτ)

/-- Part (a): an order isomorphism between the two classes transfers a coarsest member. -/
theorem least_transfer_iso {α β : Type*} [Preorder α] [Preorder β]
    (K₁ : Set α) (K₂ : Set β) (F : β → α) (P : α → β)
    (hF : ∀ σ ∈ K₂, F σ ∈ K₁) (hP : ∀ τ ∈ K₁, P τ ∈ K₂)
    (hFm : Monotone F) (hPm : Monotone P)
    (hPF : ∀ σ ∈ K₂, P (F σ) = σ) (hFP : ∀ τ ∈ K₁, F (P τ) = τ) :
    (∃ τ₀ ∈ K₁, ∀ τ ∈ K₁, τ₀ ≤ τ) ↔ (∃ σ₀ ∈ K₂, ∀ σ ∈ K₂, σ₀ ≤ σ) :=
  least_transfer K₁ K₂ F P hF hP hFm hPm hPF (fun τ hτ => (hFP τ hτ).le)

/-- The set fact behind `π^† π_* τ ≤ τ`: `U ⊆ π⁻¹(π U)`. -/
theorem subset_preimage_image {G Q : Type*} (π : G → Q) (U : Set G) :
    U ⊆ π ⁻¹' (π '' U) :=
  Set.subset_preimage_image π U

/-- Part (a), finite index: a subgroup of finite index lying in a proper ideal closed
under finite unions and translation is impossible (finitely many translates cover `G`). -/
theorem finite_index_not_bounded {G : Type*} [AddCommGroup G] (H : AddSubgroup G)
    [H.FiniteIndex] (I : Set (Set G)) (hsub : ∀ A B, A ∈ I → B ⊆ A → B ∈ I)
    (hunion : ∀ A B, A ∈ I → B ∈ I → A ∪ B ∈ I) (hempty : ∅ ∈ I)
    (htrans : ∀ A g, A ∈ I → (fun x => g + x) '' A ∈ I)
    (hproper : (Set.univ : Set G) ∉ I) : (H : Set G) ∉ I := by
  intro hH
  apply hproper
  classical
  have : Finite (G ⧸ H) := H.finite_quotient_of_finiteIndex
  let _ : Fintype (G ⧸ H) := Fintype.ofFinite _
  -- `G` is the union of the finitely many cosets of `H`
  obtain ⟨s, hs⟩ : ∃ s : Finset G, ∀ x : G, ∃ g ∈ s, x ∈ (fun y => g + y) '' (H : Set G) := by
    refine ⟨(Finset.univ : Finset (G ⧸ H)).image (fun q => q.out), fun x => ?_⟩
    refine ⟨(QuotientAddGroup.mk x : G ⧸ H).out, Finset.mem_image_of_mem _ (Finset.mem_univ _), ?_⟩
    refine ⟨-(QuotientAddGroup.mk x : G ⧸ H).out + x, ?_, by simp⟩
    have h := QuotientAddGroup.mk_out_eq_add (s := H) x
    obtain ⟨h0, hh0⟩ := h
    have : (QuotientAddGroup.mk x : G ⧸ H).out = x + h0 := hh0
    rw [this]
    have : -(x + (h0 : G)) + x = -(h0 : G) := by abel
    rw [this]
    exact H.neg_mem h0.2
  have key : ∀ t : Finset G, (⋃ g ∈ t, (fun y => g + y) '' (H : Set G)) ∈ I := by
    intro t
    induction t using Finset.induction_on with
    | empty => simpa using hempty
    | insert a t ha ih =>
      rw [Finset.set_biUnion_insert]
      exact hunion _ _ (htrans _ a hH) ih
  apply hsub _ _ (key s)
  intro x _
  obtain ⟨g, hg, hx⟩ := hs x
  exact Set.mem_biUnion hg hx

end NineCorefPerm
end PG
