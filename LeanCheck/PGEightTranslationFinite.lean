import Mathlib

/-!
# PGeight, Definition `def:translationfinite`: the two forms agree

For `B` a set in a type with addition, the following are equivalent:
* there are no injective sequences `u`, `v` with `u i + v j ∈ B` for all `i ≤ j`;
* every infinite set `X` contains a nonempty finite set `F` such that only finitely many `y`
  satisfy `x + y ∈ B` for all `x ∈ F` (that is, `⋂_{x ∈ F} (B - x)` is finite).

`translationFinite_iff` proves this. The choice of distinct elements from a decreasing family
of infinite sets is `pick`.
-/

namespace PG
namespace EightTranslationFinite

open Function

/-- From a family of infinite sets, choose `pick I hI k ∈ I k`, different from all earlier
choices. -/
noncomputable def pick {α : Type*} (I : ℕ → Set α) (hI : ∀ k, (I k).Infinite) (k : ℕ) : α :=
  letI := Classical.decEq α
  ((hI k).exists_notMem_finset ((Finset.range k).attach.image fun i => pick I hI i.1)).choose
termination_by k
decreasing_by
  all_goals
    have h := i.2
    rw [Finset.mem_range] at h
    exact h

theorem pick_spec {α : Type*} (I : ℕ → Set α) (hI : ∀ k, (I k).Infinite) (k : ℕ) :
    pick I hI k ∈ I k ∧ ∀ i < k, pick I hI k ≠ pick I hI i := by
  let := Classical.decEq α
  rw [pick]
  obtain ⟨h1, h2⟩ := ((hI k).exists_notMem_finset _).choose_spec
  refine ⟨h1, fun i hi heq => h2 ?_⟩
  rw [heq]
  exact Finset.mem_image.2 ⟨⟨i, Finset.mem_range.2 hi⟩, Finset.mem_attach _ _, rfl⟩

theorem pick_mem {α : Type*} (I : ℕ → Set α) (hI : ∀ k, (I k).Infinite) (k : ℕ) :
    pick I hI k ∈ I k :=
  (pick_spec I hI k).1

theorem pick_injective {α : Type*} (I : ℕ → Set α) (hI : ∀ k, (I k).Infinite) :
    Injective (pick I hI) := by
  intro i k h
  rcases lt_trichotomy i k with hik | rfl | hki
  · exact absurd h.symm ((pick_spec I hI k).2 i hik)
  · rfl
  · exact absurd h ((pick_spec I hI i).2 k hki)

theorem translationFinite_iff {G : Type*} [Add G] (B : Set G) :
    (¬ ∃ u v : ℕ → G, Injective u ∧ Injective v ∧ ∀ i j, i ≤ j → u i + v j ∈ B) ↔
      ∀ X : Set G, X.Infinite →
        ∃ F : Finset G, ↑F ⊆ X ∧ F.Nonempty ∧ {y | ∀ x ∈ F, x + y ∈ B}.Finite := by
  classical
  constructor
  · intro hno X hX
    by_contra hall
    simp only [not_exists, not_and, Set.not_finite] at hall
    apply hno
    let u : ℕ → G := fun i => (hX.natEmbedding _ i : G)
    have hu : Injective u := fun i j h => (hX.natEmbedding _).injective (Subtype.ext h)
    let I : ℕ → Set G := fun k => {y | ∀ x ∈ (Finset.range (k + 1)).image u, x + y ∈ B}
    have hI : ∀ k, (I k).Infinite := fun k =>
      hall _ (by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hx
        exact (hX.natEmbedding _ i).2) ⟨u 0, Finset.mem_image.2 ⟨0, Finset.mem_range.2 (Nat.succ_pos k), rfl⟩⟩
    refine ⟨u, pick I hI, hu, pick_injective I hI, fun i j hij => ?_⟩
    exact pick_mem I hI j (u i) (Finset.mem_image.2 ⟨i, Finset.mem_range.2 (by omega), rfl⟩)
  · rintro hall ⟨u, v, hu, hv, huv⟩
    obtain ⟨F, hFX, hFne, hfin⟩ := hall (Set.range u) (Set.infinite_range_of_injective hu)
    choose idx hidx using fun x : F => hFX x.2
    set N := Finset.univ.sup fun x : F => idx x
    have hsub : v '' {j | N ≤ j} ⊆ {y | ∀ x ∈ F, x + y ∈ B} := by
      rintro _ ⟨j, hj, rfl⟩ x hx
      have hle : idx ⟨x, hx⟩ ≤ N := Finset.le_sup (f := fun x : F => idx x) (Finset.mem_univ _)
      have := huv (idx ⟨x, hx⟩) j (le_trans hle hj)
      rwa [hidx ⟨x, hx⟩] at this
    exact (Set.infinite_of_injOn_mapsTo (f := v) (fun a _ b _ h => hv h)
      (fun j hj => hsub ⟨j, hj, rfl⟩) (Set.infinite_of_not_bddAbove (fun ⟨b, hb⟩ => by
        have := hb (show N + b + 1 ∈ {j | N ≤ j} by simp only [Set.mem_ofPred_eq]; omega)
        omega))) hfin

end EightTranslationFinite
end PG
