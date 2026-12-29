import Mathlib
import LeanCheck.PGNineTFValues

/-!
# PGnine, Proposition `prop:tfshadow`: translation-finiteness through ultrafilters

For an ultrafilter `u` on `ℤ` the *shadow* of `B` is `{x | B - x ∈ u}`.
* `tf_iff_shadow`: `B` is translation-finite iff every free ultrafilter has a finite shadow;
* `gaps_iff_shadow`: `d ∈ R(B)` iff `d ≠ 0` and `0, d` lie in one shadow of a free ultrafilter;
* `hered_iff_shadow`: every infinite `X` contains an infinite `X'` all of whose finite subsets are
  recurrent iff every infinite `X` meets some shadow of a free ultrafilter in an infinite set;
* `shadow_union`, and from it a second proof that translation-finite sets are closed under unions.
-/

namespace PG
namespace NineTFShadow
open PG.EightIterFail PG.NineTFValues

def shadow (B : Set ℤ) (u : Ultrafilter ℤ) : Set ℤ := {x | {t | x + t ∈ B} ∈ u}

theorem free_mem_infinite {u : Ultrafilter ℤ} (hu : (u : Filter ℤ) ≤ Filter.cofinite)
    {s : Set ℤ} (hs : s ∈ u) : s.Infinite := by
  intro hfin
  have h2 : sᶜ ∈ u := hu (Filter.mem_cofinite.2 (by simpa using hfin))
  obtain ⟨t, ht1, ht2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hs h2)
  exact ht2 ht1

/-- a set all of whose finite subsets are recurrent lies in a shadow of a free ultrafilter -/
theorem exists_free_of_rec (B Y : Set ℤ)
    (h : ∀ F : Finset ℤ, ↑F ⊆ Y → {t : ℤ | ∀ x ∈ F, x + t ∈ B}.Infinite) :
    ∃ u : Ultrafilter ℤ, (u : Filter ℤ) ≤ Filter.cofinite ∧ Y ⊆ shadow B u := by
  have : Nonempty ({F : Finset ℤ // (↑F : Set ℤ) ⊆ Y} × ℕ) := ⟨(⟨∅, by simp⟩, 0)⟩
  let g : ({F : Finset ℤ // (↑F : Set ℤ) ⊆ Y} × ℕ) → Set ℤ := fun p =>
    {t | ∀ x ∈ p.1.1, x + t ∈ B} ∩ {t | (p.2 : ℤ) < |t|}
  let f : Filter ℤ := ⨅ p, Filter.principal (g p)
  have hne : f.NeBot := by
    apply Filter.iInf_neBot_of_directed'
    · intro p q
      refine ⟨(⟨p.1.1 ∪ q.1.1, by rw [Finset.coe_union]; exact Set.union_subset p.1.2 q.1.2⟩,
        max p.2 q.2), ?_, ?_⟩
      · refine Filter.principal_mono.2 ?_
        rintro t ⟨h1, h2⟩
        refine ⟨fun x hx => h1 x (Finset.mem_union_left _ hx), ?_⟩
        have : (p.2 : ℤ) ≤ (max p.2 q.2 : ℕ) := by exact_mod_cast le_max_left _ _
        show (p.2 : ℤ) < |t|
        exact lt_of_le_of_lt this h2
      · refine Filter.principal_mono.2 ?_
        rintro t ⟨h1, h2⟩
        refine ⟨fun x hx => h1 x (Finset.mem_union_right _ hx), ?_⟩
        have : (q.2 : ℤ) ≤ (max p.2 q.2 : ℕ) := by exact_mod_cast le_max_right _ _
        show (q.2 : ℤ) < |t|
        exact lt_of_le_of_lt this h2
    · intro p
      rw [Filter.principal_neBot_iff]
      have hfin : {t : ℤ | |t| ≤ (p.2 : ℤ)}.Finite := by
        refine (Set.finite_Icc (-(p.2 : ℤ)) p.2).subset ?_
        intro t ht
        exact abs_le.1 ht
      obtain ⟨t, ht1, ht2⟩ := ((h p.1.1 p.1.2).sdiff hfin).nonempty
      exact ⟨t, ht1, show (p.2 : ℤ) < |t| from not_le.1 ht2⟩
  let u : Ultrafilter ℤ := Ultrafilter.of f
  have hu : ∀ p, g p ∈ u := fun p =>
    Ultrafilter.of_le f (Filter.mem_iInf_of_mem p (Filter.mem_principal_self _))
  refine ⟨u, ?_, ?_⟩
  · intro s hs
    have hc : sᶜ.Finite := Filter.mem_cofinite.1 hs
    let N : ℕ := hc.toFinset.sup (fun t => t.natAbs)
    refine Filter.mem_of_superset (hu (⟨∅, by simp⟩, N)) ?_
    rintro t ⟨-, htN⟩
    by_contra hts
    have hle : t.natAbs ≤ N := Finset.le_sup (f := fun t => t.natAbs) (hc.mem_toFinset.2 hts)
    have htN' : (N : ℤ) < |t| := htN
    rw [Int.abs_eq_natAbs] at htN'
    omega
  · intro x hx
    refine Filter.mem_of_superset (hu (⟨{x}, by simpa using hx⟩, 0)) ?_
    rintro t ⟨ht, -⟩
    exact ht x (Finset.mem_singleton_self x)

theorem rec_of_shadow {B : Set ℤ} {u : Ultrafilter ℤ} (hu : (u : Filter ℤ) ≤ Filter.cofinite)
    (G : Finset ℤ) (hG : ↑G ⊆ shadow B u) : {t : ℤ | ∀ x ∈ G, x + t ∈ B}.Infinite := by
  have hmem : (⋂ x ∈ G, {t | x + t ∈ B}) ∈ u :=
    (Filter.biInter_finset_mem G).2 (fun x hx => hG hx)
  refine (free_mem_infinite hu hmem).mono ?_
  intro t ht x hx
  exact Set.mem_iInter₂.1 ht x hx

theorem tf_iff_shadow (B : Set ℤ) :
    TF B ↔ ∀ u : Ultrafilter ℤ, (u : Filter ℤ) ≤ Filter.cofinite → (shadow B u).Finite := by
  constructor
  · intro hB u hu
    by_contra hinf
    obtain ⟨F, hF, hfin⟩ := hB _ hinf
    exact rec_of_shadow hu F hF hfin
  · intro h X hX
    by_contra hcon
    push Not at hcon
    obtain ⟨u, hu, hXu⟩ := exists_free_of_rec B X (fun F hF => Set.not_finite.1 (hcon F hF))
    exact hX ((h u hu).subset hXu)

theorem gaps_iff_shadow (B : Set ℤ) (d : ℤ) :
    d ∈ gaps B ↔ d ≠ 0 ∧ ∃ u : Ultrafilter ℤ, (u : Filter ℤ) ≤ Filter.cofinite ∧
      (0 : ℤ) ∈ shadow B u ∧ d ∈ shadow B u := by
  constructor
  · rintro ⟨hd, hinf⟩
    refine ⟨hd, ?_⟩
    obtain ⟨u, hu, hsub⟩ := exists_free_of_rec B {0, d} (fun F hF => by
      refine hinf.mono ?_
      rintro t ⟨ht1, ht2⟩ x hx
      rcases hF hx with h | h
      · rw [h, zero_add]; exact ht1
      · rw [Set.mem_singleton_iff.1 h, add_comm]; exact ht2)
    exact ⟨u, hu, hsub (Set.mem_insert _ _), hsub (Set.mem_insert_of_mem _ rfl)⟩
  · rintro ⟨hd, u, hu, h0, hdu⟩
    refine ⟨hd, ?_⟩
    have := rec_of_shadow hu {0, d} (by
      intro x hx
      rcases Finset.mem_insert.1 hx with h | h
      · rw [h]; exact h0
      · rw [Finset.mem_singleton.1 h]; exact hdu)
    refine this.mono ?_
    intro t ht
    refine ⟨by simpa using ht 0 (by simp), ?_⟩
    rw [add_comm]; exact ht d (by simp)

theorem hered_iff_shadow (B : Set ℤ) :
    (∀ X : Set ℤ, X.Infinite → ∃ X' ⊆ X, X'.Infinite ∧
        ∀ G : Finset ℤ, ↑G ⊆ X' → {t : ℤ | ∀ x ∈ G, x + t ∈ B}.Infinite) ↔
      ∀ X : Set ℤ, X.Infinite → ∃ u : Ultrafilter ℤ, (u : Filter ℤ) ≤ Filter.cofinite ∧
        (X ∩ shadow B u).Infinite := by
  constructor
  · intro h X hX
    obtain ⟨X', hX'X, hX'inf, hrec⟩ := h X hX
    obtain ⟨u, hu, hsub⟩ := exists_free_of_rec B X' hrec
    exact ⟨u, hu, hX'inf.mono (fun x hx => ⟨hX'X hx, hsub hx⟩)⟩
  · intro h X hX
    obtain ⟨u, hu, hinf⟩ := h X hX
    exact ⟨_, Set.inter_subset_left, hinf, fun G hG =>
      rec_of_shadow hu G (hG.trans Set.inter_subset_right)⟩

theorem shadow_union (A B : Set ℤ) (u : Ultrafilter ℤ) :
    shadow (A ∪ B) u = shadow A u ∪ shadow B u := by
  ext x
  simp only [shadow, Set.mem_ofPred_eq, Set.mem_union]
  exact Ultrafilter.union_mem_iff

theorem tf_union' {A B : Set ℤ} (hA : TF A) (hB : TF B) : TF (A ∪ B) := by
  rw [tf_iff_shadow] at hA hB ⊢
  intro u hu
  rw [shadow_union]
  exact (hA u hu).union (hB u hu)

end NineTFShadow
end PG
