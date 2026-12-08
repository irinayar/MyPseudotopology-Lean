import Mathlib
import LeanCheck.PGNullFilters

/-!
# PGsix: the cross condition for two sets, the one-sided test, and a subgroup plus a sparse set

`IsPGConv` (from `PGNullFilters`) is a convergence of filters making the abelian group `G` a
pseudotopological group. For `E ⊆ G \ {0}` the filter `V_E` consists of the sets `A` with `0 ∈ A`
and `E \ A` finite. "`V_E` is the vicinity filter of the PG" means: a set belongs to `V_E` exactly
when it belongs to every ultrafilter converging to `0` (the vicinity filter is the intersection of
these ultrafilters).

* `cross_two`: Proposition `prop:crossE` of PGsix for `k = 2`, with the signs `+,+` or `+,-`
  (the second set is moved by `σ = id` or `σ = -id`).
* `one_sided`: Corollary `cor:onesided`.
* `subgroup_add_sparse`: Proposition `prop:subplussparse` with the hypothesis on `X - X`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

set_option autoImplicit false

open Filter Set

namespace PG
namespace CrossSix

variable {G : Type*} [AddCommGroup G]

/-- `V_E` is the vicinity filter of the convergence `Conv`. -/
def IsVicinityOf (Conv : Filter G → G → Prop) (E : Set G) : Prop :=
  ∀ A : Set G, (0 ∈ A ∧ (E \ A).Finite) ↔ ∀ U : Ultrafilter G, Conv (U : Filter G) 0 → A ∈ U

section
variable {Conv : Filter G → G → Prop} {E : Set G}

/-- `E \ (E ∪ {0})` is empty, hence finite. -/
theorem finite_diff_insert (E : Set G) : (E \ insert 0 E).Finite :=
  finite_empty.subset fun _ hx => hx.2 (mem_insert_of_mem 0 hx.1)

/-- Every ultrafilter converging to `0` contains every member of `V_E`. -/
theorem mem_of_vic (hV : IsVicinityOf Conv E) {A : Set G} (h0 : 0 ∈ A) (hf : (E \ A).Finite)
    (U : Ultrafilter G) (hU : Conv (U : Filter G) 0) : A ∈ U :=
  (hV A).1 ⟨h0, hf⟩ U hU

/-- An infinite `X ⊆ E` lies in some ultrafilter converging to `0`. -/
theorem exists_ultra (hV : IsVicinityOf Conv E) {X : Set G} (hXE : X ⊆ E)
    (hX : X.Infinite) : ∃ U : Ultrafilter G, Conv (U : Filter G) 0 ∧ X ∈ U := by
  have hA : ¬ (0 ∈ (insert 0 E) \ X ∧ (E \ ((insert 0 E) \ X)).Finite) := by
    rintro ⟨-, hfin⟩
    apply hX
    refine hfin.subset ?_
    intro x hx
    refine ⟨hXE hx, ?_⟩
    rintro ⟨-, hnx⟩
    exact hnx hx
  rw [hV] at hA
  push Not at hA
  obtain ⟨U, hU, hAU⟩ := hA
  refine ⟨U, hU, ?_⟩
  have hS : insert 0 E ∈ U :=
    mem_of_vic hV (mem_insert 0 E) (finite_diff_insert E) U hU
  have hc : ((insert 0 E) \ X)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hAU
  filter_upwards [hS, hc] with x hx1 hx2
  by_contra hxX
  exact hx2 ⟨hx1, hxX⟩

/-- A member of an ultrafilter converging to `0` meets an infinite `X ⊆ E` in an infinite set,
provided `X` belongs to the ultrafilter. -/
theorem inter_infinite (hV : IsVicinityOf Conv E) (hE : (0 : G) ∉ E) {X s : Set G} (hXE : X ⊆ E)
    (U : Ultrafilter G) (hU : Conv (U : Filter G) 0) (hXU : X ∈ U) (hs : s ∈ U) :
    (s ∩ X).Infinite := by
  intro hfin
  have hmem : (insert 0 E) \ (s ∩ X) ∈ U := by
    refine mem_of_vic hV ?_ ?_ U hU
    · refine ⟨mem_insert 0 E, ?_⟩
      rintro ⟨-, h0X⟩
      exact hE (hXE h0X)
    · refine hfin.subset ?_
      intro x hx
      by_contra hn
      exact hx.2 ⟨mem_insert_of_mem 0 hx.1, hn⟩
  have h3 : (s ∩ X) ∩ ((insert 0 E) \ (s ∩ X)) ∈ U :=
    Filter.inter_mem (Filter.inter_mem hs hXU) hmem
  have hempty : (s ∩ X) ∩ ((insert 0 E) \ (s ∩ X)) = ∅ := by
    ext x
    constructor
    · rintro ⟨h1, -, h2⟩
      exact h2 h1
    · intro h
      exact h.elim
  rw [hempty] at h3
  exact (Ultrafilter.neBot U).ne (Filter.empty_mem_iff_bot.mp h3)

/-- **Cross condition for two sets** (PGsix `prop:crossE`, `k = 2`). The map `σ` is `id` or `-id`;
all that is used is that it preserves convergence to `0`. -/
theorem cross_two (hC : IsPGConv Conv) (hV : IsVicinityOf Conv E) (hE : (0 : G) ∉ E)
    (σ : G → G) (hσ : ∀ F : Filter G, Conv F 0 → Conv (Filter.map σ F) 0)
    {X Y : Set G} (hXE : X ⊆ E) (hYE : Y ⊆ E) (hX : X.Infinite) (hY : Y.Infinite) :
    ∃ X' ⊆ X, ∃ Y' ⊆ Y, X'.Infinite ∧ Y'.Infinite ∧
      ∀ a ∈ X', ∀ b ∈ Y', a + σ b ∈ insert 0 E := by
  obtain ⟨p, hp, hXp⟩ := exists_ultra hV hXE hX
  obtain ⟨q, hq, hYq⟩ := exists_ultra hV hYE hY
  set F : Filter G := Filter.map₂ (· + ·) (p : Filter G) (Filter.map σ (q : Filter G)) with hF
  have hFc : Conv F 0 := by
    have := hC.add _ _ 0 0 hp (hσ _ hq)
    simpa [hF] using this
  have hmem : insert 0 E ∈ F := by
    by_contra hn
    have hne : (F ⊓ 𝓟 (insert 0 E)ᶜ).NeBot := Filter.notMem_iff_inf_principal_compl.mp hn
    obtain ⟨U, hU⟩ := Ultrafilter.exists_le (F ⊓ 𝓟 (insert 0 E)ᶜ)
    have hUF : (U : Filter G) ≤ F := le_trans hU inf_le_left
    have hUc : (insert 0 E)ᶜ ∈ U := hU (mem_inf_of_right (mem_principal_self _))
    have hUconv : Conv (U : Filter G) 0 := hC.p2 F U 0 hFc hUF (Ultrafilter.neBot U)
    have hin : insert 0 E ∈ U := mem_of_vic hV (mem_insert 0 E) (finite_diff_insert E) U hUconv
    exact Ultrafilter.compl_notMem_iff.mpr hin hUc
  rw [hF, Filter.mem_map₂_iff] at hmem
  obtain ⟨s, hs, t, ht, hst⟩ := hmem
  rw [Filter.mem_map] at ht
  refine ⟨s ∩ X, inter_subset_right, σ ⁻¹' t ∩ Y, inter_subset_right,
    inter_infinite hV hE hXE p hp hXp hs, inter_infinite hV hE hYE q hq hYq ht, ?_⟩
  intro a ha b hb
  exact hst (mem_image2_of_mem ha.1 hb.1)

/-- **One-sided test** (PGsix `cor:onesided`): if each `x ∈ X` has only finitely many `y ∈ Y` with
`x + σ y ∈ E ∪ {0}`, then `V_E` is not the vicinity filter of a PG. -/
theorem one_sided (hC : IsPGConv Conv) (hE : (0 : G) ∉ E)
    (σ : G → G) (hσ : ∀ F : Filter G, Conv F 0 → Conv (Filter.map σ F) 0)
    {X Y : Set G} (hXE : X ⊆ E) (hYE : Y ⊆ E) (hX : X.Infinite) (hY : Y.Infinite)
    (hfin : ∀ x ∈ X, {y | y ∈ Y ∧ x + σ y ∈ insert 0 E}.Finite) :
    ¬ IsVicinityOf Conv E := by
  intro hV
  obtain ⟨X', hX'X, Y', hY'Y, hX', hY', hsum⟩ := cross_two hC hV hE σ hσ hXE hYE hX hY
  obtain ⟨x, hx⟩ := hX'.nonempty
  exact hY' ((hfin x (hX'X hx)).subset fun y hy => ⟨hY'Y hy, hsum x hx y hy⟩)

/-- **A subgroup plus a sparse set** (PGsix `prop:subplussparse`, with the weaker hypothesis on
`X - X`). -/
theorem subgroup_add_sparse (hC : IsPGConv Conv) (H : AddSubgroup G) {T X : Set G}
    (hTH : ∀ t ∈ T, t ∉ H) (hT : T.Infinite) (hXH : X ⊆ H) (hX0 : (0 : G) ∉ X) (hX : X.Infinite)
    (hfin : ∀ x ∈ X, ∀ x' ∈ X, x ≠ x' → (T ∩ (fun t => t + (x - x')) '' T).Finite) :
    ¬ IsVicinityOf Conv (((H : Set G) ∪ T) \ {0}) := by
  intro hV
  have hE : (0 : G) ∉ ((H : Set G) ∪ T) \ {0} := fun h => h.2 rfl
  have hXE : X ⊆ ((H : Set G) ∪ T) \ {0} := fun x hx =>
    ⟨Or.inl (hXH hx), fun h => hX0 (by rw [mem_singleton_iff.mp h] at hx; exact hx)⟩
  have hTE : T ⊆ ((H : Set G) ∪ T) \ {0} := fun t ht =>
    ⟨Or.inr ht, fun h => hTH t ht (by rw [mem_singleton_iff.mp h]; exact H.zero_mem)⟩
  obtain ⟨X', hX'X, Y', hY'T, hX', hY', hsum⟩ :=
    cross_two hC hV hE id (fun F hF => by simpa using hF) hXE hTE hX hT
  obtain ⟨x, hx, x', hx', hne⟩ := hX'.nontrivial
  -- every sum of an element of `X' ⊆ H` and an element of `Y' ⊆ T` lies in `T`
  have hinT : ∀ a ∈ X', ∀ b ∈ Y', a + b ∈ T := by
    intro a ha b hb
    have h := hsum a ha b hb
    simp only [id] at h
    rcases h with h | ⟨h | h, -⟩
    · exfalso
      apply hTH b (hY'T hb)
      have hb' : b = (a + b) - a := by abel
      rw [hb', h]
      exact H.sub_mem H.zero_mem (hXH (hX'X ha))
    · exfalso
      apply hTH b (hY'T hb)
      have hb' : b = (a + b) - a := by abel
      rw [hb']
      exact H.sub_mem h (hXH (hX'X ha))
    · exact h
  apply hY'
  have hf := hfin x (hX'X hx) x' (hX'X hx') hne
  have hinj : Set.InjOn (fun b => x + b) Y' := fun b _ c _ h => by simpa using h
  refine Set.Finite.of_finite_image (hf.subset ?_) hinj
  rintro _ ⟨b, hb, rfl⟩
  refine ⟨hinT x hx b hb, x' + b, hinT x' hx' b hb, ?_⟩
  show x' + b + (x - x') = x + b
  abel

end

end CrossSix
end PG
