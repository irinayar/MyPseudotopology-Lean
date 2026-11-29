import Mathlib
import LeanCheck.PGTwoCoreflection
import LeanCheck.PGTwoCosets
import LeanCheck.PGFourAllGroups
import LeanCheck.PGFourSection

/-!
# PGfour: coreflections, and minimal topologies (Lean check)

Scope. `PGfour.tex`, Sections 5 and 6.

* `hasCoref_iff` : a PG (given by its null family `C`) has a coreflection into the topological groups, in the sense of
  a universal continuous homomorphism, if and only if there is a coarsest group topology all of whose convergent
  filters converge for the PG. This combines `univ_of_coarsest` and `coarsest_of_coreflection` of `PGTwoCoreflection`;
* `kmem_meet` : any two such topologies have a greatest lower bound among all group topologies, and it is one of them;
  `coarsest_of_minimal` : a minimal one is the coarsest (Proposition 5.10(a), for every PG);
* `kmem_pair` : for the PG of a topology and an ideal, membership is the condition used in `PGFourAllGroups`;
* `every_infinite_group_no_coreflection` : Theorem 5.9, stated with coreflections;
* `nocoref_generated` : the conclusion of `PGFourSection` stated with coreflections (Theorem 6.1, one ultrafilter).

In Mathlib `t ≤ t'` for topologies means that `t` is finer than `t'`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise

namespace PG
namespace CorefFour

universe u

variable {G : Type u} [AddCommGroup G]

/-- Group topologies are compared by their neighbourhood filters at `0`. -/
theorem le_of_nhds_zero_le {t t' : TopologicalSpace G} (ht : @IsTopologicalAddGroup G t _)
    (ht' : @IsTopologicalAddGroup G t' _) (h : @nhds G t 0 ≤ @nhds G t' 0) : t ≤ t' := by
  refine le_of_nhds_le_nhds fun x => ?_
  have h1 : Filter.map (fun y : G => x + y) (@nhds G t 0) = @nhds G t x := by
    letI : TopologicalSpace G := t
    haveI : IsTopologicalAddGroup G := ht
    exact map_add_left_nhds_zero x
  have h2 : Filter.map (fun y : G => x + y) (@nhds G t' 0) = @nhds G t' x := by
    letI : TopologicalSpace G := t'
    haveI : IsTopologicalAddGroup G := ht'
    exact map_add_left_nhds_zero x
  rw [← h1, ← h2]
  exact Filter.map_mono h

theorem isNbhd_of_group {t : TopologicalSpace G} (ht : @IsTopologicalAddGroup G t _) :
    IsNbhdFilter (@nhds G t 0) := by
  letI : TopologicalSpace G := t
  haveI : IsTopologicalAddGroup G := ht
  have h := isNbhdFilter_map (AddMonoidHom.id G)
  simpa using h

/-- Two members of `𝒦` have a greatest lower bound among the group topologies, and it belongs to `𝒦`. -/
theorem kmem_meet {C : Set (Filter G)} (hC : NullFamily C) {t₁ t₂ : TopologicalSpace G}
    (h₁ : KMem C t₁) (h₂ : KMem C t₂) :
    ∃ t : TopologicalSpace G, KMem C t ∧ t₁ ≤ t ∧ t₂ ≤ t ∧
      ∀ t' : TopologicalSpace G, @IsTopologicalAddGroup G t' _ → t₁ ≤ t' → t₂ ≤ t' → t ≤ t' := by
  have n1 := isNbhd_of_group h₁.1
  have n2 := isNbhd_of_group h₂.1
  set N : Filter G := Filter.map₂ (· + ·) (@nhds G t₁ 0) (@nhds G t₂ 0) with hNdef
  have hN : IsNbhdFilter N := by
    refine ⟨?_, ?_, ?_⟩
    · intro A hA
      obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_map₂_iff.1 hA
      have := hUV (Set.mem_image2_of_mem (n1.zero_mem U hU) (n2.zero_mem V hV))
      simpa using this
    · intro A hA
      obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_map₂_iff.1 hA
      refine Filter.mem_map₂_iff.2 ⟨_, n1.neg_mem U hU, _, n2.neg_mem V hV, ?_⟩
      rintro z ⟨a, ha, b, hb, rfl⟩
      have := hUV (Set.mem_image2_of_mem ha hb)
      show -(a + b) ∈ A
      rw [neg_add]
      exact this
    · intro A hA
      obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_map₂_iff.1 hA
      obtain ⟨B1, hB1, hB1U⟩ := n1.halve U hU
      obtain ⟨B2, hB2, hB2V⟩ := n2.halve V hV
      refine ⟨Set.image2 (· + ·) B1 B2, Filter.image2_mem_map₂ hB1 hB2, ?_⟩
      rintro x ⟨a, ha, b, hb, rfl⟩ y ⟨c, hc, d, hd, rfl⟩
      have := hUV (Set.mem_image2_of_mem (hB1U a ha c hc) (hB2V b hb d hd))
      have e : a + b + (c + d) = a + c + (b + d) := by abel
      show a + b + (c + d) ∈ A
      rw [e]
      exact this
  have hNC : N ∈ C := hC.add _ ((kmem_iff hC h₁.1).1 h₁) _ ((kmem_iff hC h₂.1).1 h₂)
  obtain ⟨t, htg, htN⟩ := exists_topology hN
  have le1 : @nhds G t₁ 0 ≤ N := by
    intro A hA
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_map₂_iff.1 hA
    refine Filter.mem_of_superset hU fun a ha => ?_
    have := hUV (Set.mem_image2_of_mem ha (n2.zero_mem V hV))
    simpa using this
  have le2 : @nhds G t₂ 0 ≤ N := by
    intro A hA
    obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_map₂_iff.1 hA
    refine Filter.mem_of_superset hV fun b hb => ?_
    have := hUV (Set.mem_image2_of_mem (n1.zero_mem U hU) hb)
    simpa using this
  refine ⟨t, (kmem_iff hC htg).2 (by rw [htN]; exact hNC), ?_, ?_, ?_⟩
  · exact le_of_nhds_zero_le h₁.1 htg (by rw [htN]; exact le1)
  · exact le_of_nhds_zero_le h₂.1 htg (by rw [htN]; exact le2)
  · intro t' ht' l1 l2
    refine le_of_nhds_zero_le htg ht' ?_
    rw [htN]
    intro A hA
    obtain ⟨B, hB, hBA⟩ := (isNbhd_of_group ht').halve A hA
    refine Filter.mem_map₂_iff.2 ⟨B, (nhds_mono l1) hB, B, (nhds_mono l2) hB, ?_⟩
    rintro z ⟨a, ha, b, hb, rfl⟩
    exact hBA a ha b hb

/-- A minimal member of `𝒦` (no member is strictly coarser) is the coarsest member. -/
theorem coarsest_of_minimal {C : Set (Filter G)} (hC : NullFamily C) {t₀ : TopologicalSpace G}
    (h₀ : KMem C t₀) (hmin : ∀ t : TopologicalSpace G, KMem C t → t₀ ≤ t → t ≤ t₀) :
    ∀ t : TopologicalSpace G, KMem C t → t ≤ t₀ := by
  intro t ht
  obtain ⟨m, hm, l0, l1, _⟩ := kmem_meet hC h₀ ht
  exact le_trans l1 (hmin m hm l0)

/-- A coreflection into the topological groups: a continuous homomorphism through which every continuous
homomorphism from a topological group factors uniquely. -/
def HasCoref (C : Set (Filter G)) : Prop :=
  ∃ (R : Type u) (_ : AddCommGroup R) (_ : TopologicalSpace R) (_ : IsTopologicalAddGroup R) (ε : R →+ G),
    XiCont C ε ∧ ∀ (T : Type u) [AddCommGroup T] [TopologicalSpace T] [IsTopologicalAddGroup T]
      (f : T →+ G), XiCont C f → ∃! g : T →+ R, Continuous g ∧ ε.comp g = f

theorem hasCoref_iff {C : Set (Filter G)} (hC : NullFamily C) :
    HasCoref C ↔ ∃ t₀ : TopologicalSpace G, KMem C t₀ ∧ ∀ t : TopologicalSpace G, KMem C t → t ≤ t₀ := by
  constructor
  · rintro ⟨R, iR, tR, gR, ε, hε, huniv⟩
    obtain ⟨t₀, h0, hmin⟩ := coarsest_of_coreflection hC ε hε huniv
    exact ⟨t₀, h0, fun t ht => continuous_id_iff_le.1 (hmin t ht)⟩
  · rintro ⟨t₀, h0, hmin⟩
    letI : TopologicalSpace G := t₀
    haveI : IsTopologicalAddGroup G := h0.1
    refine ⟨G, inferInstance, t₀, h0.1, AddMonoidHom.id G, ?_, ?_⟩
    · refine (xiCont_iff hC (AddMonoidHom.id G)).2 ?_
      have := (kmem_iff hC h0.1).1 h0
      simpa using this
    · intro T _ _ _ f hf
      have hc : @Continuous T G _ t₀ f :=
        univ_of_coarsest hC h0 (fun t ht => continuous_id_iff_le.2 (hmin t ht)) f hf
      refine ⟨f, ⟨hc, AddMonoidHom.id_comp f⟩, ?_⟩
      rintro g ⟨_, hg⟩
      rw [AddMonoidHom.id_comp] at hg
      exact hg

/-- Without a coreflection there is no minimal member of `𝒦`. -/
theorem no_minimal_of_no_coreflection {C : Set (Filter G)} (hC : NullFamily C) (h : ¬ HasCoref C) :
    ¬ ∃ t₀ : TopologicalSpace G, KMem C t₀ ∧ ∀ t : TopologicalSpace G, KMem C t → t₀ ≤ t → t ≤ t₀ := by
  rintro ⟨t₀, h0, hmin⟩
  exact h ((hasCoref_iff hC).2 ⟨t₀, h0, coarsest_of_minimal hC h0 hmin⟩)

/-- For the PG of the topology `β` and the ideal `J`, membership in `𝒦`. -/
theorem kmem_pair (β : TopologicalSpace G) (hβ : @IsTopologicalAddGroup G β _) (ht2 : @T2Space G β)
    {J : Set (Set G)} (hJ : AdmIdeal J) (hC : NullFamily (idealNull β J)) {σ : TopologicalSpace G}
    (hσ : @IsTopologicalAddGroup G σ _) :
    KMem (idealNull β J) σ ↔ ∀ x : G, @xi G β J (@nhds G σ x) x := by
  have key : ∀ x : G, Filter.map (fun y : G => y - x) (@nhds G σ x) = @nhds G σ 0 := by
    intro x
    letI : TopologicalSpace G := σ
    haveI : IsTopologicalAddGroup G := hσ
    have h := (Homeomorph.addRight (-x)).map_nhds_eq x
    have e : (fun y : G => y - x) = ⇑(Homeomorph.addRight (-x)) := by
      funext y
      simp [sub_eq_add_neg]
    rw [e, h]
    simp
  have shift : ∀ x : G, @xi G β J (@nhds G σ x) x ↔ @xi G β J (@nhds G σ 0) 0 := by
    intro x
    letI : TopologicalSpace G := β
    haveI : IsTopologicalAddGroup G := hβ
    haveI : T2Space G := ht2
    rw [xi_iff_sub hJ, key x]
  rw [kmem_iff hC hσ]
  constructor
  · intro h x
    exact (shift x).2 h
  · intro h
    exact h 0

/-- Theorem 5.9, with coreflections: every infinite abelian group carries the PG of a Hausdorff group topology and an
admissible ideal that has no coreflection into the topological groups. -/
theorem every_infinite_group_no_coreflection (G : Type u) [AddCommGroup G] [Infinite G] :
    ∃ (β : TopologicalSpace G) (J : Set (Set G)), @IsTopologicalAddGroup G β _ ∧ @T2Space G β ∧ AdmIdeal J ∧
      NullFamily (idealNull β J) ∧ ¬ HasCoref (idealNull β J) := by
  obtain ⟨β, J, hβ, ht2, hJ, hno⟩ := PG.NoCoreAll.every_infinite_group G
  have hC : NullFamily (idealNull β J) := by
    letI : TopologicalSpace G := β
    haveI : IsTopologicalAddGroup G := hβ
    haveI : T2Space G := ht2
    exact nullFamily_idealNull hJ
  refine ⟨β, J, hβ, ht2, hJ, hC, fun h => hno ?_⟩
  obtain ⟨t₀, h0, hmin⟩ := (hasCoref_iff hC).1 h
  refine ⟨t₀, h0.1, (kmem_pair β hβ ht2 hJ hC h0.1).1 h0, fun τ hτ hconv => ?_⟩
  exact hmin τ ((kmem_pair β hβ ht2 hJ hC hτ).2 hconv)

/-- The conclusion of `PGFourSection` in terms of coreflections. -/
theorem nocoref_generated {G : Type} [AddCommGroup G] (h : PG.Section4.NoCoref G) :
    ∃ u : Ultrafilter G, (∀ a, u ≠ pure a) ∧
      (∀ x : G, (pure x : Filter G) ∈ genFam (PG.Sel.ultraGen {u}) → x = 0) ∧
      ¬ HasCoref (genFam (PG.Sel.ultraGen {u})) := by
  obtain ⟨u, hfree, hT2, hno⟩ := h
  have hC : NullFamily (genFam (PG.Sel.ultraGen {u})) := genFam_nullFamily _
  refine ⟨u, hfree, hT2, fun hc => hno ?_⟩
  obtain ⟨t₀, h0, hmin⟩ := (hasCoref_iff hC).1 hc
  refine ⟨@nhds G t₀ 0, ⟨isNbhd_of_group h0.1, (kmem_iff hC h0.1).1 h0⟩, fun N hN hNC => ?_⟩
  obtain ⟨t, htg, htN⟩ := exists_topology hN
  have ht : KMem (genFam (PG.Sel.ultraGen {u})) t := (kmem_iff hC htg).2 (by rw [htN]; exact hNC)
  have := nhds_mono (a := (0 : G)) (hmin t ht)
  rwa [htN] at this

end CorefFour
end PG
