import Mathlib
import LeanCheck.PGFiveReflect
import LeanCheck.PGThreeBohr

/-!
# PGfive: the Bohr case (Lean check)

Setting of `PGFiveBelow`: `c : G →+ C` has dense range, `C` compact Hausdorff, `G` countably infinite, `M` a countable
subgroup of `C`, and `c g ∈ M` only for `g = 0`.  Assume that no sequence of distinct points of `G` has images which
converge in `C` (`NoSeq`).

* `noSeq_of_characters` : `NoSeq` holds when every character `G →+ ℝ/ℤ` factors through a continuous map of `C`;
* `noSeq_bohr` : in particular it holds for the closure of `G` in the product of circles over all characters;
* `exists_closed_discrete` : every infinite set contains an infinite set all of whose subsets are closed for the
  modification;
* `compact_finite`, `eventually_const`, `not_countably_generated_nhds`, `not_countably_generated_vicinity` : the
  consequences for the modification and for the vicinity filter.

The proof of `NoSeq` here uses Haar measure on the dual group and dominated convergence.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise MeasureTheory
open PG PG.BelowFive

namespace PG
namespace BohrFive

variable {G : Type} [AddCommGroup G]
variable {C : Type} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C] [CompactSpace C] [T2Space C]

/-- No sequence of distinct points of `G` has images which converge in `C`. -/
def NoSeq (c : G →+ C) : Prop :=
  ∀ x : ℕ → G, Function.Injective x → ∀ k : C, ¬ Tendsto (fun n => c (x n)) atTop (𝓝 k)

/-! ### Sequences and characters -/

/-- The dual group of the discrete group `G`. -/
def dual (G : Type) [AddCommGroup G] : AddSubgroup (G → UnitAddCircle) where
  carrier := {χ | ∀ a b, χ (a + b) = χ a + χ b}
  zero_mem' a b := by simp
  add_mem' {χ ψ} h1 h2 a b := by
    simp only [Pi.add_apply, h1 a b, h2 a b]
    abel
  neg_mem' {χ} h a b := by
    simp only [Pi.neg_apply, h a b]
    abel

theorem dual_closed : IsClosed (dual G : Set (G → UnitAddCircle)) := by
  have h : (dual G : Set (G → UnitAddCircle)) = ⋂ a : G, ⋂ b : G, {χ | χ (a + b) = χ a + χ b} := by
    ext χ
    simp only [mem_iInter, mem_setOf_eq]
    rfl
  rw [h]
  exact isClosed_iInter fun a => isClosed_iInter fun b =>
    isClosed_eq (continuous_apply _) ((continuous_apply a).add (continuous_apply b))

theorem noSeq_of_characters [Countable G] (c : G →+ C)
    (hc : ∀ χ : G →+ UnitAddCircle, ∃ φ : C → UnitAddCircle, Continuous φ ∧ ∀ g, φ (c g) = χ g) : NoSeq c := by
  intro x hx k hk
  set y : ℕ → G := fun n => x (n + 1) - x n with hy
  have hy0 : Tendsto (fun n => c (y n)) atTop (𝓝 0) := by
    have h1 := (hk.comp (tendsto_add_atTop_nat 1)).sub hk
    rw [sub_self] at h1
    refine h1.congr fun n => ?_
    simp [hy, map_sub]
  have yne : ∀ n, y n ≠ 0 := by
    intro n h
    have h1 : x (n + 1) = x n := sub_eq_zero.1 h
    exact Nat.succ_ne_self n (hx h1)
  have chi0 : ∀ χ : G →+ UnitAddCircle, Tendsto (fun n => χ (y n)) atTop (𝓝 0) := by
    intro χ
    obtain ⟨φ, hφ, h⟩ := hc χ
    have h0 : φ 0 = 0 := by
      have := h 0
      rwa [map_zero, map_zero] at this
    have h1 := (hφ.tendsto 0).comp hy0
    rw [h0] at h1
    exact h1.congr fun n => h (y n)
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  haveI : CompactSpace (dual G) := isCompact_iff_compactSpace.1 dual_closed.isCompact
  letI : MeasurableSpace (dual G) := borel _
  haveI : BorelSpace (dual G) := ⟨rfl⟩
  let μ : Measure (dual G) := Measure.addHaarMeasure ⊤
  haveI : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self⟩
  let f : G → dual G → ℂ := fun g χ => fourier 1 ((χ : G → UnitAddCircle) g)
  have fcont : ∀ g, Continuous (f g) := fun g =>
    (map_continuous (fourier 1)).comp ((continuous_apply g).comp continuous_subtype_val)
  have fadd : ∀ a b : UnitAddCircle, (fourier 1 (a + b) : ℂ) = fourier 1 a * fourier 1 b := by
    intro a b
    simp [fourier_apply, AddCircle.toCircle_add]
  have fzero : (fourier 1 (0 : UnitAddCircle) : ℂ) = 1 := by simp [fourier_apply]
  have fne : ∀ a : UnitAddCircle, a ≠ 0 → (fourier 1 a : ℂ) ≠ 1 := by
    intro a ha h
    refine ha (AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0) ?_)
    rw [AddCircle.toCircle_zero]
    refine Subtype.ext ?_
    simpa [fourier_apply] using h
  have zero : ∀ g : G, g ≠ 0 → ∫ χ, f g χ ∂μ = 0 := by
    intro g hg
    obtain ⟨d, hd⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hg
    set χ0 : G →+ UnitAddCircle := PG.Bohr.ratCircle.comp (d : G →+ AddCircle (1 : ℚ)) with hχ0
    have h0 : χ0 g ≠ 0 := by
      intro h
      exact hd (PG.Bohr.ratCircle_injective (by rw [map_zero]; exact h))
    let e : dual G := ⟨χ0, fun a b => map_add χ0 a b⟩
    have h1 : ∫ χ, f g (e + χ) ∂μ = ∫ χ, f g χ ∂μ := integral_add_left_eq_self (f g) e
    have h2 : (fun χ => f g (e + χ)) = fun χ => fourier 1 (χ0 g) * f g χ := by
      funext χ
      exact fadd _ _
    rw [h2, integral_const_mul] at h1
    have h3 : (fourier 1 (χ0 g) - 1) * ∫ χ, f g χ ∂μ = 0 := by rw [sub_mul, one_mul, h1, sub_self]
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd (sub_eq_zero.1 h) (fne _ h0)
    · exact h
  have lim : Tendsto (fun n => ∫ χ, f (y n) χ ∂μ) atTop (𝓝 (∫ _χ : dual G, (1 : ℂ) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun n => (fcont (y n)).aestronglyMeasurable) (integrable_const _) (fun n => ?_) ?_
    · refine Eventually.of_forall fun χ => ?_
      simp [f, fourier_apply]
    · refine Eventually.of_forall fun χ => ?_
      let d : G →+ UnitAddCircle := AddMonoidHom.mk' (χ : G → UnitAddCircle) χ.2
      have h1 := ((map_continuous (fourier 1 : C(UnitAddCircle, ℂ))).tendsto 0).comp (chi0 d)
      rw [fzero] at h1
      exact h1
  have h4 : (fun n => ∫ χ, f (y n) χ ∂μ) = fun _ => (0 : ℂ) := funext fun n => zero _ (yne n)
  rw [h4, integral_const] at lim
  have h5 := tendsto_nhds_unique lim tendsto_const_nhds
  simp at h5

/-- The Bohr compactification of `G`, as the closure of `G` in the product of circles over all characters. -/
theorem noSeq_bohr [Countable G] :
    ∃ (K : AddSubgroup (PG.Bohr.Circles G)) (c : G →+ K),
      IsCompact (K : Set (PG.Bohr.Circles G)) ∧ DenseRange c ∧ Function.Injective c ∧ NoSeq c := by
  set K := (PG.Bohr.iota (G := G)).range.topologicalClosure with hK
  have hmem : ∀ g : G, PG.Bohr.iota g ∈ K := fun g =>
    AddSubgroup.le_topologicalClosure _ ⟨g, rfl⟩
  let c : G →+ K := (PG.Bohr.iota (G := G)).codRestrict K hmem
  have hcl : IsClosed (K : Set (PG.Bohr.Circles G)) := AddSubgroup.isClosed_topologicalClosure _
  have hd : DenseRange c := by
    intro z
    rw [closure_subtype]
    have h1 : Subtype.val '' range c = ((PG.Bohr.iota (G := G)).range : Set (PG.Bohr.Circles G)) := by
      ext w
      constructor
      · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
        exact ⟨g, rfl⟩
      · rintro ⟨g, rfl⟩
        exact ⟨c g, ⟨g, rfl⟩, rfl⟩
    rw [h1]
    exact z.2
  haveI : CompactSpace K := isCompact_iff_compactSpace.1 hcl.isCompact
  refine ⟨K, c, hcl.isCompact, hd, ?_, ?_⟩
  · intro a b h
    exact PG.Bohr.iota_injective (congrArg Subtype.val h)
  · exact noSeq_of_characters c fun χ =>
      ⟨fun z => (z : PG.Bohr.Circles G) χ, (continuous_apply χ).comp continuous_subtype_val, fun _ => rfl⟩

/-! ### Closed discrete sets -/

variable (c : G →+ C)

/-- The point in the closure of an infinite set which is not in `G + M`. -/
theorem exists_outside (hns : NoSeq c) (hinj : Function.Injective c) (S : AddSubgroup C)
    (hS : (S : Set C).Countable) (A : Set G) (hA : A.Infinite) : ∃ k ∈ closure (c '' A), k ∉ S := by
  by_contra hcon
  push Not at hcon
  obtain ⟨N, hN, hmet, hsep⟩ := PG.ReflectFive.exists_quotient (S : Set C) hS (fun _ => ({0} : Set C))
    fun _ => isClosed_singleton
  haveI : IsClosed (N : Set C) := hN
  haveI : TopologicalSpace.MetrizableSpace (C ⧸ N) := hmet
  set q : C →+ C ⧸ N := QuotientAddGroup.mk' N with hq
  have qc : Continuous q := continuous_quotient_mk'
  have qinj : ∀ s ∈ S, ∀ t ∈ S, q s = q t → s = t := by
    intro s hs t ht h
    have h1 : (QuotientAddGroup.mk (s - t) : C ⧸ N) ∈ QuotientAddGroup.mk '' ({0} : Set C) := by
      refine ⟨0, rfl, ?_⟩
      show q 0 = q (s - t)
      rw [map_zero, map_sub, h, sub_self]
    exact sub_eq_zero.1 (hsep 0 (s - t) (S.sub_mem hs ht) h1)
  let a := hA.natEmbedding A
  have ainj : Function.Injective fun n => (a n : G) := fun _ _ h => a.injective (Subtype.ext h)
  obtain ⟨z, -, φ, hφ, hz⟩ := (isCompact_univ (X := C ⧸ N)).tendsto_subseq
    (x := fun n => q (c (a n))) fun _ => mem_univ _
  set b : ℕ → G := fun n => (a (φ n) : G) with hb
  have binj : Function.Injective b := ainj.comp hφ.injective
  have bmem : ∀ n, c (b n) ∈ closure (c '' A) := fun n => subset_closure ⟨b n, (a (φ n)).2, rfl⟩
  have hcpt : IsCompact (closure (c '' A)) := isClosed_closure.isCompact
  have hz' : z ∈ q '' closure (c '' A) := by
    refine (hcpt.image qc).isClosed.mem_of_tendsto hz (Eventually.of_forall fun n => ?_)
    exact ⟨c (b n), bmem n, rfl⟩
  obtain ⟨k, hk, hkz⟩ := hz'
  refine hns b binj k ?_
  haveI : CompactSpace (closure (c '' A)) := isCompact_iff_compactSpace.1 hcpt
  let r : closure (c '' A) → C ⧸ N := fun w => q w
  have rinj : Function.Injective r := fun u v h =>
    Subtype.ext (qinj _ (hcon _ u.2) _ (hcon _ v.2) h)
  have remb : IsClosedEmbedding r := (qc.comp continuous_subtype_val).isClosedEmbedding rinj
  have h1 : Tendsto (fun n => (⟨c (b n), bmem n⟩ : closure (c '' A))) atTop (𝓝 ⟨k, hk⟩) := by
    rw [remb.isInducing.tendsto_nhds_iff]
    show Tendsto (fun n => q (c (b n))) atTop (𝓝 (q k))
    rw [hkz]
    exact hz
  exact (continuous_subtype_val.tendsto _).comp h1

theorem open_compl_of_closure [Countable G] (M : AddSubgroup C) (hG : ∀ g : G, c g ∈ M → g = 0) (B : Set G)
    (h : ∀ s ∈ closure (c '' B), ∀ x : G, ∀ m ∈ M, s = c x + m → ∃ b ∈ B, c b = s) :
    IsOpenMod (Cm c M) Bᶜ := by
  intro x hx F _ hF
  refine Filter.mem_iff_ultrafilter.2 fun r hr => ?_
  by_contra hnot
  have hB : B ∈ r := by
    have := Ultrafilter.compl_mem_iff_notMem.2 hnot
    rwa [compl_compl] at this
  have h1 : lam c (r.map fun y => y - x) ∈ M :=
    hF.2 _ (by rw [Ultrafilter.coe_map]; exact Filter.map_mono hr)
  have h2 : lam c (r.map fun y => y - x) = lam c r - c x := by
    refine lam_eq c ?_
    rw [Ultrafilter.coe_map, tendsto_map'_iff]
    have he : (c ∘ fun y => y - x) = fun y => c y - c x := by
      funext y
      simp
    rw [he]
    exact (tendsto_lam c r).sub_const (c x)
  rw [h2] at h1
  have h3 : lam c r ∈ closure (c '' B) :=
    mem_closure_of_tendsto (tendsto_lam c r) (Filter.mem_of_superset hB fun y hy => ⟨y, hy, rfl⟩)
  obtain ⟨b, hb, hbs⟩ := h _ h3 x _ h1 (add_sub_cancel _ _).symm
  have h4 : c (b - x) ∈ M := by
    rw [map_sub, hbs]
    exact h1
  exact hx (sub_eq_zero.1 (hG _ h4) ▸ hb)

/-- Every infinite set contains an infinite set all of whose subsets are closed for the modification. -/
theorem exists_closed_discrete [Countable G] (hns : NoSeq c) (M : AddSubgroup C) (hMc : (M : Set C).Countable)
    (hG : ∀ g : G, c g ∈ M → g = 0) (A : Set G) (hA : A.Infinite) :
    ∃ E ⊆ A, E.Infinite ∧ ∀ B ⊆ E, IsOpenMod (Cm c M) Bᶜ := by
  have hinj : Function.Injective c := by
    refine (injective_iff_map_eq_zero c).2 fun g hg => hG g ?_
    rw [hg]
    exact M.zero_mem
  set S : AddSubgroup C := c.range ⊔ M with hSdef
  have hS : (S : Set C).Countable := by
    have h1 : (S : Set C) = (c.range : Set C) + (M : Set C) := AddSubgroup.add_normal _ _
    rw [h1]
    exact (countable_range c).image2 hMc _
  have cS : ∀ g, c g ∈ S := fun g => AddSubgroup.mem_sup_left ⟨g, rfl⟩
  obtain ⟨k, hk, hkS⟩ := exists_outside c hns hinj S hS A hA
  let F : ℕ → Set C := fun n => Nat.casesOn n {0} fun _ => {k}
  have hF : ∀ n, IsClosed (F n) := by
    rintro (_ | n) <;> exact isClosed_singleton
  obtain ⟨N, hN, hmet, hsep⟩ := PG.ReflectFive.exists_quotient (S : Set C) hS F hF
  haveI : IsClosed (N : Set C) := hN
  haveI : TopologicalSpace.MetrizableSpace (C ⧸ N) := hmet
  set q : C →+ C ⧸ N := QuotientAddGroup.mk' N with hq
  have qc : Continuous q := continuous_quotient_mk'
  have qinj : ∀ s ∈ S, ∀ t ∈ S, q s = q t → s = t := by
    intro s hs t ht h
    have h1 : (QuotientAddGroup.mk (s - t) : C ⧸ N) ∈ QuotientAddGroup.mk '' F 0 := by
      refine ⟨0, rfl, ?_⟩
      show q 0 = q (s - t)
      rw [map_zero, map_sub, h, sub_self]
    exact sub_eq_zero.1 (hsep 0 (s - t) (S.sub_mem hs ht) h1)
  have qk : ∀ s ∈ S, q s ≠ q k := by
    intro s hs h
    have h1 : (QuotientAddGroup.mk s : C ⧸ N) ∈ QuotientAddGroup.mk '' F 1 := ⟨k, rfl, h.symm⟩
    have h2 : s = k := hsep 1 s hs h1
    exact hkS (h2 ▸ hs)
  have h1 : q k ∈ closure ((fun a => q (c a)) '' A) := by
    have := image_closure_subset_closure_image qc (mem_image_of_mem q hk)
    rwa [image_image] at this
  obtain ⟨z, hz, hzk⟩ := mem_closure_iff_seq_limit.1 h1
  choose b hbA hbz using hz
  have hlim : Tendsto (fun n => q (c (b n))) atTop (𝓝 (q k)) := hzk.congr fun n => (hbz n).symm
  have Einf : (range b).Infinite := by
    intro hfin
    have h2 : IsClosed ((fun a => q (c a)) '' range b) := (hfin.image _).isClosed
    obtain ⟨a, -, ha⟩ := h2.mem_of_tendsto hlim
      (Eventually.of_forall fun n => ⟨b n, ⟨n, rfl⟩, rfl⟩)
    exact qk _ (cS a) ha
  refine ⟨range b, fun _ ⟨n, hn⟩ => hn ▸ hbA n, Einf, fun B hB => ?_⟩
  refine open_compl_of_closure c M hG B fun s hs x m hm hsx => ?_
  have sS : s ∈ S := hsx ▸ S.add_mem (cS x) (AddSubgroup.mem_sup_right hm)
  have h3 : q s ∈ closure ((fun a => q (c a)) '' B) := by
    have := image_closure_subset_closure_image qc (mem_image_of_mem q hs)
    rwa [image_image] at this
  obtain ⟨U, V, hU, hV, hsU, hkV, hUV⟩ := t2_separation (qk s sS)
  have h4 : {n | q (c (b n)) ∈ U}.Finite := by
    have h5 : ∀ᶠ n in atTop, q (c (b n)) ∈ V := hlim.eventually (hV.mem_nhds hkV)
    obtain ⟨n0, hn0⟩ := eventually_atTop.1 h5
    refine (finite_Iio n0).subset fun n hn => ?_
    by_contra hlt
    exact hUV.le_bot ⟨hn, hn0 n (not_lt.1 hlt)⟩
  set T : Set (C ⧸ N) := (fun a => q (c a)) '' B ∩ U with hT
  have Tfin : T.Finite := by
    refine (h4.image fun n => q (c (b n))).subset ?_
    rintro w ⟨⟨a, ha, rfl⟩, hw⟩
    obtain ⟨n, hn⟩ := hB ha
    exact ⟨n, by simpa [hn] using hw, by simp only [hn]⟩
  have h6 : q s ∈ closure T := by
    refine mem_closure_iff.2 fun W hW hsW => ?_
    obtain ⟨w, ⟨hwW, hwU⟩, hwB⟩ := mem_closure_iff.1 h3 (W ∩ U) (hW.inter hU) ⟨hsW, hsU⟩
    exact ⟨w, hwW, hwB, hwU⟩
  rw [Tfin.isClosed.closure_eq] at h6
  obtain ⟨⟨a, ha, haq⟩, -⟩ := h6
  exact ⟨a, ha, qinj _ (cS a) s sS haq⟩

/-! ### Consequences -/

/-- The topological modification. -/
@[instance_reducible] def tau (M : AddSubgroup C) : TopologicalSpace G where
  IsOpen O := IsOpenMod (Cm c M) O
  isOpen_univ := fun _ _ _ _ _ => univ_mem
  isOpen_inter := fun _ _ hs ht x hx F hne hF => inter_mem (hs x hx.1 F hne hF) (ht x hx.2 F hne hF)
  isOpen_sUnion := fun _ h x hx F hne hF => by
    obtain ⟨t, ht, hxt⟩ := hx
    exact Filter.mem_of_superset (h t ht x hxt F hne hF) (subset_sUnion_of_mem ht)

theorem compact_finite [Countable G] (hns : NoSeq c) (M : AddSubgroup C) (hMc : (M : Set C).Countable)
    (hG : ∀ g : G, c g ∈ M → g = 0) (K : Set G) (hK : @IsCompact G (tau c M) K) : K.Finite := by
  letI : TopologicalSpace G := tau c M
  by_contra hinf
  obtain ⟨E, hEK, hE, hcl⟩ := exists_closed_discrete c hns M hMc hG K hinf
  have closed : ∀ B ⊆ E, IsClosed B := fun B hB => ⟨hcl B hB⟩
  have Ecpt : IsCompact E := hK.of_isClosed_subset (closed E Subset.rfl) hEK
  obtain ⟨t, ht⟩ := Ecpt.elim_finite_subcover (fun e : E => (E \ {(e : G)})ᶜ)
    (fun e => (closed _ diff_subset).isOpen_compl)
    (fun e he => mem_iUnion.2 ⟨⟨e, he⟩, fun h => h.2 rfl⟩)
  refine hE ((t.finite_toSet.image Subtype.val).subset fun e he => ?_)
  obtain ⟨i, hi⟩ := mem_iUnion.1 (ht he)
  obtain ⟨hit, hei⟩ := mem_iUnion.1 hi
  have h1 : e = (i : G) := by
    by_contra hne
    exact hei ⟨he, hne⟩
  exact ⟨i, hit, h1.symm⟩

theorem singleton_closed [Countable G] (M : AddSubgroup C) (hG : ∀ g : G, c g ∈ M → g = 0) (g : G) :
    IsOpenMod (Cm c M) {g}ᶜ := by
  refine open_compl_of_closure c M hG {g} fun s hs _ _ _ _ => ⟨g, rfl, ?_⟩
  rw [image_singleton, closure_singleton] at hs
  exact (mem_singleton_iff.1 hs).symm

theorem eventually_const [Countable G] (hns : NoSeq c) (M : AddSubgroup C) (hMc : (M : Set C).Countable)
    (hG : ∀ g : G, c g ∈ M → g = 0) (x : ℕ → G) (l : G) (hx : Tendsto x atTop (@nhds G (tau c M) l)) :
    ∀ᶠ n in atTop, x n = l := by
  letI : TopologicalSpace G := tau c M
  haveI : T1Space G := ⟨fun g => ⟨singleton_closed c M hG g⟩⟩
  have hfin : (insert l (range x)).Finite := compact_finite c hns M hMc hG _ hx.isCompact_insert_range
  have h1 : (range x \ {l}).Finite := (hfin.subset (subset_insert _ _)).subset diff_subset
  have h2 : (range x \ {l})ᶜ ∈ 𝓝 l := h1.isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  filter_upwards [hx.eventually h2] with n hn
  by_contra hne
  exact hn ⟨⟨n, rfl⟩, hne⟩

/-- An ultrafilter which converges to `0` in `C` and contains the complement of every point. -/
theorem exists_free_null [Infinite G] (hd : DenseRange c) (hinj : Function.Injective c) :
    ∃ r : Ultrafilter G, lam c r = 0 ∧ ∀ g : G, ({g}ᶜ : Set G) ∈ r := by
  haveI : Infinite C := Infinite.of_injective c hinj
  have hne : (𝓝[≠] (0 : C)).NeBot := by
    refine neBot_iff.2 fun h => ?_
    have h1 : IsOpen ({0} : Set C) := (isOpen_singleton_iff_punctured_nhds _).2 h
    have h2 : DiscreteTopology C := discreteTopology_of_isOpen_singleton_zero h1
    exact not_finite_iff_infinite.2 ‹Infinite C› finite_of_compact_of_discrete
  have hne2 : (comap c (𝓝[≠] (0 : C))).NeBot := by
    refine comap_neBot fun t ht => ?_
    obtain ⟨U, hU, h0U, hUt⟩ := mem_nhdsWithin.1 ht
    obtain ⟨w, ⟨hwU, hw0⟩⟩ : (U ∩ {0}ᶜ).Nonempty := by
      have : (U ∩ {0}ᶜ) ∈ 𝓝[≠] (0 : C) :=
        inter_mem (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds h0U)) self_mem_nhdsWithin
      exact Filter.nonempty_of_mem this
    obtain ⟨y, hy, a, ha⟩ := mem_closure_iff.1 (hd w) (U ∩ {0}ᶜ) (hU.inter isOpen_compl_singleton) ⟨hwU, hw0⟩
    exact ⟨a, hUt (ha ▸ hy)⟩
  haveI := hne2
  set r : Ultrafilter G := Ultrafilter.of (comap c (𝓝[≠] (0 : C))) with hr
  have hle : (r : Filter G) ≤ comap c (𝓝[≠] (0 : C)) := Ultrafilter.of_le _
  have hlim : lam c r = 0 :=
    lam_eq c ((tendsto_comap.mono_left hle).mono_right nhdsWithin_le_nhds)
  refine ⟨r, hlim, fun g => ?_⟩
  by_cases hg : g = 0
  · have h1 : c ⁻¹' ({0}ᶜ : Set C) ∈ r := hle (preimage_mem_comap self_mem_nhdsWithin)
    refine Filter.mem_of_superset h1 fun a ha h => ha ?_
    rw [mem_singleton_iff] at h
    rw [mem_singleton_iff, h, hg, map_zero]
  · have h0 : c g ≠ 0 := fun h => hg (hinj (by rw [h, map_zero]))
    obtain ⟨U, V, hU, hV, h0U, hgV, hUV⟩ := t2_separation (Ne.symm h0)
    have h1 : c ⁻¹' U ∈ r := by
      have := tendsto_lam c r
      rw [hlim] at this
      exact this (hU.mem_nhds h0U)
    refine Filter.mem_of_superset h1 fun a ha h => ?_
    rw [mem_singleton_iff] at h
    rw [mem_preimage, h] at ha
    exact hUV.le_bot ⟨ha, hgV⟩

theorem notMem_of_finite {r : Ultrafilter G} (h : ∀ g : G, ({g}ᶜ : Set G) ∈ r) {T : Set G} (hT : T.Finite) :
    Tᶜ ∈ r := by
  have h1 : (⋂ g ∈ T, ({g}ᶜ : Set G)) ∈ (r : Filter G) := (biInter_mem hT).2 fun g _ => h g
  refine Filter.mem_of_superset h1 fun a ha haT => ?_
  exact mem_iInter₂.1 ha a haT rfl

theorem not_countably_generated_nhds [Countable G] [Infinite G] (hd : DenseRange c) (hns : NoSeq c)
    (M : AddSubgroup C) (hMc : (M : Set C).Countable) (hG : ∀ g : G, c g ∈ M → g = 0) :
    ¬ (@nhds G (tau c M) 0).IsCountablyGenerated := by
  letI : TopologicalSpace G := tau c M
  intro hcg
  have hinj : Function.Injective c := by
    refine (injective_iff_map_eq_zero c).2 fun g hg => hG g ?_
    rw [hg]
    exact M.zero_mem
  obtain ⟨r, hr0, hr⟩ := exists_free_null c hd hinj
  have hne : (𝓝[≠] (0 : G)).NeBot := by
    refine neBot_iff.2 fun h => ?_
    have h1 : IsOpen ({0} : Set G) := (isOpen_singleton_iff_punctured_nhds _).2 h
    have h2 : conv (Cm c M) (r : Filter G) 0 := by
      refine (conv_zero _ _).2 ⟨r.neBot, fun s hs => ?_⟩
      rw [Ultrafilter.coe_le_coe.1 hs, hr0]
      exact M.zero_mem
    have h3 : ({0} : Set G) ∈ (r : Filter G) := h1 0 rfl _ r.neBot h2
    exact (Ultrafilter.compl_mem_iff_notMem.1 (hr 0)) h3
  have hcg' : (𝓝[≠] (0 : G)).IsCountablyGenerated := by
    unfold nhdsWithin
    infer_instance
  obtain ⟨x, hx⟩ := exists_seq_tendsto (𝓝[≠] (0 : G))
  have h4 := eventually_const c hns M hMc hG x 0 (hx.mono_right nhdsWithin_le_nhds)
  have h5 : ∀ᶠ n in atTop, x n ∈ ({0}ᶜ : Set G) := hx.eventually self_mem_nhdsWithin
  obtain ⟨n, h6, h7⟩ := (h4.and h5).exists
  exact h7 h6

theorem not_countably_generated_vicinity [Countable G] [Infinite G] (hd : DenseRange c) (hns : NoSeq c)
    (M : AddSubgroup C) (hMc : (M : Set C).Countable) (hG : ∀ g : G, c g ∈ M → g = 0) :
    ¬ (sSup (Cm c M)).IsCountablyGenerated := by
  intro hcg
  have hinj : Function.Injective c := by
    refine (injective_iff_map_eq_zero c).2 fun g hg => hG g ?_
    rw [hg]
    exact M.zero_mem
  obtain ⟨r, hr0, hr⟩ := exists_free_null c hd hinj
  have rCm : (r : Filter G) ∈ Cm c M := ⟨r.neBot, fun s hs => by
    rw [Ultrafilter.coe_le_coe.1 hs, hr0]
    exact M.zero_mem⟩
  have inf : ∀ S ∈ sSup (Cm c M), S.Infinite := by
    intro S hS hfin
    have h1 : S ∈ (r : Filter G) := (le_sSup rCm) hS
    exact (Ultrafilter.compl_mem_iff_notMem.1 (notMem_of_finite hr hfin)) h1
  obtain ⟨B, hB⟩ := (sSup (Cm c M)).exists_antitone_basis
  obtain ⟨g, hg⟩ := exists_surjective_nat G
  have pick : ∀ n, ∃ e ∈ B n, e ∉ insert (0 : G) (g '' Iic n) := by
    intro n
    have h1 : (B n).Infinite := inf _ (hB.toHasBasis.mem_of_mem trivial)
    exact (h1.diff (((finite_Iic n).image g).insert 0)).nonempty
  choose e heB he using pick
  have Ainf : (range e).Infinite := by
    intro hfin
    have h1 : ∀ a ∈ range e, ∃ i, g i = a := fun a _ => hg a
    choose! i hi using h1
    obtain ⟨n, hn⟩ := (hfin.image i).bddAbove
    refine he n (mem_insert_of_mem _ ⟨i (e n), ?_, hi _ ⟨n, rfl⟩⟩)
    exact hn ⟨e n, ⟨n, rfl⟩, rfl⟩
  obtain ⟨E, hEA, hE, hcl⟩ := exists_closed_discrete c hns M hMc hG _ Ainf
  have h0E : (0 : G) ∈ Eᶜ := by
    intro h
    obtain ⟨n, hn⟩ := hEA h
    exact he n (hn ▸ mem_insert _ _)
  have hV : Eᶜ ∈ sSup (Cm c M) :=
    mem_sSup.2 fun F hF => hcl E Subset.rfl 0 h0E F hF.1 ((conv_zero _ _).2 hF)
  obtain ⟨n, -, hn⟩ := hB.toHasBasis.mem_iff.1 hV
  refine hE (((finite_Iio n).image e).subset fun a ha => ?_)
  obtain ⟨m, rfl⟩ := hEA ha
  refine ⟨m, ?_, rfl⟩
  by_contra hlt
  exact hn (hB.antitone (not_lt.1 hlt) (heB m)) ha

end BohrFive
end PG
