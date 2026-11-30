import Mathlib
import LeanCheck.PGFiveStrict

/-!
# PGfive: metrizable quotients that keep countably many tests, and the first countable case (Lean check)

Setting of `PGFiveBelow`: `C` any compact Hausdorff abelian group, `G` countable, `M` a countably infinite
subgroup of `C` with `c g ∈ M` only for `g = 0`.

* `exists_quotient` : given countably many points and closed sets, there is a metrizable quotient `C ⧸ N` in which
  none of the points enters the image of a closed set that did not contain it;
* `second_strict_firstCountable` : if the topological modification has a countable base at `0`, some vicinity set
  of `0` contains no set which contains `0` and is open for the modification.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise
open PG PG.BelowFive

namespace PG
namespace ReflectFive

variable {C : Type} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C] [CompactSpace C] [T2Space C]

theorem exists_quotient (S : Set C) (hS : S.Countable) (F : ℕ → Set C) (hF : ∀ n, IsClosed (F n)) :
    ∃ N : AddSubgroup C, IsClosed (N : Set C) ∧ TopologicalSpace.MetrizableSpace (C ⧸ N) ∧
      ∀ n, ∀ s ∈ S, (QuotientAddGroup.mk s : C ⧸ N) ∈ QuotientAddGroup.mk '' F n → s ∈ F n := by
  classical
  let J := {p : C × ℕ // p.1 ∈ S ∧ p.1 ∉ F p.2}
  haveI : Countable J := by
    have h1 : (S ×ˢ (univ : Set ℕ)).Countable := hS.prod countable_univ
    haveI := h1.to_subtype
    refine Function.Injective.countable (f := fun j : J => (⟨j.1, j.2.1, trivial⟩ : ↥(S ×ˢ (univ : Set ℕ))))
      fun a b h => Subtype.ext (congrArg (fun z : ↥(S ×ˢ (univ : Set ℕ)) => z.1) h)
  have sep : ∀ j : J, ∃ f : _root_.ContinuousMap C ℝ, f j.1.1 = 1 ∧ ∀ x ∈ F j.1.2, f x = 0 := by
    intro j
    obtain ⟨f, h0, h1, _⟩ := exists_continuous_zero_one_of_isClosed (hF j.1.2) (isClosed_singleton (x := j.1.1))
      (Set.disjoint_singleton_right.2 j.2.2)
    exact ⟨f, h1 rfl, fun x hx => h0 hx⟩
  choose f hf1 hf0 using sep
  let tr : J → C → _root_.ContinuousMap C ℝ := fun j x =>
    (f j).comp ⟨fun z => x + z, continuous_const_add x⟩
  have trc : ∀ j, Continuous (tr j) := fun j => by
    refine _root_.ContinuousMap.continuous_of_continuous_uncurry (tr j) ?_
    exact (f j).continuous.comp (continuous_fst.add continuous_snd)
  let Φ : C → (J → _root_.ContinuousMap C ℝ) := fun x j => tr j x
  have Φc : Continuous Φ := continuous_pi trc
  let N : AddSubgroup C :=
    { carrier := {x | ∀ (j : J) (z : C), f j (x + z) = f j z}
      zero_mem' := fun j z => by rw [zero_add]
      add_mem' := by
        intro a b ha hb j z
        rw [add_assoc, ha j, hb j]
      neg_mem' := by
        intro a ha j z
        have := ha j (-a + z)
        rwa [add_neg_cancel_left, eq_comm] at this }
  have same : ∀ x y : C, Φ x = Φ y ↔ -x + y ∈ N := by
    intro x y
    constructor
    · intro h j z
      have h1 := _root_.ContinuousMap.congr_fun (congrFun h j) (-x + z)
      change f j (x + (-x + z)) = f j (y + (-x + z)) at h1
      rw [add_neg_cancel_left] at h1
      rw [show -x + y + z = y + (-x + z) by abel]
      exact h1.symm
    · intro h
      funext j
      refine _root_.ContinuousMap.ext fun z => ?_
      change f j (x + z) = f j (y + z)
      have h1 := h j (x + z)
      rw [show -x + y + (x + z) = y + z by abel] at h1
      exact h1.symm
  have hN : IsClosed (N : Set C) := by
    have h1 : (N : Set C) = Φ ⁻¹' {Φ 0} := by
      ext x
      rw [mem_preimage, mem_singleton_iff, eq_comm, same, neg_zero, zero_add]
      rfl
    rw [h1]
    exact isClosed_singleton.preimage Φc
  haveI : IsClosed (N : Set C) := hN
  refine ⟨N, hN, ?_, fun n s hs ⟨x, hx, hxs⟩ => ?_⟩
  · have lift : ∀ x y : C, (QuotientAddGroup.leftRel N) x y → Φ x = Φ y := fun x y h =>
      (same x y).2 (QuotientAddGroup.leftRel_apply.1 h)
    let Ψ : C ⧸ N → (J → _root_.ContinuousMap C ℝ) := Quotient.lift Φ lift
    have Ψc : Continuous Ψ := Φc.quotient_lift lift
    have Ψi : Function.Injective Ψ := by
      intro a b h
      induction a using Quotient.inductionOn' with
      | _ x =>
        induction b using Quotient.inductionOn' with
        | _ y => exact QuotientAddGroup.eq.2 ((same x y).1 h)
    exact (Ψc.isClosedEmbedding Ψi).isEmbedding.metrizableSpace
  · by_contra hsF
    set j : J := ⟨(s, n), hs, hsF⟩ with hj
    have h1 : -x + s ∈ N := QuotientAddGroup.eq.1 hxs
    have h2 := h1 j x
    rw [show -x + s + x = s by abel] at h2
    have h3 : f j s = 1 := hf1 j
    have h4 : f j x = 0 := hf0 j x hx
    rw [h3, h4] at h2
    exact one_ne_zero h2

variable {G : Type} [AddCommGroup G] (c : G →+ C)

theorem second_strict_firstCountable [Countable G] (hd : DenseRange c) (M : AddSubgroup C)
    (hMc : (M : Set C).Countable) (hMi : (M : Set C).Infinite) (hG : ∀ g : G, c g ∈ M → g = 0)
    (U : ℕ → Set G) (hU : ∀ n, IsOpenMod (Cm c M) (U n) ∧ (0 : G) ∈ U n)
    (hbase : ∀ O : Set G, IsOpenMod (Cm c M) O → (0 : G) ∈ O → ∃ n, U n ⊆ O) :
    ∃ A ∈ sSup (Cm c M), ∀ O ⊆ A, (0 : G) ∈ O → ¬ IsOpenMod (Cm c M) O := by
  classical
  set S : Set C := Set.image2 (· + ·) (range c) (M : Set C) with hSdef
  have hS : S.Countable := (countable_range c).image2 hMc _
  let F : ℕ → Set C := fun n => Nat.casesOn n {0} fun k => closure (c '' (U k)ᶜ)
  have hF : ∀ n, IsClosed (F n) := by
    rintro (_ | k)
    · exact isClosed_singleton
    · exact isClosed_closure
  obtain ⟨N, hN, hmet, hsep⟩ := exists_quotient S hS F hF
  haveI : IsClosed (N : Set C) := hN
  haveI : TopologicalSpace.MetrizableSpace (C ⧸ N) := hmet
  set q : C →+ C ⧸ N := QuotientAddGroup.mk' N with hq
  have qc : Continuous q := continuous_quotient_mk'
  set c' : G →+ C ⧸ N := q.comp c with hc'
  set M' : AddSubgroup (C ⧸ N) := M.map q with hM'
  have hd' : DenseRange c' := (QuotientAddGroup.mk_surjective.denseRange).comp hd qc
  have zero : ∀ s ∈ S, q s = 0 → s = 0 := by
    intro s hs h
    have h1 : (QuotientAddGroup.mk s : C ⧸ N) ∈ QuotientAddGroup.mk '' F 0 := ⟨0, rfl, h.symm⟩
    exact hsep 0 s hs h1
  have MS : ∀ m ∈ M, m ∈ S := fun m hm => ⟨0, ⟨0, map_zero c⟩, m, hm, zero_add m⟩
  have hMc' : (M' : Set (C ⧸ N)).Countable := hMc.image q
  have hMi' : (M' : Set (C ⧸ N)).Infinite := by
    refine hMi.image fun a ha b hb h => ?_
    have h1 : a - b = 0 := zero _ (MS _ (M.sub_mem ha hb)) (by rw [map_sub, h, sub_self])
    exact sub_eq_zero.1 h1
  have hG' : ∀ g : G, c' g ∈ M' → g = 0 := by
    rintro g ⟨m, hm, h⟩
    have h1 : c g - m = 0 := by
      refine zero _ ⟨c g, ⟨g, rfl⟩, -m, M.neg_mem hm, (sub_eq_add_neg _ _).symm⟩ ?_
      rw [map_sub, h]
      exact sub_self _
    exact hG g (by rw [sub_eq_zero.1 h1]; exact hm)
  have lam' : ∀ r : Ultrafilter G, lam c' r = q (lam c r) := fun r =>
    lam_eq c' ((qc.tendsto _).comp (tendsto_lam c r))
  have sub : Cm c M ⊆ Cm c' M' := fun G0 h0 => ⟨h0.1, fun r hr => by
    rw [lam']
    exact ⟨_, h0.2 r hr, rfl⟩⟩
  have Uopen : ∀ k, IsOpenMod (Cm c' M') (U k) := by
    intro k x hx G0 hne hconv
    refine Filter.mem_iff_ultrafilter.2 fun r hr => ?_
    by_contra hnot
    have hcompl : (U k)ᶜ ∈ r := Ultrafilter.compl_mem_iff_notMem.2 hnot
    have h1 : lam c' (r.map fun y => y - x) ∈ M' :=
      hconv.2 _ (by rw [Ultrafilter.coe_map]; exact Filter.map_mono hr)
    have h2 : lam c' (r.map fun y => y - x) = q (lam c r - c x) := by
      rw [lam']
      congr 1
      refine lam_eq c ?_
      rw [Ultrafilter.coe_map, tendsto_map'_iff]
      have he : (c ∘ fun y => y - x) = fun y => c y - c x := by
        funext y
        simp
      rw [he]
      exact (tendsto_lam c r).sub_const (c x)
    rw [h2] at h1
    obtain ⟨m, hm, hqm⟩ := h1
    have hlam : lam c r ∈ closure (c '' (U k)ᶜ) :=
      mem_closure_of_tendsto (tendsto_lam c r) (Filter.mem_of_superset hcompl fun y hy => ⟨y, hy, rfl⟩)
    have hs : c x + m ∈ S := ⟨c x, ⟨x, rfl⟩, m, hm, rfl⟩
    have h3 : (QuotientAddGroup.mk (c x + m) : C ⧸ N) ∈ QuotientAddGroup.mk '' F (k + 1) := by
      refine ⟨lam c r, hlam, ?_⟩
      show q (lam c r) = q (c x + m)
      rw [map_add, hqm, map_sub, add_sub_cancel]
    have h4 : c x + m ∈ closure (c '' (U k)ᶜ) := hsep (k + 1) _ hs h3
    -- an ultrafilter on the complement which converges to `x`
    have hnb : (comap c (𝓝 (c x + m)) ⊓ 𝓟 (U k)ᶜ).NeBot := by
      refine inf_principal_neBot_iff.2 fun V hV => ?_
      obtain ⟨W, hW, hWV⟩ := mem_comap.1 hV
      obtain ⟨z, hzW, y, hy, hyz⟩ := mem_closure_iff_nhds.1 h4 W hW
      exact ⟨y, hWV (show c y ∈ W by rw [hyz]; exact hzW), hy⟩
    haveI := hnb
    set r' : Ultrafilter G := Ultrafilter.of (comap c (𝓝 (c x + m)) ⊓ 𝓟 (U k)ᶜ) with hr'
    have hr'1 : lam c r' = c x + m :=
      lam_eq c (tendsto_comap.mono_left (le_trans (Ultrafilter.of_le _) inf_le_left))
    have hr'2 : (U k)ᶜ ∈ r' := Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
    have hconv' : conv (Cm c M) (r' : Filter G) x := by
      refine ⟨r'.neBot.map _, fun s0 hs0 => ?_⟩
      have hs0' : s0 = r'.map (fun y => y - x) := Ultrafilter.coe_le_coe.1 (by rwa [Ultrafilter.coe_map])
      have h5 : lam c s0 = m := by
        refine lam_eq c ?_
        rw [hs0', Ultrafilter.coe_map, tendsto_map'_iff]
        have he : (c ∘ fun y => y - x) = fun y => c y - c x := by
          funext y
          simp
        rw [he]
        have h6 := (tendsto_lam c r').sub_const (c x)
        rwa [hr'1, add_sub_cancel_left] at h6
      rw [h5]
      exact hm
    have h7 : U k ∈ (r' : Filter G) := (hU k).1 x hx _ r'.neBot hconv'
    exact (Ultrafilter.compl_mem_iff_notMem.1 hr'2) h7
  obtain ⟨A, hA, hesc⟩ := PG.StrictFive.second_strict c' hd' M' hMc' hMi' hG'
  refine ⟨A, sSup_le_sSup sub hA, fun O hOA h0 hopen => ?_⟩
  obtain ⟨k, hk⟩ := hbase O hopen h0
  exact hesc (U k) (hk.trans hOA) (hU k).2 (Uopen k)

end ReflectFive
end PG
