import Mathlib
import LeanCheck.PGFiveBelow

/-!
# PGfive: the three filters when the closure of `M` is not open, without metrizability (Lean check)

Setting of `PGFiveBelow`: `C` any compact Hausdorff abelian group, `G` countable, `M` a countably infinite
subgroup of `C` with `c g ∈ M` only for `g = 0`, and `H` the closure of `M`.

* `second_strict_nonopen` : if `H` is not open in `C`, some vicinity set of `0` contains no set which contains `0`
  and is open for the modification;
* `first_strict_kernel` : if `c x ∈ H` for some `x ≠ 0`, some open set of the modification which contains `0` is
  no neighbourhood of `0` for the topology induced from `C ⧸ H`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise MeasureTheory
open PG PG.BelowFive

namespace PG
namespace NonMetricFive

variable {G : Type} [AddCommGroup G]
variable {C : Type} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C] [CompactSpace C] [T2Space C]
variable (c : G →+ C)

theorem second_strict_nonopen [Countable G] (hd : DenseRange c) (M : AddSubgroup C) (hMc : (M : Set C).Countable)
    (hMi : (M : Set C).Infinite) (hG : ∀ g : G, c g ∈ M → g = 0)
    (hH : ¬ IsOpen (M.topologicalClosure : Set C)) :
    ∃ A ∈ sSup (Cm c M), ∀ O ⊆ A, (0 : G) ∈ O → ¬ IsOpenMod (Cm c M) O := by
  classical
  set H : AddSubgroup C := M.topologicalClosure with hHdef
  have hHc : IsClosed (H : Set C) := M.isClosed_topologicalClosure
  haveI : CompactSpace H := isCompact_iff_compactSpace.1 hHc.isCompact
  have hHinf : Infinite H := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    have h1 : (H : Set C).Finite := Set.finite_coe_iff.1 (inferInstanceAs (Finite H))
    exact hMi (h1.subset M.le_topologicalClosure)
  -- every neighbourhood of `0` in `C` leaves `H`, so contains points of `G` outside `H`
  have leave : ∀ U ∈ 𝓝 (0 : C), ∃ g : G, c g ∉ H ∧ c g ∈ U := by
    intro U hU
    obtain ⟨V, hVU, hVo, h0V⟩ := mem_nhds_iff.1 hU
    have hne : (V ∩ (H : Set C)ᶜ).Nonempty := by
      by_contra h
      apply hH
      refine AddSubgroup.isOpen_of_mem_nhds H (g := 0) (Filter.mem_of_superset (hVo.mem_nhds h0V) fun x hx => ?_)
      by_contra hxH
      exact h ⟨x, hx, hxH⟩
    obtain ⟨y, hy1, hy2⟩ := hne
    obtain ⟨z, hz, g, hg⟩ := mem_closure_iff.1 (hd y) (V ∩ (H : Set C)ᶜ) (hVo.inter hHc.isOpen_compl) ⟨hy1, hy2⟩
    exact ⟨g, hg ▸ hz.2, hg ▸ hVU hz.1⟩
  have hne : Nonempty {g : G // c g ∉ H} := by
    obtain ⟨g, hg, _⟩ := leave univ Filter.univ_mem
    exact ⟨⟨g, hg⟩⟩
  obtain ⟨gs, hgs⟩ := exists_surjective_nat {g : G // c g ∉ H}
  letI : MeasurableSpace H := borel H
  haveI : BorelSpace H := ⟨rfl⟩
  let μ : Measure H := Measure.addHaarMeasure ⊤
  have hμ1 : μ univ = 1 := by
    have := Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts H))
    simpa using this
  haveI : (𝓝[≠] (0 : H)).NeBot := by
    refine (neBot_iff.2 fun h => ?_)
    have h1 : IsOpen ({0} : Set H) := by
      rw [isOpen_singleton_iff_punctured_nhds]
      exact h
    haveI : DiscreteTopology H := discreteTopology_of_isOpen_singleton_zero h1
    haveI : Finite H := finite_of_compact_of_discrete
    haveI := hHinf
    exact not_finite H
  have hμ0 : μ {(0 : H)} = 0 := measure_singleton 0
  have small : ∀ i : ℕ, ∃ W0 ∈ 𝓝 (0 : C), μ {h : H | (h : C) ∈ W0} < (1 / 2 : ENNReal) ^ (i + 2) := by
    intro i
    have hpos : μ {(0 : H)} < (1 / 2 : ENNReal) ^ (i + 2) := by
      rw [hμ0]
      exact ENNReal.pow_pos (by norm_num) _
    obtain ⟨U, hU0, hUo, hU⟩ := Set.exists_isOpen_lt_of_lt _ _ hpos
    obtain ⟨T, hT, hTU⟩ := isOpen_induced_iff.1 hUo
    refine ⟨T, hT.mem_nhds ?_, ?_⟩
    · have : (0 : H) ∈ U := hU0 rfl
      rw [← hTU] at this
      exact this
    · have he : {h : H | (h : C) ∈ T} = U := hTU
      rwa [he]
  have good : ∀ (i : ℕ) (m : C) (K : Set C), IsClosed K → m ∉ K → ∃ W : Set C, IsOpen W ∧ m ∈ W ∧
      Disjoint (closure W) K ∧ ∀ z : C, μ {h : H | z + (h : C) ∈ closure W} ≤ (1 / 2 : ENNReal) ^ (i + 2) := by
    intro i m K hK hmK
    obtain ⟨W0, hW0, hlt⟩ := small i
    have hsub : Tendsto (fun p : C × C => p.1 - p.2) (𝓝 (0, 0)) (𝓝 0) := by
      have := (show Continuous (fun p : C × C => p.1 - p.2) by fun_prop).tendsto (0, 0)
      rwa [sub_self] at this
    have h1 := hsub hW0
    rw [mem_map, mem_nhds_prod_iff] at h1
    obtain ⟨V1, hV1, V2, hV2, h12⟩ := h1
    have h2 : (fun x : C => x - m) ⁻¹' (V1 ∩ V2) ∩ Kᶜ ∈ 𝓝 m := by
      refine inter_mem ?_ (hK.isOpen_compl.mem_nhds hmK)
      have : Tendsto (fun x : C => x - m) (𝓝 m) (𝓝 0) := by
        have := (continuous_sub_right m).tendsto m
        rwa [sub_self] at this
      exact this (inter_mem hV1 hV2)
    obtain ⟨D, hD, hDc, hDsub⟩ := exists_mem_nhds_isClosed_subset h2
    have hcl : closure (interior D) ⊆ D := closure_minimal interior_subset hDc
    refine ⟨interior D, isOpen_interior, mem_interior_iff_mem_nhds.2 hD,
      Set.disjoint_left.2 fun x hx => (hDsub (hcl hx)).2, fun z => ?_⟩
    by_cases hne : ∃ h0 : H, z + (h0 : C) ∈ closure (interior D)
    · obtain ⟨h0, hh0⟩ := hne
      have hsub2 : {h : H | z + (h : C) ∈ closure (interior D)}
          ⊆ (fun h : H => h - h0) ⁻¹' {h : H | (h : C) ∈ W0} := by
        intro h hh
        have a1 := (hDsub (hcl hh)).1.1
        have a2 := (hDsub (hcl hh0)).1.2
        have := h12 (Set.mk_mem_prod a1 a2)
        show ((h - h0 : H) : C) ∈ W0
        have he : ((h - h0 : H) : C) = (z + (h : C) - m) - (z + (h0 : C) - m) := by
          rw [AddSubgroupClass.coe_sub]
          abel
        rw [he]
        exact this
      refine le_trans (measure_mono hsub2) (le_of_lt ?_)
      have he : μ ((fun h : H => h - h0) ⁻¹' {h : H | (h : C) ∈ W0}) = μ {h : H | (h : C) ∈ W0} := by
        simp_rw [sub_eq_add_neg]
        exact measure_preimage_add_right μ _ _
      rw [he]
      exact hlt
    · have : {h : H | z + (h : C) ∈ closure (interior D)} = ∅ :=
        eq_empty_iff_forall_notMem.2 fun h hh => hne ⟨h, hh⟩
      rw [this, measure_empty]
      exact zero_le
  haveI : Countable M := hMc.to_subtype
  obtain ⟨f, hf⟩ := exists_surjective_nat M
  let Good : ℕ → Set C → Set C → Prop := fun j K U => IsClosed K ∧ Disjoint K (H : Set C) ∧ IsClosed U ∧
    ∀ z : C, μ {h : H | z + (h : C) ∈ U} ≤ ∑ i ∈ Finset.range j, (1 / 2 : ENNReal) ^ (i + 2)
  have sum_lt : ∀ j, ∑ i ∈ Finset.range j, (1 / 2 : ENNReal) ^ (i + 2) < 1 := by
    intro j
    have h1 : ∑ i ∈ Finset.range j, (1 / 2 : ENNReal) ^ (i + 2) ≤ ∑' i : ℕ, (1 / 2 : ENNReal) ^ (i + 2) :=
      ENNReal.sum_le_tsum _
    have h2 : ∑' i : ℕ, (1 / 2 : ENNReal) ^ (i + 2) = 1 / 2 := by
      have h3 : ∑' i : ℕ, (1 / 2 : ENNReal) ^ (i + 2) = (1 / 2) ^ 2 * ∑' i : ℕ, (1 / 2 : ENNReal) ^ i := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun i => by rw [pow_add, mul_comm]
      rw [h3, ENNReal.tsum_geometric, one_div, ENNReal.one_sub_inv_two, inv_inv, sq, mul_assoc,
        ENNReal.inv_mul_cancel (by norm_num) (by norm_num), mul_one]
    exact lt_of_le_of_lt (le_trans h1 (le_of_eq h2)) (by rw [one_div]; exact ENNReal.one_half_lt_one)
  have step : ∀ (j : ℕ) (K U : Set C), Good j K U → ∃ (k m : C) (O W : Set C),
      m ∈ M ∧ k = c (gs j).1 + m ∧ IsOpen O ∧ k ∈ O ∧ Disjoint (closure O) U ∧
      IsOpen W ∧ ((f j : M) : C) ∈ W ∧ Disjoint (closure W) (closure O) ∧ Disjoint (closure W) K ∧
      Good (j + 1) (K ∪ closure O) (U ∪ closure W) := by
    rintro j K U ⟨hK, hKH, hU, hμU⟩
    have hex : ∃ h : H, c (gs j).1 + (h : C) ∉ U := by
      by_contra hno
      push Not at hno
      have h1 : {h : H | c (gs j).1 + (h : C) ∈ U} = univ := eq_univ_of_forall hno
      have h2 := hμU (c (gs j).1)
      rw [h1, hμ1] at h2
      exact absurd (lt_of_le_of_lt h2 (sum_lt j)) (lt_irrefl 1)
    have hopen : IsOpen {x : C | c (gs j).1 + x ∉ U} :=
      hU.isOpen_compl.preimage (continuous_const_add (c (gs j).1))
    obtain ⟨h, hh⟩ := hex
    obtain ⟨m, hmo, hmM⟩ := mem_closure_iff.1 (show (h : C) ∈ closure (M : Set C) from h.2) _ hopen hh
    set k : C := c (gs j).1 + m with hk
    have hkH : k ∉ H := by
      intro hk'
      refine (gs j).2 ?_
      have := H.sub_mem hk' (M.le_topologicalClosure hmM)
      rwa [hk, add_sub_cancel_right] at this
    have hk2 : k ∈ ((H : Set C) ∪ U)ᶜ := fun h => h.elim hkH hmo
    obtain ⟨D, hD, hDc, hDsub⟩ := exists_mem_nhds_isClosed_subset ((hHc.union hU).isOpen_compl.mem_nhds hk2)
    set O : Set C := interior D with hO
    have hcl : closure O ⊆ D := closure_minimal interior_subset hDc
    set K' : Set C := K ∪ closure O with hK'
    have hK'c : IsClosed K' := hK.union isClosed_closure
    have hK'H : Disjoint K' (H : Set C) := Disjoint.union_left hKH
      (Set.disjoint_left.2 fun x hx hxH => hDsub (hcl hx) (Or.inl hxH))
    have hfK : ((f j : M) : C) ∉ K' := fun hc => Set.disjoint_left.1 hK'H hc (M.le_topologicalClosure (f j).2)
    obtain ⟨W, hWo, hmW, hdisj, hμW⟩ := good j _ K' hK'c hfK
    refine ⟨k, m, O, W, hmM, rfl, isOpen_interior, mem_interior_iff_mem_nhds.2 hD,
      Set.disjoint_left.2 fun x hx hxU => hDsub (hcl hx) (Or.inr hxU), hWo, hmW,
      hdisj.mono_right subset_union_right, hdisj.mono_right subset_union_left,
      hK'c, hK'H, hU.union isClosed_closure, fun z => ?_⟩
    have h1 : {h : H | z + (h : C) ∈ U ∪ closure W}
        = {h : H | z + (h : C) ∈ U} ∪ {h : H | z + (h : C) ∈ closure W} := rfl
    rw [h1, Finset.sum_range_succ]
    exact le_trans (measure_union_le _ _) (add_le_add (hμU z) (hμW z))
  choose k m O W hmM hk hOo hkO hOU hWo hfW hWO hWK hgood using step
  let S : (j : ℕ) → {p : Set C × Set C // Good j p.1 p.2} := fun j =>
    Nat.rec (motive := fun j => {p : Set C × Set C // Good j p.1 p.2})
      ⟨(∅, ∅), isClosed_empty, by simp, isClosed_empty, fun z => by simp⟩
      (fun j s => ⟨(s.1.1 ∪ closure (O j s.1.1 s.1.2 s.2), s.1.2 ∪ closure (W j s.1.1 s.1.2 s.2)),
        hgood j s.1.1 s.1.2 s.2⟩) j
  let OO : ℕ → Set C := fun j => O j (S j).1.1 (S j).1.2 (S j).2
  let WW : ℕ → Set C := fun j => W j (S j).1.1 (S j).1.2 (S j).2
  have Ssucc1 : ∀ j, (S (j + 1)).1.1 = (S j).1.1 ∪ closure (OO j) := fun j => rfl
  have Ssucc2 : ∀ j, (S (j + 1)).1.2 = (S j).1.2 ∪ closure (WW j) := fun j => rfl
  have mono1 : Monotone fun j => (S j).1.1 := monotone_nat_of_le_succ fun j => by
    show (S j).1.1 ⊆ (S (j + 1)).1.1
    rw [Ssucc1]
    exact subset_union_left
  have mono2 : Monotone fun j => (S j).1.2 := monotone_nat_of_le_succ fun j => by
    show (S j).1.2 ⊆ (S (j + 1)).1.2
    rw [Ssucc2]
    exact subset_union_left
  set Obig : Set C := ⋃ j, WW j with hObig
  have hObo : IsOpen Obig := isOpen_iUnion fun j => hWo j _ _ _
  have hMOb : (M : Set C) ⊆ Obig := by
    intro x hx
    obtain ⟨j, hj⟩ := hf ⟨x, hx⟩
    refine mem_iUnion.2 ⟨j, ?_⟩
    have := hfW j (S j).1.1 (S j).1.2 (S j).2
    rw [hj] at this
    exact this
  have avoid : ∀ i, Disjoint (OO i) Obig := by
    intro i
    refine Set.disjoint_left.2 fun x hx hxO => ?_
    obtain ⟨j, hj⟩ := mem_iUnion.1 hxO
    rcases lt_or_ge j i with hji | hij
    · have h1 : closure (WW j) ⊆ (S i).1.2 := by
        refine le_trans ?_ (mono2 (Nat.succ_le_of_lt hji))
        show closure (WW j) ⊆ (S (j + 1)).1.2
        rw [Ssucc2]
        exact subset_union_right
      exact Set.disjoint_left.1 (hOU i _ _ (S i).2) (subset_closure hx) (h1 (subset_closure hj))
    · rcases eq_or_lt_of_le hij with h | h
      · rw [← h] at hj
        exact Set.disjoint_left.1 (hWO i _ _ (S i).2) (subset_closure hj) (subset_closure hx)
      · have h1 : x ∈ (S j).1.1 := by
          refine mono1 (Nat.succ_le_of_lt h) ?_
          show x ∈ (S (i + 1)).1.1
          rw [Ssucc1]
          exact Or.inr (subset_closure hx)
        exact Set.disjoint_left.1 (hWK j _ _ (S j).2) (subset_closure hj) h1
  have vic : c ⁻¹' Obig ∈ sSup (Cm c M) := by
    refine mem_sSup.2 fun F hF => Filter.mem_iff_ultrafilter.2 fun r hr => ?_
    exact tendsto_lam c r (hObo.mem_nhds (hMOb (hF.2 r hr)))
  refine ⟨c ⁻¹' Obig, vic, fun U hUA h0 hopen => ?_⟩
  have hbeta : @nhds G (beta c) 0 ∈ Cm c M := beta_null c M
  have hUn : U ∈ @nhds G (beta c) 0 := by
    haveI := hbeta.1
    exact hopen 0 h0 _ hbeta.1 ((conv_zero _ _).2 hbeta)
  rw [beta_nhds, mem_comap] at hUn
  obtain ⟨T, hT, hTU⟩ := hUn
  obtain ⟨g, hgH, hgT⟩ := leave T hT
  obtain ⟨j, hj⟩ := hgs ⟨g, hgH⟩
  have hgjU : (gs j).1 ∈ U := by
    rw [hj]
    exact hTU hgT
  obtain ⟨r, hr⟩ := exists_lam c hd (k j (S j).1.1 (S j).1.2 (S j).2)
  have hconv : conv (Cm c M) (r : Filter G) (gs j).1 := by
    refine ⟨r.neBot.map _, fun s hs => ?_⟩
    have hs' : s = r.map (fun y => y - (gs j).1) := Ultrafilter.coe_le_coe.1 (by rwa [Ultrafilter.coe_map])
    have h1 : lam c s = m j (S j).1.1 (S j).1.2 (S j).2 := by
      refine lam_eq c ?_
      rw [hs', Ultrafilter.coe_map, tendsto_map'_iff]
      have h2 : Tendsto (fun y => c y - c (gs j).1) (r : Filter G)
          (𝓝 (k j (S j).1.1 (S j).1.2 (S j).2 - c (gs j).1)) := by
        have := (tendsto_lam c r).sub_const (c (gs j).1)
        rwa [hr] at this
      have h3 : k j (S j).1.1 (S j).1.2 (S j).2 - c (gs j).1 = m j (S j).1.1 (S j).1.2 (S j).2 := by
        rw [hk j _ _ (S j).2]
        abel
      rw [h3] at h2
      have he : (c ∘ fun y => y - (gs j).1) = fun y => c y - c (gs j).1 := by
        funext y
        simp
      rwa [he]
    rw [h1]
    exact hmM j _ _ (S j).2
  have hUr : U ∈ (r : Filter G) := hopen _ hgjU _ r.neBot hconv
  have hOr : c ⁻¹' OO j ∈ (r : Filter G) := by
    have h1 := tendsto_lam c r
    rw [hr] at h1
    exact h1 ((hOo j _ _ (S j).2).mem_nhds (hkO j _ _ (S j).2))
  obtain ⟨y, hyU, hyO⟩ := Ultrafilter.nonempty_of_mem (inter_mem (f := (r : Filter G)) hUr hOr)
  exact Set.disjoint_left.1 (avoid j) hyO (hUA hyU)

theorem first_strict_kernel (M : AddSubgroup C) (hG : ∀ g : G, c g ∈ M → g = 0) (x : G) (hx : x ≠ 0)
    (hxH : c x ∈ M.topologicalClosure) :
    ∃ O : Set G, IsOpenMod (Cm c M) O ∧ (0 : G) ∈ O ∧ O ∉ @nhds G (quo c M.topologicalClosure) 0 := by
  refine ⟨{x}ᶜ, ?_, fun h => hx (mem_singleton_iff.1 h).symm, fun hmem => ?_⟩
  · intro y hy F hF hconv
    refine Filter.mem_iff_ultrafilter.2 fun r hr => Ultrafilter.compl_mem_iff_notMem.2 fun hrx => ?_
    obtain ⟨a, ha, hra⟩ := Ultrafilter.eq_pure_of_finite_mem (finite_singleton x) hrx
    rw [mem_singleton_iff] at ha
    rw [ha] at hra
    have h1 : lam c (r.map fun z => z - y) ∈ M :=
      hconv.2 _ (by rw [Ultrafilter.coe_map]; exact Filter.map_mono hr)
    rw [hra, Ultrafilter.map_pure, lam_pure] at h1
    exact hy (mem_singleton_iff.2 (sub_eq_zero.1 (hG _ h1)).symm)
  · have hH : IsClosed (M.topologicalClosure : Set C) := M.isClosed_topologicalClosure
    have h1 : ((pure x : Ultrafilter G) : Filter G) ≤ @nhds G (quo c M.topologicalClosure) 0 :=
      (le_quo_nhds_iff c _ hH _).2 (by rw [lam_pure]; exact hxH)
    have h2 := h1 hmem
    rw [Ultrafilter.coe_pure, mem_pure] at h2
    exact h2 rfl

end NonMetricFive
end PG
