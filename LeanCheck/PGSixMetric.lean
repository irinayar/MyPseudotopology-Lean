import Mathlib
import LeanCheck.PGSixUncountable

/-!
# PGsix: the semigroup property of the finer ultrafilters, without countability (Lean check)

Setting: `C` compact Hausdorff, `c : G →+ C`, `ξ_M`, `H = {g | c g ∈ M}`, `D` the closure of `c '' H`.

* `closed_semigroup` : if `M` is closed, the ultrafilters finer than the vicinity filter are closed under sums;
* `not_semigroup_infinite_index` : if `C` is metrizable, `c` is injective with dense image, `M` is not closed and
  `H` has infinite index, there are `p` converging to `0` and `q` finer than the vicinity filter with `p + q` not
  finer than it;
* `not_semigroup_index_three` : the same if `H` has finite index, `g ∉ H`, the coset `c g + D` meets `M` and some
  `h ∈ D` has neither `h` nor `h + c g` in `M`;
* `index_two` : if `H` has finite index, `g ∉ H`, `c g + D` meets `M` and every `d ∈ D` has `d` or `d + c g` in `M`,
  the ultrafilters finer than the vicinity filter are closed under sums, but some member of the vicinity filter
  contains no open set around `0` (no metrizability);
* `bohr_example` : in the Bohr compactification of `ℤ`, for `k ≥ 2`, a subgroup `M` with `M ∩ ℤ = kℤ` such that the
  coset `1 + D` meets `M`, the finer ultrafilters are closed under sums and the only open sets are empty or all.

That the subgroup of `bohr_example` has index at least `3` in the sense above is a count of cardinalities which is
not formalized.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise Cardinal
open PG PG.BelowFive PG.SemiSix PG.OneBohrFive

attribute [local instance] Ultrafilter.add

namespace PG
namespace MetricSix

variable {G : Type} [AddCommGroup G]
variable {C : Type} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C] [CompactSpace C] [T2Space C]
variable (c : G →+ C) (M : AddSubgroup C)

theorem mem_vic_H {A : Set G} (hA : A ∈ vicU (null c M)) (x : G) (hx : x ∈ Hsub c M) : x ∈ A := by
  have hp : (pure x : Ultrafilter G) ∈ null c M := by
    show lam c (pure x) ∈ M
    rw [lam_pure]
    exact hx
  exact Ultrafilter.mem_pure.1 (mem_vicU.1 hA _ hp)

theorem closed_semigroup (hM : IsClosed (M : Set C)) (q r : Ultrafilter G)
    (hq : (q : Filter G) ≤ vicU (null c M)) (hr : (r : Filter G) ≤ vicU (null c M)) :
    ((q + r : Ultrafilter G) : Filter G) ≤ vicU (null c M) := by
  have key : ∀ s : Ultrafilter G, (s : Filter G) ≤ vicU (null c M) → s ∈ null c M := by
    intro s hs
    by_contra h
    have h1 : (M : Set C)ᶜ ∈ 𝓝 (lam c s) := hM.isOpen_compl.mem_nhds h
    obtain ⟨W, hW, hWc, hWM⟩ := exists_mem_nhds_isClosed_subset h1
    have h2 : (c ⁻¹' W)ᶜ ∈ vicU (null c M) := by
      refine (mem_vicU_iff c M _).2 fun m hm hcl => ?_
      rw [compl_compl] at hcl
      exact hWM (closure_minimal (image_preimage_subset c W) hWc hcl) hm
    have h3 : c ⁻¹' W ∈ s := tendsto_lam c s hW
    exact (Ultrafilter.compl_mem_iff_notMem.1 (hs h2)) h3
  exact le_vicU (null_add c M q (key q hq) r (key r hr))

/-- Points of `G` outside finitely many cosets of `H` are found in every non-empty open set. -/
theorem exists_off (hd : DenseRange c) (hinf : ¬ Finite (G ⧸ Hsub c M)) (W : Set C) (hW : IsOpen W)
    (hne : W.Nonempty) (F : Finset G) : ∃ x : G, c x ∈ W ∧ ∀ f ∈ F, x - f ∉ Hsub c M := by
  classical
  by_contra hno
  push Not at hno
  have cover : (univ : Set C) ⊆ ⋃ t : G, (fun z => z - c t) ⁻¹' W := by
    intro z _
    obtain ⟨w, hw⟩ := hne
    have ho : IsOpen ((fun y => z - y) ⁻¹' W) := hW.preimage (continuous_const.sub continuous_id)
    have hn : ((fun y => z - y) ⁻¹' W).Nonempty := ⟨z - w, by simpa using hw⟩
    obtain ⟨t, ht⟩ := hd.exists_mem_open ho hn
    exact mem_iUnion.2 ⟨t, ht⟩
  obtain ⟨T, hT⟩ := isCompact_univ.elim_finite_subcover _
    (fun t : G => hW.preimage (continuous_sub_right (c t))) cover
  refine hinf (Finite.of_surjective (fun p : T × F => (QuotientAddGroup.mk (p.1.1 + p.2.1) : G ⧸ Hsub c M)) ?_)
  intro z
  obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective z
  obtain ⟨t, ht, htx⟩ := mem_iUnion₂.1 (hT (mem_univ (c x)))
  have h1 : c (x - t) ∈ W := by
    rw [map_sub]
    exact htx
  obtain ⟨f, hf, h2⟩ := hno (x - t) h1
  refine ⟨(⟨t, ht⟩, ⟨f, hf⟩), QuotientAddGroup.eq.2 ?_⟩
  show -(t + f) + x ∈ Hsub c M
  have : -(t + f) + x = x - t - f := by abel
  rwa [this]

theorem infinitely_off [Infinite C] (hd : DenseRange c) (hinf : ¬ Finite (G ⧸ Hsub c M)) (F : Finset G)
    (z : C) (U : Set C) (hU : U ∈ 𝓝 z) :
    (U ∩ c '' {x | ∀ f ∈ F, x - f ∉ Hsub c M}).Infinite := by
  intro hfin
  haveI := neBot_nhdsNE z
  obtain ⟨W, hWU, hWo, hzW⟩ := mem_nhds_iff.1 hU
  set E := U ∩ c '' {x | ∀ f ∈ F, x - f ∉ Hsub c M} with hE
  have h1 : (W \ E).Infinite := (infinite_of_mem_nhds z (hWo.mem_nhds hzW)).sdiff hfin
  obtain ⟨x, hx, hoff⟩ := exists_off c M hd hinf (W \ E) (hWo.sdiff hfin.isClosed) h1.nonempty F
  exact hx.2 ⟨hWU hx.1, x, hoff, rfl⟩

theorem not_semigroup_infinite_index [Countable G] [TopologicalSpace.MetrizableSpace C]
    (hc : Function.Injective c) (hd : DenseRange c) (hcl : ¬ IsClosed (M : Set C))
    (hinf : ¬ Finite (G ⧸ Hsub c M)) :
    ∃ p ∈ null c M, ∃ q : Ultrafilter G, (q : Filter G) ≤ vicU (null c M) ∧
      ¬ ((p + q : Ultrafilter G) : Filter G) ≤ vicU (null c M) := by
  classical
  letI : MetricSpace C := TopologicalSpace.metrizableSpaceMetric C
  have hMi : (M : Set C).Infinite := fun hfin => hcl hfin.isClosed
  haveI : Infinite C := Set.infinite_univ_iff.1 (hMi.mono (subset_univ _))
  obtain ⟨h, hhcl, hhM⟩ : ∃ h, h ∈ closure (M : Set C) ∧ h ∉ (M : Set C) :=
    not_subset.1 fun hsub => hcl (closure_subset_iff_isClosed.1 hsub)
  obtain ⟨hi, hiM, hit⟩ := mem_closure_iff_seq_limit.1 hhcl
  obtain ⟨g0, hg0⟩ : ∃ g0 : G, ∀ g : G, c g + h ∈ M → c g0 + h ∈ M := by
    by_cases he : ∃ g : G, c g + h ∈ M
    · obtain ⟨g, hg⟩ := he
      exact ⟨g, fun _ _ => hg⟩
    · exact ⟨0, fun g hg => absurd ⟨g, hg⟩ he⟩
  -- the sequence `a`
  have ha : ∃ a : ℕ → G, Function.Injective a ∧ (∀ j, ∀ f ∈ ({0, g0} : Finset G), a j - f ∉ Hsub c M) ∧
      Tendsto (fun j => c (a j)) atTop (𝓝 0) := by
    obtain ⟨f, finj, fS, ft⟩ := exists_inj_seq (0 : C)
      (c '' {x | ∀ f ∈ ({0, g0} : Finset G), x - f ∉ Hsub c M})
      (fun U hU => infinitely_off c M hd hinf _ 0 U hU)
    choose a haS haf using fS
    refine ⟨a, fun m n hmn => finj (by rw [← haf m, ← haf n, hmn]), haS, ?_⟩
    exact ft.congr fun n => (haf n).symm
  obtain ⟨a, ainj, aoff, at0⟩ := ha
  have a0 : ∀ j, a j ∉ Hsub c M := by
    intro j
    have := aoff j 0 (Finset.mem_insert_self _ _)
    rwa [sub_zero] at this
  have ag : ∀ j, c (a j - g0) ∉ M := fun j => aoff j g0 (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  -- the sequences `b i`
  have hb : ∀ i : ℕ, ∃ b : ℕ → G, Function.Injective b ∧ (∀ k, ∀ j ≤ i, b k + a j ∉ Hsub c M) ∧
      (∀ k, dist (c (b k)) (hi i) < 1 / ((i : ℝ) + 1)) ∧ Tendsto (fun k => c (b k)) atTop (𝓝 (hi i)) := by
    intro i
    set F : Finset G := (Finset.range (i + 1)).image (fun j => -a j) with hF
    have hball : Metric.ball (hi i) (1 / ((i : ℝ) + 1)) ∈ 𝓝 (hi i) := Metric.ball_mem_nhds _ (by positivity)
    obtain ⟨f, finj, fS, ft⟩ := exists_inj_seq (hi i)
      ((c '' {x | ∀ f ∈ F, x - f ∉ Hsub c M}) ∩ Metric.ball (hi i) (1 / ((i : ℝ) + 1))) (fun U hU => by
        have h1 := infinitely_off c M hd hinf F (hi i) _ (inter_mem hU hball)
        refine h1.mono ?_
        rintro y ⟨⟨hyU, hyb⟩, hyc⟩
        exact ⟨hyU, hyc, hyb⟩)
    choose b hbS hbf using fun n => (fS n).1
    refine ⟨b, fun m n hmn => finj (by rw [← hbf m, ← hbf n, hmn]), fun k j hj => ?_, fun k => ?_, ?_⟩
    · have := hbS k (-a j) (Finset.mem_image.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), rfl⟩)
      rwa [sub_neg_eq_add] at this
    · rw [hbf k]
      exact (fS k).2
    · exact ft.congr fun n => (hbf n).symm
  choose b binj bne bd bt using hb
  set Y : Set G := {y | ∃ i j k : ℕ, j ≤ i ∧ y = a j + b i k} with hY
  have miss : ∀ m ∈ M, m ∉ closure (c '' Y) := by
    intro m hm hmcl
    obtain ⟨y, hyY, hyt⟩ := mem_closure_iff_seq_limit.1 hmcl
    choose g hgY hgy using hyY
    choose I J K hJI hg using hgY
    have ht : Tendsto (fun n => c (a (J n)) + c (b (I n) (K n))) atTop (𝓝 m) := by
      refine hyt.congr fun n => ?_
      rw [← hgy n, hg n, map_add]
    by_cases hI : ∃ i0, ∃ᶠ n in atTop, I n = i0
    · obtain ⟨i0, hi0⟩ := hI
      have hJ : ∃ j0, ∃ᶠ n in atTop, I n = i0 ∧ J n = j0 := by
        by_contra hcon
        push Not at hcon
        have : ∀ᶠ n in atTop, ∀ j ∈ Iic i0, I n = i0 → J n ≠ j :=
          (eventually_all_finite (finite_Iic i0)).2 fun j _ => by
            have := hcon j
            simpa [not_frequently] using this
        obtain ⟨n, hn, hn'⟩ := (hi0.and_eventually this).exists
        exact hn' (J n) (hn ▸ hJI n) hn rfl
      obtain ⟨j0, hj0⟩ := hJ
      obtain ⟨φ, φm, hφ⟩ := extraction_of_frequently_atTop hj0
      have hj0i : j0 ≤ i0 := by
        have := hJI (φ 0)
        rwa [(hφ 0).1, (hφ 0).2] at this
      have h1 : Tendsto (fun n => c (a j0) + c (b i0 (K (φ n)))) atTop (𝓝 m) := by
        refine (ht.comp φm.tendsto_atTop).congr fun n => ?_
        simp only [Function.comp_apply, (hφ n).1, (hφ n).2]
      by_cases hK : ∃ k0, ∃ᶠ n in atTop, K (φ n) = k0
      · obtain ⟨k0, hk0⟩ := hK
        obtain ⟨ψ, ψm, hψ⟩ := extraction_of_frequently_atTop hk0
        have h2 : Tendsto (fun _ : ℕ => c (a j0) + c (b i0 k0)) atTop (𝓝 m) := by
          refine (h1.comp ψm.tendsto_atTop).congr fun n => ?_
          simp only [Function.comp_apply, hψ n]
        have h3 : c (b i0 k0 + a j0) = m := by
          rw [map_add, add_comm]
          exact tendsto_nhds_unique tendsto_const_nhds h2
        exact bne i0 k0 j0 hj0i (show c (b i0 k0 + a j0) ∈ M from h3 ▸ hm)
      · have hKt : Tendsto (fun n => K (φ n)) atTop atTop := by
          refine tendsto_atTop.2 fun k1 => ?_
          push Not at hK
          have : ∀ᶠ n in atTop, ∀ k ∈ Iio k1, K (φ n) ≠ k :=
            (eventually_all_finite (finite_Iio k1)).2 fun k _ => by
              simpa [not_frequently] using hK k
          refine this.mono fun n hn => ?_
          by_contra hlt
          exact hn _ (not_le.1 hlt) rfl
        have h2 : Tendsto (fun n => c (a j0) + c (b i0 (K (φ n)))) atTop (𝓝 (c (a j0) + hi i0)) :=
          ((bt i0).comp hKt).const_add _
        have h3 : m = c (a j0) + hi i0 := tendsto_nhds_unique h1 h2
        have h4 : c (a j0) ∈ M := by
          have := M.sub_mem hm (hiM i0)
          rwa [h3, add_sub_cancel_right] at this
        exact a0 j0 h4
    · have hIt : Tendsto I atTop atTop := by
        refine tendsto_atTop.2 fun i1 => ?_
        push Not at hI
        have : ∀ᶠ n in atTop, ∀ i ∈ Iio i1, I n ≠ i :=
          (eventually_all_finite (finite_Iio i1)).2 fun i _ => by
            simpa [not_frequently] using hI i
        refine this.mono fun n hn => ?_
        by_contra hlt
        exact hn _ (not_le.1 hlt) rfl
      have hbt : Tendsto (fun n => c (b (I n) (K n))) atTop (𝓝 h) := by
        refine (hit.comp hIt).congr_dist ?_
        have h0 : Tendsto (fun n => 1 / ((I n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hIt
        refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0
        rw [Function.comp_apply, dist_comm]
        exact (bd (I n) (K n)).le
      have ha_t : Tendsto (fun n => c (a (J n))) atTop (𝓝 (m - h)) := by
        refine (ht.sub hbt).congr fun n => ?_
        rw [add_sub_cancel_right]
      by_cases hJ : ∃ j0, ∃ᶠ n in atTop, J n = j0
      · obtain ⟨j0, hj0⟩ := hJ
        obtain ⟨φ, φm, hφ⟩ := extraction_of_frequently_atTop hj0
        have h2 : Tendsto (fun _ : ℕ => c (a j0)) atTop (𝓝 (m - h)) := by
          refine (ha_t.comp φm.tendsto_atTop).congr fun n => ?_
          simp only [Function.comp_apply, hφ n]
        have h3 : c (a j0) = m - h := tendsto_nhds_unique tendsto_const_nhds h2
        have h4 : c (a j0) + h ∈ M := by
          rw [h3, sub_add_cancel]
          exact hm
        have h5 := hg0 (a j0) h4
        refine ag j0 ?_
        have : c (a j0 - g0) = (c (a j0) + h) - (c g0 + h) := by
          rw [map_sub]
          abel
        rw [this]
        exact M.sub_mem h4 h5
      · have hJt : Tendsto J atTop atTop := by
          refine tendsto_atTop.2 fun j1 => ?_
          push Not at hJ
          have : ∀ᶠ n in atTop, ∀ j ∈ Iio j1, J n ≠ j :=
            (eventually_all_finite (finite_Iio j1)).2 fun j _ => by
              simpa [not_frequently] using hJ j
          refine this.mono fun n hn => ?_
          by_contra hlt
          exact hn _ (not_le.1 hlt) rfl
        have h2 : m - h = 0 := tendsto_nhds_unique ha_t (at0.comp hJt)
        have h3 : m = h := sub_eq_zero.1 h2
        exact hhM (h3 ▸ hm)
  have hA : Yᶜ ∈ vicU (null c M) := by
    rw [mem_vicU_iff, compl_compl]
    exact miss
  set w : Ultrafilter ℕ := hyperfilter ℕ with hw
  have wle : (w : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  set p : Ultrafilter G := w.map a with hp
  have pnull : p ∈ null c M := by
    have h1 : lam c p = 0 := by
      refine lam_eq c ?_
      rw [hp, Ultrafilter.coe_map, tendsto_map'_iff]
      exact at0.mono_left wle
    show lam c p ∈ M
    rw [h1]
    exact M.zero_mem
  set r : ℕ → Ultrafilter G := fun i => w.map (b i) with hr
  have rnull : ∀ i, r i ∈ null c M := by
    intro i
    have h1 : lam c (r i) = hi i := by
      refine lam_eq c ?_
      simp only [hr, Ultrafilter.coe_map, tendsto_map'_iff]
      exact (bt i).mono_left wle
    show lam c (r i) ∈ M
    rw [h1]
    exact hiM i
  set q : Ultrafilter G := Ultrafilter.bind w r with hq
  have memq : ∀ A : Set G, A ∈ q ↔ {i | A ∈ r i} ∈ w := fun A => Filter.mem_bind'
  have qle : (q : Filter G) ≤ vicU (null c M) := by
    intro A hA'
    rw [Ultrafilter.mem_coe, memq]
    exact univ_mem' fun i => mem_vicU.1 hA' _ (rnull i)
  refine ⟨p, pnull, q, qle, fun hpq => ?_⟩
  have h1 : Yᶜ ∈ p + q := hpq hA
  rw [mem_add_iff] at h1
  have h2 : {j | {y | a j + y ∈ Yᶜ} ∈ q} ∈ w := h1
  obtain ⟨j, hj⟩ := Ultrafilter.nonempty_of_mem h2
  have h3 : {i | {y | a j + y ∈ Yᶜ} ∈ r i} ∈ w := (memq _).1 hj
  have h4 : {i | j ≤ i} ∈ w := wle (mem_atTop j)
  obtain ⟨i, hi1, hi2⟩ := Ultrafilter.nonempty_of_mem (inter_mem h3 h4)
  have h5 : {k | a j + b i k ∈ Yᶜ} ∈ w := hi1
  obtain ⟨k, hk⟩ := Ultrafilter.nonempty_of_mem h5
  exact hk ⟨i, j, k, hi2, rfl⟩

/-! ### Finite index -/

theorem infinite_H [Infinite G] [Finite (G ⧸ Hsub c M)] : Infinite (Hsub c M) := by
  by_contra h
  haveI : Finite (Hsub c M) := not_infinite_iff_finite.1 h
  haveI : Finite G := Finite.of_equiv _ (AddSubgroup.addGroupEquivQuotientProdAddSubgroup (s := Hsub c M)).symm
  exact not_finite G

/-- Every neighbourhood of a point of `D` has infinitely many points of `c '' H`. -/
theorem infinitely_in_D [Infinite G] [Finite (G ⧸ Hsub c M)] (hc : Function.Injective c) (d : C)
    (hd : d ∈ closure (c '' (Hsub c M : Set G))) (U : Set C) (hU : U ∈ 𝓝 d) :
    (U ∩ c '' (Hsub c M : Set G)).Infinite := by
  intro hfin
  set Dg := ((Hsub c M).map c).topologicalClosure with hDg
  have coe : (Dg : Set C) = closure (c '' (Hsub c M : Set G)) := by
    rw [hDg, AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_map]
  haveI : CompactSpace Dg :=
    isCompact_iff_compactSpace.1 ((Hsub c M).map c).isClosed_topologicalClosure.isCompact
  haveI : Infinite (Hsub c M) := infinite_H c M
  have hHi : (c '' (Hsub c M : Set G)).Infinite :=
    (Set.infinite_coe_iff.1 (inferInstance : Infinite (Hsub c M))).image hc.injOn
  haveI : Infinite Dg := by
    have : (Dg : Set C).Infinite := by
      rw [coe]
      exact hHi.mono subset_closure
    exact this.to_subtype
  have hdD : d ∈ (Dg : Set C) := by rwa [coe]
  set x : Dg := ⟨d, hdD⟩ with hx
  haveI := neBot_nhdsNE x
  set E : Set C := U ∩ c '' (Hsub c M : Set G) with hE
  have hU' : (Subtype.val ⁻¹' U : Set Dg) ∈ 𝓝 x := continuous_subtype_val.continuousAt.preimage_mem_nhds hU
  obtain ⟨W, hWU, hWo, hxW⟩ := mem_nhds_iff.1 hU'
  have hEf : (Subtype.val ⁻¹' E : Set Dg).Finite := hfin.preimage Subtype.val_injective.injOn
  have h1 : (W \ Subtype.val ⁻¹' E).Infinite := (infinite_of_mem_nhds x (hWo.mem_nhds hxW)).sdiff hEf
  obtain ⟨y, hy⟩ := h1.nonempty
  have hycl : (y : C) ∈ closure (c '' (Hsub c M : Set G)) := by
    rw [← coe]
    exact y.2
  have ho : IsOpen (W \ Subtype.val ⁻¹' E) := hWo.sdiff hEf.isClosed
  obtain ⟨V, hVo, hV⟩ := isOpen_induced_iff.1 ho
  have hyV : (y : C) ∈ V := by
    have : y ∈ Subtype.val ⁻¹' V := by
      rw [hV]
      exact hy
    exact this
  obtain ⟨z, hzV, hz⟩ := mem_closure_iff.1 hycl V hVo hyV
  have hzD : z ∈ (Dg : Set C) := by
    rw [coe]
    exact subset_closure hz
  have h2 : (⟨z, hzD⟩ : Dg) ∈ W \ Subtype.val ⁻¹' E := by
    rw [← hV]
    exact hzV
  exact h2.2 ⟨hWU h2.1, hz⟩

theorem not_semigroup_index_three [Countable G] [Infinite G] [TopologicalSpace.MetrizableSpace C]
    [Finite (G ⧸ Hsub c M)] (hc : Function.Injective c) (g : G) (hg : c g ∉ M) (m : C) (hm : m ∈ M)
    (hmD : m - c g ∈ closure (c '' (Hsub c M : Set G))) (h : C)
    (hD : h ∈ closure (c '' (Hsub c M : Set G))) (h1 : h ∉ M) (h2 : h + c g ∉ M) :
    ∃ p ∈ null c M, ∃ q : Ultrafilter G, (q : Filter G) ≤ vicU (null c M) ∧
      ¬ ((p + q : Ultrafilter G) : Filter G) ≤ vicU (null c M) := by
  classical
  letI : MetricSpace C := TopologicalSpace.metrizableSpaceMetric C
  -- the sequence `a` in the coset of `g`, tending to `m`
  have ha : ∃ a : ℕ → G, (∀ j, a j - g ∈ Hsub c M) ∧ Tendsto (fun j => c (a j)) atTop (𝓝 m) := by
    obtain ⟨f, _, fS, ft⟩ := exists_inj_seq m ((fun z => c g + z) '' (c '' (Hsub c M : Set G))) (fun U hU => by
      have h3 : (fun z => c g + z) ⁻¹' U ∈ 𝓝 (m - c g) := by
        refine (continuous_const_add (c g)).continuousAt.preimage_mem_nhds ?_
        rwa [add_sub_cancel]
      have h4 := infinitely_in_D c M hc _ hmD _ h3
      refine (h4.image (add_right_injective (c g)).injOn).mono ?_
      rintro _ ⟨z, ⟨hzU, hz⟩, rfl⟩
      exact ⟨hzU, z, hz, rfl⟩)
    have hch : ∀ n, ∃ x : G, x - g ∈ Hsub c M ∧ c x = f n := by
      intro n
      obtain ⟨_, ⟨η, hη, rfl⟩, hz⟩ := fS n
      refine ⟨g + η, by rwa [add_sub_cancel_left], ?_⟩
      rw [map_add]
      exact hz
    choose a haH haf using hch
    exact ⟨a, haH, ft.congr fun n => (haf n).symm⟩
  obtain ⟨a, aH, am⟩ := ha
  have hbx : ∃ b : ℕ → G, (∀ i, b i ∈ Hsub c M) ∧ Tendsto (fun i => c (b i)) atTop (𝓝 h) := by
    obtain ⟨f, _, fS, ft⟩ := exists_inj_seq h (c '' (Hsub c M : Set G))
      (fun U hU => infinitely_in_D c M hc _ hD U hU)
    choose b hbH hbf using fS
    exact ⟨b, hbH, ft.congr fun n => (hbf n).symm⟩
  obtain ⟨b, bH, bh⟩ := hbx
  set Y : Set G := {y | ∃ i j : ℕ, j ≤ i ∧ y = a j + b i} with hY
  have miss : ∀ m' ∈ M, m' ∉ closure (c '' Y) := by
    intro m' hm' hmcl
    obtain ⟨y, hyY, hyt⟩ := mem_closure_iff_seq_limit.1 hmcl
    choose z hzY hzy using hyY
    choose I J hJI hz using hzY
    have ht : Tendsto (fun n => c (a (J n)) + c (b (I n))) atTop (𝓝 m') := by
      refine hyt.congr fun n => ?_
      rw [← hzy n, hz n, map_add]
    have aM : ∀ j, c (a j) - c g ∈ M := fun j => by
      have := aH j
      change c (a j - g) ∈ M at this
      rwa [map_sub] at this
    by_cases hI : ∃ i0, ∃ᶠ n in atTop, I n = i0
    · obtain ⟨i0, hi0⟩ := hI
      have hJ : ∃ j0, ∃ᶠ n in atTop, I n = i0 ∧ J n = j0 := by
        by_contra hcon
        push Not at hcon
        have : ∀ᶠ n in atTop, ∀ j ∈ Iic i0, I n = i0 → J n ≠ j :=
          (eventually_all_finite (finite_Iic i0)).2 fun j _ => by
            have := hcon j
            simpa [not_frequently] using this
        obtain ⟨n, hn, hn'⟩ := (hi0.and_eventually this).exists
        exact hn' (J n) (hn ▸ hJI n) hn rfl
      obtain ⟨j0, hj0⟩ := hJ
      obtain ⟨φ, φm, hφ⟩ := extraction_of_frequently_atTop hj0
      have h3 : Tendsto (fun _ : ℕ => c (a j0) + c (b i0)) atTop (𝓝 m') := by
        refine (ht.comp φm.tendsto_atTop).congr fun n => ?_
        simp only [Function.comp_apply, (hφ n).1, (hφ n).2]
      have h4 : c (a j0) + c (b i0) = m' := tendsto_nhds_unique tendsto_const_nhds h3
      refine hg ?_
      have h5 : c g = m' - c (b i0) - (c (a j0) - c g) := by
        rw [← h4]
        abel
      rw [h5]
      exact M.sub_mem (M.sub_mem hm' (bH i0)) (aM j0)
    · have hIt : Tendsto I atTop atTop := by
        refine tendsto_atTop.2 fun i1 => ?_
        push Not at hI
        have : ∀ᶠ n in atTop, ∀ i ∈ Iio i1, I n ≠ i :=
          (eventually_all_finite (finite_Iio i1)).2 fun i _ => by
            simpa [not_frequently] using hI i
        refine this.mono fun n hn => ?_
        by_contra hlt
        exact hn _ (not_le.1 hlt) rfl
      have ha_t : Tendsto (fun n => c (a (J n))) atTop (𝓝 (m' - h)) := by
        refine (ht.sub (bh.comp hIt)).congr fun n => ?_
        simp only [Function.comp_apply, add_sub_cancel_right]
      by_cases hJ : ∃ j0, ∃ᶠ n in atTop, J n = j0
      · obtain ⟨j0, hj0⟩ := hJ
        obtain ⟨φ, φm, hφ⟩ := extraction_of_frequently_atTop hj0
        have h3 : Tendsto (fun _ : ℕ => c (a j0)) atTop (𝓝 (m' - h)) := by
          refine (ha_t.comp φm.tendsto_atTop).congr fun n => ?_
          simp only [Function.comp_apply, hφ n]
        have h4 : c (a j0) = m' - h := tendsto_nhds_unique tendsto_const_nhds h3
        refine h2 ?_
        have h5 : h + c g = m' - (c (a j0) - c g) := by
          rw [h4]
          abel
        rw [h5]
        exact M.sub_mem hm' (aM j0)
      · have hJt : Tendsto J atTop atTop := by
          refine tendsto_atTop.2 fun j1 => ?_
          push Not at hJ
          have : ∀ᶠ n in atTop, ∀ j ∈ Iio j1, J n ≠ j :=
            (eventually_all_finite (finite_Iio j1)).2 fun j _ => by
              simpa [not_frequently] using hJ j
          refine this.mono fun n hn => ?_
          by_contra hlt
          exact hn _ (not_le.1 hlt) rfl
        have h3 : m' - h = m := tendsto_nhds_unique ha_t (am.comp hJt)
        refine h1 ?_
        have h4 : h = m' - m := by
          rw [← h3]
          abel
        rw [h4]
        exact M.sub_mem hm' hm
  have hA : Yᶜ ∈ vicU (null c M) := by
    rw [mem_vicU_iff, compl_compl]
    exact miss
  set w : Ultrafilter ℕ := hyperfilter ℕ with hw
  have wle : (w : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  set p : Ultrafilter G := w.map a with hp
  have pnull : p ∈ null c M := by
    have h3 : lam c p = m := by
      refine lam_eq c ?_
      rw [hp, Ultrafilter.coe_map, tendsto_map'_iff]
      exact am.mono_left wle
    show lam c p ∈ M
    rw [h3]
    exact hm
  set q : Ultrafilter G := w.map b with hq
  have qle : (q : Filter G) ≤ vicU (null c M) := by
    intro A hA'
    show b ⁻¹' A ∈ w
    exact univ_mem' fun i => mem_vic_H c M hA' (b i) (bH i)
  refine ⟨p, pnull, q, qle, fun hpq => ?_⟩
  have h3 : Yᶜ ∈ p + q := hpq hA
  rw [mem_add_iff] at h3
  have h4 : {j | {y | a j + y ∈ Yᶜ} ∈ q} ∈ w := h3
  obtain ⟨j, hj⟩ := Ultrafilter.nonempty_of_mem h4
  have h5 : {i | a j + b i ∈ Yᶜ} ∈ w := hj
  have h6 : {i | j ≤ i} ∈ w := wle (mem_atTop j)
  obtain ⟨i, hi1, hi2⟩ := Ultrafilter.nonempty_of_mem (inter_mem h5 h6)
  exact hi1 ⟨i, j, hi2, rfl⟩

theorem index_two [Finite (G ⧸ Hsub c M)] (hd : DenseRange c) (g : G) (hg : c g ∉ M) (m : C) (hm : m ∈ M)
    (hmD : m - c g ∈ closure (c '' (Hsub c M : Set G)))
    (htwo : ∀ d ∈ closure (c '' (Hsub c M : Set G)), d ∈ M ∨ d + c g ∈ M) :
    (∀ q r : Ultrafilter G, (q : Filter G) ≤ vicU (null c M) → (r : Filter G) ≤ vicU (null c M) →
        ((q + r : Ultrafilter G) : Filter G) ≤ vicU (null c M)) ∧
      ∃ A ∈ vicU (null c M), ¬ IsNbhd (vicU (null c M)) A := by
  classical
  set H := Hsub c M with hH
  set Dg := (H.map c).topologicalClosure with hDg
  have coe : (Dg : Set C) = closure (c '' (H : Set G)) := by
    rw [hDg, AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_map]
  have Dclosed : IsClosed (Dg : Set C) := (H.map c).isClosed_topologicalClosure
  have HD : ∀ x ∈ H, c x ∈ Dg := fun x hx => by
    rw [← SetLike.mem_coe, coe]
    exact subset_closure (mem_image_of_mem c hx)
  -- `D` has finite index in `C`
  haveI : Finite (C ⧸ Dg) := by
    set f : G ⧸ H → C ⧸ Dg := fun z => (QuotientAddGroup.mk (c z.out) : C ⧸ Dg) with hf
    have surj : Function.Surjective f := by
      intro y
      obtain ⟨z, rfl⟩ := QuotientAddGroup.mk_surjective y
      set S : Set C := ⋃ t : G ⧸ H, (fun w => w - c t.out) ⁻¹' (Dg : Set C) with hS
      have Sc : IsClosed S := isClosed_iUnion_of_finite fun t => Dclosed.preimage (continuous_sub_right _)
      have sub : range c ⊆ S := by
        rintro _ ⟨x, rfl⟩
        refine mem_iUnion.2 ⟨QuotientAddGroup.mk x, ?_⟩
        show c x - c (QuotientAddGroup.mk x : G ⧸ H).out ∈ Dg
        rw [← map_sub]
        refine HD _ ?_
        have h1 : (QuotientAddGroup.mk (QuotientAddGroup.mk x : G ⧸ H).out : G ⧸ H) = QuotientAddGroup.mk x :=
          QuotientAddGroup.out_eq' _
        have h2 := QuotientAddGroup.eq.1 h1
        rwa [neg_add_eq_sub] at h2
      have hz : z ∈ S := closure_minimal sub Sc (hd z)
      obtain ⟨t, ht⟩ := mem_iUnion.1 hz
      refine ⟨t, QuotientAddGroup.eq.2 ?_⟩
      show -c t.out + z ∈ Dg
      rw [neg_add_eq_sub]
      exact ht
    exact Finite.of_surjective f surj
  haveI : Dg.FiniteIndex := AddSubgroup.finiteIndex_of_finite_quotient
  have Dopen : IsOpen (Dg : Set C) := Dg.isOpen_of_isClosed_of_finiteIndex Dclosed
  have Uopen : IsOpen ((M ⊔ Dg : AddSubgroup C) : Set C) :=
    AddSubgroup.isOpen_mono (le_sup_right : Dg ≤ M ⊔ Dg) Dopen
  set G0 : AddSubgroup G := (M ⊔ Dg).comap c with hG0
  have G0v : (G0 : Set G) ∈ vicU (null c M) := by
    rw [mem_vicU]
    intro r hr
    have h1 : lam c r ∈ M ⊔ Dg := (le_sup_left : M ≤ M ⊔ Dg) hr
    exact tendsto_lam c r (Uopen.mem_nhds h1)
  have gG0 : g ∈ G0 := by
    show c g ∈ M ⊔ Dg
    refine AddSubgroup.mem_sup.2 ⟨m, hm, c g - m, ?_, add_sub_cancel _ _⟩
    have : m - c g ∈ Dg := by rwa [← SetLike.mem_coe, coe]
    have h1 := Dg.neg_mem this
    rwa [neg_sub] at h1
  have split : ∀ x ∈ G0, x ∈ H ∨ x + g ∈ H := by
    intro x hx
    obtain ⟨m', hm', d, hdD, h1⟩ := AddSubgroup.mem_sup.1 hx
    have hdc : d ∈ closure (c '' (H : Set G)) := by rwa [← coe]
    rcases htwo d hdc with h2 | h2
    · left
      show c x ∈ M
      rw [← h1]
      exact M.add_mem hm' h2
    · right
      show c (x + g) ∈ M
      rw [map_add, ← h1, add_assoc]
      exact M.add_mem hm' h2
  have two : g + g ∈ H := by
    rcases split g gG0 with h | h
    · exact absurd h hg
    · exact h
  set J : Set G := {x | x - g ∈ H} with hJ
  have split' : ∀ x ∈ G0, x ∈ H ∨ x ∈ J := by
    intro x hx
    rcases split x hx with h | h
    · exact Or.inl h
    · right
      show x - g ∈ H
      have : x - g = (x + g) - (g + g) := by abel
      rw [this]
      exact H.sub_mem h two
  have inJ : ∀ y : C, y ∈ closure (c '' J) ↔ y - c g ∈ closure (c '' (H : Set G)) := by
    intro y
    have h1 : c '' J = (Homeomorph.addLeft (c g)) '' (c '' (H : Set G)) := by
      ext z
      constructor
      · rintro ⟨x, hx, rfl⟩
        refine ⟨c (x - g), mem_image_of_mem c hx, ?_⟩
        show c g + c (x - g) = c x
        rw [map_sub, add_sub_cancel]
      · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
        refine ⟨g + x, show g + x - g ∈ H by rwa [add_sub_cancel_left], ?_⟩
        show c (g + x) = c g + c x
        exact map_add c g x
    rw [h1, ← (Homeomorph.addLeft (c g)).image_closure]
    constructor
    · rintro ⟨z, hz, rfl⟩
      show c g + z - c g ∈ closure (c '' (H : Set G))
      rwa [add_sub_cancel_left]
    · intro h
      exact ⟨y - c g, h, add_sub_cancel (c g) y⟩
  constructor
  · intro q r hq hr
    have cases : ∀ s : Ultrafilter G, (s : Filter G) ≤ vicU (null c M) → (H : Set G) ∈ s ∨ J ∈ s := by
      intro s hs
      exact Ultrafilter.union_mem_iff.1 (mem_of_superset (hs G0v) fun x hx => split' x hx)
    intro A hA
    rw [Ultrafilter.mem_coe, mem_add_iff]
    rcases cases q hq with hqH | hqJ
    · refine mem_of_superset hqH fun x hx => hr ?_
      rw [mem_vicU]
      intro s hs
      have hp : (pure x : Ultrafilter G) ∈ null c M := by
        show lam c (pure x) ∈ M
        rw [lam_pure]
        exact hx
      have h1 := mem_vicU.1 hA _ (null_add c M _ hp s hs)
      rw [mem_add_iff] at h1
      exact Ultrafilter.mem_pure.1 h1
    rcases cases r hr with hrH | hrJ
    · by_cases hrn : r ∈ null c M
      · have h1 := add_mem_finer (null_add c M) q r hq hrn hA
        rwa [Ultrafilter.mem_coe, mem_add_iff] at h1
      · have hrD : lam c r ∈ closure (c '' (H : Set G)) :=
          mem_closure_of_tendsto (tendsto_lam c r) (mem_of_superset hrH fun x hx => mem_image_of_mem c hx)
        have hsum : lam c r + c g ∈ M := (htwo _ hrD).resolve_left hrn
        by_contra hno
        have h1 : {x | {y | x + y ∈ A} ∈ r}ᶜ ∈ q := Ultrafilter.compl_mem_iff_notMem.2 hno
        obtain ⟨x, hxn, hxJ⟩ := Ultrafilter.nonempty_of_mem (inter_mem h1 hqJ)
        have h2 : {y | x + y ∈ A}ᶜ ∈ r := Ultrafilter.compl_mem_iff_notMem.2 hxn
        have h3 : Tendsto (fun y => c x + c y) (r : Filter G) (𝓝 (c x + lam c r)) :=
          (tendsto_lam c r).const_add _
        have h4 : c x + lam c r ∈ closure (c '' Aᶜ) := by
          refine mem_closure_of_tendsto h3 (mem_of_superset h2 fun y hy => ⟨x + y, hy, map_add c x y⟩)
        have h5 : c x + lam c r ∈ M := by
          have e1 : c x + lam c r = c (x - g) + (lam c r + c g) := by
            rw [map_sub]
            abel
          rw [e1]
          exact M.add_mem hxJ hsum
        exact (mem_vicU_iff c M A).1 hA _ h5 h4
    · have h1 : (H : Set G) ∈ q + r := by
        rw [mem_add_iff]
        refine mem_of_superset hqJ fun x hx => mem_of_superset hrJ fun y hy => ?_
        show x + y ∈ H
        have : x + y = (x - g) + (y - g) + (g + g) := by abel
        rw [this]
        exact H.add_mem (H.add_mem hx hy) two
      rw [mem_add_iff] at h1
      refine mem_of_superset h1 fun x hx => mem_of_superset hx fun y hy => ?_
      exact mem_vic_H c M hA (x + y) hy
  · refine ⟨{g}ᶜ, ?_, ?_⟩
    · refine (mem_vicU_iff c M _).2 fun m' hm' hcl => ?_
      rw [compl_compl, image_singleton, closure_singleton] at hcl
      exact hg (mem_singleton_iff.1 hcl ▸ hm')
    · rintro ⟨U, hUA, h0, hUo⟩
      have hUv : U ∈ vicU (null c M) := mem_of_isNbhd ⟨U, Subset.rfl, h0, hUo⟩
      have sat : ∀ x ∈ U, ∀ η ∈ H, x + η ∈ U := fun x hx η hη => mem_vic_H c M (hUo x hx) η hη
      have gU : g ∈ U := by
        by_contra hgU
        have h1 : J ⊆ Uᶜ := by
          intro x hx hxU
          refine hgU ?_
          have h2 := sat x hxU (-(x - g)) (H.neg_mem hx)
          have : x + -(x - g) = g := by abel
          rwa [this] at h2
        have h3 : m ∈ closure (c '' Uᶜ) := closure_mono (image_mono h1) ((inJ m).2 hmD)
        exact (mem_vicU_iff c M U).1 hUv m hm h3
      exact hUA gU rfl

/-! ### The Bohr compactification: metrizability cannot be omitted -/

theorem bohr_example (k : ℤ) (hk : 2 ≤ k) :
    ∃ M : AddSubgroup bZ, (∀ n : ℤ, e n ∈ M ↔ k ∣ n) ∧
      (∃ m ∈ M, m - e 1 ∈ closure (e '' {n : ℤ | k ∣ n})) ∧
      (∀ q r : Ultrafilter ℤ, (q : Filter ℤ) ≤ vicU (null e M) → (r : Filter ℤ) ≤ vicU (null e M) →
        ((q + r : Ultrafilter ℤ) : Filter ℤ) ≤ vicU (null e M)) ∧
      (∀ U : Set ℤ, IsOpenV (vicU (null e M)) U → U.Nonempty → U = Set.univ) := by
  classical
  obtain ⟨M0, h0, hM0⟩ := PG.UncountSix.exists_group
  set M : AddSubgroup bZ := M0 ⊔ AddSubgroup.zmultiples (e k) with hMdef
  have k0 : k ≠ 0 := by omega
  have memZ : ∀ n : ℤ, e n ∈ M ↔ k ∣ n := by
    intro n
    constructor
    · intro hn
      obtain ⟨x, hx, y, hy, hxy⟩ := AddSubgroup.mem_sup.1 hn
      obtain ⟨z, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
      have h1 : e (n - z * k) ∈ M0 := by
        have h2 : e (n - z * k) = x := by
          rw [map_sub, ← hxy, ← smul_eq_mul, map_zsmul]
          abel
        rwa [h2]
      have h3 := h0 _ h1
      exact ⟨z, by rw [mul_comm]; omega⟩
    · rintro ⟨z, rfl⟩
      refine (le_sup_right : AddSubgroup.zmultiples (e k) ≤ M) (AddSubgroup.mem_zmultiples_iff.2 ⟨z, ?_⟩)
      rw [← map_zsmul, smul_eq_mul, mul_comm]
  have meets : ∀ W : Set ℤ, W.Infinite → ∃ m ∈ M, m ∈ closure (e '' W) := fun W hW => by
    obtain ⟨m, hm, hcl⟩ := hM0 W hW
    exact ⟨m, (le_sup_left : M0 ≤ M) hm, hcl⟩
  have hv : ∀ A : Set ℤ, A ∈ vicU (null e M) ↔ (∀ n, k ∣ n → n ∈ A) ∧ Aᶜ.Finite := by
    intro A
    constructor
    · intro hA
      refine ⟨fun n hn => mem_vic_H e M hA n ((memZ n).2 hn), ?_⟩
      by_contra hinf
      obtain ⟨m, hm, hcl⟩ := meets _ hinf
      exact (mem_vicU_iff e M A).1 hA m hm hcl
    · rintro ⟨h1, h2⟩
      refine (mem_vicU_iff e M A).2 fun m hm hcl => ?_
      rw [(h2.image e).isClosed.closure_eq] at hcl
      obtain ⟨n, hn, rfl⟩ := hcl
      exact hn (h1 n ((memZ n).1 hm))
  have mult_inf : ∀ z : ℤ, (range fun t : ℤ => z + k * t).Infinite := fun z =>
    infinite_range_of_injective fun a b h => mul_left_cancel₀ k0 (add_left_cancel h)
  refine ⟨M, memZ, ?_, ?_, ?_⟩
  · obtain ⟨m, hm, hcl⟩ := meets _ (mult_inf 1)
    refine ⟨m, hm, ?_⟩
    have h1 : e '' (range fun t : ℤ => 1 + k * t) = (Homeomorph.addLeft (e 1)) '' (e '' {n : ℤ | k ∣ n}) := by
      ext z
      constructor
      · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
        exact ⟨e (k * t), ⟨k * t, ⟨t, rfl⟩, rfl⟩, (map_add e 1 (k * t)).symm⟩
      · rintro ⟨_, ⟨n, ⟨t, rfl⟩, rfl⟩, rfl⟩
        exact ⟨1 + k * t, ⟨t, rfl⟩, map_add e 1 (k * t)⟩
    rw [h1, ← (Homeomorph.addLeft (e 1)).image_closure] at hcl
    obtain ⟨z, hz, rfl⟩ := hcl
    show e 1 + z - e 1 ∈ closure (e '' {n : ℤ | k ∣ n})
    rwa [add_sub_cancel_left]
  · intro q r hq hr A hA
    obtain ⟨h1, h2⟩ := (hv A).1 hA
    rw [Ultrafilter.mem_coe, mem_add_iff]
    have kind : ∀ s : Ultrafilter ℤ, (s : Filter ℤ) ≤ vicU (null e M) →
        (s : Filter ℤ) ≤ cofinite ∨ ∃ a, k ∣ a ∧ s = pure a := by
      intro s hs
      rcases Ultrafilter.le_cofinite_or_eq_pure s with h | ⟨a, ha⟩
      · exact Or.inl h
      refine Or.inr ⟨a, ?_, ha⟩
      by_contra hka
      have h3 : ({a}ᶜ : Set ℤ) ∈ vicU (null e M) :=
        (hv _).2 ⟨fun n hn h => hka (mem_singleton_iff.1 h ▸ hn), by rw [compl_compl]; exact finite_singleton a⟩
      have h4 : ({a}ᶜ : Set ℤ) ∈ s := hs h3
      rw [ha, Ultrafilter.mem_pure] at h4
      exact h4 rfl
    have shiftfin : ∀ x : ℤ, {y | x + y ∈ A}ᶜ.Finite := by
      intro x
      have : {y | x + y ∈ A}ᶜ = (fun y => x + y) ⁻¹' Aᶜ := rfl
      rw [this]
      exact h2.preimage (add_right_injective x).injOn
    rcases kind q hq with hqf | ⟨a, ha, rfl⟩
    · rcases kind r hr with hrf | ⟨b, hb, rfl⟩
      · refine univ_mem' fun x => hrf ?_
        exact shiftfin x
      · have h3 : {x | x + b ∈ A}ᶜ.Finite := by
          have : {x | x + b ∈ A}ᶜ = (fun x => x + b) ⁻¹' Aᶜ := rfl
          rw [this]
          exact h2.preimage (add_left_injective b).injOn
        have h4 : {x | x + b ∈ A} ∈ q := hqf h3
        exact mem_of_superset h4 fun x hx => Ultrafilter.mem_pure.2 hx
    · rw [Ultrafilter.mem_pure]
      refine hr ((hv _).2 ⟨fun n hn => ?_, shiftfin a⟩)
      exact h1 _ (dvd_add ha hn)
  · intro U hU ⟨x, hx⟩
    obtain ⟨hx1, hx2⟩ := (hv _).1 (hU x hx)
    have Ufin : Uᶜ.Finite := by
      refine (hx2.image fun y => x + y).subset fun u hu => ⟨u - x, ?_, add_sub_cancel x u⟩
      show x + (u - x) ∉ U
      rwa [add_sub_cancel]
    refine Set.eq_univ_of_forall fun z => ?_
    obtain ⟨u, ⟨t, rfl⟩, hu⟩ := (mult_inf z).exists_notMem_finset Ufin.toFinset
    rw [Set.Finite.mem_toFinset, notMem_compl_iff] at hu
    obtain ⟨h3, -⟩ := (hv _).1 (hU _ hu)
    have h4 : z + k * t + k * -t ∈ U := h3 (k * -t) ⟨-t, rfl⟩
    have : z + k * t + k * -t = z := by ring
    rwa [this] at h4

end MetricSix
end PG
