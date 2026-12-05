import Mathlib
import LeanCheck.PGSixSmall

/-!
# PGsix: the finer ultrafilters need not form a semigroup, in any compact group (Lean check)

* `not_semigroup_small_infinite`, `not_semigroup_small_finite` : see the hypotheses of the statements; they are what
  the article derives from `|M| < non (null)`, `|M| < cov (meagre)` and the separation of `M` from `G` in a
  metrizable quotient;
* `not_semigroup_countable_infinite` : `M` countably infinite with `{g | c g ∈ M}` of infinite index;
* `not_semigroup_countable_finite` : `M` countable, `{g | c g ∈ M}` of finite index, and a coset `c g + D`, `g`
  outside it, which meets `M`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise Cardinal MeasureTheory
open PG PG.BelowFive PG.SemiSix PG.MetricSix PG.SmallSix

attribute [local instance] Ultrafilter.add

namespace PG
namespace SmallSix

variable {G : Type} [AddCommGroup G]
variable {C : Type} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C] [CompactSpace C] [T2Space C]
variable {L : Type} [AddCommGroup L] [MetricSpace L] [IsTopologicalAddGroup L] [CompactSpace L]
variable [MeasurableSpace C] [BorelSpace C] [MeasurableSpace L] [BorelSpace L]
variable (c : G →+ C) (M : AddSubgroup C)

open Classical in
/-- The mass that the averages give to a coset of a subgroup of infinite index tends to `0`. -/
theorem coset_mass (e : ℕ → G) (es : Function.Surjective e) (H0 : AddSubgroup G)
    (hinf : ¬ Finite (G ⧸ H0)) (x : G) :
    Tendsto (fun N => ∑ k : Fin N → Fin N, wt N * (if (∑ i, (k i : ℕ) • e i) - x ∈ H0 then (1 : ℝ) else 0))
      atTop (𝓝 0) := by
  classical
  set φ : G → G → ℝ := fun y g => if g - y ∈ H0 then 1 else 0 with hφ
  set a : ℕ → G → ℝ := fun N y => ∑ k : Fin N → Fin N, wt N * φ y (∑ i, (k i : ℕ) • e i) with ha
  have a0 : ∀ N y, 0 ≤ a N y := fun N y => Finset.sum_nonneg fun k _ => by
    refine mul_nonneg (wt_nonneg N) ?_
    simp only [hφ]
    split_ifs
    exacts [zero_le_one, le_rfl]
  have key : ∀ m : ℕ, 0 < m → ∀ᶠ N in atTop, a N x ≤ 2 / m := by
    intro m hm
    -- `m` points in different cosets
    haveI : Infinite (G ⧸ H0) := not_finite_iff_infinite.1 hinf
    set z : Fin m → G := fun j => (Infinite.natEmbedding (G ⧸ H0) j).out with hz
    have zdiff : ∀ j l : Fin m, z j - z l ∈ H0 → j = l := by
      intro j l h
      have h1 : (QuotientAddGroup.mk (z l) : G ⧸ H0) = QuotientAddGroup.mk (z j) :=
        QuotientAddGroup.eq.2 (by rwa [neg_add_eq_sub])
      rw [hz] at h1
      simp only [QuotientAddGroup.out_eq'] at h1
      exact Fin.val_injective ((Infinite.natEmbedding (G ⧸ H0)).injective h1.symm)
    have idx : ∀ j : Fin m, ∃ i : ℕ, e i = x - z j := fun j => es _
    choose I hI using idx
    have total : ∀ N, 1 ≤ N → ∑ j, a N (z j) ≤ 1 := by
      intro N hN
      have h1 : ∑ j, a N (z j) = ∑ k : Fin N → Fin N, wt N * ∑ j, φ (z j) (∑ i, (k i : ℕ) • e i) := by
        rw [ha]
        simp only [Finset.mul_sum]
        exact Finset.sum_comm
      rw [h1]
      refine le_trans (Finset.sum_le_sum fun k _ => ?_) (sum_wt N hN).le
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (wt_nonneg N)) (mul_one _).le
      simp only [hφ]
      rw [Finset.sum_boole]
      have : (Finset.univ.filter fun j => (∑ i, (k i : ℕ) • e i) - z j ∈ H0).card ≤ 1 := by
        refine Finset.card_le_one.2 fun j hj l hl => zdiff j l ?_
        rw [Finset.mem_filter] at hj hl
        have h2 := H0.sub_mem hl.2 hj.2
        have : z j - z l = ((∑ i, (k i : ℕ) • e i) - z l) - ((∑ i, (k i : ℕ) • e i) - z j) := by abel
        rw [this]
        exact h2
      exact_mod_cast this
    have shift : ∀ j : Fin m, ∀ N, I j < N → a N x ≤ a N (z j) + 2 / N := by
      intro j N hN
      -- translate by `e (I j) = x - z j` in the group `G`, read as averages of a function on `G`
      have h1 := avg_shift e N (I j) hN (φ x) 1 (fun g => by
        simp only [hφ]
        split_ifs <;> simp)
      have h2 : (fun g => φ x (g + e (I j))) = φ (z j) := by
        funext g
        simp only [hφ]
        have : g + e (I j) - x = g - z j := by
          rw [hI j]
          abel
        rw [this]
      rw [h2, mul_one] at h1
      have h3 := (abs_le.1 h1).1
      simp only [ha]
      unfold avg pt at h3
      linarith
    have big : ∀ᶠ N in atTop, ∀ j : Fin m, I j < N := eventually_all.2 fun j => eventually_gt_atTop _
    have big2 : ∀ᶠ N : ℕ in atTop, 2 * (m : ℝ) ≤ N := by
      refine (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop _
    filter_upwards [big, big2, eventually_ge_atTop 1] with N h1 h2 h3
    have h4 : (m : ℝ) * a N x ≤ 1 + m * (2 / N) := by
      have h5 : ∑ _j : Fin m, a N x ≤ ∑ j : Fin m, (a N (z j) + 2 / N) :=
        Finset.sum_le_sum fun j _ => shift j N (h1 j)
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h5
      exact le_trans h5 (by linarith [total N h3])
    have Npos : (0 : ℝ) < N := Nat.cast_pos.2 h3
    have mpos : (0 : ℝ) < m := Nat.cast_pos.2 hm
    have h6 : (m : ℝ) * (2 / N) ≤ 1 := by
      rw [mul_div_assoc', div_le_one Npos]
      linarith
    rw [le_div_iff₀ mpos, mul_comm]
    linarith
  refine Metric.tendsto_atTop.2 fun ε ε0 => ?_
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have mpos : 0 < m := by
    have : (0 : ℝ) < m := lt_trans (by positivity) hm
    exact_mod_cast this
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (key m mpos)
  refine ⟨N0, fun N hN => ?_⟩
  rw [Real.dist_eq, sub_zero]
  show |a N x| < ε
  rw [abs_of_nonneg (a0 N x)]
  refine lt_of_le_of_lt (hN0 N hN) ?_
  rw [div_lt_iff₀ (Nat.cast_pos.2 mpos)]
  rw [div_lt_iff₀ ε0] at hm
  linarith

/-- A countable set is null for the image of a Haar probability measure in an infinite group. -/
theorem countable_null {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] [Infinite K] (μ : Measure C) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (φ : C →+ K) (φc : Continuous φ) (φs : Function.Surjective φ) (E : Set K) (hE : E.Countable) :
    (μ.map φ) E = 0 := by
  classical
  haveI : IsProbabilityMeasure (μ.map φ) := inferInstance
  have val : ∀ y : K, (μ.map φ) {y} = (μ.map φ) {0} := by
    intro y
    obtain ⟨x, rfl⟩ := φs y
    rw [Measure.map_apply φc.measurable (measurableSet_singleton _),
      Measure.map_apply φc.measurable (measurableSet_singleton _)]
    have : φ ⁻¹' {φ x} = (fun z => z + -x) ⁻¹' (φ ⁻¹' {0}) := by
      ext z
      simp [← sub_eq_add_neg, sub_eq_zero]
    rw [this, measure_preimage_add_right]
  have zero : (μ.map φ) {0} = 0 := by
    by_contra h
    have h1 : ∑' _n : ℕ, (μ.map φ) {(0 : K)} ≤ 1 := by
      set f := Infinite.natEmbedding K with hf
      have h2 : ∑' n : ℕ, (μ.map φ) {f n} ≤ (μ.map φ) (⋃ n, {f n}) := by
        rw [measure_iUnion (fun a b hab => Set.disjoint_singleton.2 fun h => hab (f.injective h))
          fun n => measurableSet_singleton _]
      simp only [val] at h2
      exact le_trans h2 prob_le_one
    rw [ENNReal.tsum_const_eq_top_of_ne_zero h] at h1
    exact absurd h1 (not_le.2 ENNReal.one_lt_top)
  rw [show E = ⋃ y ∈ E, {y} from (biUnion_of_singleton E).symm]
  exact (measure_biUnion_null_iff hE).2 fun y _ => by rw [val, zero]

theorem not_semigroup_small_infinite [Countable G] (hc : Function.Injective c) (hd : DenseRange c)
    (π : C →+ L) (πc : Continuous π) (πs : Function.Surjective π) (πinj : Function.Injective (π.comp c))
    (μ : Measure C) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ]
    (hMi : ((M.map π : AddSubgroup L) : Set L).Infinite) (hsmall : #(M.map π) < 𝔠)
    (hnull : (μ.map π) ((M.map π : AddSubgroup L) : Set L) = 0)
    (hinf : ¬ Finite (G ⧸ Hsub (π.comp c) (M.map π))) :
    ∃ p ∈ null c M, ∃ q : Ultrafilter G, (q : Filter G) ≤ vicU (null c M) ∧
      ¬ ((p + q : Ultrafilter G) : Filter G) ≤ vicU (null c M) := by
  classical
  set M' : AddSubgroup L := M.map π with hM'
  set c' : G →+ L := π.comp c with hc'
  set H0 : AddSubgroup G := Hsub c' M' with hH0
  have mH0 : ∀ g : G, g ∈ H0 ↔ π (c g) ∈ M' := fun _ => Iff.rfl
  have hd' : DenseRange c' := πs.denseRange.comp hd πc
  haveI : Infinite L := Set.infinite_univ_iff.1 (hMi.mono (subset_univ _))
  haveI : Infinite G := by
    by_contra h
    haveI : Finite G := not_infinite_iff_finite.1 h
    exact hinf inferInstance
  -- the finite sets of differences
  have seqs : ∀ n : ℕ, ∃ y : ℕ → G, (∀ i, dist (c' (y i)) 0 < 1 / ((n : ℝ) + 1)) ∧
      ∀ i j, i < j → y j - y i ∉ H0 := by
    intro n
    have hr : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    refine exists_seq_of_forall_finset_exists (fun x : G => dist (c' x) 0 < 1 / ((n : ℝ) + 1))
      (fun x y => y - x ∉ H0) fun s _ => ?_
    obtain ⟨x, hx, hoff⟩ := exists_off c' M' hd' hinf (Metric.ball 0 (1 / ((n : ℝ) + 1))) Metric.isOpen_ball
      ⟨0, Metric.mem_ball_self hr⟩ s
    exact ⟨x, hx, hoff⟩
  choose y yball yoff using seqs
  set Fn : ℕ → Set G := fun n =>
    (fun ij : ℕ × ℕ => y n ij.1 - y n ij.2) '' {ij | ij.1 ≤ n ∧ ij.2 ≤ n ∧ ij.1 ≠ ij.2} with hFn
  have Fnfin : ∀ n, (Fn n).Finite := fun n => by
    refine Set.Finite.image _ (((finite_Iic n).prod (finite_Iic n)).subset ?_)
    exact fun ij h => ⟨h.1, h.2.1⟩
  set F : Set G := ⋃ n, Fn n with hF
  have Foff : ∀ x ∈ F, x ∉ H0 := by
    intro x hx
    obtain ⟨n, ⟨⟨i, j⟩, ⟨_, _, hij⟩, rfl⟩⟩ := mem_iUnion.1 hx
    rcases lt_or_gt_of_ne hij with h | h
    · intro h2
      have h3 := H0.neg_mem h2
      rw [neg_sub] at h3
      exact yoff n i j h h3
    · exact yoff n j i h
  have F0 : (0 : C) ∈ closure (c '' F) := by
    refine mem_closure_iff_nhds.2 fun O hO => ?_
    obtain ⟨V, hV, hVO⟩ := exists_nhds_half_neg hO
    obtain ⟨W, hWV, Wo, h0W⟩ := mem_nhds_iff.1 hV
    have cover : (univ : Set C) ⊆ ⋃ x : C, (fun z => z - x) ⁻¹' W := fun z _ =>
      mem_iUnion.2 ⟨z, show z - z ∈ W by rwa [sub_self]⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover _
      (fun x : C => Wo.preimage (continuous_sub_right x)) cover
    set n := s.card with hn
    have pig : ∀ i : Fin (n + 1), ∃ x ∈ s, c (y n i) - x ∈ W := fun i => by
      obtain ⟨x, hx, h⟩ := mem_iUnion₂.1 (hs (mem_univ (c (y n i))))
      exact ⟨x, hx, h⟩
    choose f fs fW using pig
    obtain ⟨i, j, hij, hf⟩ : ∃ i j : Fin (n + 1), i ≠ j ∧ f i = f j := by
      have : ¬ Function.Injective (fun i : Fin (n + 1) => (⟨f i, fs i⟩ : s)) := fun h => by
        have h2 := Fintype.card_le_of_injective _ h
        rw [Fintype.card_fin, Fintype.card_coe] at h2
        omega
      rw [Function.not_injective_iff] at this
      obtain ⟨i, j, h1, h2⟩ := this
      exact ⟨i, j, h2, congrArg Subtype.val h1⟩
    refine ⟨c (y n i - y n j), ?_, y n i - y n j, mem_iUnion.2 ⟨n, ?_⟩, rfl⟩
    · have h1 := hVO _ (hWV (fW i)) _ (hWV (fW j))
      rw [hf, sub_sub_sub_cancel_right] at h1
      rwa [map_sub]
    · exact ⟨(i, j), ⟨Nat.le_of_lt_succ i.isLt, Nat.le_of_lt_succ j.isLt, fun h => hij (Fin.val_injective h)⟩, rfl⟩
  have Finf : F.Infinite := by
    intro hfin
    rw [(hfin.image c).isClosed.closure_eq] at F0
    obtain ⟨x, hx, h⟩ := F0
    have : x = 0 := hc (by rw [h, map_zero])
    exact Foff x hx (this ▸ H0.zero_mem)
  haveI : Infinite F := Finf.to_subtype
  obtain ⟨ea⟩ : Nonempty (ℕ ≃ F) := nonempty_equiv_of_countable
  set a : ℕ → G := fun j => (ea j).1 with ha
  have ainj : Function.Injective a := Subtype.val_injective.comp ea.injective
  have aF : ∀ j, a j ∈ F := fun j => (ea j).2
  have a0 : ∀ j, a j ∉ H0 := fun j => Foff _ (aF j)
  have at0 : Tendsto (fun j => c' (a j)) atTop (𝓝 0) := by
    refine tendsto_def.2 fun U hU => ?_
    obtain ⟨V, hV, hVU⟩ := exists_nhds_half_neg hU
    obtain ⟨ε, ε0, hε⟩ := Metric.mem_nhds_iff.1 hV
    obtain ⟨n0, hn0⟩ := exists_nat_one_div_lt ε0
    have fin : (⋃ n ∈ Finset.range n0, Fn n).Finite :=
      (Finset.range n0).finite_toSet.biUnion fun n _ => Fnfin n
    have h1 : ∀ᶠ j in atTop, a j ∉ ⋃ n ∈ Finset.range n0, Fn n := by
      rw [← Nat.cofinite_eq_atTop]
      exact (fin.preimage ainj.injOn).eventually_cofinite_notMem
    refine h1.mono fun j hj => ?_
    obtain ⟨n, ⟨⟨i, k⟩, hik, h⟩⟩ := mem_iUnion.1 (aF j)
    have hn : n0 ≤ n := by
      by_contra h2
      exact hj (mem_iUnion₂.2 ⟨n, Finset.mem_range.2 (not_le.1 h2), ⟨(i, k), hik, h⟩⟩)
    have inV : ∀ l, c' (y n l) ∈ V := by
      intro l
      refine hε (Metric.mem_ball.2 (lt_trans (yball n l) (lt_of_le_of_lt ?_ hn0)))
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (n0 : ℝ) ≤ n := by exact_mod_cast hn
      linarith
    show c' (a j) ∈ U
    rw [← h, map_sub]
    exact hVU _ (inV i) _ (inV k)
  -- the point `h`
  have M'closure : 𝔠 ≤ #(M'.topologicalClosure) := by
    haveI : CompactSpace M'.topologicalClosure :=
      isCompact_iff_compactSpace.1 M'.isClosed_topologicalClosure.isCompact
    haveI : Infinite M'.topologicalClosure :=
      (hMi.mono M'.le_topologicalClosure : (M'.topologicalClosure : Set L).Infinite).to_subtype
    have perf : Perfect (univ : Set M'.topologicalClosure) := by
      refine ⟨isClosed_univ, fun x _ => ?_⟩
      haveI := neBot_nhdsNE x
      show (𝓝[≠] x ⊓ 𝓟 univ).NeBot
      rwa [principal_univ, inf_top_eq]
    obtain ⟨f, -, -, finj⟩ := perf.exists_nat_bool_injection univ_nonempty
    have h1 := Cardinal.mk_le_of_injective finj
    simpa using h1
  have at0T : IsCompact (insert 0 (range fun j => c' (a j))) := at0.isCompact_insert_range
  set T : Set L := insert 0 (range fun j => c' (a j)) with hT
  obtain ⟨h, hcl, hnot⟩ : ∃ h : L, h ∈ closure (M' : Set L) ∧ h ∉ image2 (fun u t => u - t) (M' : Set L) T := by
    by_contra hcon
    push Not at hcon
    have Tc : T.Countable := (countable_range _).insert _
    have small : #(image2 (fun u t => u - t) (M' : Set L) T) < 𝔠 := by
      refine lt_of_le_of_lt Cardinal.mk_image2_le (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hsmall ?_)
      exact lt_of_le_of_lt Tc.le_aleph0 Cardinal.aleph0_lt_continuum
    have big : #(M'.topologicalClosure) ≤ #(image2 (fun u t => u - t) (M' : Set L) T) := by
      refine Cardinal.mk_le_mk_of_subset (s := (M'.topologicalClosure : Set L)) fun x hx => hcon x ?_
      rwa [← M'.topologicalClosure_coe]
    exact absurd (lt_of_le_of_lt (le_trans M'closure big) small) (lt_irrefl _)
  obtain ⟨hi, hiM, hit⟩ := mem_closure_iff_seq_limit.1 hcl
  have mi_ex : ∀ i, ∃ m ∈ M, π m = hi i := fun i => hiM i
  choose mi miM miπ using mi_ex
  -- the sets to be avoided
  set D : ℕ → Set L := fun i => ⋃ j ∈ Iic i, (fun u => u - c' (a j)) '' (M' : Set L) with hD
  set N0 : Set L := toMeasurable (μ.map π) (M' : Set L) with hN0
  have N00 : μ (π ⁻¹' N0) = 0 := by
    rw [← Measure.map_apply πc.measurable (measurableSet_toMeasurable _ _), measure_toMeasurable]
    exact hnull
  have Dnull : ∀ i, (μ.map π) (D i) = 0 := by
    intro i
    have h1 : D i ⊆ ⋃ j ∈ Iic i, (fun z => z + c' (a j)) ⁻¹' N0 := by
      intro z hz
      obtain ⟨j, hj, u, hu, rfl⟩ := mem_iUnion₂.1 hz
      refine mem_iUnion₂.2 ⟨j, hj, subset_toMeasurable _ _ ?_⟩
      show u - c' (a j) + c' (a j) ∈ (M' : Set L)
      rwa [sub_add_cancel]
    refine measure_mono_null h1 ((measure_biUnion_null_iff (Iic i).to_countable).2 fun j _ => ?_)
    have m1 : MeasurableSet ((fun z => z + c' (a j)) ⁻¹' N0) :=
      (continuous_add_const (c' (a j))).measurable (measurableSet_toMeasurable _ _)
    rw [Measure.map_apply πc.measurable m1]
    have : π ⁻¹' ((fun z => z + c' (a j)) ⁻¹' N0) = (fun x => x + c (a j)) ⁻¹' (π ⁻¹' N0) := by
      ext x
      show π x + π (c (a j)) ∈ N0 ↔ π (x + c (a j)) ∈ N0
      rw [map_add]
    rw [this, measure_preimage_add_right]
    exact N00
  have sD : ∀ i, π (mi i) ∉ D i := by
    intro i hz
    obtain ⟨j, _, u, hu, h⟩ := mem_iUnion₂.1 hz
    refine a0 j ?_
    show c' (a j) ∈ M'
    have : c' (a j) = u - π (mi i) := by
      rw [← h, sub_sub_cancel]
    rw [this]
    exact M'.sub_mem hu ⟨mi i, miM i, rfl⟩
  obtain ⟨e, es⟩ : ∃ e : ℕ → G, Function.Surjective e := exists_surjective_nat G
  have ce : DenseRange (fun n => c (e n)) := by
    have : range (fun n => c (e n)) = range c := by
      rw [show (fun n => c (e n)) = c ∘ e from rfl, es.range_comp]
    show Dense (range fun n => c (e n))
    rw [this]
    exact hd
  have ptc : ∀ N (k : Fin N → Fin N), pt (fun n => c (e n)) N k = c (pt e N k) := by
    intro N k
    unfold pt
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_nsmul c _ _).symm
  have Ai : ∀ i : ℕ, ∃ A : Set G, (∀ g ∈ A, ∀ j ≤ i, g + a j ∉ H0) ∧
      Disjoint (closure (π '' (c '' A))) (D i) ∧ mi i ∈ closure (c '' A) := by
    intro i
    set good : G → Prop := fun g => ∀ j ≤ i, g + a j ∉ H0 with hgood
    set w : ∀ N, (Fin N → Fin N) → ℝ := fun N k => if good (pt e N k) then wt N else 0 with hw
    have w0 : ∀ N k, 0 ≤ w N k := fun N k => by
      simp only [hw]
      split_ifs
      exacts [wt_nonneg N, le_rfl]
    have weak : ∀ f : C(C, ℝ), Tendsto (fun N => ∑ k, w N k * f (c (pt e N k))) atTop
        (𝓝 (∫ x, f x ∂μ)) := by
      intro f
      have full : Tendsto (fun N => ∑ k : Fin N → Fin N, wt N * f (c (pt e N k))) atTop (𝓝 (∫ x, f x ∂μ)) := by
        refine (haar_average μ (fun n => c (e n)) ce f).congr fun N => ?_
        unfold avg
        exact Finset.sum_congr rfl fun k _ => by rw [ptc]
      have lost : Tendsto (fun N => ∑ k : Fin N → Fin N, (wt N * f (c (pt e N k)) - w N k * f (c (pt e N k))))
          atTop (𝓝 0) := by
        have bound : Tendsto (fun N => ‖f‖ * ∑ j ∈ Finset.range (i + 1),
            ∑ k : Fin N → Fin N, wt N * (if pt e N k - -a j ∈ H0 then (1 : ℝ) else 0)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun N => ∑ j ∈ Finset.range (i + 1),
              ∑ k : Fin N → Fin N, wt N * (if pt e N k - -a j ∈ H0 then (1 : ℝ) else 0)) atTop
              (𝓝 (∑ _j ∈ Finset.range (i + 1), (0 : ℝ))) :=
            tendsto_finsetSum _ fun j _ => coset_mass e es H0 hinf (-a j)
          rw [Finset.sum_const_zero] at h1
          have h2 := h1.const_mul ‖f‖
          rwa [mul_zero] at h2
        refine squeeze_zero_norm (fun N => ?_) bound
        rw [Finset.sum_comm, Finset.mul_sum]
        refine le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => ?_)
        have fb : ‖f (c (pt e N k))‖ ≤ ‖f‖ := f.norm_coe_le_norm _
        have ind0 : ∀ j, 0 ≤ wt N * (if pt e N k - -a j ∈ H0 then (1 : ℝ) else 0) := fun j => by
          refine mul_nonneg (wt_nonneg N) ?_
          split_ifs
          exacts [zero_le_one, le_rfl]
        by_cases hg : good (pt e N k)
        · simp only [hw, if_pos hg, sub_self, norm_zero]
          exact mul_nonneg (norm_nonneg f) (Finset.sum_nonneg fun j _ => ind0 j)
        · simp only [hw, if_neg hg, zero_mul, sub_zero, norm_mul]
          rw [Real.norm_of_nonneg (wt_nonneg N), mul_comm]
          refine mul_le_mul fb ?_ (wt_nonneg N) (norm_nonneg f)
          rw [hgood] at hg
          push Not at hg
          obtain ⟨j, hj, hmem⟩ := hg
          refine le_trans (le_of_eq ?_)
            (Finset.single_le_sum (fun j _ => ind0 j) (Finset.mem_range.2 (Nat.lt_succ_of_le hj)))
          rw [sub_neg_eq_add, if_pos hmem, mul_one]
      have h2 := full.sub lost
      rw [sub_zero] at h2
      refine h2.congr fun N => ?_
      rw [Finset.sum_sub_distrib, sub_sub_cancel]
    have pts : ∀ N k, 0 < w N k → π (c (pt e N k)) ∉ D i := by
      intro N k hk hz
      have hg : good (pt e N k) := by
        by_contra h
        simp only [hw, if_neg h, lt_irrefl] at hk
      obtain ⟨j, hj, u, hu, h⟩ := mem_iUnion₂.1 hz
      refine hg j hj ?_
      show c' (pt e N k + a j) ∈ M'
      have : c' (pt e N k + a j) = u := by
        rw [map_add]
        show π (c (pt e N k)) + c' (a j) = u
        rw [← h, sub_add_cancel]
      rw [this]
      exact hu
    obtain ⟨A, hApts, hAD, hAfib⟩ := null_holes μ π πc πs (fun N => Fin N → Fin N) w w0
      (fun N k => c (pt e N k)) weak (D i) (Dnull i) pts (π (mi i)) (sD i)
    have image : c '' (c ⁻¹' A) = A := by
      refine image_preimage_eq_of_subset fun x hx => ?_
      obtain ⟨N, k, _, rfl⟩ := hApts x hx
      exact mem_range_self _
    refine ⟨c ⁻¹' A, fun g hg => ?_, ?_, ?_⟩
    · obtain ⟨N, k, hk, h⟩ := hApts (c g) hg
      have : pt e N k = g := hc h
      rw [← this]
      by_contra h2
      have h3 : ¬ good (pt e N k) := h2
      simp only [hw, if_neg h3, lt_irrefl] at hk
    · rw [image]
      exact hAD
    · rw [image]
      exact hAfib rfl
  choose A Agood AD Am using Ai
  set B : ℕ → Set G := fun i => {g ∈ A i | dist (c' g) (π (mi i)) < 1 / ((i : ℝ) + 1)} with hB
  have Bm : ∀ i, mi i ∈ closure (c '' B i) := by
    intro i
    refine mem_closure_iff_nhds.2 fun U hU => ?_
    have hr : (0 : ℝ) < 1 / ((i : ℝ) + 1) := by positivity
    have h1 : π ⁻¹' Metric.ball (π (mi i)) (1 / ((i : ℝ) + 1)) ∈ 𝓝 (mi i) :=
      πc.continuousAt.preimage_mem_nhds (Metric.ball_mem_nhds _ hr)
    obtain ⟨x, ⟨hxU, hxb⟩, g, hg, rfl⟩ := mem_closure_iff_nhds.1 (Am i) _ (inter_mem hU h1)
    exact ⟨c g, hxU, g, ⟨hg, hxb⟩, rfl⟩
  set Y : Set G := {z | ∃ i j : ℕ, j ≤ i ∧ ∃ b ∈ B i, z = a j + b} with hY
  have miss : ∀ m ∈ M, m ∉ closure (c '' Y) := by
    intro m hm hmcl
    have h1 : π m ∈ closure (π '' (c '' Y)) := image_closure_subset_closure_image πc (mem_image_of_mem π hmcl)
    obtain ⟨z, hz, zt⟩ := mem_closure_iff_seq_limit.1 h1
    have hz' : ∀ n, ∃ i j : ℕ, j ≤ i ∧ ∃ b ∈ B i, π (c (a j + b)) = z n := by
      intro n
      obtain ⟨_, ⟨g, ⟨i, j, hji, b, hb, rfl⟩, rfl⟩, h⟩ := hz n
      exact ⟨i, j, hji, b, hb, h⟩
    choose I J hJI b hbB hzb using hz'
    have ht : Tendsto (fun n => c' (a (J n)) + c' (b n)) atTop (𝓝 (π m)) := by
      refine zt.congr fun n => ?_
      rw [← hzb n, map_add, map_add]
      rfl
    have mM' : π m ∈ M' := ⟨m, hm, rfl⟩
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
      have h2 : Tendsto (fun n => c' (b (φ n))) atTop (𝓝 (π m - c' (a j0))) := by
        have h3 := (ht.comp φm.tendsto_atTop).sub_const (c' (a j0))
        refine h3.congr fun n => ?_
        simp only [Function.comp_apply, (hφ n).2, add_sub_cancel_left]
      have h4 : π m - c' (a j0) ∈ closure (π '' (c '' A i0)) := by
        refine mem_closure_of_tendsto h2 (Eventually.of_forall fun n => ?_)
        have h5 := (hbB (φ n)).1
        rw [(hφ n).1] at h5
        exact ⟨c (b (φ n)), mem_image_of_mem c h5, rfl⟩
      refine Set.disjoint_left.1 (AD i0) h4 (mem_iUnion₂.2 ⟨j0, hj0i, π m, mM', rfl⟩)
    · have hIt : Tendsto I atTop atTop := by
        refine tendsto_atTop.2 fun i1 => ?_
        push Not at hI
        have : ∀ᶠ n in atTop, ∀ i ∈ Iio i1, I n ≠ i :=
          (eventually_all_finite (finite_Iio i1)).2 fun i _ => by
            simpa [not_frequently] using hI i
        refine this.mono fun n hn => ?_
        by_contra hlt
        exact hn _ (not_le.1 hlt) rfl
      have hbt : Tendsto (fun n => c' (b n)) atTop (𝓝 h) := by
        refine (hit.comp hIt).congr_dist ?_
        have h0 : Tendsto (fun n => 1 / ((I n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hIt
        refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0
        rw [Function.comp_apply, dist_comm, ← miπ]
        exact (hbB n).2.le
      have ha_t : Tendsto (fun n => c' (a (J n))) atTop (𝓝 (π m - h)) := by
        refine (ht.sub hbt).congr fun n => ?_
        rw [add_sub_cancel_right]
      have final : ∀ t ∈ T, π m - h = t → False := by
        intro t ht' e1
        refine hnot ⟨π m, mM', t, ht', ?_⟩
        show π m - t = h
        rw [← e1, sub_sub_cancel]
      by_cases hJ : ∃ j0, ∃ᶠ n in atTop, J n = j0
      · obtain ⟨j0, hj0⟩ := hJ
        obtain ⟨φ, φm, hφ⟩ := extraction_of_frequently_atTop hj0
        have h3 : Tendsto (fun _ : ℕ => c' (a j0)) atTop (𝓝 (π m - h)) := by
          refine (ha_t.comp φm.tendsto_atTop).congr fun n => ?_
          simp only [Function.comp_apply, hφ n]
        exact final _ (mem_insert_of_mem _ (mem_range_self j0)) (tendsto_nhds_unique h3 tendsto_const_nhds)
      · have hJt : Tendsto J atTop atTop := by
          refine tendsto_atTop.2 fun j1 => ?_
          push Not at hJ
          have : ∀ᶠ n in atTop, ∀ j ∈ Iio j1, J n ≠ j :=
            (eventually_all_finite (finite_Iio j1)).2 fun j _ => by
              simpa [not_frequently] using hJ j
          refine this.mono fun n hn => ?_
          by_contra hlt
          exact hn _ (not_le.1 hlt) rfl
        exact final 0 (mem_insert _ _) (tendsto_nhds_unique ha_t (at0.comp hJt))
  have hA : Yᶜ ∈ vicU (null c M) := by
    rw [mem_vicU_iff, compl_compl]
    exact miss
  -- the ultrafilters
  have ultra : ∀ (x : C) (S : Set G), x ∈ closure (c '' S) → ∃ r : Ultrafilter G, S ∈ r ∧ lam c r = x := by
    intro x S hx
    have hne : (comap c (𝓝 x) ⊓ 𝓟 S).NeBot := by
      refine inf_principal_neBot_iff.2 fun s hs => ?_
      obtain ⟨t, ht, hts⟩ := mem_comap.1 hs
      obtain ⟨_, hyt, g, hg, rfl⟩ := mem_closure_iff_nhds.1 hx t ht
      exact ⟨g, hts hyt, hg⟩
    haveI := hne
    refine ⟨Ultrafilter.of (comap c (𝓝 x) ⊓ 𝓟 S), ?_, lam_eq c (tendsto_comap.mono_left
      ((Ultrafilter.of_le _).trans inf_le_left))⟩
    exact (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self S)
  have aF' : range a = F := by
    ext x
    constructor
    · rintro ⟨j, rfl⟩
      exact aF j
    · intro hx
      refine ⟨ea.symm ⟨x, hx⟩, ?_⟩
      show (ea (ea.symm ⟨x, hx⟩)).1 = x
      rw [Equiv.apply_symm_apply]
  obtain ⟨p, pF, plam⟩ := ultra 0 F F0
  have pnull : p ∈ null c M := by
    show lam c p ∈ M
    rw [plam]
    exact M.zero_mem
  choose r rB rlam using fun i => ultra (mi i) (B i) (Bm i)
  have rnull : ∀ i, r i ∈ null c M := by
    intro i
    show lam c (r i) ∈ M
    rw [rlam]
    exact miM i
  set u : Ultrafilter ℕ := hyperfilter ℕ with hu
  have ule : (u : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  set q : Ultrafilter G := Ultrafilter.bind u r with hq
  have memq : ∀ S : Set G, S ∈ q ↔ {i | S ∈ r i} ∈ u := fun S => Filter.mem_bind'
  have qle : (q : Filter G) ≤ vicU (null c M) := by
    intro S hS
    rw [Ultrafilter.mem_coe, memq]
    exact univ_mem' fun i => mem_vicU.1 hS _ (rnull i)
  refine ⟨p, pnull, q, qle, fun hpq => ?_⟩
  have h1 : Yᶜ ∈ p + q := hpq hA
  rw [mem_add_iff] at h1
  obtain ⟨x, hx1, hxF⟩ := Ultrafilter.nonempty_of_mem (inter_mem h1 pF)
  obtain ⟨j, rfl⟩ : x ∈ range a := by rwa [aF']
  have h2 : {i | {z | a j + z ∈ Yᶜ} ∈ r i} ∈ u := (memq _).1 hx1
  have h3 : {i | j ≤ i} ∈ u := ule (mem_atTop j)
  obtain ⟨i, hi1, hi2⟩ := Ultrafilter.nonempty_of_mem (inter_mem h2 h3)
  obtain ⟨b, hb1, hb2⟩ := Ultrafilter.nonempty_of_mem (inter_mem hi1 (rB i))
  exact hb1 ⟨i, j, hi2, b, hb2, rfl⟩

theorem not_semigroup_small_finite [Countable G] [Infinite G] (hc : Function.Injective c)
    (π : C →+ L) (πc : Continuous π) (πinj : Function.Injective (π.comp c))
    [Finite (G ⧸ Hsub c M)] (hH : Hsub (π.comp c) (M.map π) = Hsub c M)
    (g : G) (hg : c g ∉ M) (m : C) (hm : m ∈ M) (hmD : m - c g ∈ closure (c '' (Hsub c M : Set G)))
    (hcov : ∀ S : (M.map π) → Set ((Hsub c M).map (π.comp c)).topologicalClosure,
      (∀ v, IsClosed (S v)) → (∀ v, interior (S v) = ∅) →
        ∀ Z : Set ((Hsub c M).map (π.comp c)).topologicalClosure, Z.Countable → ∃ z, z ∉ Z ∧ ∀ v, z ∉ S v) :
    ∃ p ∈ null c M, ∃ q : Ultrafilter G, (q : Filter G) ≤ vicU (null c M) ∧
      ¬ ((p + q : Ultrafilter G) : Filter G) ≤ vicU (null c M) := by
  classical
  set H : AddSubgroup G := Hsub c M with hHdef
  haveI : Infinite H := infinite_H c M
  set Dg : AddSubgroup C := (H.map c).topologicalClosure with hDg
  set L1 : AddSubgroup L := (H.map (π.comp c)).topologicalClosure with hL1
  have Dcoe : (Dg : Set C) = closure (c '' (H : Set G)) := by
    rw [hDg, AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_map]
  have L1coe : (L1 : Set L) = closure ((fun x => π (c x)) '' (H : Set G)) := by
    rw [hL1, AddSubgroup.topologicalClosure_coe, AddSubgroup.coe_map]
    rfl
  have Dclosed : IsClosed (Dg : Set C) := (H.map c).isClosed_topologicalClosure
  have L1closed : IsClosed (L1 : Set L) := (H.map (π.comp c)).isClosed_topologicalClosure
  haveI : CompactSpace Dg := isCompact_iff_compactSpace.1 Dclosed.isCompact
  haveI : CompactSpace L1 := isCompact_iff_compactSpace.1 L1closed.isCompact
  have cD : ∀ x ∈ H, c x ∈ Dg := fun x hx => by
    rw [← SetLike.mem_coe, Dcoe]
    exact subset_closure (mem_image_of_mem c hx)
  have πD : ∀ x ∈ Dg, π x ∈ L1 := by
    intro x hx
    rw [← SetLike.mem_coe, Dcoe] at hx
    rw [← SetLike.mem_coe, L1coe, show (fun x => π (c x)) = π ∘ c from rfl, image_comp]
    exact image_closure_subset_closure_image πc (mem_image_of_mem π hx)
  set ψ : Dg →+ L1 := AddMonoidHom.mk' (fun x => ⟨π x.1, πD x.1 x.2⟩)
    (fun a b => Subtype.ext (map_add π a.1 b.1)) with hψ
  have ψc : Continuous ψ := (πc.comp continuous_subtype_val).subtype_mk _
  have ψs : Function.Surjective ψ := by
    intro y
    have h1 : IsClosed (π '' (Dg : Set C)) := (Dclosed.isCompact.image πc).isClosed
    have h2 : (y : L) ∈ π '' (Dg : Set C) := by
      have h3 : closure ((fun x => π (c x)) '' (H : Set G)) ⊆ π '' (Dg : Set C) := by
        refine closure_minimal ?_ h1
        rintro _ ⟨x, hx, rfl⟩
        exact ⟨c x, cD x hx, rfl⟩
      exact h3 (L1coe ▸ y.2)
    obtain ⟨x, hx, h⟩ := h2
    exact ⟨⟨x, hx⟩, Subtype.ext h⟩
  have πcH : Function.Injective fun x : H => π (c x.1) := fun a b h => Subtype.ext (πinj h)
  haveI : Infinite L1 := by
    refine Infinite.of_injective (fun x : H => (⟨π (c x.1), πD _ (cD _ x.2)⟩ : L1)) fun a b h => ?_
    exact πcH (congrArg Subtype.val h)
  letI : MeasurableSpace Dg := borel Dg
  haveI : BorelSpace Dg := ⟨rfl⟩
  letI : MeasurableSpace L1 := borel L1
  haveI : BorelSpace L1 := ⟨rfl⟩
  set μ : Measure Dg := Measure.addHaarMeasure ⊤ with hμ
  haveI : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self⟩
  obtain ⟨e, es⟩ : ∃ e : ℕ → H, Function.Surjective e := exists_surjective_nat H
  set eD : ℕ → Dg := fun n => ⟨c (e n).1, cD _ (e n).2⟩ with heD
  have eDd : DenseRange eD := by
    intro x
    rw [closure_subtype]
    have h1 : c '' (H : Set G) ⊆ Subtype.val '' range eD := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨n, hn⟩ := es ⟨z, hz⟩
      refine ⟨eD n, mem_range_self n, ?_⟩
      show c (e n).1 = c z
      rw [hn]
    refine closure_mono h1 ?_
    rw [← Dcoe]
    exact x.2
  have ptD : ∀ N (k : Fin N → Fin N), (pt eD N k).1 = c (pt (fun n => (e n).1) N k) := by
    intro N k
    unfold pt
    rw [map_sum, AddSubmonoidClass.coe_finsetSum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [AddSubmonoidClass.coe_nsmul, map_nsmul]
  have ptH : ∀ N (k : Fin N → Fin N), pt (fun n => (e n).1) N k ∈ H := by
    intro N k
    exact sum_mem fun i _ => nsmul_mem (e _).2 _
  -- the countable set to be avoided
  set x : C := m - c g with hx
  have xD : x ∈ Dg := by rwa [← SetLike.mem_coe, Dcoe]
  set s : L1 := ψ ⟨x, xD⟩ with hs
  set Z0 : Set L1 := range (fun z : H => (⟨π (c z.1), πD _ (cD _ z.2)⟩ : L1)) with hZ0
  have Z0c : Z0.Countable := countable_range _
  obtain ⟨E, Ec, Edense, Eavoid⟩ : ∃ E : Set L1, E.Countable ∧ Dense E ∧ Disjoint E (insert s Z0) := by
    have bad : (insert s Z0).Countable := Z0c.insert s
    have dense : Dense (insert s Z0)ᶜ := by
      have h1 : Dense (⋂ v ∈ insert s Z0, ({v}ᶜ : Set L1)) := by
        refine dense_biInter_of_isOpen (fun v _ => isClosed_singleton.isOpen_compl) bad fun v _ => ?_
        haveI := neBot_nhdsNE v
        exact dense_compl_singleton v
      refine h1.mono fun y hy hyb => ?_
      exact mem_iInter₂.1 hy y hyb rfl
    obtain ⟨E, Esub, Ec, Ed⟩ := (TopologicalSpace.IsSeparable.of_separableSpace
      (insert s Z0 : Set L1)ᶜ).exists_countable_dense_subset
    refine ⟨E, Ec, ?_, Set.disjoint_left.2 fun y hy => Esub hy⟩
    exact dense_closure.1 (dense.mono Ed)
  have Enull : (μ.map ψ) E = 0 := countable_null μ ψ ψc ψs E Ec
  have sE : s ∉ E := fun h => Set.disjoint_left.1 Eavoid h (mem_insert _ _)
  set w : ∀ N, (Fin N → Fin N) → ℝ := fun N _ => wt N with hw
  have pts : ∀ N k, 0 < w N k → ψ (pt eD N k) ∉ E := by
    intro N k _ h
    refine Set.disjoint_left.1 Eavoid h (mem_insert_of_mem _ ⟨⟨_, ptH N k⟩, Subtype.ext ?_⟩)
    show π (c (pt (fun n => (e n).1) N k)) = π (pt eD N k).1
    rw [ptD]
  obtain ⟨A, hApts, hAE, hAfib⟩ := null_holes μ ψ ψc ψs (fun N => Fin N → Fin N) w
    (fun N _ => wt_nonneg N) (fun N k => pt eD N k) (fun f => haar_average μ eD eDd f) E Enull pts s sE
  set AH : Set G := {z | z ∈ H ∧ ∃ hz : c z ∈ Dg, (⟨c z, hz⟩ : Dg) ∈ A} with hAH
  have Aimg : Subtype.val '' A = c '' AH := by
    ext y
    constructor
    · rintro ⟨a, ha, rfl⟩
      obtain ⟨N, k, _, h⟩ := hApts a ha
      have h1 : c (pt (fun n => (e n).1) N k) = a.1 := by rw [← ptD, h]
      refine ⟨_, ⟨ptH N k, cD _ (ptH N k), ?_⟩, h1⟩
      have : (⟨c (pt (fun n => (e n).1) N k), cD _ (ptH N k)⟩ : Dg) = a := Subtype.ext h1
      rwa [this]
    · rintro ⟨z, ⟨_, hz, hA⟩, rfl⟩
      exact ⟨_, hA, rfl⟩
  set K : Set L1 := closure (ψ '' A) with hK
  have Kclosed : IsClosed K := isClosed_closure
  have Kint : interior K = ∅ := by
    by_contra h
    obtain ⟨y, hyi, hyE⟩ := Edense.inter_open_nonempty _ isOpen_interior (nonempty_iff_ne_empty.2 h)
    exact Set.disjoint_left.1 hAE (interior_subset hyi) hyE
  have Kcoe : Subtype.val '' K = closure (π '' (c '' AH)) := by
    have h1 : IsClosedEmbedding (Subtype.val : L1 → L) := L1closed.isClosedEmbedding_subtypeVal
    rw [hK, ← h1.closure_image_eq, image_image, ← Aimg, image_image]
    rfl
  set F : Set G := (fun z => g + z) '' AH with hF
  have mF : m ∈ closure (c '' F) := by
    have h1 : x ∈ closure (c '' AH) := by
      have h2 : (⟨x, xD⟩ : Dg) ∈ closure A := hAfib rfl
      rw [closure_subtype] at h2
      rwa [Aimg] at h2
    have h3 : c '' F = (Homeomorph.addLeft (c g)) '' (c '' AH) := by
      rw [hF, image_image, image_image]
      exact image_congr fun z _ => map_add c g z
    rw [h3, ← (Homeomorph.addLeft (c g)).image_closure]
    refine ⟨x, h1, ?_⟩
    show c g + x = m
    rw [hx, add_sub_cancel]
  have Fcoset : ∀ f ∈ F, f - g ∈ H := by
    rintro _ ⟨z, hz, rfl⟩
    show g + z - g ∈ H
    rw [add_sub_cancel_left]
    exact hz.1
  have Fmiss : ∀ f ∈ F, c f ∉ M := by
    intro f hf h
    have h1 : f ∈ H := h
    have h2 := H.sub_mem h1 (Fcoset f hf)
    rw [sub_sub_cancel] at h2
    exact hg h2
  have Finf : F.Infinite := by
    intro hfin
    rw [(hfin.image c).isClosed.closure_eq] at mF
    obtain ⟨f, hf, h⟩ := mF
    exact Fmiss f hf (h ▸ hm)
  haveI : Infinite F := Finf.to_subtype
  obtain ⟨ea⟩ : Nonempty (ℕ ≃ F) := nonempty_equiv_of_countable
  set a : ℕ → G := fun j => (ea j).1 with ha
  have aF : ∀ j, a j ∈ F := fun j => (ea j).2
  -- the point `z`
  set S : (M.map π) → Set L1 := fun v => {z | ∃ k ∈ K, (v : L) = π (c g) + (z : L) + (k : L)} with hS
  have Sform : ∀ v : (M.map π), S v = ∅ ∨ ∃ d : L1, S v = (fun z : L1 => d - z) ⁻¹' K := by
    intro v
    by_cases h : (v : L) - π (c g) ∈ L1
    · refine Or.inr ⟨⟨_, h⟩, ?_⟩
      ext z
      constructor
      · rintro ⟨k, hk, hv⟩
        have : (⟨_, h⟩ : L1) - z = k := by
          refine Subtype.ext ?_
          show (v : L) - π (c g) - (z : L) = (k : L)
          rw [hv]
          abel
        show (⟨_, h⟩ : L1) - z ∈ K
        rwa [this]
      · intro hz
        refine ⟨_, hz, ?_⟩
        show (v : L) = π (c g) + (z : L) + ((v : L) - π (c g) - (z : L))
        abel
    · refine Or.inl (eq_empty_of_forall_notMem fun z hz => ?_)
      obtain ⟨k, _, hv⟩ := hz
      refine h ?_
      have : (v : L) - π (c g) = (z : L) + (k : L) := by
        rw [hv]
        abel
      rw [this]
      exact L1.add_mem z.2 k.2
  have Sclosed : ∀ v, IsClosed (S v) := by
    intro v
    rcases Sform v with h | ⟨d, h⟩
    · rw [h]
      exact isClosed_empty
    · rw [h]
      exact Kclosed.preimage (continuous_const.sub continuous_id)
  have Sint : ∀ v, interior (S v) = ∅ := by
    intro v
    rcases Sform v with h | ⟨d, h⟩
    · rw [h, interior_empty]
    · have : (fun z : L1 => d - z) = (Homeomorph.subLeft d) := rfl
      rw [h, this, ← (Homeomorph.subLeft d).preimage_interior, Kint, preimage_empty]
  obtain ⟨z, zZ, zS⟩ := hcov S Sclosed Sint Z0 Z0c
  have hbx : ∃ b : ℕ → G, (∀ i, b i ∈ H) ∧ Tendsto (fun i => π (c (b i))) atTop (𝓝 (z : L)) := by
    have h1 : (z : L) ∈ closure ((fun x => π (c x)) '' (H : Set G)) := L1coe ▸ z.2
    obtain ⟨y, hy, yt⟩ := mem_closure_iff_seq_limit.1 h1
    choose b hbH hb using hy
    exact ⟨b, hbH, yt.congr fun n => (hb n).symm⟩
  obtain ⟨b, bH, bz⟩ := hbx
  set Y : Set G := {y | ∃ i j : ℕ, j ≤ i ∧ y = a j + b i} with hY
  have miss : ∀ m' ∈ M, m' ∉ closure (c '' Y) := by
    intro m' hm' hmcl
    have h1 : π m' ∈ closure (π '' (c '' Y)) := image_closure_subset_closure_image πc (mem_image_of_mem π hmcl)
    obtain ⟨y, hy, yt⟩ := mem_closure_iff_seq_limit.1 h1
    have hy' : ∀ n, ∃ i j : ℕ, j ≤ i ∧ π (c (a j + b i)) = y n := by
      intro n
      obtain ⟨_, ⟨_, ⟨i, j, hji, rfl⟩, rfl⟩, h⟩ := hy n
      exact ⟨i, j, hji, h⟩
    choose I J hJI hyb using hy'
    have ht : Tendsto (fun n => π (c (a (J n))) + π (c (b (I n)))) atTop (𝓝 (π m')) := by
      refine yt.congr fun n => ?_
      rw [← hyb n, map_add, map_add]
    have mM' : π m' ∈ M.map π := ⟨m', hm', rfl⟩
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
      have h3 : Tendsto (fun _ : ℕ => π (c (a j0)) + π (c (b i0))) atTop (𝓝 (π m')) := by
        refine (ht.comp φm.tendsto_atTop).congr fun n => ?_
        simp only [Function.comp_apply, (hφ n).1, (hφ n).2]
      have h4 : π (c (a j0)) + π (c (b i0)) = π m' := tendsto_nhds_unique tendsto_const_nhds h3
      have h5 : a j0 + b i0 ∈ H := by
        rw [← hH]
        show π (c (a j0 + b i0)) ∈ M.map π
        rw [map_add, map_add, h4]
        exact mM'
      have h6 := H.sub_mem (H.sub_mem h5 (bH i0)) (Fcoset _ (aF j0))
      have h7 : a j0 + b i0 - b i0 - (a j0 - g) = g := by abel
      rw [h7] at h6
      exact hg h6
    · have hIt : Tendsto I atTop atTop := by
        refine tendsto_atTop.2 fun i1 => ?_
        push Not at hI
        have : ∀ᶠ n in atTop, ∀ i ∈ Iio i1, I n ≠ i :=
          (eventually_all_finite (finite_Iio i1)).2 fun i _ => by
            simpa [not_frequently] using hI i
        refine this.mono fun n hn => ?_
        by_contra hlt
        exact hn _ (not_le.1 hlt) rfl
      have ha_t : Tendsto (fun n => π (c (a (J n)))) atTop (𝓝 (π m' - (z : L))) := by
        refine (ht.sub (bz.comp hIt)).congr fun n => ?_
        simp only [Function.comp_apply, add_sub_cancel_right]
      have h2 : π m' - (z : L) ∈ closure (π '' (c '' F)) := by
        refine mem_closure_of_tendsto ha_t (Eventually.of_forall fun n => ?_)
        exact mem_image_of_mem π (mem_image_of_mem c (aF _))
      have h3 : π '' (c '' F) = (Homeomorph.addLeft (π (c g))) '' (π '' (c '' AH)) := by
        rw [hF, image_image, image_image, image_image, image_image]
        refine image_congr fun w _ => ?_
        show π (c (g + w)) = π (c g) + π (c w)
        rw [map_add, map_add]
      rw [h3, ← (Homeomorph.addLeft (π (c g))).image_closure, ← Kcoe] at h2
      obtain ⟨_, ⟨k, hk, rfl⟩, h4⟩ := h2
      refine zS ⟨π m', mM'⟩ ⟨k, hk, ?_⟩
      show π m' = π (c g) + (z : L) + (k : L)
      have h5 : π (c g) + (k : L) = π m' - (z : L) := h4
      rw [add_right_comm, h5, sub_add_cancel]
  have hA : Yᶜ ∈ vicU (null c M) := by
    rw [mem_vicU_iff, compl_compl]
    exact miss
  have hne : (comap c (𝓝 m) ⊓ 𝓟 F).NeBot := by
    refine inf_principal_neBot_iff.2 fun s hs => ?_
    obtain ⟨t, ht, hts⟩ := mem_comap.1 hs
    obtain ⟨_, hyt, w', hw', rfl⟩ := mem_closure_iff_nhds.1 mF t ht
    exact ⟨w', hts hyt, hw'⟩
  haveI := hne
  set p : Ultrafilter G := Ultrafilter.of (comap c (𝓝 m) ⊓ 𝓟 F) with hp
  have pF : F ∈ p := (Ultrafilter.of_le _).trans inf_le_right (mem_principal_self F)
  have pnull : p ∈ null c M := by
    have h1 : lam c p = m := lam_eq c (tendsto_comap.mono_left ((Ultrafilter.of_le _).trans inf_le_left))
    show lam c p ∈ M
    rw [h1]
    exact hm
  set u : Ultrafilter ℕ := hyperfilter ℕ with hu
  have ule : (u : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  set q : Ultrafilter G := u.map b with hq
  have qle : (q : Filter G) ≤ vicU (null c M) := by
    intro A' hA'
    show b ⁻¹' A' ∈ u
    exact univ_mem' fun i => mem_vic_H c M hA' (b i) (bH i)
  refine ⟨p, pnull, q, qle, fun hpq => ?_⟩
  have h1 : Yᶜ ∈ p + q := hpq hA
  rw [mem_add_iff] at h1
  obtain ⟨f, hf1, hfF⟩ := Ultrafilter.nonempty_of_mem (inter_mem h1 pF)
  obtain ⟨j, hj⟩ : ∃ j, a j = f := by
    refine ⟨ea.symm ⟨f, hfF⟩, ?_⟩
    show (ea (ea.symm ⟨f, hfF⟩)).1 = f
    rw [Equiv.apply_symm_apply]
  have h2 : {i | f + b i ∈ Yᶜ} ∈ u := hf1
  have h3 : {i | j ≤ i} ∈ u := ule (mem_atTop j)
  obtain ⟨i, hi1, hi2⟩ := Ultrafilter.nonempty_of_mem (inter_mem h2 h3)
  exact hi1 ⟨i, j, hi2, by rw [hj]⟩

/-! ### Countable subgroups -/

section Countable

variable {G : Type} [AddCommGroup G]
variable {C : Type} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C] [CompactSpace C] [T2Space C]
variable (c : G →+ C) (M : AddSubgroup C)

/-- A metrizable quotient that separates the points of a countable set. -/
theorem separating_quotient (S : Set C) (hS : S.Countable) (hne : S.Nonempty) :
    ∃ N : AddSubgroup C, IsClosed (N : Set C) ∧ TopologicalSpace.MetrizableSpace (C ⧸ N) ∧
      InjOn (QuotientAddGroup.mk : C → C ⧸ N) S := by
  obtain ⟨f, hf⟩ := hS.exists_eq_range hne
  obtain ⟨N, hN, hm, h⟩ := PG.ReflectFive.exists_quotient S hS (fun n => {f n}) fun _ => isClosed_singleton
  refine ⟨N, hN, hm, fun s hs t ht hst => ?_⟩
  obtain ⟨n, rfl⟩ : t ∈ range f := hf ▸ ht
  exact h n s hs ⟨f n, rfl, hst.symm⟩

theorem not_semigroup_countable_infinite [Countable G] (hc : Function.Injective c) (hd : DenseRange c)
    (hMc : (M : Set C).Countable) (hMi : (M : Set C).Infinite) (hinf : ¬ Finite (G ⧸ Hsub c M)) :
    ∃ p ∈ null c M, ∃ q : Ultrafilter G, (q : Filter G) ≤ vicU (null c M) ∧
      ¬ ((p + q : Ultrafilter G) : Filter G) ≤ vicU (null c M) := by
  classical
  obtain ⟨N, hN, hm, sep⟩ := separating_quotient (range c ∪ (M : Set C)) ((countable_range c).union hMc)
    ⟨0, Or.inr M.zero_mem⟩
  haveI : IsClosed (N : Set C) := hN
  haveI := hm
  letI : MetricSpace (C ⧸ N) := TopologicalSpace.metrizableSpaceMetric _
  letI : MeasurableSpace C := borel C
  haveI : BorelSpace C := ⟨rfl⟩
  letI : MeasurableSpace (C ⧸ N) := borel _
  haveI : BorelSpace (C ⧸ N) := ⟨rfl⟩
  set π : C →+ C ⧸ N := QuotientAddGroup.mk' N with hπ
  have πc : Continuous π := continuous_quotient_mk'
  have πs : Function.Surjective π := QuotientAddGroup.mk'_surjective N
  set μ : Measure C := Measure.addHaarMeasure ⊤ with hμ
  haveI : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self⟩
  have πinj : Function.Injective (π.comp c) := fun a b h =>
    hc (sep (Or.inl (mem_range_self a)) (Or.inl (mem_range_self b)) h)
  have M'coe : ((M.map π : AddSubgroup (C ⧸ N)) : Set (C ⧸ N)) = π '' (M : Set C) := rfl
  have M'i : ((M.map π : AddSubgroup (C ⧸ N)) : Set (C ⧸ N)).Infinite := by
    rw [M'coe]
    exact hMi.image fun a ha b hb h => sep (Or.inr ha) (Or.inr hb) h
  have M'c : ((M.map π : AddSubgroup (C ⧸ N)) : Set (C ⧸ N)).Countable := by
    rw [M'coe]
    exact hMc.image π
  haveI : Infinite (C ⧸ N) := Set.infinite_univ_iff.1 (M'i.mono (subset_univ _))
  have small : #(M.map π) < 𝔠 := lt_of_le_of_lt M'c.le_aleph0 Cardinal.aleph0_lt_continuum
  have H0 : Hsub (π.comp c) (M.map π) = Hsub c M := by
    ext g
    constructor
    · rintro ⟨m, hm', h⟩
      have : m = c g := sep (Or.inr hm') (Or.inl (mem_range_self g)) h
      exact show c g ∈ M from this ▸ hm'
    · intro hg
      exact ⟨c g, hg, rfl⟩
  exact not_semigroup_small_infinite c M hc hd π πc πs πinj μ M'i small
    (countable_null μ π πc πs _ M'c) (H0 ▸ hinf)

theorem not_semigroup_countable_finite [Countable G] [Infinite G] (hc : Function.Injective c)
    (hMc : (M : Set C).Countable) [Finite (G ⧸ Hsub c M)]
    (g : G) (hg : c g ∉ M) (m : C) (hm : m ∈ M) (hmD : m - c g ∈ closure (c '' (Hsub c M : Set G))) :
    ∃ p ∈ null c M, ∃ q : Ultrafilter G, (q : Filter G) ≤ vicU (null c M) ∧
      ¬ ((p + q : Ultrafilter G) : Filter G) ≤ vicU (null c M) := by
  classical
  obtain ⟨N, hN, hmet, sep⟩ := separating_quotient (range c ∪ (M : Set C)) ((countable_range c).union hMc)
    ⟨0, Or.inr M.zero_mem⟩
  haveI : IsClosed (N : Set C) := hN
  haveI := hmet
  letI : MetricSpace (C ⧸ N) := TopologicalSpace.metrizableSpaceMetric _
  letI : MeasurableSpace C := borel C
  haveI : BorelSpace C := ⟨rfl⟩
  letI : MeasurableSpace (C ⧸ N) := borel _
  haveI : BorelSpace (C ⧸ N) := ⟨rfl⟩
  set π : C →+ C ⧸ N := QuotientAddGroup.mk' N with hπ
  have πc : Continuous π := continuous_quotient_mk'
  have πinj : Function.Injective (π.comp c) := fun a b h =>
    hc (sep (Or.inl (mem_range_self a)) (Or.inl (mem_range_self b)) h)
  have H0 : Hsub (π.comp c) (M.map π) = Hsub c M := by
    ext x
    constructor
    · rintro ⟨m', hm', h⟩
      have : m' = c x := sep (Or.inr hm') (Or.inl (mem_range_self x)) h
      exact show c x ∈ M from this ▸ hm'
    · intro hx
      exact ⟨c x, hx, rfl⟩
  refine not_semigroup_small_finite c M hc π πc πinj H0 g hg m hm hmD fun S Sc Si Z Zc => ?_
  haveI : CompactSpace ((Hsub c M).map (π.comp c)).topologicalClosure :=
    isCompact_iff_compactSpace.1 ((Hsub c M).map (π.comp c)).isClosed_topologicalClosure.isCompact
  haveI : Infinite (Hsub c M) := infinite_H c M
  haveI : Infinite ((Hsub c M).map (π.comp c)).topologicalClosure := by
    refine Infinite.of_injective (fun x : Hsub c M =>
      (⟨π (c x.1), ((Hsub c M).map (π.comp c)).le_topologicalClosure ⟨x.1, x.2, rfl⟩⟩ : ((Hsub c M).map (π.comp c)).topologicalClosure)) fun a b h => ?_
    exact Subtype.ext (πinj (congrArg Subtype.val h))
  have M'c : Countable (M.map π) := by
    have : ((M.map π : AddSubgroup (C ⧸ N)) : Set (C ⧸ N)).Countable := hMc.image π
    exact this.to_subtype
  have d1 : Dense (⋂ v : M.map π, (S v)ᶜ) :=
    dense_iInter_of_isOpen (fun v => (Sc v).isOpen_compl)
      fun v => interior_eq_empty_iff_dense_compl.1 (Si v)
  have d2 : IsGδ (⋂ v : M.map π, (S v)ᶜ) := IsGδ.iInter_of_isOpen fun v => (Sc v).isOpen_compl
  have d3 : Dense (⋂ z ∈ Z, ({z}ᶜ : Set ((Hsub c M).map (π.comp c)).topologicalClosure)) :=
    dense_biInter_of_isOpen (fun z _ => isClosed_singleton.isOpen_compl) Zc fun z _ => by
      haveI := neBot_nhdsNE z
      exact dense_compl_singleton z
  have d4 : IsGδ (⋂ z ∈ Z, ({z}ᶜ : Set ((Hsub c M).map (π.comp c)).topologicalClosure)) := IsGδ.biInter_of_isOpen Zc fun z _ => isClosed_singleton.isOpen_compl
  obtain ⟨z, hz1, hz2⟩ := (Dense.inter_of_Gδ d2 d4 d1 d3).nonempty
  refine ⟨z, fun h => ?_, fun v => mem_iInter.1 hz1 v⟩
  exact mem_iInter₂.1 hz2 z h rfl

end Countable

end SmallSix
end PG
