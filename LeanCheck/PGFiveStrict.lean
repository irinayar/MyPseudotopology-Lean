import Mathlib
import LeanCheck.PGFiveBelow

/-!
# PGfive: the three filters of the PG of a countable subgroup of a metrizable compactification (Lean check)

Setting of `PGFiveBelow`, with `C` metrizable, `G` countably infinite, `M` a countably infinite subgroup of `C` and
`c g ∈ M` only for `g = 0`.

* `second_strict` : some vicinity set of `0` contains no set which contains `0` and is open for the modification;
* `first_strict` : some open set of the modification which contains `0` is no neighbourhood of `0` for the finest
  group topology receiving the convergent filters, which is `quo c M.topologicalClosure`;
* `not_pretopological` : the vicinity filter does not converge to `0`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise MeasureTheory
open PG PG.BelowFive

namespace PG
namespace StrictFive

variable {G : Type} [AddCommGroup G]
variable {C : Type} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C] [CompactSpace C] [T2Space C]
  [TopologicalSpace.MetrizableSpace C]
variable (c : G →+ C)

theorem mem_vicinity {M : AddSubgroup C} {O : Set C} (hO : IsOpen O) (hM : (M : Set C) ⊆ O) {A : Set G}
    (h : c ⁻¹' O ⊆ A) : A ∈ sSup (Cm c M) := by
  refine mem_sSup.2 fun F hF => Filter.mem_iff_ultrafilter.2 fun r hr => ?_
  have h1 : c ⁻¹' O ∈ r := tendsto_lam c r (hO.mem_nhds (hM (hF.2 r hr)))
  exact Filter.mem_of_superset h1 h

theorem seq_to (hd : DenseRange c) (k : C) (U : Set C) (hU : IsOpen U) (hk : k ∈ U) :
    ∃ b : ℕ → G, Tendsto (fun n => c (b n)) atTop (𝓝 k) ∧ ∀ n, c (b n) ∈ U := by
  have h1 : k ∈ closure (range c ∩ U) := by
    refine mem_closure_iff.2 fun V hV hkV => ?_
    obtain ⟨y, hy, x, hx⟩ := mem_closure_iff.1 (hd k) (V ∩ U) (hV.inter hU) ⟨hkV, hk⟩
    exact ⟨y, hy.1, ⟨x, hx⟩, hy.2⟩
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 h1
  choose b hb using fun n => (hx n).1
  refine ⟨b, ?_, fun n => ?_⟩
  · simpa only [hb] using hlim
  · rw [hb]
    exact (hx n).2

/-- A sequence of nonzero points of `G` whose images converge to `0`. -/
theorem null_seq (hd : DenseRange c) (hinf : Infinite C) :
    ∃ g : ℕ → G, (∀ n, g n ≠ 0) ∧ Tendsto (fun n => c (g n)) atTop (𝓝 0) := by
  haveI := hinf
  have h0 : (0 : C) ∈ closure (range c \ {0}) := by
    refine mem_closure_iff.2 fun V hV h0V => ?_
    have hne : (𝓝[≠] (0 : C)).NeBot := by
      refine (neBot_iff.2 fun h => ?_)
      have h1 : IsOpen ({0} : Set C) := by
        rw [isOpen_singleton_iff_punctured_nhds]
        exact h
      haveI : DiscreteTopology C := discreteTopology_of_isOpen_singleton_zero h1
      haveI : Finite C := finite_of_compact_of_discrete
      exact not_finite C
    obtain ⟨y, ⟨hyV, hy0⟩⟩ := hne.nonempty_of_mem
      (inter_mem (mem_nhdsWithin_of_mem_nhds (hV.mem_nhds h0V)) self_mem_nhdsWithin)
    have hW : IsOpen (V ∩ {0}ᶜ) := hV.inter isOpen_compl_singleton
    obtain ⟨z, hz, x, hx⟩ := mem_closure_iff.1 (hd y) _ hW ⟨hyV, hy0⟩
    exact ⟨z, hz.1, ⟨x, hx⟩, hz.2⟩
  obtain ⟨x, hx, hlim⟩ := mem_closure_iff_seq_limit.1 h0
  choose g hg using fun n => (hx n).1
  refine ⟨g, fun n h => (hx n).2 ?_, by simpa only [hg] using hlim⟩
  rw [mem_singleton_iff, ← hg, h, map_zero]

theorem closure_uncountable (M : AddSubgroup C) (hM : (M : Set C).Infinite)
    (h : (M.topologicalClosure : Set C).Countable) : False := by
  have h1 := finite_of_countable_closed M.topologicalClosure M.isClosed_topologicalClosure h
  exact hM (h1.subset M.le_topologicalClosure)

theorem second_strict (hd : DenseRange c) (M : AddSubgroup C) (hMc : (M : Set C).Countable)
    (hMi : (M : Set C).Infinite) (hG : ∀ g : G, c g ∈ M → g = 0) :
    ∃ A ∈ sSup (Cm c M), ∀ O ⊆ A, (0 : G) ∈ O → ¬ IsOpenMod (Cm c M) O := by
  classical
  set H : AddSubgroup C := M.topologicalClosure with hH
  have hHc : IsClosed (H : Set C) := M.isClosed_topologicalClosure
  haveI : CompactSpace H := isCompact_iff_compactSpace.1 hHc.isCompact
  have hHinf : Infinite H := by
    by_contra h
    rw [not_infinite_iff_finite] at h
    have h1 : (H : Set C).Finite := Set.finite_coe_iff.1 (inferInstanceAs (Finite H))
    exact hMi (h1.subset M.le_topologicalClosure)
  have hCinf : Infinite C := Infinite.of_injective (fun h : H => (h : C)) Subtype.val_injective
  obtain ⟨g, hg0, hg⟩ := null_seq c hd hCinf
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
  -- neighbourhoods all of whose translates are small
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
  have good : ∀ (i : ℕ) (m : C) (K : Set C), IsCompact K → m ∉ K → ∃ W : Set C, IsOpen W ∧ m ∈ W ∧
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
      refine inter_mem ?_ (hK.isClosed.isOpen_compl.mem_nhds hmK)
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
      have hsub2 : {h : H | z + (h : C) ∈ closure (interior D)} ⊆ (fun h : H => h - h0) ⁻¹' {h : H | (h : C) ∈ W0} := by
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
  -- the state after `j` steps
  let Good : ℕ → Set C → Set C → Prop := fun j K U => IsCompact K ∧ (∀ x ∈ K, x ∉ M) ∧ IsClosed U ∧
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
  have step : ∀ (j : ℕ) (K U : Set C), Good j K U → ∃ (b : ℕ → G) (k m : C) (W : Set C),
      m ∈ M ∧ k = c (g j) + m ∧ Tendsto (fun n => c (b n)) atTop (𝓝 k) ∧ (∀ n, c (b n) ∉ U) ∧
      IsOpen W ∧ ((f j : M) : C) ∈ W ∧ (∀ n, c (b n) ∉ closure W) ∧ (∀ x ∈ K, x ∉ closure W) ∧
      Good (j + 1) (K ∪ insert k (range fun n => c (b n))) (U ∪ closure W) := by
    rintro j K U ⟨hK, hKM, hU, hμU⟩
    -- a point of the coset outside `U`
    have hex : ∃ h : H, c (g j) + (h : C) ∉ U := by
      by_contra hno
      push Not at hno
      have h1 : {h : H | c (g j) + (h : C) ∈ U} = univ := eq_univ_of_forall hno
      have h2 := hμU (c (g j))
      rw [h1, hμ1] at h2
      exact absurd (lt_of_le_of_lt h2 (sum_lt j)) (lt_irrefl 1)
    have hopen : IsOpen {x : C | c (g j) + x ∉ U} :=
      hU.isOpen_compl.preimage (continuous_const_add (c (g j)))
    obtain ⟨h, hh⟩ := hex
    obtain ⟨m, hmo, hmM⟩ := mem_closure_iff.1 (show (h : C) ∈ closure (M : Set C) from h.2) _ hopen hh
    set k : C := c (g j) + m with hk
    have hkM : k ∉ M := by
      intro hk'
      have : c (g j) ∈ M := by
        have := M.sub_mem hk' hmM
        rwa [hk, add_sub_cancel_right] at this
      exact hg0 j (hG _ this)
    have hk0 : k ≠ 0 := fun h0 => hkM (h0 ▸ M.zero_mem)
    obtain ⟨b, hb, hbU⟩ := seq_to c hd k (Uᶜ ∩ {0}ᶜ) (hU.isOpen_compl.inter isOpen_compl_singleton)
      ⟨hmo, hk0⟩
    have hbM : ∀ n, c (b n) ∉ M := by
      intro n hn
      have := hG _ hn
      exact (hbU n).2 (by rw [mem_singleton_iff, this, map_zero])
    set K' : Set C := K ∪ insert k (range fun n => c (b n)) with hK'
    have hK'c : IsCompact K' := hK.union hb.isCompact_insert_range
    have hK'M : ∀ x ∈ K', x ∉ M := by
      rintro x (hx | hx | ⟨n, rfl⟩)
      · exact hKM x hx
      · rw [hx]
        exact hkM
      · exact hbM n
    have hfK : ((f j : M) : C) ∉ K' := fun hc => hK'M _ hc (f j).2
    obtain ⟨W, hWo, hmW, hdisj, hμW⟩ := good j _ K' hK'c hfK
    refine ⟨b, k, m, W, hmM, rfl, hb, fun n => (hbU n).1, hWo, hmW, fun n hc => ?_, fun x hx hc => ?_,
      hK'c, hK'M, hU.union isClosed_closure, fun z => ?_⟩
    · exact Set.disjoint_left.1 hdisj hc (Or.inr (Or.inr ⟨n, rfl⟩))
    · exact Set.disjoint_left.1 hdisj hc (Or.inl hx)
    · have h1 : {h : H | z + (h : C) ∈ U ∪ closure W}
          = {h : H | z + (h : C) ∈ U} ∪ {h : H | z + (h : C) ∈ closure W} := rfl
      rw [h1, Finset.sum_range_succ]
      exact le_trans (measure_union_le _ _) (add_le_add (hμU z) (hμW z))
  choose b k m W hmM hk hb hbU hWo hfW hbW hKW hgood using step
  -- the recursion
  let S : (j : ℕ) → {p : Set C × Set C // Good j p.1 p.2} := fun j =>
    Nat.rec (motive := fun j => {p : Set C × Set C // Good j p.1 p.2})
      ⟨(∅, ∅), isCompact_empty, by simp, isClosed_empty, fun z => by simp⟩
      (fun j s => ⟨(s.1.1 ∪ insert (k j s.1.1 s.1.2 s.2) (range fun n => c (b j s.1.1 s.1.2 s.2 n)),
        s.1.2 ∪ closure (W j s.1.1 s.1.2 s.2)), hgood j s.1.1 s.1.2 s.2⟩) j
  let bb : ℕ → ℕ → G := fun j => b j (S j).1.1 (S j).1.2 (S j).2
  let WW : ℕ → Set C := fun j => W j (S j).1.1 (S j).1.2 (S j).2
  let kk : ℕ → C := fun j => k j (S j).1.1 (S j).1.2 (S j).2
  let mm : ℕ → C := fun j => m j (S j).1.1 (S j).1.2 (S j).2
  have Ssucc1 : ∀ j, (S (j + 1)).1.1 = (S j).1.1 ∪ insert (kk j) (range fun n => c (bb j n)) := fun j => rfl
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
  have avoid : ∀ i n, c (bb i n) ∉ Obig := by
    intro i n hc
    obtain ⟨j, hj⟩ := mem_iUnion.1 hc
    rcases lt_or_ge j i with hji | hij
    · have h1 : closure (WW j) ⊆ (S i).1.2 := by
        refine le_trans ?_ (mono2 (Nat.succ_le_of_lt hji))
        show closure (WW j) ⊆ (S (j + 1)).1.2
        rw [Ssucc2]
        exact subset_union_right
      exact hbU i _ _ (S i).2 n (h1 (subset_closure hj))
    · rcases eq_or_lt_of_le hij with h | h
      · rw [← h] at hj
        exact hbW i _ _ (S i).2 n (subset_closure hj)
      · have h1 : c (bb i n) ∈ (S j).1.1 := by
          refine mono1 (Nat.succ_le_of_lt h) ?_
          show c (bb i n) ∈ (S (i + 1)).1.1
          rw [Ssucc1]
          exact Or.inr (Or.inr ⟨n, rfl⟩)
        exact hKW j _ _ (S j).2 _ h1 (subset_closure hj)
  refine ⟨c ⁻¹' Obig, mem_vicinity c hObo hMOb subset_rfl, fun O hOA h0 hopen => ?_⟩
  have hbeta : @nhds G (beta c) 0 ∈ Cm c M := beta_null c M
  have hO : O ∈ @nhds G (beta c) 0 := by
    haveI := hbeta.1
    exact hopen 0 h0 _ hbeta.1 ((conv_zero _ _).2 hbeta)
  rw [beta_nhds, mem_comap] at hO
  obtain ⟨T, hT, hTO⟩ := hO
  obtain ⟨j, hj⟩ := (hg.eventually_mem hT).exists
  have hgjO : g j ∈ O := hTO hj
  set r : Ultrafilter G := (Ultrafilter.of (atTop : Filter ℕ)).map (bb j) with hr
  have hrk : lam c r = kk j := by
    refine lam_eq c ?_
    rw [hr, Ultrafilter.coe_map, tendsto_map'_iff]
    exact (hb j _ _ (S j).2).mono_left (Ultrafilter.of_le _)
  have hconv : conv (Cm c M) (r : Filter G) (g j) := by
    refine ⟨r.neBot.map _, fun s hs => ?_⟩
    have hs' : s = r.map (fun y => y - g j) := Ultrafilter.coe_le_coe.1 (by rwa [Ultrafilter.coe_map])
    have h1 : lam c s = mm j := by
      refine lam_eq c ?_
      rw [hs', Ultrafilter.coe_map, tendsto_map'_iff]
      have h2 : Tendsto (fun y => c y - c (g j)) (r : Filter G) (𝓝 (kk j - c (g j))) := by
        have := (tendsto_lam c r).sub_const (c (g j))
        rwa [hrk] at this
      have h3 : kk j - c (g j) = mm j := by
        show k j _ _ _ - c (g j) = m j _ _ _
        rw [hk j _ _ (S j).2]
        abel
      rw [h3] at h2
      have he : (c ∘ fun y => y - g j) = fun y => c y - c (g j) := by
        funext y
        simp
      rwa [he]
    rw [h1]
    exact hmM j _ _ (S j).2
  have hOr : O ∈ (r : Filter G) := hopen (g j) hgjO _ r.neBot hconv
  have hrange : range (bb j) ∈ (r : Filter G) := by
    rw [hr, Ultrafilter.coe_map]
    exact mem_map.2 (univ_mem' fun n => ⟨n, rfl⟩)
  obtain ⟨y, hyO, n, hn⟩ := Ultrafilter.nonempty_of_mem (inter_mem (f := (r : Filter G)) hOr hrange)
  have h1 : y ∈ c ⁻¹' Obig := hOA hyO
  rw [← hn] at h1
  exact avoid j n h1

theorem first_strict [Countable G] (hd : DenseRange c) (M : AddSubgroup C) (hMc : (M : Set C).Countable)
    (hMi : (M : Set C).Infinite) (hG : ∀ g : G, c g ∈ M → g = 0) :
    ∃ O : Set G, IsOpenMod (Cm c M) O ∧ (0 : G) ∈ O ∧ O ∉ @nhds G (quo c M.topologicalClosure) 0 := by
  set H : AddSubgroup C := M.topologicalClosure with hH
  have hHc : IsClosed (H : Set C) := M.isClosed_topologicalClosure
  have hex : ∃ h ∈ H, h ∉ (M : Set C) + range c := by
    by_contra hno
    push Not at hno
    have hcount : ((M : Set C) + range c).Countable := hMc.image2 (countable_range c) _
    exact closure_uncountable M hMi (hcount.mono fun x hx => hno x hx)
  obtain ⟨h, hhH, hh⟩ := hex
  have hh0 : h ≠ 0 := fun e => hh ⟨0, M.zero_mem, 0, ⟨0, map_zero c⟩, by rw [e]; exact add_zero 0⟩
  obtain ⟨b, hb, hbU⟩ := seq_to c hd h {0}ᶜ isOpen_compl_singleton hh0
  refine ⟨(range b)ᶜ, ?_, ?_, ?_⟩
  · intro x hx F hF hconv
    refine Filter.mem_iff_ultrafilter.2 fun r hr => ?_
    refine Ultrafilter.compl_mem_iff_notMem.2 fun hrange => ?_
    have h1 : lam c (r.map fun y => y - x) ∈ M :=
      hconv.2 _ (by rw [Ultrafilter.coe_map]; exact Filter.map_mono hr)
    have h2 : lam c r - c x ∈ M := by
      have h3 : lam c (r.map fun y => y - x) = lam c r - c x := by
        refine lam_eq c ?_
        rw [Ultrafilter.coe_map, tendsto_map'_iff]
        have he : (c ∘ fun y => y - x) = fun y => c y - c x := by
          funext y
          simp
        rw [he]
        exact (tendsto_lam c r).sub_const (c x)
      rwa [h3] at h1
    by_cases hfin : ∃ n, r = pure (b n)
    · obtain ⟨n, hn⟩ := hfin
      rw [hn, lam_pure, ← map_sub] at h2
      have h3 := sub_eq_zero.1 (hG _ h2)
      exact hx ⟨n, h3⟩
    · have hfree : (r : Filter G) ≤ Filter.map b atTop := by
        intro s hs
        obtain ⟨N, hN⟩ := mem_atTop_sets.1 (mem_map.1 hs)
        have hfs : (b '' Iio N).Finite := (finite_Iio N).image b
        have h4 : b '' Iio N ∉ r := fun hm => by
          obtain ⟨z, ⟨n, _, hz⟩, hrz⟩ := Ultrafilter.eq_pure_of_finite_mem hfs hm
          exact hfin ⟨n, by rw [hrz, hz]⟩
        refine Filter.mem_of_superset (inter_mem hrange (Ultrafilter.compl_mem_iff_notMem.2 h4)) ?_
        rintro y ⟨⟨n, rfl⟩, hy⟩
        refine hN n (not_lt.1 fun hlt => hy ⟨n, hlt, rfl⟩)
      have h5 : lam c r = h := by
        refine lam_eq c (Filter.Tendsto.mono_left ?_ hfree)
        rw [tendsto_map'_iff]
        exact hb
      rw [h5] at h2
      refine hh ⟨h - c x, h2, c x, ⟨x, rfl⟩, sub_add_cancel h (c x)⟩
  · rintro ⟨n, hn⟩
    exact hbU n (by rw [hn, map_zero]; rfl)
  · intro hmem
    set r : Ultrafilter G := (Ultrafilter.of (atTop : Filter ℕ)).map b with hr
    have hrh : lam c r = h := by
      refine lam_eq c ?_
      rw [hr, Ultrafilter.coe_map, tendsto_map'_iff]
      exact hb.mono_left (Ultrafilter.of_le _)
    have h1 : (r : Filter G) ≤ @nhds G (quo c H) 0 :=
      (le_quo_nhds_iff c H hHc r).2 (hrh ▸ hhH)
    have h2 : range b ∈ (r : Filter G) := by
      rw [hr, Ultrafilter.coe_map]
      exact mem_map.2 (univ_mem' fun n => ⟨n, rfl⟩)
    obtain ⟨y, hy1, hy2⟩ := Ultrafilter.nonempty_of_mem (inter_mem (f := (r : Filter G)) (h1 hmem) h2)
    exact hy1 hy2

theorem not_pretopological (hd : DenseRange c) (M : AddSubgroup C) (hMc : (M : Set C).Countable)
    (hMi : (M : Set C).Infinite) : sSup (Cm c M) ∉ Cm c M := by
  intro hV
  set X : Set (Ultrafilter G) := {r | (r : Filter G) ≤ sSup (Cm c M)} with hX
  have hXc : IsClosed X := by
    have : X = ⋂ A ∈ (sSup (Cm c M) : Filter G).sets, {r : Ultrafilter G | A ∈ r} := by
      ext r
      simp only [hX, mem_setOf_eq, mem_iInter, Filter.mem_sets]
      exact ⟨fun h A hA => h hA, fun h A hA => h A hA⟩
    rw [this]
    exact isClosed_biInter fun A _ => ultrafilter_isClosed_basic A
  have hlam : ∀ r : Ultrafilter G, lam c r = Ultrafilter.extend c r := by
    intro r
    refine lam_eq c ?_
    have := (continuous_ultrafilter_extend c).tendsto r
    exact (ultrafilter_extend_eq_iff.1 rfl)
  have hclosed : IsClosed (Ultrafilter.extend c '' X) :=
    (hXc.isCompact.image (continuous_ultrafilter_extend c)).isClosed
  have hsub : (M : Set C) ⊆ Ultrafilter.extend c '' X := by
    intro k hk
    obtain ⟨r, hr⟩ := exists_lam c hd k
    refine ⟨r, ?_, by rw [← hlam, hr]⟩
    have h1 : (r : Filter G) ∈ Cm c M := ⟨r.neBot, fun s hs => by
      rw [Ultrafilter.coe_le_coe.1 hs, hr]
      exact hk⟩
    exact le_sSup h1
  have himg : Ultrafilter.extend c '' X ⊆ (M : Set C) := by
    rintro _ ⟨r, hr, rfl⟩
    rw [← hlam]
    exact hV.2 r hr
  have heq : Ultrafilter.extend c '' X = (M : Set C) := Subset.antisymm himg hsub
  have hMclosed : IsClosed (M : Set C) := heq ▸ hclosed
  exact hMi (finite_of_countable_closed M hMclosed hMc)

end StrictFive
end PG
