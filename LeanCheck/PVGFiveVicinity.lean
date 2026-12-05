import Mathlib
import LeanCheck.PVGNotGroup
import LeanCheck.PVGNotGroupPos

/-!
# The vicinity filter of the lacunary PVG and of the lacunary group (Lean check)

`s_n = 2^(n²)`, `S` the set of the `± s_n` and `0`, `I_S` (`IS`) the ideal of the subsets of the sets
`[-m, m] + a₁ S + … + a_k S`, and `I_Z` (`IZ`) the same with integers `a_i`.

For an ideal `I` the vicinity filter at `0` of the convergence "Bohr convergent and with a member
in `I`" consists of the sets `A` with `0 ∉ cl_B (J \ A)` for every `J ∈ I`, and `U` is open for the
topological modification when `cl_B (J \ U)` does not meet `U` for any `J ∈ I`.

* `vicinity_ne_nhds`: for every ideal `I ⊆ IS` with the sets used, some member of the vicinity filter
  contains no open set around `0`.
* `vicinity_ne_nhds_IS`: the case of the lacunary PVG, in terms of `lacConv` and `modTop`.
* `vicinity_ne_nhds_IZ`: the case of the integer ideal.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

open Filter Topology Set Pointwise
open scoped Classical

namespace PVG
namespace Lac
open Q95

/-- `s_p - s_q + 3^p (s_n - s_m)` with the indices `3p + 4 ≤ n < m` far out. -/
def Cpq (p q : ℕ) : Set ℝ :=
  {y | ∃ n m : ℕ, MM p ≤ n ∧ n < m ∧ y = sS p - sS q + cc p * (sS n - sS m)}

/-- The set whose complement lies in the vicinity filter. -/
def Cvic : Set ℝ := {y | ∃ p q : ℕ, 1 ≤ q ∧ q < p ∧ y ∈ Cpq p q}

lemma sS_sub_ne_zero {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p) : sS p - sS q ≠ 0 := by
  have h1 := eight_le_sS hq hqp
  have h2 := sS_pos q
  intro h
  linarith

/-- `0` is not in the Bohr closure of one of the sets `Cpq`. -/
lemma zero_notMem_closure_Cpq {p q : ℕ} (hq : 1 ≤ q) (hqp : q < p) :
    (0 : ℝ) ∉ @closure ℝ bohrTop (Cpq p q) := by
  classical
  intro h0
  let tB : TopologicalSpace ℝ := bohrTop
  have hind : @Topology.IsInducing ℝ K tB _ e := ⟨rfl⟩
  have hx' : e 0 ∈ closure (e '' Cpq p q) := by
    have := hind.closure_eq_preimage_closure_image (Cpq p q)
    rw [this] at h0
    exact h0
  obtain ⟨U, hUmem, hUle⟩ := mem_closure_iff_ultrafilter.1 hx'
  set u : ℝ := sS p - sS q with hu
  set c : ℝ := cc p with hc
  have hc0 : c ≠ 0 := (cc_pos p).ne'
  have hu0 : u ≠ 0 := sS_sub_ne_zero hq hqp
  set g : ℕ × ℕ → K := fun r => e (u + c * (sS r.1 - sS r.2)) with hg
  set s0 : Set (ℕ × ℕ) := {r | MM p ≤ r.1 ∧ r.1 < r.2} with hs0
  have hne : (Filter.comap g (U : Filter K) ⊓ 𝓟 s0).NeBot := by
    rw [Filter.inf_principal_neBot_iff]
    intro W hW
    obtain ⟨t, ht, htW⟩ := Filter.mem_comap.1 hW
    have hmem : t ∩ e '' Cpq p q ∈ (U : Filter K) := Filter.inter_mem ht hUmem
    obtain ⟨z, hzt, y, hyC, rfl⟩ := Filter.nonempty_of_mem hmem
    obtain ⟨n, m, hn, hnm, rfl⟩ := hyC
    exact ⟨(n, m), htW hzt, hn, hnm⟩
  set V : Ultrafilter (ℕ × ℕ) := Ultrafilter.of (Filter.comap g (U : Filter K) ⊓ 𝓟 s0) with hV
  have hVle : (V : Filter (ℕ × ℕ)) ≤ Filter.comap g (U : Filter K) ⊓ 𝓟 s0 := Ultrafilter.of_le _
  have hPmem : s0 ∈ (V : Filter (ℕ × ℕ)) :=
    hVle (Filter.mem_inf_of_right (Filter.mem_principal_self _))
  have htend : Tendsto g (V : Filter (ℕ × ℕ)) (𝓝 (e 0)) :=
    (Filter.tendsto_iff_comap.2 (hVle.trans inf_le_left)).mono_right hUle
  have hP : ∀ᶠ r in (V : Filter (ℕ × ℕ)), MM p ≤ r.1 ∧ r.1 < r.2 := hPmem
  have hmain : ∀ n m : ℕ, MM p ≤ n → n < m → u + c * (sS n - sS m) ≠ 0 := by
    intro n m hn hnm
    have hp1 : 1 ≤ p := by omega
    have hMM : MM p = 3 * p + 4 := rfl
    exact pos_ne_zero (i := p) hp1 (p1 := p) (p2 := q) (p3 := n) (p4 := m) hp1 (by omega)
      (by omega) hnm
  set Z1 : Ultrafilter ℕ := V.map (fun r => r.1) with hZ1
  set Z2 : Ultrafilter ℕ := V.map (fun r => r.2) with hZ2
  by_cases hZ2f : Free Z2
  swap
  · obtain ⟨m0, hm0⟩ := not_free_iff hZ2f
    have hm : ∀ᶠ r in (V : Filter (ℕ × ℕ)), r.2 = m0 := by
      have h1 : ({m0} : Set ℕ) ∈ ((Z2 : Ultrafilter ℕ) : Filter ℕ) := by
        rw [hm0]; exact Filter.mem_pure.2 rfl
      rw [hZ2, Ultrafilter.coe_map, Filter.mem_map] at h1
      exact h1
    set T : Set (ℕ × ℕ) := (fun n => (n, m0)) '' Set.Iic m0 with hT
    have hTmem : T ∈ (V : Filter (ℕ × ℕ)) := by
      filter_upwards [hm, hP] with r h1 h2
      refine ⟨r.1, ?_, ?_⟩
      · simp only [Set.mem_Iic]
        omega
      · show (r.1, m0) = r
        rw [← h1]
    obtain ⟨a, _, ha⟩ := Ultrafilter.eq_pure_of_finite_mem ((Set.finite_Iic m0).image _) hTmem
    have hPa : MM p ≤ a.1 ∧ a.1 < a.2 := by
      have : s0 ∈ ((pure a : Ultrafilter _) : Filter _) := ha ▸ hPmem
      simpa [hs0] using this
    rw [ha, Ultrafilter.coe_pure] at htend
    have h1 : g a = e 0 :=
      tendsto_nhds_unique ((tendsto_pure_pure g a).mono_right (pure_le_nhds _)) htend
    exact hmain a.1 a.2 hPa.1 hPa.2 (e_injective' h1)
  have h2 : Tendsto (fun r : ℕ × ℕ => e (sS r.2)) (V : Filter (ℕ × ℕ)) (𝓝 (L sS Z2)) := by
    have h := tendsto_L sS Z2
    rw [hZ2, Ultrafilter.coe_map, tendsto_map'_iff] at h
    exact h
  have h1 : Tendsto (fun r : ℕ × ℕ => e (sS r.1)) (V : Filter (ℕ × ℕ)) (𝓝 (L sS Z1)) := by
    have h := tendsto_L sS Z1
    rw [hZ1, Ultrafilter.coe_map, tendsto_map'_iff] at h
    exact h
  have hlim : e u + c • L sS Z1 - c • L sS Z2 = 0 := by
    have h3 : Tendsto g (V : Filter (ℕ × ℕ)) (𝓝 (e u + c • L sS Z1 - c • L sS Z2)) := by
      have h4 : g = fun r : ℕ × ℕ => e u + c • e (sS r.1) - c • e (sS r.2) := by
        funext r
        have h5 : u + c * (sS r.1 - sS r.2) = u + c * sS r.1 - c * sS r.2 := by ring
        simp only [hg]
        rw [h5, e_sub, e_add, ← smul_e, ← smul_e]
      rw [h4]
      exact (tendsto_const_nhds.add (((continuous_smul_const c).tendsto _).comp h1)).sub
        (((continuous_smul_const c).tendsto _).comp h2)
    have h6 := tendsto_nhds_unique h3 htend
    rwa [e_zero] at h6
  have hneg : e (-u) = -e u := by
    have h := e_sub 0 u
    rwa [zero_sub, e_zero, zero_sub] at h
  have hns : ∀ κ : K, (-c) • κ = -(c • κ) := fun κ => neg_smul c κ
  have hrel : c • L sS Z1 + (-c) • L sS Z2 = e (-u) := by
    rw [hneg, hns, ← sub_eq_add_neg]
    refine eq_neg_of_add_eq_zero_left ?_
    rw [← hlim]
    abel
  have h00 : ∀ κ : K, (0 : ℝ) • κ = 0 := fun κ => zero_smul ℝ κ
  by_cases hZ1f : Free Z1
  · by_cases heq : Z1 = Z2
    · rw [heq] at hrel
      have h0 : c • L sS Z2 + (-c) • L sS Z2 = 0 := by
        rw [hns, add_neg_cancel]
      rw [h0] at hrel
      have h7 : e (-u) = e 0 := by rw [← hrel, e_zero]
      exact hu0 (neg_eq_zero.1 (e_injective' h7))
    · have h8 := indep4 Z1 Z2 Z1 Z1 hZ1f hZ2f hZ1f hZ1f c (-c) 0 0 (-u)
        (by rw [h00, add_zero, add_zero]; exact hrel) Z1 (by simp)
      simp [heq] at h8
      exact hc0 h8
  · obtain ⟨a, ha⟩ := not_free_iff hZ1f
    rw [ha, L_pure] at hrel
    have h9 : (-c) • L sS Z2 = e (-u - c * sS a) := by
      rw [e_sub, ← smul_e, ← hrel]
      abel
    have h8 := indep4 Z2 Z2 Z2 Z2 hZ2f hZ2f hZ2f hZ2f (-c) 0 0 0 (-u - c * sS a)
      (by rw [h00, add_zero, add_zero, add_zero]; exact h9) Z2 (by simp)
    simp at h8
    exact hc0 h8

/-- Two terms of a sequence in a compact group have a difference in a neighbourhood of `0`, with both
indices beyond a given bound. -/
lemma close_pair (x : ℕ → K) {Y : Set K} (hY : Y ∈ 𝓝 (0 : K)) (N : ℕ) :
    ∃ n m : ℕ, N ≤ n ∧ n < m ∧ x n - x m ∈ Y := by
  obtain ⟨κ, hκ⟩ := exists_clusterPt_of_compactSpace (Filter.map x atTop)
  have h1 : Tendsto (fun r : K × K => r.1 - r.2) (𝓝 (κ, κ)) (𝓝 (κ - κ)) :=
    continuous_sub.tendsto (κ, κ)
  rw [sub_self] at h1
  have h2 := h1 hY
  rw [nhds_prod_eq, Filter.mem_map, mem_prod_self_iff] at h2
  obtain ⟨W, hW, hWsub⟩ := h2
  have h3 : ∀ M, ∃ k ≥ M, x k ∈ W := by
    have h4 : MapClusterPt κ atTop x := hκ
    have h5 := h4.frequently hW
    intro M
    obtain ⟨k, hk, hkW⟩ := (frequently_atTop.1 h5) M
    exact ⟨k, hk, hkW⟩
  obtain ⟨n, hn, hnW⟩ := h3 N
  obtain ⟨m, hm, hmW⟩ := h3 (n + 1)
  exact ⟨n, m, hn, by omega, hWsub (Set.mk_mem_prod hnW hmW)⟩

/-- Some member of the vicinity filter contains no set that is open around `0` for the
modification, for every ideal inside `IS` that has the sets used here. -/
theorem vicinity_ne_nhds (I : Set (Set ℝ)) (hsub : ∀ J ∈ I, J ∈ IS) (h1 : Jc 1 ∈ I)
    (h2 : ∀ i a b : ℕ, 1 ≤ a → 1 ≤ b → (fun w => (sS a - sS b) + w) '' Jc (cc i) ∈ I) :
    ∃ A : Set ℝ, (∀ J ∈ I, (0 : ℝ) ∉ @closure ℝ bohrTop (J \ A)) ∧
      ∀ V : Set ℝ, (∀ J ∈ I, @closure ℝ bohrTop (J \ V) ∩ V = ∅) → (0 : ℝ) ∈ V → ¬ V ⊆ A := by
  classical
  let tB : TopologicalSpace ℝ := bohrTop
  refine ⟨Cvicᶜ, fun J hJ => ?_, fun V hV h0V hVA => ?_⟩
  · obtain ⟨m0, l, hJsub⟩ := hsub J hJ
    obtain ⟨i0, hi0⟩ := pos_not_mem_piece m0 l
    have hs : J \ Cvicᶜ ⊆ ⋃ p : Fin i0, ⋃ q : Fin p.1, {y | 1 ≤ q.1 ∧ y ∈ Cpq p.1 q.1} := by
      rintro y ⟨hyJ, hyC⟩
      have hyC' : y ∈ Cvic := by simpa using hyC
      obtain ⟨p, q, hq, hqp, n, m, hn, hnm, rfl⟩ := hyC'
      have hMM : MM p = 3 * p + 4 := rfl
      have hlt : p < i0 := by
        by_contra hge
        exact hi0 p (not_lt.1 hge) p q n m (by omega) (by omega) hnm (by omega) hn (hJsub hyJ)
      exact mem_iUnion.2 ⟨⟨p, hlt⟩, mem_iUnion.2 ⟨⟨q, hqp⟩, hq, n, m, hn, hnm, rfl⟩⟩
    intro h
    have h3 := closure_mono hs h
    rw [closure_iUnion_of_finite] at h3
    obtain ⟨p, hp⟩ := mem_iUnion.1 h3
    rw [closure_iUnion_of_finite] at hp
    obtain ⟨q, hq⟩ := mem_iUnion.1 hp
    by_cases hq1 : 1 ≤ q.1
    · refine zero_notMem_closure_Cpq hq1 q.2 (closure_mono ?_ hq)
      exact fun y hy => hy.2
    · have h4 : {y : ℝ | 1 ≤ q.1 ∧ y ∈ Cpq p.1 q.1} = ∅ := by
        ext y
        simp [hq1]
      rw [h4, closure_empty] at hq
      exact hq
  · -- local Bohr neighbourhoods inside `V`
    have loc : ∀ x ∈ V, ∀ J ∈ I, ∃ N ∈ @nhds ℝ bohrTop x, ∀ z ∈ J, z ∈ N → z ∈ V := by
      intro x hx J hJ
      have h3 : x ∉ closure (J \ V) := by
        intro h
        have : x ∈ closure (J \ V) ∩ V := ⟨h, hx⟩
        rw [hV J hJ] at this
        exact this
      refine ⟨(closure (J \ V))ᶜ, isClosed_closure.isOpen_compl.mem_nhds h3, fun z hz hzN => ?_⟩
      by_contra hzV
      exact hzN (subset_closure ⟨hz, hzV⟩)
    have pre : ∀ x : ℝ, ∀ N ∈ @nhds ℝ bohrTop x, ∃ Y ∈ 𝓝 (e x), e ⁻¹' Y ⊆ N := by
      intro x N hN
      rw [nhds_bohr] at hN
      exact Filter.mem_comap.1 hN
    obtain ⟨N0, hN0, hN0V⟩ := loc 0 h0V (Jc 1) h1
    obtain ⟨Y0, hY0, hY0N⟩ := pre 0 N0 hN0
    rw [e_zero] at hY0
    -- two indices `q < p` with `s_p - s_q` close to `0`
    have hneg : (fun z : K => -z) ⁻¹' Y0 ∈ 𝓝 (0 : K) :=
      continuous_neg.continuousAt.preimage_mem_nhds (by rwa [neg_zero])
    obtain ⟨q, p, hq, hqp, hpq⟩ := close_pair (fun k => e (sS k)) hneg 1
    set u : ℝ := sS p - sS q with hu
    have hpq' : e u ∈ Y0 := by
      have h3 : e u = -(e (sS q) - e (sS p)) := by rw [hu, e_sub, neg_sub]
      rw [h3]
      exact hpq
    have huJ : u ∈ Jc 1 := ⟨p, q, by omega, hq, by rw [one_mul]⟩
    have huV : u ∈ V := hN0V u huJ (hY0N hpq')
    -- a point of `Cvic` in `V`
    have hp1 : 1 ≤ p := by omega
    obtain ⟨N1, hN1, hN1V⟩ := loc u huV _ (h2 p p q hp1 hq)
    obtain ⟨Y1, hY1, hY1N⟩ := pre u N1 hN1
    have hY1' : (fun z : K => e u + z) ⁻¹' Y1 ∈ 𝓝 (0 : K) :=
      (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds (by simpa using hY1)
    obtain ⟨n, m, hn, hnm, hnmY⟩ := close_pair (fun k => cc p • e (sS k)) hY1' (MM p)
    set w : ℝ := cc p * (sS n - sS m) with hw
    have hwJ : w ∈ Jc (cc p) := by
      have hMM : MM p = 3 * p + 4 := rfl
      exact ⟨n, m, by omega, by omega, rfl⟩
    have hy1 : e (u + w) ∈ Y1 := by
      have h3 : e (u + w) = e u + (cc p • e (sS n) - cc p • e (sS m)) := by
        rw [e_add, hw, e_mul_sub]
      rw [h3]
      exact hnmY
    have hyV : u + w ∈ V := hN1V (u + w) ⟨w, hwJ, rfl⟩ (hY1N hy1)
    have hyC : u + w ∈ Cvic := ⟨p, q, hq, hqp, n, m, hn, hnm, rfl⟩
    exact hVA hyV hyC

/-- The translates used belong to `IS`, with the coefficients `1, -1, c, -c`. -/
lemma translate_Jc_subset (c : ℝ) (a b : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    (fun w => (sS a - sS b) + w) '' Jc c ⊆ Icc (-(0 : ℝ)) 0 + sumSet [1, -1, c, -c] := by
  rintro _ ⟨_, ⟨n, m, hn, hm, rfl⟩, rfl⟩
  refine ⟨0, ⟨by simp, by simp⟩,
    1 * sS a + ((-1) * sS b + (c * sS n + ((-c) * sS m + 0))), ?_, by ring⟩
  refine ⟨1 * sS a, ⟨sS a, Sset_mem_pos ha, rfl⟩, _, ?_, rfl⟩
  refine ⟨(-1) * sS b, ⟨sS b, Sset_mem_pos hb, rfl⟩, _, ?_, rfl⟩
  refine ⟨c * sS n, ⟨sS n, Sset_mem_pos hn, rfl⟩, _, ?_, rfl⟩
  exact ⟨(-c) * sS m, ⟨sS m, Sset_mem_pos hm, rfl⟩, 0, rfl, rfl⟩

/-- The ideal with integer coefficients. -/
def IZ : Set (Set ℝ) :=
  {J | ∃ (m0 : ℝ) (l : List ℝ), (∀ a ∈ l, ∃ k : ℤ, a = k) ∧ J ⊆ Icc (-m0) m0 + sumSet l}

lemma IZ_sub_IS : ∀ J ∈ IZ, J ∈ IS := by
  rintro J ⟨m0, l, -, h⟩
  exact ⟨m0, l, h⟩

/-- The integer ideal: some member of the vicinity filter contains no open set around `0`. -/
theorem vicinity_ne_nhds_IZ :
    ∃ A : Set ℝ, (∀ J ∈ IZ, (0 : ℝ) ∉ @closure ℝ bohrTop (J \ A)) ∧
      ∀ V : Set ℝ, (∀ J ∈ IZ, @closure ℝ bohrTop (J \ V) ∩ V = ∅) → (0 : ℝ) ∈ V → ¬ V ⊆ A := by
  refine vicinity_ne_nhds IZ IZ_sub_IS ?_ fun i a b ha hb => ?_
  · refine ⟨0, [1, -1], ?_, ?_⟩
    · intro x hx
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      · exact ⟨1, by norm_num⟩
      · exact ⟨-1, by norm_num⟩
    · rintro z ⟨a, b, ha, hb, rfl⟩
      refine ⟨0, ⟨by simp, by simp⟩, 1 * sS a + ((-1) * sS b + 0), ?_, by ring⟩
      refine ⟨1 * sS a, ⟨sS a, Sset_mem_pos ha, rfl⟩, (-1) * sS b + 0, ?_, rfl⟩
      exact ⟨(-1) * sS b, ⟨sS b, Sset_mem_pos hb, rfl⟩, 0, rfl, rfl⟩
  · have hcc : ∃ k : ℤ, cc i = k := ⟨3 ^ i, by unfold cc; push_cast; ring⟩
    refine ⟨0, [1, -1, cc i, -cc i], ?_, translate_Jc_subset (cc i) a b ha hb⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl
    · exact ⟨1, by norm_num⟩
    · exact ⟨-1, by norm_num⟩
    · exact hcc
    · obtain ⟨k, hk⟩ := hcc
      exact ⟨-k, by rw [hk]; push_cast; ring⟩

/-- The lacunary PVG: its vicinity filter at `0` is not the neighbourhood filter of its topological
modification. -/
theorem vicinity_ne_nhds_IS :
    ∃ A : Set ℝ, (∀ F : Filter ℝ, lacConv F 0 → A ∈ F) ∧
      ∀ V : Set ℝ, @IsOpen ℝ (modTop lacConv) V → (0 : ℝ) ∈ V → ¬ V ⊆ A := by
  obtain ⟨A, hA, hV⟩ := vicinity_ne_nhds IS (fun J h => h) (Jc_mem_IS 1) fun i a b ha hb =>
    ⟨0, [1, -1, cc i, -cc i], translate_Jc_subset (cc i) a b ha hb⟩
  refine ⟨A, fun F hF => ?_, fun V hVo h0 => hV V ?_ h0⟩
  · obtain ⟨hB, J, hJF, hJ⟩ := hF
    have h1 := hA J hJ
    have h2 : (closure[bohrTop] (J \ A))ᶜ ∈ @nhds ℝ bohrTop 0 := by
      let tB : TopologicalSpace ℝ := bohrTop
      exact isClosed_closure.isOpen_compl.mem_nhds h1
    refine Filter.mem_of_superset (Filter.inter_mem (hB h2) hJF) fun x hx => ?_
    by_contra hxA
    exact hx.1 (@subset_closure ℝ bohrTop (J \ A) x ⟨hx.2, hxA⟩)
  · exact (@mem_modTop_iff ℝ _ _ bohrTop bohr_isTopologicalAddGroup bohr_constSMul IS V).1 hVo

end Lac
end PVG
