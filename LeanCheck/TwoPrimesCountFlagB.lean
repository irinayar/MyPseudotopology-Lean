import LeanCheck.TwoPrimesCountBase

/-!
# TwoPrimes: the step of the descent, second case

The classes of the coordinate forms when a difference does not lie in the span.
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

/-- The classes of the coordinate forms modulo the forms of the `u`, when a difference does not
lie in their span. -/
lemma flagB {s h h' : ℕ} (hs0 : 0 < s) (bs : Fin h → Fin s) (θ : Fin h → ℚ)
    (W : Submodule ℚ (Fin (s + h) → ℚ)) (tt : Fin h' → Fin h)
    (hgli : LinearIndependent ℚ fun a => (pgF s h (tt a)).comp W.subtype)
    (hgsp : Submodule.span ℚ (Set.range fun a => (pgF s h (tt a)).comp W.subtype)
      = Submodule.span ℚ (Set.range fun t => (pgF s h t).comp W.subtype))
    (hones : Fin.append (fun _ : Fin s => (1 : ℚ)) (fun _ : Fin h => (0 : ℚ)) ∈ W) (is i0 : Fin s)
    (hFH : (FlF bs θ is i0).comp W.subtype
      ∉ Submodule.span ℚ (Set.range fun t => (pgF s h t).comp W.subtype)) :
    ∃ (k : ℕ) (lev : Fin s → Fin k) (ig : Fin k → Fin s) (t0 : Fin k), 2 ≤ k ∧
      Module.finrank ℚ W = h' + k ∧ (∀ t, lev (ig t) = t) ∧
      (∀ ir : Fin k → Fin s, (∀ t, lev (ir t) = t) →
        LinearIndependent ℚ fun a : Fin (h' + k) =>
          (Fin.append (fun a => pgF s h (tt a)) (fun t => pfF s h (ir t)) a).comp W.subtype) ∧
      LinearIndependent ℚ fun a : Fin (h' + k) =>
        (Fin.append (fun a => pgF s h (tt a))
          (fun t => if t = t0 then pfF s h (ig t0) else FlF bs θ (ig t) (ig t0)) a).comp W.subtype := by
  classical
  set gW : Fin h → Module.Dual ℚ W := fun t => (pgF s h t).comp W.subtype with hgW
  set H0 : Submodule ℚ (Module.Dual ℚ W) := Submodule.span ℚ (Set.range gW) with hH0
  have hθH : ∀ i, (pthF bs θ i).comp W.subtype ∈ H0 := by
    intro i
    have e1 : (pthF bs θ i).comp W.subtype = ∑ t ∈ univ.filter (fun t => bs t = i), θ t • gW t := by
      refine LinearMap.ext fun z => ?_
      simp only [pthF, hgW, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.sum_apply,
        LinearMap.smul_apply]
    rw [e1]
    exact Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self t))
  have hgli' : LinearIndependent ℚ (gW ∘ tt) := hgli
  have hHrank : Module.finrank ℚ H0 = h' := by
    have h1 : H0 = Submodule.span ℚ (Set.range (gW ∘ tt)) := hgsp.symm
    rw [h1, finrank_span_eq_card hgli', Fintype.card_fin]
  set F : (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := FlF bs θ is i0 with hFl
  have hFH' : ¬F.comp W.subtype ∈ H0 := hFH
  set pf : Fin s → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := fun i => pfF s h i with hpf
  set pg : Fin h → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := fun t => pgF s h t with hpg
  set Fl : Fin s → Fin s → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := fun i j => FlF bs θ i j with hFlf
  set fW : Fin s → Module.Dual ℚ W := fun i => (pf i).comp W.subtype with hfW
  have hFmod : ∀ i j, (Fl i j).comp W.subtype - (fW i - fW j) ∈ H0 := by
    intro i j
    have e1 : (Fl i j).comp W.subtype - (fW i - fW j)
        = (pthF bs θ i).comp W.subtype - (pthF bs θ j).comp W.subtype := by
      refine LinearMap.ext fun z => ?_
      simp only [hFlf, FlF, hfW, hpf, LinearMap.sub_apply, LinearMap.comp_apply,
        LinearMap.add_apply]
      ring
    rw [e1]
    exact H0.sub_mem (hθH i) (hθH j)
  set πW : Module.Dual ℚ W →ₗ[ℚ] (Module.Dual ℚ W ⧸ H0) := H0.mkQ with hπ
  set fb : Fin s → Module.Dual ℚ W ⧸ H0 := fun i => πW (fW i) with hfb
  have hπg : ∀ t, πW (gW t) = 0 := fun t =>
    (Submodule.Quotient.mk_eq_zero H0).2 (Submodule.subset_span (Set.mem_range_self t))
  have hπH : ∀ z ∈ H0, πW z = 0 := fun z hz => (Submodule.Quotient.mk_eq_zero H0).2 hz
  have hfbspan : Submodule.span ℚ (Set.range fb) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    obtain ⟨z0, rfl⟩ := Submodule.mkQ_surjective H0 z
    have h1 : z0 ∈ Submodule.span ℚ (Set.range fun j : Fin (s + h) =>
        ((LinearMap.proj j : (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ)).comp W.subtype) := by
      rw [span_coords W]; exact Submodule.mem_top
    induction h1 using Submodule.span_induction with
    | mem z1 hz1 =>
      obtain ⟨j, rfl⟩ := hz1
      refine Fin.addCases (fun i => ?_) (fun t => ?_) j
      · exact Submodule.subset_span ⟨i, rfl⟩
      · have : H0.mkQ (((LinearMap.proj (Fin.natAdd s t) :
            (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ)).comp W.subtype) = 0 := hπg t
        rw [this]; exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  set ow : W := ⟨_, hones⟩ with how
  have hHow : ∀ z ∈ H0, z ow = 0 := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem z1 hz1 =>
      obtain ⟨t, rfl⟩ := hz1
      simp only [hgW, pgF, how, LinearMap.comp_apply, Submodule.coe_subtype,
        LinearMap.proj_apply, Fin.append_right]
    | zero => rw [LinearMap.zero_apply]
    | add a b _ _ ha hb => rw [LinearMap.add_apply, ha, hb, add_zero]
    | smul c a _ ha => rw [LinearMap.smul_apply, ha, smul_zero]
  have hfWow : ∀ i, fW i ow = 1 := by
    intro i
    simp only [hfW, hpf, pfF, how, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.proj_apply, Fin.append_left]
  have hfb0 : ∀ i, fb i ≠ 0 := by
    intro i h0
    have h1 : fW i ∈ H0 := (Submodule.Quotient.mk_eq_zero H0).1 h0
    have h3 := hHow _ h1
    rw [hfWow] at h3
    exact one_ne_zero h3
  set k := Module.finrank ℚ (Module.Dual ℚ W ⧸ H0) with hk
  have hk1 : 1 ≤ k := by
    have : Nontrivial (Module.Dual ℚ W ⧸ H0) := ⟨⟨fb i0, 0, hfb0 i0⟩⟩
    exact Module.finrank_pos
  have hk2 : 2 ≤ k := by
    by_contra hk2
    have hk1' : k = 1 := by omega
    have hmul : ∀ i, ∃ c : ℚ, c • fb i0 = fb i :=
      fun i => (finrank_eq_one_iff_of_nonzero' (fb i0) (hfb0 i0)).1 hk1' (fb i)
    have hfbeq : ∀ i, fb i = fb i0 := by
      intro i
      obtain ⟨c, hc⟩ := hmul i
      have h1 : fW i - c • fW i0 ∈ H0 := by
        refine (Submodule.Quotient.mk_eq_zero H0).1 ?_
        have : πW (fW i - c • fW i0) = 0 := by
          rw [map_sub, map_smul]
          change fb i - c • fb i0 = 0
          rw [hc, sub_self]
        exact this
      have h3 := hHow _ h1
      rw [LinearMap.sub_apply, LinearMap.smul_apply, hfWow, hfWow, smul_eq_mul, mul_one] at h3
      have hc1 : c = 1 := by linarith
      rw [← hc, hc1, one_smul]
    apply hFH'
    have h2 : fW is - fW i0 ∈ H0 := by
      refine (Submodule.Quotient.mk_eq_zero H0).1 ?_
      have : πW (fW is - fW i0) = 0 := by
        rw [map_sub]
        change fb is - fb i0 = 0
        rw [hfbeq is, sub_self]
      exact this
    have h3 := H0.add_mem (hFmod is i0) h2
    rw [sub_add_cancel] at h3
    rw [hFl]
    exact h3
  obtain ⟨lev, hlevsurj, hlevind⟩ := flag_levels fb hfbspan hfb0 k hk.symm (by omega)
  have hdk : Module.finrank ℚ W = h' + k := by
    have h1 := Submodule.finrank_quotient_add_finrank H0
    rw [Subspace.dual_finrank_eq, hHrank, ← hk] at h1
    omega
  have hcomb : ∀ φ : Fin k → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ,
      LinearIndependent ℚ (fun t => πW ((φ t).comp W.subtype)) →
      LinearIndependent ℚ fun a : Fin (h' + k) =>
        (Fin.append (fun a => pg (tt a)) φ a).comp W.subtype := by
    intro φ hφ
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_add] at hc
    simp only [Fin.append_left, Fin.append_right] at hc
    have h1 : ∑ t : Fin k, c (Fin.natAdd h' t) • πW ((φ t).comp W.subtype) = 0 := by
      have h2 := congrArg πW hc
      rw [map_add, map_sum, map_sum, map_zero] at h2
      simp only [map_smul] at h2
      have h3 : ∑ a : Fin h', c (Fin.castAdd k a) • πW ((pg (tt a)).comp W.subtype) = 0 :=
        sum_eq_zero fun a _ => by
          have h4 : πW ((pg (tt a)).comp W.subtype) = 0 := hπg (tt a)
          rw [h4, smul_zero]
      rwa [h3, zero_add] at h2
    have h5 := Fintype.linearIndependent_iff.1 hφ (fun t => c (Fin.natAdd h' t)) h1
    have h6 : ∑ a : Fin h', c (Fin.castAdd k a) • (gW ∘ tt) a = 0 := by
      have h7 : ∑ t : Fin k, c (Fin.natAdd h' t) • (φ t).comp W.subtype = 0 :=
        sum_eq_zero fun t _ => by rw [h5 t, zero_smul]
      rwa [h7, add_zero] at hc
    have h8 := Fintype.linearIndependent_iff.1 hgli (fun a => c (Fin.castAdd k a)) h6
    exact fun a => Fin.addCases (motive := fun a => c a = 0) h8 h5 a
  have hflag : ∀ i : Fin k → Fin s, (∀ t, lev (i t) = t) →
      LinearIndependent ℚ fun t => πW ((pf (i t)).comp W.subtype) := fun i hi => hlevind i hi
  choose ig hig using hlevsurj
  set t0 : Fin k := ⟨0, by omega⟩ with ht0
  set φinf : Fin k → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := fun t =>
    if t = t0 then pf (ig t0) else Fl (ig t) (ig t0) with hφinf
  have hinfq : LinearIndependent ℚ fun t => πW ((φinf t).comp W.subtype) := by
    have hbase := hflag ig hig
    have hval : ∀ t, πW ((φinf t).comp W.subtype)
        = if t = t0 then fb (ig t0) else fb (ig t) - fb (ig t0) := by
      intro t
      simp only [hφinf]
      split_ifs
      · rfl
      · have h1 := hπH _ (hFmod (ig t) (ig t0))
        rw [map_sub, sub_eq_zero] at h1
        rw [h1, map_sub]
    rw [Fintype.linearIndependent_iff]
    intro c hc
    simp only [hval] at hc
    set c' : Fin k → ℚ := fun t => if t = t0 then c t0 - ∑ u ∈ univ.erase t0, c u else c t
      with hc'
    have h1 : ∑ t, c' t • πW ((pf (ig t)).comp W.subtype) = 0 := by
      rw [← hc]
      rw [← add_sum_erase _ _ (mem_univ t0), ← add_sum_erase _ _ (mem_univ t0)]
      rw [if_pos rfl]
      have e1 : ∑ t ∈ univ.erase t0, c t • (if t = t0 then fb (ig t0) else fb (ig t) - fb (ig t0))
          = ∑ t ∈ univ.erase t0, c t • fb (ig t) - (∑ t ∈ univ.erase t0, c t) • fb (ig t0) := by
        rw [sum_smul, ← sum_sub_distrib]
        exact sum_congr rfl fun t ht => by rw [if_neg (mem_erase.1 ht).1, smul_sub]
      have e2 : ∑ t ∈ univ.erase t0, c' t • πW ((pf (ig t)).comp W.subtype)
          = ∑ t ∈ univ.erase t0, c t • fb (ig t) :=
        sum_congr rfl fun t ht => by simp only [hc', if_neg (mem_erase.1 ht).1]; rfl
      have e3 : c' t0 • πW ((pf (ig t0)).comp W.subtype)
          = c t0 • fb (ig t0) - (∑ u ∈ univ.erase t0, c u) • fb (ig t0) := by
        simp only [hc', if_pos]
        rw [sub_smul]
        try rfl
      rw [e1, e2, e3]
      abel
    have h2 := Fintype.linearIndependent_iff.1 hbase c' h1
    have hrest : ∀ t, t ≠ t0 → c t = 0 := by
      intro t ht
      have h3 := h2 t
      simp only [hc', if_neg ht] at h3
      exact h3
    intro t
    by_cases ht : t = t0
    · have h3 := h2 t0
      simp only [hc', if_pos] at h3
      rw [sum_eq_zero (fun u hu => hrest u (mem_erase.1 hu).1), sub_zero] at h3
      rw [ht]; exact h3
    · exact hrest t ht
  exact ⟨k, lev, ig, t0, hk2, hdk, hig,
    fun ir hir => hcomb _ (hflag ir hir), hcomb φinf hinfq⟩

end TwoPrimesFlag
