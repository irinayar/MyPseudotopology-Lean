import LeanCheck.TwoPrimesManyProduct

/-!
# TwoPrimes: the estimate for the theorem on few changes

`relations_case`: when never all `γ` vanish, the classes of the coordinate forms modulo the forms
of the `u` give a contradiction, by the case of one class or by the subspace theorem.
-/

namespace TwoPrimesFlag

open Finset Real Filter TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

set_option maxHeartbeats 1000000 in
-- the subspace estimate
lemma several_classes {s h : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (L : ℕ) (hL : L ≠ 0) (P : ℝ) (hP0 : 0 ≤ P)
    (R T δ0 : ℝ) (hR : 1 < R) (hT1 : 1 ≤ T) (hT2 : T ≤ 2) (hTR : T < R)
    (hTb : ∀ (k : ℕ), 2 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
      (∑ t, lamB l f t) - lamAll l ≤ ((k : ℝ) - 1) * T)
    (hδ0pos : 0 < δ0) (hδ1 : δ0 ≤ (R - T) / 4)
    (Y c0 c1 w : ℕ → ℝ) (hYt : Tendsto Y atTop atTop) (hY0 : ∀ n, 0 ≤ Y n)
    (hw0 : ∀ n, 0 ≤ w n) (hc00 : ∀ n, 0 ≤ c0 n) (hc10 : ∀ n, 0 ≤ c1 n)
    (hc0u : ∀ n, c0 n + w n ≤ (1 + δ0) * Y n) (hc1l : ∀ n, (R - δ0) * Y n ≤ c1 n)
    (hc1u : ∀ n, c1 n + w n ≤ R * Y n)
    (m0 m1 : ℕ → Fin s → ℕ) (hm0 : ∀ n i, (m0 n i : ℝ) ≤ c0 n / log (l i))
    (hm1 : ∀ n i, (m1 n i : ℝ) * log (l i) ≤ c1 n)
    (γ : ℕ → Fin s → ℚ) (C2 lc : ℝ) (hC20 : 0 < C2) (hlc0 : 0 ≤ lc) (hlcAll : lamAll l = lc)
    (hγb : ∀ n i, |(γ n i : ℝ)| ≤ C2 * exp (-(lc * c0 n)))
    (Tv : ℕ → Fin s → ℚ)
    (hTclose : ∀ n i j, |(Tv n i : ℝ) - Tv n j| ≤ 2 * P * exp (-(c1 n + w n)))
    (bs : Fin h → Fin s) (θ : Fin h → ℚ)
    (D : ℕ → ℕ) (hD : ∀ n, D n = ∏ i, l i ^ m1 n i) (hD0 : ∀ n, D n ≠ 0)
    (hdvd0 : ∀ n i, l i ^ m0 n i ∣ D n) (hDsupp : ∀ n, (D n).primeFactors ⊆ primes l)
    (qu : ℕ → Fin h → ℕ) (hqu0 : ∀ n t, qu n t ≠ 0) (hqudvd : ∀ n t, qu n t ∣ D n)
    (hqusupp : ∀ n t, (qu n t).primeFactors ⊆ primes l)
    (x : ℕ → Fin s → ℤ) (y : ℕ → Fin h → ℤ) (zg : ℕ → Fin s → ℤ)
    (hx : ∀ n i, x n i = ((D n / l i ^ m0 n i : ℕ) : ℤ) * zg n i)
    (hy : ∀ n t, y n t = ((L * qu n t : ℕ) : ℤ))
    (hxq : ∀ n i, (x n i : ℚ) = (D n : ℚ) * (L : ℚ) * γ n i)
    (M : Set ℕ) (hMi : M.Infinite)
    (hgen : ∀ M' : Set ℕ, M' ⊆ M → M'.Infinite → ∀ c : Fin (s + h) → ℚ,
      (∀ n ∈ M', ∑ j, c j * ((Fin.append (x n) (y n) j : ℤ) : ℚ) = 0) →
        ∀ w ∈ spanW (fun n => Fin.append (x n) (y n)) M, ∑ j, c j * w j = 0)
    (hFv : ∀ n ∈ M, ∀ i j, FlF bs θ i j (fun q => ((Fin.append (x n) (y n) q : ℤ) : ℚ))
      = (D n : ℚ) * L * (Tv n i - Tv n j))
    (hnz : ∀ n ∈ M, ∃ i, γ n i ≠ 0)
    (hθH : ∀ i, (pthF bs θ i).comp (spanW (fun n => Fin.append (x n) (y n)) M).subtype
      ∈ Hsp s h (spanW (fun n => Fin.append (x n) (y n)) M))
    (k : ℕ) (hk2 : 2 ≤ k)
    (hk : Module.finrank ℚ (Module.Dual ℚ (spanW (fun n => Fin.append (x n) (y n)) M)
      ⧸ Hsp s h (spanW (fun n => Fin.append (x n) (y n)) M)) = k)
    (lev : Fin s → Fin k) (hlevsurj : Function.Surjective lev)
    (hlevind : ∀ i : Fin k → Fin s, (∀ t, lev (i t) = t) → LinearIndependent ℚ fun t =>
      (Hsp s h (spanW (fun n => Fin.append (x n) (y n)) M)).mkQ
        ((pfF s h (i t)).comp (spanW (fun n => Fin.append (x n) (y n)) M).subtype)) : False := by
  classical
  have hs0 : 0 < s := by omega
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  have hlog : ∀ i, 0 < log (l i) := fun i =>
    log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have hl0 : ∀ i, l i ≠ 0 := fun i => by have := hl i; omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hDL : ∀ n, (D n : ℚ) * (L : ℚ) ≠ 0 := fun n =>
    mul_ne_zero (by exact_mod_cast hD0 n) (by exact_mod_cast hL)
  set v : ℕ → Fin (s + h) → ℤ := fun n => Fin.append (x n) (y n) with hv
  set W := spanW v M with hW
  have hvx : ∀ n i, v n (Fin.castAdd h i) = x n i := fun n i => by
    simp only [hv, Fin.append_left]
  have hvy : ∀ n t, v n (Fin.natAdd s t) = y n t := fun n t => by
    simp only [hv, Fin.append_right]
  set pf : Fin s → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := fun i => pfF s h i with hpf
  set pg : Fin h → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := fun t => pgF s h t with hpg
  set Fl : Fin s → Fin s → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := fun i j => FlF bs θ i j with hFl
  set vq : ℕ → Fin (s + h) → ℚ := fun n j => (v n j : ℚ) with hvq
  set gW : Fin h → Module.Dual ℚ W := fun t => (pg t).comp W.subtype with hgW
  set H : Submodule ℚ (Module.Dual ℚ W) := Submodule.span ℚ (Set.range gW) with hH
  set fW : Fin s → Module.Dual ℚ W := fun i => (pf i).comp W.subtype with hfW
  set πW : Module.Dual ℚ W →ₗ[ℚ] (Module.Dual ℚ W ⧸ H) := H.mkQ with hπ
  set fb : Fin s → Module.Dual ℚ W ⧸ H := fun i => πW (fW i) with hfb
  have hπg : ∀ t, πW (gW t) = 0 := fun t =>
    (Submodule.Quotient.mk_eq_zero H).2 (Submodule.subset_span (Set.mem_range_self t))
  have hπH : ∀ z ∈ H, πW z = 0 := fun z hz => (Submodule.Quotient.mk_eq_zero H).2 hz
  have hFmod : ∀ i j, (Fl i j).comp W.subtype - (fW i - fW j) ∈ H := by
    intro i j
    have e : (Fl i j).comp W.subtype - (fW i - fW j)
        = (pthF bs θ i).comp W.subtype - (pthF bs θ j).comp W.subtype := by
      refine LinearMap.ext fun z => ?_
      simp only [hFl, FlF, hfW, hpf, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply]
      ring
    rw [e]
    exact H.sub_mem (hθH i) (hθH j)
  have htransv : ∀ t : Fin k, ∃ j, lev j = t := hlevsurj
  choose ig hig using htransv
  have hk' : Module.finrank ℚ (Module.Dual ℚ W ⧸ H) = k := hk
  -- a basis of `H` among the `g`
  obtain ⟨κ, e, he, hespan, heli⟩ := exists_linearIndependent' ℚ gW
  have hκ : Finite κ := Finite.of_injective e he
  have : Fintype κ := Fintype.ofFinite κ
  set h' := Fintype.card κ with hh'
  let eκ : Fin h' ≃ κ := (Fintype.equivFin κ).symm
  set tt : Fin h' → Fin (h : ℕ) := fun a => e (eκ a) with htt
  have hgli : LinearIndependent ℚ (gW ∘ tt) := heli.comp eκ eκ.injective
  have hgsp : Submodule.span ℚ (Set.range (gW ∘ tt)) = H := by
    have h1 : Set.range (gW ∘ tt) = Set.range (gW ∘ e) := by
      refine Set.Subset.antisymm (Set.range_subset_iff.2 fun a => ⟨eκ a, rfl⟩)
        (Set.range_subset_iff.2 fun u => ⟨eκ.symm u, ?_⟩)
      simp only [Function.comp, htt, Equiv.apply_symm_apply]
    rw [h1, hespan]
  have hHrank : Module.finrank ℚ H = h' := by
    rw [← hgsp, finrank_span_eq_card hgli, Fintype.card_fin]
  set d := h' + k with hd
  have hrank : Module.finrank ℚ W = d := by
    have h1 := Submodule.finrank_quotient_add_finrank H
    rw [Subspace.dual_finrank_eq, hHrank, hk'] at h1
    omega
  have hd2 : 2 ≤ d := by omega
  -- the combined families are independent
  have hcomb : ∀ φ : Fin k → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ,
      LinearIndependent ℚ (fun t => πW ((φ t).comp W.subtype)) →
      LinearIndependent ℚ fun a : Fin d =>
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
    set c' : Fin k → ℚ := fun t => if t = t0 then c t0 - ∑ u ∈ univ.erase t0, c u else c t with hc'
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
  -- the primes
  set expo : Fin s → ℕ → ℝ := fun j r => ((l j).factorization r : ℝ) / log (l j) with hexpo
  have hblock : ∀ t : Fin k, (univ.filter fun j => lev j = t).Nonempty := fun t =>
    ⟨ig t, mem_filter.2 ⟨mem_univ _, hig t⟩⟩
  have hmin : ∀ (r : ℕ) (t : Fin k), ∃ j, lev j = t ∧ expoF l _ (hblock t) r = expo j r := by
    intro r t
    obtain ⟨j, hj, he⟩ := exists_mem_eq_inf' (hblock t) fun j => expo j r
    exact ⟨j, (mem_filter.1 hj).2, he⟩
  choose ir hirlev hirmin using hmin
  set Finf : Fin d → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := Fin.append (fun a => pg (tt a)) φinf with hFinf
  set Fp : ℕ → Fin d → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := fun r =>
    Fin.append (fun a => pg (tt a)) (fun t => pf (ir r t)) with hFp
  have hindinf := indepOn_coeffs W Finf (hcomb φinf hinfq)
  have hindp : ∀ r ∈ primes l, IndepOn W fun a => coeffs (Fp r a) := fun r _ =>
    indepOn_coeffs W (Fp r) (hcomb _ (hflag (ir r) (hirlev r)))
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  set δ1 : ℝ := (R - T) / 4 with hδ1def
  have hδ10 : 0 < δ1 := by rw [hδ1def]; linarith
  set εs : ℝ := δ1 / (2 * (s * R + 1)) with hεs
  have hsR1 : 0 < (s : ℝ) * R + 1 := by
    have := mul_pos hsR (lt_trans one_pos hR)
    linarith
  have hεs0 : 0 < εs := div_pos hδ10 (by linarith)
  obtain ⟨cc, hcc, hbound⟩ := form_bound (primes l) (primes_prime l) hST v M hgen hd2 hrank
    (fun a => coeffs (Finf a)) (fun r a => coeffs (Fp r a)) hindinf hindp εs hεs0
  set Kf : ℝ := (L : ℝ) ^ h' * ((L : ℝ) ^ k * C2 * (2 * P) ^ (k - 1)) with hKf
  have hKf0 : 0 ≤ Kf := mul_nonneg (pow_nonneg hLR.le _)
    (mul_nonneg (mul_nonneg (pow_nonneg hLR.le _) hC20.le) (pow_nonneg (by linarith) _))
  set Cv : ℝ := (L : ℝ) * (C2 + 1) with hCv
  have hCv0 : 0 < Cv := mul_pos hLR (by linarith)
  set Klow : ℝ := cc * Cv ^ (-εs) with hKlow
  have hKlow0 : 0 < Klow := mul_pos hcc (rpow_pos_of_pos hCv0 _)
  have htend : Tendsto (fun n => Kf / Klow * exp (-(δ1 / 2 * Y n))) atTop (nhds (Kf / Klow * 0)) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp (hYt.const_mul_atTop (half_pos hδ10))).const_mul _
  rw [mul_zero] at htend
  have h2 : ∀ᶠ n in atTop, Kf / Klow * exp (-(δ1 / 2 * Y n)) < 1 := htend.eventually_lt_const one_pos
  obtain ⟨n, hnM, hn1, hn2⟩ :=
    (Nat.frequently_atTop_iff_infinite.2 hMi |>.and_eventually (hbound.and h2)).exists
  have hn0 := hnM
  have hDR : (0 : ℝ) < D n := by exact_mod_cast Nat.pos_of_ne_zero (hD0 n)
  have hDL0 : (0 : ℝ) ≤ (D n : ℝ) * L := mul_nonneg hDR.le hLR.le
  have hxR : ∀ i, (x n i : ℝ) = (D n : ℝ) * L * (γ n i : ℝ) := by
    intro i
    have := congrArg (fun q : ℚ => (q : ℝ)) (hxq n i)
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using this
  have hyR : ∀ t, (y n t : ℝ) = (L * qu n t : ℕ) := fun t => by
    rw [hy n t, Int.cast_natCast]
  have hy0 : ∀ t, (0 : ℝ) ≤ y n t := fun t => by rw [hyR]; exact Nat.cast_nonneg _
  have hv0 : v n ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := hnz n hnM
    have h3 := congrFun h0 (Fin.castAdd h i)
    rw [hvx, Pi.zero_apply] at h3
    have h4 := hxq n i
    rw [h3, Int.cast_zero] at h4
    exact mul_ne_zero (hDL n) hi h4.symm
  have hmain := hn1 hnM hv0
  -- values of the forms
  have hpairg : ∀ a, pg (tt a) (vq n) = (y n (tt a) : ℚ) := fun a => by
    simp only [hpg, pgF, LinearMap.proj_apply, hvq, hvy]
  have hpairf : ∀ i, pf i (vq n) = (x n i : ℚ) := fun i => by
    simp only [hpf, pfF, LinearMap.proj_apply, hvq, hvx]
  have hinfprod : (∏ a, |(pair (coeffs (Finf a)) (fun j => (v n j : ℚ)) : ℝ)|)
      = (∏ a, ((L * qu n (tt a) : ℕ) : ℝ)) * ∏ t, |((φinf t (vq n) : ℚ) : ℝ)| := by
    rw [Fin.prod_univ_add]
    congr 1
    · refine prod_congr rfl fun a _ => ?_
      rw [pair_coeffs]
      simp only [hFinf, Fin.append_left]
      change |((pg (tt a) (vq n) : ℚ) : ℝ)| = _
      rw [hpairg, Rat.cast_intCast, abs_of_nonneg (hy0 _), hyR]
    · refine prod_congr rfl fun t _ => ?_
      rw [pair_coeffs]
      simp only [hFinf, Fin.append_right]
      rfl
  have hpprod : ∀ r, (∏ a, (padicNorm r (pair (coeffs (Fp r a)) (fun j => (v n j : ℚ))) : ℝ))
      = (∏ a, (padicNorm r ((L * qu n (tt a) : ℕ) : ℚ) : ℝ))
        * ∏ t, (padicNorm r (x n (ir r t) : ℚ) : ℝ) := by
    intro r
    rw [Fin.prod_univ_add]
    congr 1
    · refine prod_congr rfl fun a _ => ?_
      rw [pair_coeffs]
      simp only [hFp, Fin.append_left]
      change (padicNorm r (pg (tt a) (vq n)) : ℝ) = _
      rw [hpairg, hy n (tt a), Int.cast_natCast]
    · refine prod_congr rfl fun t _ => ?_
      rw [pair_coeffs]
      simp only [hFp, Fin.append_right]
      change (padicNorm r (pf (ir r t) (vq n)) : ℝ) = _
      rw [hpairf]
  have htot : cc * sz (v n) ^ (-εs)
      ≤ Kf * exp ((∑ t, lamB l lev t - lc) * c0 n - ((k : ℝ) - 1) * (c1 n + w n)) := by
    refine hmain.trans ?_
    rw [hinfprod, prod_congr rfl (fun r (_ : r ∈ primes l) => hpprod r), hKf]
    refine product_bound l hl L (D n) (hD0 n) (hDsupp n) P hP0 (c0 n) (c1 n + w n) (m0 n)
      (hdvd0 n) (hm0 n) (γ n) (x n) (zg n) (hx n) C2 lc hC20 (hγb n) (hxq n)
      (fun a => qu n (tt a)) (fun a => hqu0 n _) (fun a => hqusupp n _) lev hblock ir
      (fun r t => hirmin r t) (by omega) t0 (ig t0)
      (fun t => |((φinf t (vq n) : ℚ) : ℝ)|) (fun _ => abs_nonneg _) ?_ ?_
    · simp only [hφinf, if_pos]
      rw [hpairf, Rat.cast_intCast]
    · intro t ht
      simp only [hφinf, if_neg ht]
      have h1 := hFv n hn0 (ig t) (ig t0)
      have h2 : Fl (ig t) (ig t0) (vq n) = (D n : ℚ) * L * (Tv n (ig t) - Tv n (ig t0)) := h1
      rw [h2]
      push_cast
      rw [abs_mul, abs_of_nonneg hDL0]
      exact mul_le_mul_of_nonneg_left (hTclose n _ _) hDL0
  -- the size of the vector
  have hDexp : (D n : ℝ) ≤ exp ((s : ℝ) * R * Y n) := by
    have h3 : ∀ i, ((l i ^ m1 n i : ℕ) : ℝ) ≤ exp (R * Y n) := by
      intro i
      have hli : (0 : ℝ) < l i := by exact_mod_cast Nat.pos_of_ne_zero (hl0 i)
      have h9 : (m1 n i : ℝ) * log (l i) ≤ R * Y n :=
        (hm1 n i).trans (le_trans (le_add_of_nonneg_right (hw0 n)) (hc1u n))
      rw [Nat.cast_pow, ← exp_log (pow_pos hli (m1 n i)), log_pow, exp_le_exp]
      exact h9
    have h4 : (D n : ℝ) ≤ ∏ _i : Fin s, exp (R * Y n) := by
      rw [hD, Nat.cast_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => h3 i
    rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul, ← mul_assoc] at h4
    exact h4
  have hszle : sz (v n) ≤ Cv * exp ((s : ℝ) * R * Y n) := by
    refine sz_le _ (mul_nonneg hCv0.le (exp_pos _).le) fun j => ?_
    refine Fin.addCases (fun i => ?_) (fun t => ?_) j
    · rw [hvx, hxR, abs_mul, abs_of_nonneg hDL0]
      have h1 : |(γ n i : ℝ)| ≤ C2 + 1 := by
        have h2 : exp (-(lc * c0 n)) ≤ 1 := exp_le_one_iff.2 (by
          have := mul_nonneg hlc0 (hc00 n); linarith)
        have h3 := (hγb n i).trans (mul_le_mul_of_nonneg_left h2 hC20.le)
        linarith
      refine (mul_le_mul (mul_le_mul_of_nonneg_right hDexp hLR.le) h1 (abs_nonneg _)
        (mul_nonneg (exp_pos _).le hLR.le)).trans (le_of_eq ?_)
      simp only [hCv]; ring
    · rw [hvy, abs_of_nonneg (hy0 t), hyR, Nat.cast_mul]
      have h1 : (qu n t : ℝ) ≤ (D n : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (hD0 n)) (hqudvd n t)
      refine (mul_le_mul_of_nonneg_left (h1.trans hDexp) hLR.le).trans ?_
      refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
      simp only [hCv]
      exact le_mul_of_one_le_right hLR.le (by linarith)
  have hsz1 : 0 < sz (v n) := lt_of_lt_of_le one_pos (one_le_sz _ hv0)
  have hlow : Cv ^ (-εs) * exp (-(δ1 / 2 * Y n)) ≤ sz (v n) ^ (-εs) := by
    have h1 := rpow_le_rpow_of_nonpos hsz1 hszle (show -εs ≤ 0 by linarith)
    rw [mul_rpow hCv0.le (exp_pos _).le, ← exp_mul] at h1
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg hCv0.le _)) h1
    rw [exp_le_exp]
    have h3 : (s : ℝ) * R * εs ≤ δ1 / 2 := by
      rw [hεs, ← mul_div_assoc, div_le_iff₀ (mul_pos two_pos hsR1)]
      have e16 : δ1 / 2 * (2 * ((s : ℝ) * R + 1)) = (s : ℝ) * R * δ1 + δ1 := by ring
      rw [e16]
      exact le_add_of_nonneg_right hδ10.le
    have h4 := mul_le_mul_of_nonneg_right h3 (hY0 n)
    have e : (s : ℝ) * R * Y n * -εs = -((s : ℝ) * R * εs * Y n) := by ring
    rw [e]
    linarith
  -- the exponent
  have hexpo : (∑ t, lamB l lev t - lc) * c0 n - ((k : ℝ) - 1) * (c1 n + w n)
      ≤ -(δ1 * Y n) := by
    have h1 := hTb k hk2 lev hlevsurj
    rw [hlcAll] at h1
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk2
    have h2 := mul_le_mul_of_nonneg_right h1 (hc00 n)
    have h3 : T * c0 n ≤ T * ((1 + δ0) * Y n) := by
      refine mul_le_mul_of_nonneg_left ?_ (by linarith)
      exact le_trans (le_add_of_nonneg_right (hw0 n)) (hc0u n)
    have h4 : (R - δ0) * Y n ≤ c1 n + w n := le_trans (hc1l n) (le_add_of_nonneg_right (hw0 n))
    have h5 : T * ((1 + δ0) * Y n) - (R - δ0) * Y n ≤ -(δ1 * Y n) := by
      have h6 : δ0 * (T + 1) ≤ 3 * δ1 := by
        have h7 : δ0 * (T + 1) ≤ δ0 * 3 := mul_le_mul_of_nonneg_left (by linarith) hδ0pos.le
        have h8 : δ0 ≤ δ1 := hδ1
        linarith
      have h9 : T - R + δ0 * (T + 1) ≤ -δ1 := by
        have : R - T = 4 * δ1 := by rw [hδ1def]; ring
        linarith
      have h10 := mul_le_mul_of_nonneg_right h9 (hY0 n)
      have e : T * ((1 + δ0) * Y n) - (R - δ0) * Y n = (T - R + δ0 * (T + 1)) * Y n := by ring
      rw [e]
      linarith
    have h11 : T * c0 n - (c1 n + w n) ≤ -(δ1 * Y n) := by linarith
    have h12 : ((k : ℝ) - 1) * (T * c0 n - (c1 n + w n)) ≤ ((k : ℝ) - 1) * -(δ1 * Y n) :=
      mul_le_mul_of_nonneg_left h11 (by linarith)
    have h13 : ((k : ℝ) - 1) * -(δ1 * Y n) ≤ -(δ1 * Y n) := by
      have h14 : 0 ≤ δ1 * Y n := mul_nonneg hδ10.le (hY0 n)
      have h15 := le_mul_of_one_le_left h14 (show (1 : ℝ) ≤ (k : ℝ) - 1 by linarith only [hkR])
      rw [mul_neg]
      exact neg_le_neg h15
    have e : ((k : ℝ) - 1) * T * c0 n - ((k : ℝ) - 1) * (c1 n + w n)
        = ((k : ℝ) - 1) * (T * c0 n - (c1 n + w n)) := by ring
    linarith
  have hfin : Klow * exp (-(δ1 / 2 * Y n)) ≤ Kf * exp (-(δ1 * Y n)) := by
    have h1 := (mul_le_mul_of_nonneg_left hlow hcc.le).trans htot
    have h3 := h1.trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 hexpo) hKf0)
    refine le_trans (le_of_eq ?_) h3
    simp only [hKlow]
    ring
  have hsplit2 : exp (-(δ1 * Y n)) = exp (-(δ1 / 2 * Y n)) * exp (-(δ1 / 2 * Y n)) := by
    rw [← exp_add]; congr 1; ring
  rw [hsplit2] at hfin
  have h6 : exp (-(δ1 / 2 * Y n)) * Klow
      ≤ exp (-(δ1 / 2 * Y n)) * (Kf * exp (-(δ1 / 2 * Y n))) := by
    refine le_trans (le_of_eq (by ring)) (hfin.trans (le_of_eq (by ring)))
  have h7 := le_of_mul_le_mul_left h6 (exp_pos _)
  have h8 : 1 ≤ Kf / Klow * exp (-(δ1 / 2 * Y n)) := by
    rw [div_mul_eq_mul_div, one_le_div hKlow0]
    exact h7
  exact absurd hn2 (not_lt.2 h8)


set_option maxHeartbeats 1000000 in
-- the subspace estimate
lemma relations_case {s h : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (L : ℕ) (hL : L ≠ 0) (P : ℝ) (hP0 : 0 ≤ P)
    (R T δ0 : ℝ) (hR : 1 < R) (hT1 : 1 ≤ T) (hT2 : T ≤ 2) (hTR : T < R)
    (hTb : ∀ (k : ℕ), 2 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
      (∑ t, lamB l f t) - lamAll l ≤ ((k : ℝ) - 1) * T)
    (hδ0pos : 0 < δ0) (hδ1 : δ0 ≤ (R - T) / 4)
    (Y c0 c1 w : ℕ → ℝ) (hYt : Tendsto Y atTop atTop) (hY0 : ∀ n, 0 ≤ Y n)
    (hw0 : ∀ n, 0 ≤ w n) (hc00 : ∀ n, 0 ≤ c0 n) (hc10 : ∀ n, 0 ≤ c1 n)
    (hc0u : ∀ n, c0 n + w n ≤ (1 + δ0) * Y n) (hc1l : ∀ n, (R - δ0) * Y n ≤ c1 n)
    (hc1u : ∀ n, c1 n + w n ≤ R * Y n)
    (m0 m1 : ℕ → Fin s → ℕ) (hm0 : ∀ n i, (m0 n i : ℝ) ≤ c0 n / log (l i))
    (hm1 : ∀ n i, (m1 n i : ℝ) * log (l i) ≤ c1 n) (hm01 : ∀ n i, m0 n i ≤ m1 n i)
    (γ : ℕ → Fin s → ℚ) (C2 lc : ℝ) (hC20 : 0 < C2) (hlc0 : 0 ≤ lc) (hlcAll : lamAll l = lc)
    (hγb : ∀ n i, |(γ n i : ℝ)| ≤ C2 * exp (-(lc * c0 n)))
    (Tv : ℕ → Fin s → ℚ)
    (hTclose : ∀ n i j, |(Tv n i : ℝ) - Tv n j| ≤ 2 * P * exp (-(c1 n + w n)))
    (bs : Fin h → Fin s) (θ : Fin h → ℚ)
    (D : ℕ → ℕ) (hD : ∀ n, D n = ∏ i, l i ^ m1 n i)
    (qu : ℕ → Fin h → ℕ) (hqu0 : ∀ n t, qu n t ≠ 0) (hqudvd : ∀ n t, qu n t ∣ D n)
    (x : ℕ → Fin s → ℤ) (y : ℕ → Fin h → ℤ) (zg : ℕ → Fin s → ℤ)
    (hx : ∀ n i, x n i = ((D n / l i ^ m0 n i : ℕ) : ℤ) * zg n i)
    (hy : ∀ n t, y n t = ((L * qu n t : ℕ) : ℤ))
    (hxq : ∀ n i, (x n i : ℚ) = (D n : ℚ) * (L : ℚ) * γ n i)
    (M : Set ℕ) (hMi : M.Infinite)
    (hgen : ∀ M' : Set ℕ, M' ⊆ M → M'.Infinite → ∀ c : Fin (s + h) → ℚ,
      (∀ n ∈ M', ∑ j, c j * ((Fin.append (x n) (y n) j : ℤ) : ℚ) = 0) →
        ∀ w ∈ spanW (fun n => Fin.append (x n) (y n)) M, ∑ j, c j * w j = 0)
    (i0 : Fin s)
    (hFv : ∀ n ∈ M, ∀ i j, FlF bs θ i j (fun q => ((Fin.append (x n) (y n) q : ℤ) : ℚ))
      = (D n : ℚ) * L * (Tv n i - Tv n j))
    (hnz : ∀ n ∈ M, ∃ i, γ n i ≠ 0)
    (hones : Fin.append (fun _ : Fin s => (1 : ℚ)) (fun _ : Fin h => (0 : ℚ))
      ∈ spanW (fun n => Fin.append (x n) (y n)) M)
    (hcaseA : ∀ i : Fin s,
      (FlF bs θ i i0).comp (spanW (fun n => Fin.append (x n) (y n)) M).subtype ≠ 0 →
      (FlF bs θ i i0).comp (spanW (fun n => Fin.append (x n) (y n)) M).subtype
        ∈ Hsp s h (spanW (fun n => Fin.append (x n) (y n)) M) → False)
    (hex : ∃ i : Fin s,
      (FlF bs θ i i0).comp (spanW (fun n => Fin.append (x n) (y n)) M).subtype ≠ 0) : False := by
  classical
  obtain ⟨is, his⟩ := hex
  have hs0 : 0 < s := by omega
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs0
  have hlog : ∀ i, 0 < log (l i) := fun i =>
    log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have hl0 : ∀ i, l i ≠ 0 := fun i => by have := hl i; omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hD0 : ∀ n, D n ≠ 0 := fun n => by
    rw [hD]; exact prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hl0 i)
  have hdvd1 : ∀ n i, l i ^ m1 n i ∣ D n := fun n i => by
    rw [hD]; exact dvd_prod_of_mem (fun i => l i ^ m1 n i) (mem_univ i)
  have hdvd0 : ∀ n i, l i ^ m0 n i ∣ D n := fun n i =>
    (pow_dvd_pow _ (hm01 n i)).trans (hdvd1 n i)
  have hDsupp : ∀ n, (D n).primeFactors ⊆ primes l := by
    intro n r hr
    rw [Nat.mem_primeFactors, hD] at hr
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hr.1.prime _).1 hr.2.1
    exact prime_mem_primes hl hr.1 (hr.1.dvd_of_dvd_pow hi)
  have hqusupp : ∀ n t, (qu n t).primeFactors ⊆ primes l := fun n t =>
    (Nat.primeFactors_mono (hqudvd n t) (hD0 n)).trans (hDsupp n)
  have hDL : ∀ n, (D n : ℚ) * (L : ℚ) ≠ 0 := fun n =>
    mul_ne_zero (by exact_mod_cast hD0 n) (by exact_mod_cast hL)
  set v : ℕ → Fin (s + h) → ℤ := fun n => Fin.append (x n) (y n) with hv
  set W := spanW v M with hW
  have hvx : ∀ n i, v n (Fin.castAdd h i) = x n i := fun n i => by
    simp only [hv, Fin.append_left]
  have hvy : ∀ n t, v n (Fin.natAdd s t) = y n t := fun n t => by
    simp only [hv, Fin.append_right]
  set pf : Fin s → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := fun i => pfF s h i with hpf
  set pg : Fin h → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := fun t => pgF s h t with hpg
  set Fl : Fin s → Fin s → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := fun i j => FlF bs θ i j with hFl
  set vq : ℕ → Fin (s + h) → ℚ := fun n j => (v n j : ℚ) with hvq
  set gW : Fin h → Module.Dual ℚ W := fun t => (pg t).comp W.subtype with hgW
  set H : Submodule ℚ (Module.Dual ℚ W) := Submodule.span ℚ (Set.range gW) with hH
  have hcaseA' : ∀ i : Fin s, (Fl i i0).comp W.subtype ≠ 0 → (Fl i i0).comp W.subtype ∈ H → False :=
    hcaseA
  have hθH : ∀ i, (pthF bs θ i).comp W.subtype ∈ H := by
    intro i
    have e : (pthF bs θ i).comp W.subtype = ∑ t ∈ univ.filter (fun t => bs t = i), θ t • gW t := by
      refine LinearMap.ext fun z => ?_
      simp only [pthF, hgW, hpg, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.sum_apply,
        LinearMap.smul_apply]
    rw [e]
    exact Submodule.sum_mem _ fun t _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self t))
  set fW : Fin s → Module.Dual ℚ W := fun i => (pf i).comp W.subtype with hfW
  have hFmod : ∀ i j, (Fl i j).comp W.subtype - (fW i - fW j) ∈ H := by
    intro i j
    have e : (Fl i j).comp W.subtype - (fW i - fW j)
        = (pthF bs θ i).comp W.subtype - (pthF bs θ j).comp W.subtype := by
      refine LinearMap.ext fun z => ?_
      simp only [hFl, FlF, hfW, hpf, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply]
      ring
    rw [e]
    exact H.sub_mem (hθH i) (hθH j)
  -- the classes modulo `H`
  set πW : Module.Dual ℚ W →ₗ[ℚ] (Module.Dual ℚ W ⧸ H) := H.mkQ with hπ
  set fb : Fin s → Module.Dual ℚ W ⧸ H := fun i => πW (fW i) with hfb
  have hπg : ∀ t, πW (gW t) = 0 := fun t =>
    (Submodule.Quotient.mk_eq_zero H).2 (Submodule.subset_span (Set.mem_range_self t))
  have hπH : ∀ z ∈ H, πW z = 0 := fun z hz => (Submodule.Quotient.mk_eq_zero H).2 hz
  have hfbspan : Submodule.span ℚ (Set.range fb) = ⊤ := by
    rw [Submodule.eq_top_iff']
    intro z
    obtain ⟨z0, rfl⟩ := Submodule.mkQ_surjective H z
    have h1 : z0 ∈ Submodule.span ℚ (Set.range fun j : Fin (s + h) =>
        ((LinearMap.proj j : (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ)).comp W.subtype) := by
      rw [span_coords W]; exact Submodule.mem_top
    induction h1 using Submodule.span_induction with
    | mem z1 hz1 =>
      obtain ⟨j, rfl⟩ := hz1
      refine Fin.addCases (fun i => ?_) (fun t => ?_) j
      · exact Submodule.subset_span ⟨i, rfl⟩
      · have : H.mkQ (((LinearMap.proj (Fin.natAdd s t) : (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ)).comp W.subtype)
            = 0 := hπg t
        rw [this]; exact Submodule.zero_mem _
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add a b _ _ ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | smul c a _ ha => rw [map_smul]; exact Submodule.smul_mem _ _ ha
  have hfb0 : ∀ i, fb i ≠ 0 := by
    intro i h0
    have h1 : fW i ∈ H := (Submodule.Quotient.mk_eq_zero H).1 h0
    set ow : W := ⟨_, hones⟩ with how
    have h2 : ∀ z ∈ H, z ow = 0 := by
      intro z hz
      induction hz using Submodule.span_induction with
      | mem z1 hz1 =>
        obtain ⟨t, rfl⟩ := hz1
        simp only [hgW, hpg, pgF, how, LinearMap.comp_apply, Submodule.coe_subtype,
          LinearMap.proj_apply, Fin.append_right]
      | zero => rw [LinearMap.zero_apply]
      | add a b _ _ ha hb => rw [LinearMap.add_apply, ha, hb, add_zero]
      | smul c a _ ha => rw [LinearMap.smul_apply, ha, smul_zero]
    have h3 := h2 _ h1
    simp only [hfW, hpf, pfF, how, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.proj_apply, Fin.append_left] at h3
    exact one_ne_zero h3
  set k := Module.finrank ℚ (Module.Dual ℚ W ⧸ H) with hk
  have hk1 : 1 ≤ k := by
    have : Nontrivial (Module.Dual ℚ W ⧸ H) := ⟨⟨fb i0, 0, hfb0 i0⟩⟩
    exact Module.finrank_pos
  by_cases hk2 : k < 2
  · -- one class
    have hk1' : k = 1 := by omega
    have hmul : ∀ i, ∃ c : ℚ, c • fb i0 = fb i :=
      fun i => (finrank_eq_one_iff_of_nonzero' (fb i0) (hfb0 i0)).1 hk1' (fb i)
    have hfbeq : ∀ i, fb i = fb i0 := by
      intro i
      obtain ⟨c, hc⟩ := hmul i
      have h1 : fW i - c • fW i0 ∈ H := by
        refine (Submodule.Quotient.mk_eq_zero H).1 ?_
        have : πW (fW i - c • fW i0) = 0 := by
          rw [map_sub, map_smul]
          change fb i - c • fb i0 = 0
          rw [hc, sub_self]
        exact this
      set ow : W := ⟨_, hones⟩ with how
      have h2 : ∀ z ∈ H, z ow = 0 := by
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z1 hz1 =>
          obtain ⟨t, rfl⟩ := hz1
          simp only [hgW, hpg, pgF, how, LinearMap.comp_apply, Submodule.coe_subtype,
            LinearMap.proj_apply, Fin.append_right]
        | zero => rw [LinearMap.zero_apply]
        | add a b _ _ ha hb => rw [LinearMap.add_apply, ha, hb, add_zero]
        | smul c a _ ha => rw [LinearMap.smul_apply, ha, smul_zero]
      have h3 := h2 _ h1
      simp only [LinearMap.sub_apply, LinearMap.smul_apply, hfW, hpf, pfF, how, LinearMap.comp_apply,
        Submodule.coe_subtype, LinearMap.proj_apply, Fin.append_left, smul_eq_mul, mul_one] at h3
      have hc1 : c = 1 := by linarith
      rw [← hc, hc1, one_smul]
    have h1 : (Fl is i0).comp W.subtype ∈ H := by
      have h2 : fW is - fW i0 ∈ H := by
        refine (Submodule.Quotient.mk_eq_zero H).1 ?_
        have : πW (fW is - fW i0) = 0 := by
          rw [map_sub]
          change fb is - fb i0 = 0
          rw [hfbeq is, sub_self]
        exact this
      have h3 := H.add_mem (hFmod is i0) h2
      rwa [sub_add_cancel] at h3
    exact hcaseA' is his h1
  push Not at hk2
  -- several classes: the levels, then the estimate
  obtain ⟨lev, hlevsurj, hlevind⟩ := flag_levels fb hfbspan hfb0 k rfl (by omega)
  have hDsupp' : ∀ n, (D n).primeFactors ⊆ primes l := hDsupp
  exact several_classes l hl hs hST L hL P hP0 R T δ0 hR hT1 hT2 hTR hTb hδ0pos hδ1 Y c0 c1 w
    hYt hY0 hw0 hc00 hc10 hc0u hc1l hc1u m0 m1 hm0 hm1 γ C2 lc hC20 hlc0 hlcAll hγb Tv hTclose
    bs θ D hD hD0 hdvd0 hDsupp' qu hqu0 hqudvd hqusupp x y zg hx hy hxq M hMi hgen hFv hnz hθH
    k hk2 rfl lev hlevsurj hlevind

end TwoPrimesFlag
