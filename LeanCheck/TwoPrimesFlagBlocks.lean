import LeanCheck.TwoPrimesCommonGrid

/-!
# TwoPrimes: the lemma on partitions for blocks of bases

`flag_blocks` is Lemma 6.12 of the article for sets of several bases, with the subspace theorem as a
hypothesis.  It follows from the proof for single bases, since bases whose entries are equal lie at
the same level (`flag_same`).
-/

namespace TwoPrimesFlag

open Finset Real Filter TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

variable {s : ℕ}

set_option maxHeartbeats 1000000 in
/-- `flag`, with equal entries at equal levels. -/
theorem flag_same (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 0 < s) (hST : SubspaceThm (primes l))
    (L : ℕ) (hL : L ≠ 0) (Y : ℕ → ℝ) (hY : Tendsto Y atTop atTop) (γ : ℕ → Fin s → ℚ)
    (hlat : ∀ n i, InLat (L * l i ^ ⌊Y n / log (l i)⌋₊) (γ n i))
    (Γ Mm : ℕ → ℝ) (C : ℝ) (hΓ : ∀ n i, |(γ n i : ℝ)| ≤ Γ n)
    (hM : ∀ n i j, |(γ n i : ℝ) - γ n j| ≤ Mm n) (hC : ∀ n, Γ n ≤ C)
    (hne : ∀ n, ∃ i j, γ n i ≠ γ n j)
    (hrel : ∀ c : Fin s → ℚ, (∃ᶠ n in atTop, ∑ i, c i * γ n i = 0) → ∑ i, c i = 0) :
    ∃ M : Set ℕ, M.Infinite ∧ ∃ k : ℕ, 2 ≤ k ∧ ∃ f : Fin s → Fin k, Function.Surjective f ∧
      (∀ i j, (∀ n, γ n i = γ n j) → f i = f j) ∧
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, n ∈ M →
        exp (-ε * Y n) ≤ Γ n * Mm n ^ (k - 1) * exp ((∑ t, lamB l f t) * Y n) := by
  classical
  set m : ℕ → Fin s → ℕ := fun n i => ⌊Y n / log (l i)⌋₊ with hm
  set D : ℕ → ℕ := fun n => ∏ i, l i ^ m n i with hD
  have hl0 : ∀ i, l i ≠ 0 := fun i => by have := hl i; omega
  have hD0 : ∀ n, D n ≠ 0 := fun n => prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hl0 i)
  have hdvd : ∀ n j, l j ^ m n j ∣ D n := fun n j =>
    dvd_prod_of_mem (fun i => l i ^ m n i) (mem_univ j)
  choose z hz using hlat
  set x : ℕ → Fin s → ℤ := fun n j => ((D n / l j ^ m n j : ℕ) : ℤ) * z n j with hx
  have hxq : ∀ n j, (x n j : ℚ) = (D n : ℚ) * (L : ℚ) * γ n j := by
    intro n j
    have h1 : ((l j ^ m n j : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero (m n j) (hl0 j)
    have h2 : ((D n / l j ^ m n j : ℕ) : ℚ) = (D n : ℚ) / ((l j ^ m n j : ℕ) : ℚ) :=
      Nat.cast_div (hdvd n j) h1
    have h3 : (z n j : ℚ) = γ n j * ((L : ℚ) * ((l j ^ m n j : ℕ) : ℚ)) := by
      rw [← hz n j, Nat.cast_mul]
    simp only [hx, Int.cast_mul, Int.cast_natCast]
    rw [h2, h3]
    field_simp
  have hDL : ∀ n, (D n : ℚ) * (L : ℚ) ≠ 0 := fun n =>
    mul_ne_zero (by exact_mod_cast hD0 n) (by exact_mod_cast hL)
  obtain ⟨M, _, hMi, hgen⟩ := generic_span x Set.univ Set.infinite_univ
  set W := spanW x M with hW
  set k := Module.finrank ℚ W with hk
  let f : Fin s → Module.Dual ℚ W := fun j => (LinearMap.proj j).comp W.subtype
  have hf : ∀ (j : Fin s) (w : W), f j w = (w : Fin s → ℚ) j := fun _ _ => rfl
  -- the vector of ones lies in `W`
  have h1W : (fun _ => (1 : ℚ)) ∈ W := by
    intro c hc
    simp only [mul_one]
    refine hrel c (Nat.frequently_atTop_iff_infinite.2 (hMi.mono fun n hn => ?_))
    have h1 := hc n hn
    have h2 : ∑ j, c j * (x n j : ℚ) = ((D n : ℚ) * (L : ℚ)) * ∑ j, c j * γ n j := by
      rw [mul_sum]
      exact sum_congr rfl fun j _ => by rw [hxq]; ring
    rw [h2] at h1
    exact (mul_eq_zero.1 h1).resolve_left (hDL n)
  have hxW : ∀ n ∈ M, (fun j => (x n j : ℚ)) ∈ W := fun n hn => mem_spanW x hn
  have hxne : ∀ n, ∃ i j, (x n i : ℚ) ≠ (x n j : ℚ) := by
    intro n
    obtain ⟨i, j, hij⟩ := hne n
    refine ⟨i, j, fun h => hij ?_⟩
    rw [hxq, hxq] at h
    exact mul_left_cancel₀ (hDL n) h
  have hk2 : 2 ≤ k := by
    obtain ⟨n, hn⟩ := hMi.nonempty
    obtain ⟨i, j, hij⟩ := hxne n
    have hli : LinearIndependent ℚ ![(⟨_, h1W⟩ : W), ⟨_, hxW n hn⟩] := by
      rw [LinearIndependent.pair_iff]
      intro a b hab
      have h2 := congrArg (Subtype.val) hab
      have hi := congrFun h2 i
      have hj := congrFun h2 j
      simp only [Submodule.coe_add, SetLike.val_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        mul_one, ZeroMemClass.coe_zero, Pi.zero_apply] at hi hj
      have hb : b = 0 := by
        have h3 : b * ((x n i : ℚ) - (x n j : ℚ)) = 0 := by linear_combination hi - hj
        exact (mul_eq_zero.1 h3).resolve_right (sub_ne_zero.2 hij)
      refine ⟨?_, hb⟩
      rw [hb, zero_mul, add_zero] at hi
      exact hi
    simpa using hli.fintype_card_le_finrank
  have hf0 : ∀ j, f j ≠ 0 := by
    intro j h
    have h1 := LinearMap.congr_fun h ⟨_, h1W⟩
    rw [hf, LinearMap.zero_apply] at h1
    exact one_ne_zero h1
  -- the coordinate forms span the dual space
  have hspan : Submodule.span ℚ (Set.range f) = ⊤ := by
    by_contra hne'
    obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne')
    set w : W := (Module.evalEquiv ℚ W).symm φ with hw
    have hφw : ∀ g : Module.Dual ℚ W, φ g = g w := fun g => by
      rw [hw, Module.apply_evalEquiv_symm_apply]
    have hw0 : w = 0 := by
      refine Subtype.ext (funext fun j => ?_)
      have h1 : φ (f j) = 0 := hφ (Submodule.subset_span (Set.mem_range_self j))
      rw [hφw, hf] at h1
      exact h1
    exact hφ0 (LinearMap.ext fun g => by rw [hφw, hw0, map_zero, LinearMap.zero_apply])
  obtain ⟨κ, a, ha, haspan, hali⟩ := exists_linearIndependent' ℚ f
  have hκ : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = k := by
    have b : Module.Basis κ ℚ (Module.Dual ℚ W) :=
      Module.Basis.mk hali (by rw [haspan, hspan])
    rw [← Module.finrank_eq_card_basis b, Subspace.dual_finrank_eq]
  let eκ : Fin k ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let g : Fin k → Fin s := fun t => a (eκ t)
  have hgli : LinearIndependent ℚ (f ∘ g) := hali.comp eκ eκ.injective
  have hgspan : Submodule.span ℚ (Set.range (f ∘ g)) = ⊤ := by
    have : Set.range (f ∘ g) = Set.range (f ∘ a) := by
      refine Set.Subset.antisymm (Set.range_subset_iff.2 fun t => ⟨eκ t, rfl⟩)
        (Set.range_subset_iff.2 fun u => ⟨eκ.symm u, ?_⟩)
      simp only [Function.comp, g, Equiv.apply_symm_apply]
    rw [this, haspan, hspan]
  -- the levels
  set V : ℕ → Submodule ℚ (Module.Dual ℚ W) :=
    fun q => Submodule.span ℚ ((f ∘ g) '' {u : Fin k | u.val < q}) with hV
  have hVmono : ∀ {q q'}, q ≤ q' → V q ≤ V q' := fun h =>
    Submodule.span_mono (Set.image_mono fun u hu => lt_of_lt_of_le hu h)
  have hVtop : V k = ⊤ := by
    have : {u : Fin k | u.val < k} = Set.univ := Set.eq_univ_of_forall fun u => u.isLt
    simp only [hV, this, Set.image_univ, hgspan]
  have hlevne : ∀ j, (univ.filter fun t : Fin k => f j ∈ V (t.val + 1)).Nonempty := by
    intro j
    refine ⟨⟨k - 1, by omega⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    have : k - 1 + 1 = k := by omega
    simp only [this, hVtop, Submodule.mem_top]
  let lev : Fin s → Fin k := fun j => (univ.filter fun t : Fin k => f j ∈ V (t.val + 1)).min' (hlevne j)
  have hlev1 : ∀ j, f j ∈ V ((lev j).val + 1) := fun j =>
    (mem_filter.1 (min'_mem _ (hlevne j))).2
  have hlev2 : ∀ j, f j ∉ V (lev j).val := by
    intro j h
    rcases Nat.eq_zero_or_pos (lev j).val with h0 | h0
    · rw [h0] at h
      have : V 0 = ⊥ := by
        have e : {u : Fin k | u.val < 0} = ∅ := Set.eq_empty_of_forall_notMem fun u hu => by
          exact Nat.not_lt_zero _ hu
        simp only [hV, e, Set.image_empty, Submodule.span_empty]
      rw [this, Submodule.mem_bot] at h
      exact hf0 j h
    · set t' : Fin k := ⟨(lev j).val - 1, by have := (lev j).isLt; omega⟩ with ht'
      have e : t'.val + 1 = (lev j).val := by simp only [ht']; omega
      have hmem : t' ∈ univ.filter fun t : Fin k => f j ∈ V (t.val + 1) :=
        mem_filter.2 ⟨mem_univ _, by rw [e]; exact h⟩
      have h1 : lev j ≤ t' := min'_le _ _ hmem
      have h2 : (lev j).val ≤ (lev j).val - 1 := h1
      omega
  have hlevg : ∀ t, lev (g t) = t := by
    intro t
    have h1 : f (g t) ∈ V (t.val + 1) :=
      Submodule.subset_span ⟨t, Nat.lt_succ_self _, rfl⟩
    have h2 : lev (g t) ≤ t := min'_le _ t (mem_filter.2 ⟨mem_univ t, h1⟩)
    refine le_antisymm h2 (not_lt.1 fun hlt => ?_)
    have h3 : f (g t) ∈ V t.val := hVmono (Nat.succ_le_of_lt hlt) (hlev1 (g t))
    refine hgli.notMem_span_image (x := t) (s := {u : Fin k | u.val < t.val}) ?_ h3
    exact fun h => Nat.lt_irrefl _ h
  have hsurj : Function.Surjective lev := fun t => ⟨g t, hlevg t⟩
  -- every transversal of the levels is independent
  have htrans : ∀ i : Fin k → Fin s, (∀ t, lev (i t) = t) → LinearIndependent ℚ (f ∘ i) := by
    intro i hi
    rw [Fintype.linearIndependent_iff]
    intro c hc t
    by_contra hct
    set T : Finset (Fin k) := univ.filter fun u => c u ≠ 0 with hT
    have hTne : T.Nonempty := ⟨t, mem_filter.2 ⟨mem_univ _, hct⟩⟩
    set q := T.max' hTne with hq
    have hcq : c q ≠ 0 := (mem_filter.1 (T.max'_mem hTne)).2
    have hsum : c q • f (i q) = -∑ u ∈ univ.erase q, c u • f (i u) := by
      have h1 := add_sum_erase univ (fun u => c u • (f ∘ i) u) (mem_univ q)
      rw [hc] at h1
      exact eq_neg_of_add_eq_zero_left h1
    have hmem : c q • f (i q) ∈ V q.val := by
      rw [hsum]
      refine Submodule.neg_mem _ (Submodule.sum_mem _ fun u hu => ?_)
      by_cases hcu : c u = 0
      · rw [hcu, zero_smul]; exact Submodule.zero_mem _
      · have h1 : u ≤ q := le_max' _ u (mem_filter.2 ⟨mem_univ u, hcu⟩)
        have h2 : u < q := lt_of_le_of_ne h1 (mem_erase.1 hu).1
        have h3 := hlev1 (i u)
        rw [hi u] at h3
        exact Submodule.smul_mem _ _ (hVmono (Nat.succ_le_of_lt h2) h3)
    have h4 : f (i q) ∈ V q.val := by
      have := Submodule.smul_mem (V q.val) (c q)⁻¹ hmem
      rwa [inv_smul_smul₀ hcq] at this
    have h5 := hlev2 (i q)
    rw [hi q] at h5
    exact h5 h4
  have hind : ∀ i : Fin k → Fin s, (∀ t, lev (i t) = t) →
      IndepOn W (fun t => Pi.single (i t) 1) := by
    intro i hi c hc
    have hp : ∀ (j : Fin s) (w : Fin s → ℚ), pair (Pi.single j 1) w = w j := by
      intro j w
      unfold pair
      rw [sum_eq_single j]
      · rw [Pi.single_eq_same, one_mul]
      · intro u _ hu; rw [Pi.single_eq_of_ne hu, zero_mul]
      · intro h; exact absurd (mem_univ j) h
    have h0 : ∑ t, c t • (f ∘ i) t = 0 := by
      refine LinearMap.ext fun w => ?_
      rw [LinearMap.sum_apply, LinearMap.zero_apply]
      have := hc (w : Fin s → ℚ) w.2
      simp only [hp] at this
      simpa only [LinearMap.smul_apply, Function.comp, hf, smul_eq_mul] using this
    exact funext fun t => Fintype.linearIndependent_iff.1 (htrans i hi) c h0 t
  have hp : ∀ (j : Fin s) (w : Fin s → ℚ), pair (Pi.single j 1) w = w j := by
    intro j w
    unfold pair
    rw [sum_eq_single j]
    · rw [Pi.single_eq_same, one_mul]
    · intro u _ hu; rw [Pi.single_eq_of_ne hu, zero_mul]
    · intro h; exact absurd (mem_univ j) h
  -- the forms
  set t0 : Fin k := ⟨0, by omega⟩ with ht0
  set Finf : Fin k → Fin s → ℚ := fun t =>
    if t = t0 then Pi.single (g t0) 1 else Pi.single (g t) 1 - Pi.single (g t0) 1 with hFinf
  have hpinf : ∀ (t : Fin k) (w : Fin s → ℚ),
      pair (Finf t) w = if t = t0 then w (g t0) else w (g t) - w (g t0) := by
    intro t w
    simp only [hFinf]
    split_ifs
    · exact hp _ _
    · have : pair (Pi.single (g t) 1 - Pi.single (g t0) 1) w
          = pair (Pi.single (g t) 1) w - pair (Pi.single (g t0) 1) w := by
        unfold pair
        rw [← sum_sub_distrib]
        exact sum_congr rfl fun u _ => by rw [Pi.sub_apply]; ring
      rw [this, hp, hp]
  have hinfind : IndepOn W Finf := by
    intro c hc
    set c' : Fin k → ℚ := fun t => if t = t0 then c t0 - ∑ u ∈ univ.erase t0, c u else c t with hc'
    have h1 : c' = 0 := by
      refine hind g hlevg c' fun w hw => ?_
      have h2 := hc w hw
      simp only [hp]
      simp only [hpinf] at h2
      rw [← add_sum_erase _ _ (mem_univ t0)] at h2 ⊢
      rw [if_pos rfl] at h2
      have e1 : ∑ t ∈ univ.erase t0, c t * (if t = t0 then w (g t0) else w (g t) - w (g t0))
          = ∑ t ∈ univ.erase t0, c t * w (g t) - (∑ t ∈ univ.erase t0, c t) * w (g t0) := by
        rw [sum_mul, ← sum_sub_distrib]
        exact sum_congr rfl fun t ht => by rw [if_neg (mem_erase.1 ht).1]; ring
      have e2 : ∑ t ∈ univ.erase t0, c' t * w (g t) = ∑ t ∈ univ.erase t0, c t * w (g t) :=
        sum_congr rfl fun t ht => by simp only [hc', if_neg (mem_erase.1 ht).1]
      have e3 : c' t0 = c t0 - ∑ u ∈ univ.erase t0, c u := by simp only [hc', if_pos]
      rw [e1] at h2
      rw [e2, e3]
      linear_combination h2
    have hrest : ∀ t, t ≠ t0 → c t = 0 := by
      intro t ht
      have h2 := congrFun h1 t
      simp only [hc', if_neg ht, Pi.zero_apply] at h2
      exact h2
    funext t
    by_cases ht : t = t0
    · have h2 := congrFun h1 t0
      simp only [hc', if_pos, Pi.zero_apply] at h2
      rw [sum_eq_zero (fun u hu => hrest u (mem_erase.1 hu).1), sub_zero] at h2
      rw [ht]; exact h2
    · exact hrest t ht
  -- the forms at the primes
  set expo : Fin s → ℕ → ℝ := fun j r => ((l j).factorization r : ℝ) / log (l j) with hexpo
  have hblock : ∀ t : Fin k, (univ.filter fun j => lev j = t).Nonempty := fun t =>
    ⟨g t, mem_filter.2 ⟨mem_univ _, hlevg t⟩⟩
  have hmin : ∀ (r : ℕ) (t : Fin k), ∃ j, lev j = t ∧ expoF l _ (hblock t) r = expo j r := by
    intro r t
    obtain ⟨j, hj, he⟩ := exists_mem_eq_inf' (hblock t) fun j => expo j r
    exact ⟨j, (mem_filter.1 hj).2, he⟩
  choose ir hirlev hirmin using hmin
  have hpind : ∀ r ∈ primes l, IndepOn W (fun t => Pi.single (ir r t) 1) :=
    fun r _ => hind (ir r) (hirlev r)
  have hsame : ∀ i j, (∀ n, γ n i = γ n j) → lev i = lev j := by
    intro i j h
    have hfij : f i = f j := by
      refine LinearMap.ext fun w => ?_
      have hc : (Pi.single i 1 - Pi.single j 1 : Fin s → ℚ) ∈ rels x M := by
        intro n _
        have e : (x n i : ℚ) = (x n j : ℚ) := by rw [hxq, hxq, h n]
        simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, Pi.single_apply, ite_mul, one_mul,
          zero_mul, sum_ite_eq', mem_univ, if_true, e, sub_self]
      have h1 := w.2 _ hc
      simp only [Pi.sub_apply, sub_mul, sum_sub_distrib, Pi.single_apply, ite_mul, one_mul,
        zero_mul, sum_ite_eq', mem_univ, if_true, sub_eq_zero] at h1
      rw [hf, hf]
      exact h1
    have e : (univ.filter fun t : Fin k => f i ∈ V (t.val + 1))
        = univ.filter fun t : Fin k => f j ∈ V (t.val + 1) := by rw [hfij]
    simp only [lev]
    congr 1
  refine ⟨M, hMi, k, hk2, lev, hsurj, hsame, fun ε hε => ?_⟩
  have hsR : (0 : ℝ) < s := by exact_mod_cast hs
  set ε' : ℝ := ε / (2 * s) with hε'
  have hε'0 : 0 < ε' := div_pos hε (by positivity)
  obtain ⟨c0, hc0, hbound⟩ := form_bound (primes l) (primes_prime l) hST x M hgen hk2 rfl
    Finf (fun r t => Pi.single (ir r t) 1) hinfind hpind ε' hε'0
  set C1 : ℝ := max C 1 with hC1
  have hC10 : 0 < C1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  set c1 : ℝ := c0 * ((L : ℝ) * C1) ^ (-ε') / (L : ℝ) ^ k with hc1
  have hc10 : 0 < c1 :=
    div_pos (mul_pos hc0 (rpow_pos_of_pos (mul_pos hLR hC10) _)) (pow_pos hLR _)
  have htend : Tendsto (fun n => exp (-(ε / 2 * Y n))) atTop (nhds 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp (hY.const_mul_atTop (by linarith))
  have hsmall : ∀ᶠ n in atTop, exp (-(ε / 2 * Y n)) ≤ c1 :=
    htend.eventually_le_const hc10
  filter_upwards [hbound, hsmall, hY.eventually_ge_atTop 0] with n hn hn2 hY0 hnM
  have hΓ0 : 0 ≤ Γ n := le_trans (abs_nonneg _) (hΓ n ⟨0, hs⟩)
  have hMm0 : 0 ≤ Mm n := le_trans (abs_nonneg _) (hM n ⟨0, hs⟩ ⟨0, hs⟩)
  have hDR : (0 : ℝ) < D n := by exact_mod_cast Nat.pos_of_ne_zero (hD0 n)
  have hxR : ∀ j, (x n j : ℝ) = (D n : ℝ) * L * (γ n j : ℝ) := by
    intro j
    have := congrArg (fun q : ℚ => (q : ℝ)) (hxq n j)
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using this
  have hx0 : x n ≠ 0 := by
    intro h
    obtain ⟨i, j, hij⟩ := hxne n
    rw [h] at hij
    exact hij rfl
  have hmain := hn hnM hx0
  -- the place at infinity
  have hinfb : (∏ t, |(pair (Finf t) (fun j => (x n j : ℚ)) : ℝ)|)
      ≤ ((D n : ℝ) * L * Γ n) * ((D n : ℝ) * L * Mm n) ^ (k - 1) := by
    rw [← mul_prod_erase _ _ (mem_univ t0)]
    have hDL0 : (0 : ℝ) ≤ (D n : ℝ) * L := mul_nonneg hDR.le hLR.le
    refine mul_le_mul ?_ ?_ (prod_nonneg fun _ _ => abs_nonneg _) (mul_nonneg hDL0 hΓ0)
    · rw [hpinf, if_pos rfl, Rat.cast_intCast, hxR, abs_mul, abs_of_nonneg hDL0]
      exact mul_le_mul_of_nonneg_left (hΓ n _) hDL0
    · have hcard' : (univ.erase t0).card = k - 1 := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      rw [← hcard', ← prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) fun t ht => ?_
      rw [hpinf, if_neg (mem_erase.1 ht).1, Rat.cast_sub, Rat.cast_intCast, Rat.cast_intCast,
        hxR, hxR, ← mul_sub, abs_mul, abs_of_nonneg hDL0]
      exact mul_le_mul_of_nonneg_left (hM n _ _) hDL0
  -- the primes
  have hpb : ∀ r ∈ primes l, ∀ t : Fin k,
      (padicNorm r (pair (Pi.single (ir r t) 1) (fun j => (x n j : ℚ))) : ℝ)
        ≤ exp ((Y n * expoF l _ (hblock t) r - ((D n).factorization r : ℝ)) * log r) := by
    intro r hr t
    have hrp : r.Prime := primes_prime l r hr
    have : Fact r.Prime := ⟨hrp⟩
    set j := ir r t with hj
    set q : ℕ := D n / l j ^ m n j with hq
    have hq0 : q ≠ 0 := by
      rw [hq, Nat.div_ne_zero_iff]
      exact ⟨pow_ne_zero _ (hl0 j), Nat.le_of_dvd (Nat.pos_of_ne_zero (hD0 n)) (hdvd n j)⟩
    have hrR : (0 : ℝ) < r := by exact_mod_cast hrp.pos
    have h1 : padicNorm r (pair (Pi.single j 1) (fun u => (x n u : ℚ)))
        ≤ padicNorm r (q : ℚ) := by
      rw [hp]
      have e : (x n j : ℚ) = (q : ℚ) * (z n j : ℚ) := by
        simp only [hx, Int.cast_mul, Int.cast_natCast, ← hq]
      rw [e, padicNorm.mul]
      exact mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)
    have h2 : padicNorm r (q : ℚ) = (r : ℚ) ^ (-(q.factorization r : ℤ)) := by
      rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hq0), padicValRat.of_nat,
        Nat.factorization_def q hrp]
    have hfac : q.factorization r + m n j * (l j).factorization r = (D n).factorization r := by
      have h3 := Nat.factorization_div (hdvd n j)
      have h4 := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (hl0 j)) (hD0 n)).2 (hdvd n j) r
      have h5 : q.factorization r = (D n).factorization r - (l j ^ m n j).factorization r := by
        rw [hq, h3, Finsupp.tsub_apply]
      rw [Nat.factorization_pow] at h4 h5
      simp only [Finsupp.smul_apply, smul_eq_mul] at h4 h5
      omega
    have h6 : (padicNorm r (q : ℚ) : ℝ) = exp (-(q.factorization r : ℝ) * log r) := by
      rw [h2, Rat.cast_zpow, Rat.cast_natCast, ← rpow_intCast, rpow_def_of_pos hrR]
      congr 1
      push_cast
      ring
    have h7 : (m n j : ℝ) * ((l j).factorization r : ℝ) ≤ Y n * expoF l _ (hblock t) r := by
      have h8 : expoF l _ (hblock t) r = expo j r := hirmin r t
      have hlj : 0 < log (l j) := log_pos (by exact_mod_cast (show 1 < l j by have := hl j; omega))
      have h9 : (m n j : ℝ) ≤ Y n / log (l j) := Nat.floor_le (div_nonneg hY0 hlj.le)
      rw [h8]
      refine le_trans (mul_le_mul_of_nonneg_right h9 (Nat.cast_nonneg _)) (le_of_eq ?_)
      simp only [hexpo]
      ring
    refine le_trans ((Rat.cast_le (K := ℝ)).2 h1) ?_
    rw [h6, exp_le_exp]
    refine mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg r)
    have h10 : (q.factorization r : ℝ) + (m n j : ℝ) * ((l j).factorization r : ℝ)
        = ((D n).factorization r : ℝ) := by exact_mod_cast hfac
    linarith
  have hlogD : log (D n) = ∑ r ∈ primes l, ((D n).factorization r : ℝ) * log r := by
    have hsupp : (D n).factorization.support ⊆ primes l := by
      rw [Nat.support_factorization]
      intro r hr
      rw [Nat.mem_primeFactors] at hr
      obtain ⟨i, _, hi⟩ := (Prime.dvd_finset_prod_iff hr.1.prime _).1 hr.2.1
      exact prime_mem_primes hl hr.1 (hr.1.dvd_of_dvd_pow hi)
    rw [log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ hsupp _ (fun r _ => by simp)]
  have hlam : ∀ t, lamB l lev t = ∑ r ∈ primes l, expoF l _ (hblock t) r * log r := by
    intro t
    rw [lamB, dif_pos (hblock t)]
    rfl
  have hprimes : (∏ r ∈ primes l, ∏ t, (padicNorm r
        (pair (Pi.single (ir r t) 1) (fun j => (x n j : ℚ))) : ℝ))
      ≤ exp (Y n * (∑ t, lamB l lev t) - k * log (D n)) := by
    have h1 : (∏ r ∈ primes l, ∏ t, (padicNorm r
          (pair (Pi.single (ir r t) 1) (fun j => (x n j : ℚ))) : ℝ))
        ≤ ∏ r ∈ primes l, ∏ t,
            exp ((Y n * expoF l _ (hblock t) r - ((D n).factorization r : ℝ)) * log r) := by
      refine Finset.prod_le_prod₀ (fun r _ => prod_nonneg fun t _ => ?_) fun r hr => ?_
      · exact_mod_cast padicNorm.nonneg _
      · refine Finset.prod_le_prod₀ (fun t _ => ?_) fun t _ => hpb r hr t
        exact_mod_cast padicNorm.nonneg _
    refine h1.trans (le_of_eq ?_)
    simp only [← exp_sum]
    congr 1
    have e : ∀ r, ∑ t, (Y n * expoF l _ (hblock t) r - ((D n).factorization r : ℝ)) * log r
        = Y n * (∑ t, expoF l _ (hblock t) r * log r)
          - k * (((D n).factorization r : ℝ) * log r) := by
      intro r
      rw [mul_sum]
      have : (k : ℝ) * (((D n).factorization r : ℝ) * log r)
          = ∑ _t : Fin k, ((D n).factorization r : ℝ) * log r := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [this, ← sum_sub_distrib]
      exact sum_congr rfl fun t _ => by ring
    simp only [e, sum_sub_distrib, ← mul_sum]
    rw [hlogD, sum_comm]
    simp only [hlam]
  have htotal : c0 * sz (x n) ^ (-ε')
      ≤ (L : ℝ) ^ k * (Γ n * Mm n ^ (k - 1) * exp ((∑ t, lamB l lev t) * Y n)) := by
    refine hmain.trans ((mul_le_mul hinfb hprimes
      (prod_nonneg fun r _ => prod_nonneg fun t _ => by exact_mod_cast padicNorm.nonneg _)
      (mul_nonneg (mul_nonneg (mul_nonneg hDR.le hLR.le) hΓ0)
        (pow_nonneg (mul_nonneg (mul_nonneg hDR.le hLR.le) hMm0) _))).trans (le_of_eq ?_))
    have hk1 : k = (k - 1) + 1 := by omega
    have hDk : exp (k * log (D n)) = (D n : ℝ) ^ k := by
      rw [exp_nat_mul, exp_log hDR]
    rw [exp_sub, hDk]
    have e1 : ((D n : ℝ) * L * Γ n) * ((D n : ℝ) * L * Mm n) ^ (k - 1)
        = (D n : ℝ) ^ k * (L : ℝ) ^ k * (Γ n * Mm n ^ (k - 1)) := by
      have e2 : ((D n : ℝ) * L) ^ k = ((D n : ℝ) * L) ^ (k - 1) * ((D n : ℝ) * L) := by
        rw [← pow_succ, ← hk1]
      rw [← mul_pow, e2, mul_pow ((D n : ℝ) * L) (Mm n)]
      ring
    rw [e1, mul_comm (Y n)]
    have hDk0 : (D n : ℝ) ^ k ≠ 0 := pow_ne_zero _ hDR.ne'
    field_simp
  -- the size of `x`
  have hDexp : (D n : ℝ) ≤ exp (s * Y n) := by
    have h1 : ∀ i, ((l i ^ m n i : ℕ) : ℝ) ≤ exp (Y n) := by
      intro i
      have hlj : 0 < log (l i) := log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
      have hli : (0 : ℝ) < l i := by exact_mod_cast Nat.pos_of_ne_zero (hl0 i)
      have h9 : (m n i : ℝ) * log (l i) ≤ Y n :=
        (le_div_iff₀ hlj).1 (Nat.floor_le (div_nonneg hY0 hlj.le))
      rw [Nat.cast_pow, ← exp_log (pow_pos hli (m n i)), log_pow, exp_le_exp]
      exact h9
    have h2 : (D n : ℝ) ≤ ∏ _i : Fin s, exp (Y n) := by
      rw [hD, Nat.cast_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => h1 i
    rwa [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul] at h2
  have hszle : sz (x n) ≤ (L : ℝ) * C1 * exp (s * Y n) := by
    refine sz_le _ (mul_nonneg (mul_nonneg hLR.le hC10.le) (exp_pos _).le) fun j => ?_
    rw [hxR, abs_mul, abs_of_nonneg (mul_nonneg hDR.le hLR.le)]
    have h1 : |(γ n j : ℝ)| ≤ C1 := le_trans (hΓ n j) (le_trans (hC n) (le_max_left _ _))
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right hDexp hLR.le) h1 (abs_nonneg _)
      (mul_nonneg (exp_pos _).le hLR.le)) (le_of_eq ?_)
    ring
  have hsz1 : 0 < sz (x n) := lt_of_lt_of_le one_pos (one_le_sz _ hx0)
  have hlow : ((L : ℝ) * C1) ^ (-ε') * exp (-(ε / 2 * Y n)) ≤ sz (x n) ^ (-ε') := by
    have h1 := rpow_le_rpow_of_nonpos hsz1 hszle (show -ε' ≤ 0 by linarith)
    rw [mul_rpow (mul_nonneg hLR.le hC10.le) (exp_pos _).le, ← exp_mul] at h1
    have e : (s : ℝ) * Y n * -ε' = -(ε / 2 * Y n) := by
      rw [hε']
      field_simp
    rwa [e] at h1
  have hfinal : c1 * exp (-(ε / 2 * Y n))
      ≤ Γ n * Mm n ^ (k - 1) * exp ((∑ t, lamB l lev t) * Y n) := by
    have h1 := (mul_le_mul_of_nonneg_left hlow hc0.le).trans htotal
    have hLk : (0 : ℝ) < (L : ℝ) ^ k := pow_pos hLR _
    rw [hc1, div_mul_eq_mul_div, div_le_iff₀ hLk, mul_assoc]
    rw [mul_comm (Γ n * Mm n ^ (k - 1) * exp ((∑ t, lamB l lev t) * Y n))]
    exact h1
  have hsplit : exp (-ε * Y n) = exp (-(ε / 2 * Y n)) * exp (-(ε / 2 * Y n)) := by
    rw [← exp_add]; congr 1; ring
  rw [hsplit]
  exact le_trans (mul_le_mul_of_nonneg_right hn2 (exp_pos _).le) hfinal

/-- **Lemma 6.12 for blocks of bases.**  `a` says to which block each base belongs, and `γ n u`
lies in the grid of every base of the block `u`.  The levels `f` are unions of blocks, and there
are at most as many as blocks. -/
theorem flag_blocks {m : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 0 < s)
    (hST : SubspaceThm (primes l)) (a : Fin s → Fin m) (ha : Function.Surjective a)
    (L : ℕ) (hL : L ≠ 0) (Y : ℕ → ℝ) (hY : Tendsto Y atTop atTop) (γ : ℕ → Fin m → ℚ)
    (hlat : ∀ n i, InLat (L * l i ^ ⌊Y n / log (l i)⌋₊) (γ n (a i)))
    (Γ Mm : ℕ → ℝ) (C : ℝ) (hΓ : ∀ n u, |(γ n u : ℝ)| ≤ Γ n)
    (hM : ∀ n u v, |(γ n u : ℝ) - γ n v| ≤ Mm n) (hC : ∀ n, Γ n ≤ C)
    (hne : ∀ n, ∃ u v, γ n u ≠ γ n v)
    (hrel : ∀ c : Fin m → ℚ, (∃ᶠ n in atTop, ∑ u, c u * γ n u = 0) → ∑ u, c u = 0) :
    ∃ M : Set ℕ, M.Infinite ∧ ∃ k : ℕ, 2 ≤ k ∧ k ≤ m ∧ ∃ f : Fin s → Fin k,
      Function.Surjective f ∧ (∀ i j, a i = a j → f i = f j) ∧
        ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, n ∈ M →
          exp (-ε * Y n) ≤ Γ n * Mm n ^ (k - 1) * exp ((∑ t, lamB l f t) * Y n) := by
  classical
  have hne' : ∀ n, ∃ i j, γ n (a i) ≠ γ n (a j) := by
    intro n
    obtain ⟨u, v, huv⟩ := hne n
    obtain ⟨i, rfl⟩ := ha u
    obtain ⟨j, rfl⟩ := ha v
    exact ⟨i, j, huv⟩
  have hrel' : ∀ c : Fin s → ℚ, (∃ᶠ n in atTop, ∑ i, c i * γ n (a i) = 0) → ∑ i, c i = 0 := by
    intro c hc
    have hfib : ∀ g : Fin m → ℚ, ∑ i, c i * g (a i)
        = ∑ u, (∑ i ∈ univ.filter (fun i => a i = u), c i) * g u := by
      intro g
      rw [← sum_fiberwise univ a (fun i => c i * g (a i))]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_mul]
      exact sum_congr rfl fun i hi => by rw [(mem_filter.1 hi).2]
    have h1 := hrel (fun u => ∑ i ∈ univ.filter (fun i => a i = u), c i)
      (hc.mono fun n hn => by rw [← hfib]; exact hn)
    rw [← sum_fiberwise univ a c]
    exact h1
  obtain ⟨M, hMi, k, hk, f, hf, hsame, hb⟩ := flag_same l hl hs hST L hL Y hY
    (fun n i => γ n (a i)) hlat Γ Mm C (fun n i => hΓ n _) (fun n i j => hM n _ _) hC hne' hrel'
  choose r hr using ha
  have hfa : ∀ i, f i = f (r (a i)) := fun i =>
    hsame i (r (a i)) fun n => by rw [hr]
  refine ⟨M, hMi, k, hk, ?_, f, hf, fun i j h => by rw [hfa i, hfa j, h], hb⟩
  have hsurj : Function.Surjective fun u => f (r u) := by
    intro t
    obtain ⟨i, hi⟩ := hf t
    exact ⟨a i, (hfa i).symm.trans hi⟩
  simpa using Fintype.card_le_of_surjective _ hsurj

end TwoPrimesFlag
