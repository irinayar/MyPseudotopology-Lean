import LeanCheck.TwoPrimesCommonWindows

/-!
# TwoPrimes: above the critical ratio a late window holds many changes

`more_marks` and `more_changes`, `more_nonzero`: Theorem 6.17 of the article — above the critical
ratio, at most `K` changes (or non-zero digits) of all the bases in a late window `(Y, R Y]` force
the number to be within `P e^(-β Y)` of the common grid at the height `R Y`.  For bases with no
common prime this is Theorem 6.13.  `many_marks_of_exponent`: Corollary 6.18.

The subspace theorem is the **hypothesis** `SubspaceThm`.
-/

namespace TwoPrimesFlag

open Finset Real Filter TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

/-! ## Linear functionals as coefficient vectors -/

variable {N : ℕ}

/-- The coefficients of a linear functional on `ℚ^N`. -/
def coeffs (φ : (Fin N → ℚ) →ₗ[ℚ] ℚ) : Fin N → ℚ := fun j => φ (Pi.single j 1)

lemma pair_coeffs (φ : (Fin N → ℚ) →ₗ[ℚ] ℚ) (w : Fin N → ℚ) : pair (coeffs φ) w = φ w := by
  unfold pair coeffs
  conv_rhs => rw [pi_eq_sum_univ' w]
  rw [map_sum]
  exact sum_congr rfl fun j _ => by rw [map_smul, smul_eq_mul, mul_comm]

lemma indepOn_coeffs {k : ℕ} (W : Submodule ℚ (Fin N → ℚ)) (φ : Fin k → (Fin N → ℚ) →ₗ[ℚ] ℚ)
    (h : LinearIndependent ℚ fun t => (φ t).comp W.subtype) :
    IndepOn W fun t => coeffs (φ t) := by
  intro a ha
  have h0 : ∑ t, a t • (φ t).comp W.subtype = 0 := by
    refine LinearMap.ext fun w => ?_
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    have := ha (w : Fin N → ℚ) w.2
    simp only [pair_coeffs] at this
    simpa only [LinearMap.smul_apply, LinearMap.comp_apply, Submodule.coe_subtype,
      smul_eq_mul] using this
  exact funext fun t => Fintype.linearIndependent_iff.1 h a h0 t

/-- The coordinate functionals span the dual of any subspace. -/
lemma span_coords (W : Submodule ℚ (Fin N → ℚ)) :
    Submodule.span ℚ (Set.range fun j : Fin N =>
      ((LinearMap.proj j : (Fin N → ℚ) →ₗ[ℚ] ℚ)).comp W.subtype) = ⊤ := by
  set f : Fin N → Module.Dual ℚ W := fun j => (LinearMap.proj j).comp W.subtype with hf
  by_contra hne
  obtain ⟨φ, hφ0, hφ⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
  set w : W := (Module.evalEquiv ℚ W).symm φ with hw
  have hφw : ∀ g : Module.Dual ℚ W, φ g = g w := fun g => by
    rw [hw, Module.apply_evalEquiv_symm_apply]
  have hw0 : w = 0 := by
    refine Subtype.ext (funext fun j => ?_)
    have h1 : φ (f j) = 0 := hφ (Submodule.subset_span (Set.mem_range_self j))
    rw [hφw] at h1
    exact h1
  exact hφ0 (LinearMap.ext fun g => by rw [hφw, hw0, map_zero, LinearMap.zero_apply])

/-! ## The levels of a spanning family -/

/-- Nonzero vectors which span a space of dimension `k` can be divided into `k` levels so that
every choice of one from each level is independent. -/
lemma flag_levels {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V] {s : ℕ}
    (f : Fin s → V) (hspan : Submodule.span ℚ (Set.range f) = ⊤) (hf0 : ∀ j, f j ≠ 0)
    (k : ℕ) (hk : Module.finrank ℚ V = k) (hk1 : 1 ≤ k) :
    ∃ lev : Fin s → Fin k, Function.Surjective lev ∧
      ∀ i : Fin k → Fin s, (∀ t, lev (i t) = t) → LinearIndependent ℚ (f ∘ i) := by
  classical
  obtain ⟨κ, a, ha, haspan, hali⟩ := exists_linearIndependent' ℚ f
  have hκ : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = k := by
    have b : Module.Basis κ ℚ V := Module.Basis.mk hali (by rw [haspan, hspan])
    rw [← Module.finrank_eq_card_basis b, hk]
  let eκ : Fin k ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  let g : Fin k → Fin s := fun t => a (eκ t)
  have hgli : LinearIndependent ℚ (f ∘ g) := hali.comp eκ eκ.injective
  have hgspan : Submodule.span ℚ (Set.range (f ∘ g)) = ⊤ := by
    have : Set.range (f ∘ g) = Set.range (f ∘ a) := by
      refine Set.Subset.antisymm (Set.range_subset_iff.2 fun t => ⟨eκ t, rfl⟩)
        (Set.range_subset_iff.2 fun u => ⟨eκ.symm u, ?_⟩)
      simp only [Function.comp, g, Equiv.apply_symm_apply]
    rw [this, haspan, hspan]
  set W : ℕ → Submodule ℚ V :=
    fun q => Submodule.span ℚ ((f ∘ g) '' {u : Fin k | u.val < q}) with hW
  have hWmono : ∀ {q q'}, q ≤ q' → W q ≤ W q' := fun h =>
    Submodule.span_mono (Set.image_mono fun u hu => lt_of_lt_of_le hu h)
  have hWtop : W k = ⊤ := by
    have : {u : Fin k | u.val < k} = Set.univ := Set.eq_univ_of_forall fun u => u.isLt
    simp only [hW, this, Set.image_univ, hgspan]
  have hlevne : ∀ j, (univ.filter fun t : Fin k => f j ∈ W (t.val + 1)).Nonempty := by
    intro j
    refine ⟨⟨k - 1, by omega⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
    have : k - 1 + 1 = k := by omega
    simp only [this, hWtop, Submodule.mem_top]
  let lev : Fin s → Fin k := fun j => (univ.filter fun t : Fin k => f j ∈ W (t.val + 1)).min' (hlevne j)
  have hlev1 : ∀ j, f j ∈ W ((lev j).val + 1) := fun j =>
    (mem_filter.1 (min'_mem _ (hlevne j))).2
  have hlev2 : ∀ j, f j ∉ W (lev j).val := by
    intro j h
    rcases Nat.eq_zero_or_pos (lev j).val with h0 | h0
    · rw [h0] at h
      have : W 0 = ⊥ := by
        have e : {u : Fin k | u.val < 0} = ∅ := Set.eq_empty_of_forall_notMem fun u hu => by
          exact Nat.not_lt_zero _ hu
        simp only [hW, e, Set.image_empty, Submodule.span_empty]
      rw [this, Submodule.mem_bot] at h
      exact hf0 j h
    · set t' : Fin k := ⟨(lev j).val - 1, by have := (lev j).isLt; omega⟩ with ht'
      have e : t'.val + 1 = (lev j).val := by simp only [ht']; omega
      have hmem : t' ∈ univ.filter fun t : Fin k => f j ∈ W (t.val + 1) :=
        mem_filter.2 ⟨mem_univ _, by rw [e]; exact h⟩
      have h1 : lev j ≤ t' := min'_le _ _ hmem
      have h2 : (lev j).val ≤ (lev j).val - 1 := h1
      omega
  have hlevg : ∀ t, lev (g t) = t := by
    intro t
    have h1 : f (g t) ∈ W (t.val + 1) :=
      Submodule.subset_span ⟨t, Nat.lt_succ_self _, rfl⟩
    have h2 : lev (g t) ≤ t := min'_le _ t (mem_filter.2 ⟨mem_univ t, h1⟩)
    refine le_antisymm h2 (not_lt.1 fun hlt => ?_)
    have h3 : f (g t) ∈ W t.val := hWmono (Nat.succ_le_of_lt hlt) (hlev1 (g t))
    refine hgli.notMem_span_image (x := t) (s := {u : Fin k | u.val < t.val}) ?_ h3
    exact fun h => Nat.lt_irrefl _ h
  refine ⟨lev, fun t => ⟨g t, hlevg t⟩, fun i hi => ?_⟩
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
  have hmem : c q • f (i q) ∈ W q.val := by
    rw [hsum]
    refine Submodule.neg_mem _ (Submodule.sum_mem _ fun u hu => ?_)
    by_cases hcu : c u = 0
    · rw [hcu, zero_smul]; exact Submodule.zero_mem _
    · have h1 : u ≤ q := le_max' _ u (mem_filter.2 ⟨mem_univ u, hcu⟩)
      have h2 : u < q := lt_of_le_of_ne h1 (mem_erase.1 hu).1
      have h3 := hlev1 (i u)
      rw [hi u] at h3
      exact Submodule.smul_mem _ _ (hWmono (Nat.succ_le_of_lt h2) h3)
  have h4 : f (i q) ∈ W q.val := by
    have := Submodule.smul_mem (W q.val) (c q)⁻¹ hmem
    rwa [inv_smul_smul₀ hcq] at this
  have h5 := hlev2 (i q)
  rw [hi q] at h5
  exact h5 h4

/-! ## Numbers composed of the primes of `S` -/

/-- The product formula for `L` times a number composed of the primes of `S`. -/
lemma abs_mul_prod_padic (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime) (L q : ℕ) (hq : q ≠ 0)
    (hsupp : q.primeFactors ⊆ S) :
    (((L * q : ℕ) : ℝ)) * ∏ r ∈ S, (padicNorm r ((L * q : ℕ) : ℚ) : ℝ) ≤ L := by
  have h1 : ∀ r ∈ S, (padicNorm r ((L * q : ℕ) : ℚ) : ℝ)
      ≤ exp (-((q.factorization r : ℝ) * log r)) := by
    intro r hr
    have hrp := hS r hr
    have : Fact r.Prime := ⟨hrp⟩
    have hrR : (0 : ℝ) < r := by exact_mod_cast hrp.pos
    have h2 : padicNorm r ((L * q : ℕ) : ℚ) ≤ padicNorm r (q : ℚ) := by
      rw [Nat.cast_mul, padicNorm.mul]
      exact mul_le_of_le_one_left (padicNorm.nonneg _) (by exact_mod_cast padicNorm.of_nat L)
    have h3 : padicNorm r (q : ℚ) = (r : ℚ) ^ (-(q.factorization r : ℤ)) := by
      rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hq), padicValRat.of_nat,
        Nat.factorization_def q hrp]
    have h4 : (padicNorm r (q : ℚ) : ℝ) = exp (-((q.factorization r : ℝ) * log r)) := by
      rw [h3, Rat.cast_zpow, Rat.cast_natCast, ← rpow_intCast, rpow_def_of_pos hrR]
      congr 1
      push_cast
      ring
    exact le_trans ((Rat.cast_le (K := ℝ)).2 h2) h4.le
  have h5 : ∏ r ∈ S, (padicNorm r ((L * q : ℕ) : ℚ) : ℝ)
      ≤ ∏ r ∈ S, exp (-((q.factorization r : ℝ) * log r)) :=
    Finset.prod_le_prod₀ (fun r _ => by exact_mod_cast padicNorm.nonneg _) h1
  have h6 : log q = ∑ r ∈ S, (q.factorization r : ℝ) * log r := by
    have hs : q.factorization.support ⊆ S := by rw [Nat.support_factorization]; exact hsupp
    rw [log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ hs _ (fun r _ => by simp)]
  have h7 : ∏ r ∈ S, exp (-((q.factorization r : ℝ) * log r)) = (q : ℝ)⁻¹ := by
    rw [← exp_sum, sum_neg_distrib, ← h6, exp_neg, exp_log]
    exact_mod_cast Nat.pos_of_ne_zero hq
  rw [h7] at h5
  have hqR : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero hq
  refine (mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg _)).trans (le_of_eq ?_)
  rw [Nat.cast_mul]
  field_simp

/-! ## A fixed combination of reciprocals of such numbers cannot be too small -/

/-- Let `y n t = L q n t` with `q n t` composed of the primes of `S`.  A fixed rational combination
`∑ a t / q n t` which is not zero cannot be at most `C e^(-δ Y n) / q n t` for all `t`, if the
`q n t` have at most exponential size in `Y n`. -/
lemma unit_sum {h : ℕ} (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime) (hST : SubspaceThm S)
    (L D : ℕ → ℕ) (Lc0 : ℕ) (hL : ∀ n, L n = Lc0) (hLc : Lc0 ≠ 0)
    (q : ℕ → Fin h → ℕ) (hq : ∀ n t, q n t ≠ 0) (hsupp : ∀ n t, (q n t).primeFactors ⊆ S)
    (y : ℕ → Fin h → ℤ) (hy : ∀ n t, y n t = ((Lc0 * q n t : ℕ) : ℤ))
    (Y : ℕ → ℝ) (hY : Tendsto Y atTop atTop) (c1 : ℝ) (hc1 : 0 ≤ c1)
    (hsize : ∀ n t, (q n t : ℝ) ≤ exp (c1 * Y n))
    (a : Fin h → ℚ) (C δ : ℝ) (hC : 0 ≤ C) (hδ : 0 < δ) (A : Set ℕ) (hA : A.Infinite)
    (hne : ∀ n ∈ A, ∑ t, a t * ((D n : ℚ) * (y n t : ℚ)) ≠ 0)
    (E : ℕ → ℝ) (hE : ∀ n, 0 ≤ E n)
    (z : ℕ → ℚ) (hz : ∀ n ∈ A, ∑ t, a t * (y n t : ℚ) = z n)
    (hzne : ∀ n ∈ A, z n ≠ 0)
    (hsmall : ∀ n ∈ A, ∀ t, |(z n : ℝ)| ≤ C * exp (-(δ * Y n)) * (y n t : ℝ)) : False := by
  classical
  obtain ⟨M, hMA, hMi, hgen⟩ := generic_span y A hA
  set W := spanW y M with hW
  set d := Module.finrank ℚ W with hd
  set gf : Fin h → Module.Dual ℚ W := fun t => (LinearMap.proj t).comp W.subtype with hgf
  set φa : (Fin h → ℚ) →ₗ[ℚ] ℚ := ∑ t, a t • LinearMap.proj t with hφa
  have hφav : ∀ w : Fin h → ℚ, φa w = ∑ t, a t * w t := by
    intro w
    simp only [hφa, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  set ga : Module.Dual ℚ W := φa.comp W.subtype with hga
  have hgav : ga = ∑ t, a t • gf t := by
    refine LinearMap.ext fun w => ?_
    simp only [hga, hgf, LinearMap.comp_apply, Submodule.coe_subtype, hφav, LinearMap.sum_apply,
      LinearMap.smul_apply, LinearMap.proj_apply, smul_eq_mul]
  obtain ⟨n0, hn0⟩ := hMi.nonempty
  have hga0 : ga ≠ 0 := by
    intro h0
    have h1 := LinearMap.congr_fun h0 ⟨_, mem_spanW y hn0⟩
    rw [LinearMap.zero_apply] at h1
    simp only [hga, LinearMap.comp_apply, Submodule.coe_subtype, hφav] at h1
    exact hzne n0 (hMA hn0) (by rw [← hz n0 (hMA hn0)]; exact h1)
  obtain ⟨κ, e, he, hespan, heli⟩ := exists_linearIndependent' ℚ gf
  have hκ : Finite κ := Finite.of_injective e he
  have : Fintype κ := Fintype.ofFinite κ
  have hspan : Submodule.span ℚ (Set.range (gf ∘ e)) = ⊤ := by
    rw [hespan]; exact span_coords W
  set b : Module.Basis κ ℚ (Module.Dual ℚ W) := Module.Basis.mk heli (by rw [hspan]) with hb
  have hcard : Fintype.card κ = d := by
    rw [← Module.finrank_eq_card_basis b, Subspace.dual_finrank_eq]
  let eκ : Fin d ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  set tt : Fin d → Fin h := fun l => e (eκ l) with htt
  set bb : Module.Basis (Fin d) ℚ (Module.Dual ℚ W) := b.reindex eκ.symm with hbb
  have hbbv : ∀ l, bb l = gf (tt l) := by
    intro l
    simp only [hbb, Module.Basis.reindex_apply, Equiv.symm_symm, hb, Module.Basis.mk_apply,
      Function.comp, htt]
  have hrepr : ∑ l, bb.repr ga l • bb l = ga := bb.sum_repr ga
  have hm : ∃ m, bb.repr ga m ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hga0 (by rw [← hrepr]; exact sum_eq_zero fun l _ => by rw [hcon l, zero_smul])
  obtain ⟨m, hm⟩ := hm
  have hdpos : 0 < d := m.pos
  -- values at the vectors of the family
  have hyval : ∀ n ∈ M, ∀ t, (y n t : ℝ) = ((Lc0 * q n t : ℕ) : ℝ) := by
    intro n _ t
    rw [hy n t, Int.cast_natCast]
  have hy1 : ∀ n t, (1 : ℝ) ≤ (y n t : ℝ) := by
    intro n t
    rw [hy n t, Int.cast_natCast]
    exact_mod_cast Nat.one_le_iff_ne_zero.2 (mul_ne_zero hLc (hq n t))
  have hzsum : ∀ n ∈ M, (z n : ℝ) = ∑ l, ((bb.repr ga l : ℚ) : ℝ) * (y n (tt l) : ℝ) := by
    intro n hn
    have h1 := LinearMap.congr_fun hrepr ⟨_, mem_spanW y hn⟩
    rw [LinearMap.sum_apply] at h1
    simp only [LinearMap.smul_apply, hbbv, hgf, hga, LinearMap.comp_apply, Submodule.coe_subtype,
      LinearMap.proj_apply, hφav, smul_eq_mul] at h1
    rw [← hz n (hMA hn)]
    have h2 := congrArg (fun r : ℚ => (r : ℝ)) h1.symm
    push_cast at h2 ⊢
    exact h2
  have hsc : ∀ n, (Lc0 : ℝ) * exp (c1 * Y n) ≥ 1 → ∀ t, (y n t : ℝ) ≤ (Lc0 : ℝ) * exp (c1 * Y n) := by
    intro n _ t
    rw [hy n t, Int.cast_natCast, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_left (hsize n t) (Nat.cast_nonneg _)
  set am : ℝ := |((bb.repr ga m : ℚ) : ℝ)| with ham
  have ham0 : 0 < am := abs_pos.2 (by exact_mod_cast hm)
  have hexp : Tendsto (fun n => C * exp (-(δ * Y n))) atTop (nhds 0) := by
    have := (tendsto_exp_neg_atTop_nhds_zero.comp (hY.const_mul_atTop hδ)).const_mul C
    rwa [mul_zero] at this
  rcases Nat.lt_or_ge d 2 with hd1 | hd2
  · -- one dimension: `z` is a multiple of one coordinate
    have hd1' : d = 1 := by omega
    have huniq : ∀ l : Fin d, l = m := fun l => by
      have h1 := l.isLt
      have h2 := m.isLt
      exact Fin.ext (by omega)
    have hz1 : ∀ n ∈ M, (z n : ℝ) = ((bb.repr ga m : ℚ) : ℝ) * (y n (tt m) : ℝ) := by
      intro n hn
      rw [hzsum n hn]
      exact sum_eq_single m (fun l _ hl => absurd (huniq l) hl) (fun h => absurd (mem_univ m) h)
    have h2 : ∀ᶠ n in atTop, C * exp (-(δ * Y n)) < am := hexp.eventually_lt_const ham0
    obtain ⟨n, hnM, hn⟩ := (Nat.frequently_atTop_iff_infinite.2 hMi |>.and_eventually h2).exists
    have h3 := hsmall n (hMA hnM) (tt m)
    rw [hz1 n hnM, abs_mul, abs_of_nonneg (le_trans zero_le_one (hy1 n (tt m))), ← ham] at h3
    exact absurd (le_of_mul_le_mul_right h3 (lt_of_lt_of_le one_pos (hy1 n (tt m))))
      (not_le.2 hn)
  · -- the subspace theorem
    set φinf : Fin d → (Fin h → ℚ) →ₗ[ℚ] ℚ :=
      fun l => if l = m then φa else LinearMap.proj (tt l) with hφinf
    set φp : Fin d → (Fin h → ℚ) →ₗ[ℚ] ℚ := fun l => LinearMap.proj (tt l) with hφp
    have hpli : LinearIndependent ℚ fun l => (φp l).comp W.subtype := by
      have : (fun l => (φp l).comp W.subtype) = bb := funext fun l => by
        rw [hbbv]
      rw [this]
      exact bb.linearIndependent
    have hinfli : LinearIndependent ℚ fun l => (φinf l).comp W.subtype := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hform : ∀ l, (φinf l).comp W.subtype = if l = m then ga else bb l := by
        intro l
        simp only [hφinf]
        split_ifs
        · rfl
        · rw [hbbv]
      simp only [hform] at hc
      have hco := congrArg (fun w => bb.repr w) hc
      simp only [map_sum, map_smul, map_zero] at hco
      have hcm : c m = 0 := by
        have h1 := DFunLike.congr_fun hco m
        rw [Finsupp.finset_sum_apply, Finsupp.zero_apply, sum_eq_single m] at h1
        · rw [if_pos rfl, Finsupp.smul_apply, smul_eq_mul] at h1
          exact (mul_eq_zero.1 h1).resolve_right hm
        · intro l _ hl
          rw [if_neg hl, Finsupp.smul_apply, bb.repr_self, Finsupp.single_eq_of_ne (Ne.symm hl),
            smul_zero]
        · intro h; exact absurd (mem_univ m) h
      intro l0
      by_cases hl0 : l0 = m
      · rw [hl0]; exact hcm
      · have h1 := DFunLike.congr_fun hco l0
        rw [Finsupp.finset_sum_apply, Finsupp.zero_apply, sum_eq_single l0] at h1
        · rw [if_neg hl0, Finsupp.smul_apply, bb.repr_self, Finsupp.single_eq_same,
            smul_eq_mul, mul_one] at h1
          exact h1
        · intro l _ hl
          by_cases hlm : l = m
          · rw [hlm, hcm, zero_smul, Finsupp.zero_apply]
          · rw [if_neg hlm, Finsupp.smul_apply, bb.repr_self, Finsupp.single_eq_of_ne (Ne.symm hl),
              smul_zero]
        · intro h; exact absurd (mem_univ l0) h
    set ε : ℝ := δ / (2 * (c1 + 1)) with hε
    have hε0 : 0 < ε := div_pos hδ (by linarith)
    obtain ⟨c0, hc0, hbound⟩ := form_bound S hS hST y M hgen hd2 rfl
      (fun l => coeffs (φinf l)) (fun _ l => coeffs (φp l))
      (indepOn_coeffs W φinf hinfli) (fun _ _ => indepOn_coeffs W φp hpli) ε hε0
    have hLR : (1 : ℝ) ≤ Lc0 := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hLc
    set K : ℝ := (Lc0 : ℝ) ^ d * C / (c0 * (Lc0 : ℝ) ^ (-ε)) with hK
    have hden : 0 < c0 * (Lc0 : ℝ) ^ (-ε) :=
      mul_pos hc0 (rpow_pos_of_pos (by linarith) _)
    have htend : Tendsto (fun n => K * exp (-(δ / 2 * Y n))) atTop (nhds (K * 0)) :=
      (tendsto_exp_neg_atTop_nhds_zero.comp (hY.const_mul_atTop (half_pos hδ))).const_mul K
    rw [mul_zero] at htend
    have h2 : ∀ᶠ n in atTop, K * exp (-(δ / 2 * Y n)) < 1 := htend.eventually_lt_const one_pos
    obtain ⟨n, hnM, hn1, hn2, hn3⟩ := (Nat.frequently_atTop_iff_infinite.2 hMi |>.and_eventually
      (hbound.and (h2.and (hY.eventually_ge_atTop 0)))).exists
    have hx0 : y n ≠ 0 := by
      intro h0
      have h1 := hy1 n (tt m)
      rw [h0] at h1
      simp only [Pi.zero_apply, Int.cast_zero] at h1
      linarith
    have hmain := hn1 hnM hx0
    set yr : Fin d → ℝ := fun l => (y n (tt l) : ℝ) with hyr
    have hyr1 : ∀ l, 1 ≤ yr l := fun l => hy1 n (tt l)
    have hpairp : ∀ l, pair (coeffs (φp l)) (fun j => (y n j : ℚ)) = (y n (tt l) : ℚ) := by
      intro l
      rw [pair_coeffs]
      rfl
    have hpairm : pair (coeffs (φinf m)) (fun j => (y n j : ℚ)) = z n := by
      rw [pair_coeffs]
      simp only [hφinf, if_pos]
      rw [hφav]
      exact hz n (hMA hnM)
    have hpairl : ∀ l, l ≠ m → pair (coeffs (φinf l)) (fun j => (y n j : ℚ)) = (y n (tt l) : ℚ) := by
      intro l hl
      rw [pair_coeffs]
      simp only [hφinf, if_neg hl]
      rfl
    have hinfprod : (∏ l, |(pair (coeffs (φinf l)) (fun j => (y n j : ℚ)) : ℝ)|)
        = |(z n : ℝ)| * ∏ l ∈ univ.erase m, yr l := by
      rw [← mul_prod_erase _ _ (mem_univ m), hpairm]
      congr 1
      refine prod_congr rfl fun l hl => ?_
      rw [hpairl l (mem_erase.1 hl).1, Rat.cast_intCast,
        abs_of_nonneg (le_trans zero_le_one (hyr1 l))]
    have hpprod : (∏ r ∈ S, ∏ l, (padicNorm r (pair (coeffs (φp l)) (fun j => (y n j : ℚ))) : ℝ))
        = ∏ l, ∏ r ∈ S, (padicNorm r ((Lc0 * q n (tt l) : ℕ) : ℚ) : ℝ) := by
      rw [Finset.prod_comm]
      refine prod_congr rfl fun l _ => prod_congr rfl fun r _ => ?_
      rw [hpairp, hy n (tt l), Int.cast_natCast]
    have hunit : ∀ l, yr l * ∏ r ∈ S, (padicNorm r ((Lc0 * q n (tt l) : ℕ) : ℚ) : ℝ) ≤ Lc0 := by
      intro l
      have e : yr l = ((Lc0 * q n (tt l) : ℕ) : ℝ) := by
        simp only [hyr]; rw [hy n (tt l), Int.cast_natCast]
      rw [e]
      exact abs_mul_prod_padic S hS Lc0 _ (hq n (tt l)) (hsupp n (tt l))
    have hnn : ∀ l, 0 ≤ ∏ r ∈ S, (padicNorm r ((Lc0 * q n (tt l) : ℕ) : ℚ) : ℝ) :=
      fun l => prod_nonneg fun r _ => by exact_mod_cast padicNorm.nonneg _
    have htot : c0 * sz (y n) ^ (-ε) ≤ (Lc0 : ℝ) ^ d * (C * exp (-(δ * Y n))) := by
      refine hmain.trans ?_
      rw [hinfprod, hpprod]
      have h1 := hsmall n (hMA hnM) (tt m)
      have h3 : (|(z n : ℝ)| * ∏ l ∈ univ.erase m, yr l)
          ≤ C * exp (-(δ * Y n)) * ∏ l, yr l := by
        rw [← mul_prod_erase _ _ (mem_univ m), ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h1
          (prod_nonneg fun l _ => le_trans zero_le_one (hyr1 l))
      refine (mul_le_mul_of_nonneg_right h3 (prod_nonneg fun l _ => hnn l)).trans ?_
      have h4 : (∏ l, yr l) * (∏ l, ∏ r ∈ S, (padicNorm r ((Lc0 * q n (tt l) : ℕ) : ℚ) : ℝ))
          ≤ (Lc0 : ℝ) ^ d := by
        rw [← prod_mul_distrib]
        refine (Finset.prod_le_prod₀ (fun l _ => mul_nonneg
          (le_trans zero_le_one (hyr1 l)) (hnn l)) fun l _ => hunit l).trans (le_of_eq ?_)
        rw [prod_const, card_univ, Fintype.card_fin]
      have h5 : 0 ≤ C * exp (-(δ * Y n)) := mul_nonneg hC (exp_pos _).le
      calc C * exp (-(δ * Y n)) * (∏ l, yr l)
            * (∏ l, ∏ r ∈ S, (padicNorm r ((Lc0 * q n (tt l) : ℕ) : ℚ) : ℝ))
          = C * exp (-(δ * Y n)) * ((∏ l, yr l)
              * (∏ l, ∏ r ∈ S, (padicNorm r ((Lc0 * q n (tt l) : ℕ) : ℚ) : ℝ))) := by ring
        _ ≤ C * exp (-(δ * Y n)) * (Lc0 : ℝ) ^ d := mul_le_mul_of_nonneg_left h4 h5
        _ = (Lc0 : ℝ) ^ d * (C * exp (-(δ * Y n))) := by ring
    have hszle : sz (y n) ≤ (Lc0 : ℝ) * exp (c1 * Y n) := by
      refine sz_le _ (mul_nonneg (Nat.cast_nonneg _) (exp_pos _).le) fun t => ?_
      rw [abs_of_nonneg (le_trans zero_le_one (hy1 n t)), hy n t, Int.cast_natCast, Nat.cast_mul]
      exact mul_le_mul_of_nonneg_left (hsize n t) (Nat.cast_nonneg _)
    have hsz1 : 0 < sz (y n) := lt_of_lt_of_le one_pos (one_le_sz _ hx0)
    have hlow : (Lc0 : ℝ) ^ (-ε) * exp (-(δ / 2 * Y n)) ≤ sz (y n) ^ (-ε) := by
      have h1 := rpow_le_rpow_of_nonpos hsz1 hszle (show -ε ≤ 0 by linarith)
      rw [mul_rpow (Nat.cast_nonneg _) (exp_pos _).le, ← exp_mul] at h1
      refine le_trans (mul_le_mul_of_nonneg_left ?_ (rpow_nonneg (Nat.cast_nonneg _) _)) h1
      rw [exp_le_exp]
      have h2 : c1 * ε ≤ δ / 2 := by
        rw [hε, ← mul_div_assoc, div_le_iff₀ (by linarith)]
        nlinarith
      have h3 := mul_le_mul_of_nonneg_right h2 hn3
      have e : c1 * Y n * -ε = -(c1 * ε * Y n) := by ring
      rw [e]
      linarith
    have hfin : exp (-(δ / 2 * Y n)) ≤ K * exp (-(δ * Y n)) := by
      have h1 := (mul_le_mul_of_nonneg_left hlow hc0.le).trans htot
      have e : K * exp (-(δ * Y n))
          = (Lc0 : ℝ) ^ d * (C * exp (-(δ * Y n))) / (c0 * (Lc0 : ℝ) ^ (-ε)) := by
        rw [hK]; ring
      rw [e, le_div_iff₀ hden]
      refine le_trans (le_of_eq ?_) h1
      ring
    have hsplit : exp (-(δ * Y n)) = exp (-(δ / 2 * Y n)) * exp (-(δ / 2 * Y n)) := by
      rw [← exp_add]; congr 1; ring
    rw [hsplit] at hfin
    have h6 : exp (-(δ / 2 * Y n)) * 1
        ≤ exp (-(δ / 2 * Y n)) * (K * exp (-(δ / 2 * Y n))) := by
      rw [mul_one]
      refine hfin.trans (le_of_eq ?_)
      ring
    exact absurd (le_of_mul_le_mul_left h6 (exp_pos _)) (not_le.2 hn2)

end TwoPrimesFlag
