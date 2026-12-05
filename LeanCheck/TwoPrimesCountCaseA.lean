import LeanCheck.TwoPrimesCountCaseABig

/-!
# TwoPrimes: the step of the descent

`step_A`: the difference lies in the span of the forms of the `u`.
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

set_option maxHeartbeats 4000000 in
-- the case in which the difference lies in the span of the forms of the `u`
lemma step_A {s h : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s) (L : ℕ) (hL : L ≠ 0)
    (P : ℝ) (hP0 : 0 ≤ P) (C2 lc : ℝ) (hC20 : 0 < C2) (hlcAll : lamAll l = lc)
    (R T δ0 : ℝ) (hR : 1 < R) (hT1 : 1 ≤ T) (hT2 : T ≤ 2) (hTR : T < R)
    (hTb : ∀ (k : ℕ), 2 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
      (∑ t, lamB l f t) - lamAll l ≤ ((k : ℝ) - 1) * T)
    (hδ0pos : 0 < δ0) (hδ1 : δ0 ≤ (R - T) / 4)
    (K : ℕ) (ρ μ C9 : ℝ) (hρ : ρ = δ0 / ((K : ℝ) + 1)) (hμ0 : 0 < μ)
    (hμ : ((s + K : ℕ) : ℝ) * ((primes l).card + 1) * μ ≤ ρ / 4) (hC9 : R ≤ C9)
    (hK : h ≤ K) (bs : Fin h → Fin s) (θ : Fin h → ℚ) (E : ℕ) (e : Fin h → ℤ)
    (he : ∀ t, |e t| ≤ (E : ℤ)) (hθ : ∀ t, θ t = (e t : ℚ) / ((l (bs t) : ℚ) - 1)) (i0 : Fin s)
    (hIT : IntervalThm (primes l))
    (B : ℕ) (hBN : s + K + 2 ≤ B) (hBLg : (s + K + 2) * (Lg l * (E + 2)) ≤ B) (hBL : L ≤ B)
    (hBC : C2 ≤ (B : ℝ)) (hBP : 4 * (P + 1) * ((s : ℝ) + K + 2) ≤ (B : ℝ))
    (Rel : Finset (Fin (s + h) → ℤ)) (hRel : ∀ σ ∈ Rel, ∀ j, |σ j| ≤ (B : ℤ))
    (κ : Idx s h → Option ℕ → Option ℤ)
    (is : Fin s) (his : κ (Sum.inr (is, i0)) none ≠ none)
    (hrel : (¬∀ i : Fin s, κ (Sum.inl (Sum.inl i)) none = none) →
      ∀ σ ∈ Rel, ∑ i, σ (Fin.castAdd h i) = 0)
    (hFH0 : (Fd κ bs θ is i0).comp (sol Rel).subtype
      ∈ Submodule.span ℚ (Set.range fun t => (pgF s h t).comp (sol Rel).subtype)) :
    ∃ (Rel' : Finset (Fin (s + h) → ℤ)) (ys : Finset ℝ), Rel ⊆ Rel' ∧
      (∀ σ ∈ Rel', ∀ j, |σ j| ≤ ((B ^ Gexp (s + K) : ℕ) : ℤ)) ∧
      (ys.card : ℝ) ≤ mmax (s + K) (primes l).card (dmin (s + K) (primes l).card ρ C9) ∧
      (∀ y ∈ ys, 0 ≤ y) ∧
      ∀ Y : ℝ, Thr (s + K) (primes l).card ρ * log B ≤ Y →
        (∀ y ∈ ys, ¬(y ≤ Y ∧ Y < Omg (s + K) (primes l).card ρ C9 * y)) →
        ∀ H : Point l L P C2 lc R δ0 ρ bs θ i0 Y, HasType (primes l) bs θ μ C9 Y κ H.v →
          (fun j => (H.v j : ℚ)) ∈ sol Rel →
          (fun j => (H.v j : ℚ)) ∈ sol Rel' ∧
            Module.finrank ℚ (sol Rel') < Module.finrank ℚ (sol Rel) := by
  classical
  -- constants
  set N := s + K with hNdef
  set S := primes l with hSdef
  set p := S.card with hpdef
  have hS : ∀ r ∈ S, r.Prime := primes_prime l
  have hs0 : 0 < s := by omega
  have hN2 : 2 ≤ N := by omega
  have hshN : s + h ≤ N := by omega
  have hNR : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hρ0 : 0 < ρ := by rw [hρ]; exact div_pos hδ0pos (by linarith)
  have hρδ : ρ ≤ δ0 := by
    rw [hρ]; exact div_le_self hδ0pos.le (by linarith)
  set δ1 : ℝ := (R - T) / 4 with hδ1def
  have hρδ1 : ρ ≤ δ1 := hρδ.trans hδ1
  have hδ10 : 0 < δ1 := lt_of_lt_of_le hρ0 hρδ1
  have hC90 : 0 ≤ C9 := by linarith
  have hδ1C : δ1 ≤ C9 := by rw [hδ1def]; linarith
  have hρC : ρ ≤ 2 * (C9 + 1) := by linarith
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hlog : ∀ i, 0 < log (l i) := fun i =>
    log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have hl0 : ∀ i, l i ≠ 0 := fun i => by have := hl i; omega
  have hLg0 : 0 < Lg l := Lg_pos hl
  have hB3 : 3 ≤ B := by omega
  have hB1 : 1 ≤ B := by omega
  have hBR : (3 : ℝ) ≤ B := by exact_mod_cast hB3
  have hBR0 : (0 : ℝ) < B := by linarith
  have hlogB : 1 ≤ log B := by
    rw [le_log_iff_exp_le hBR0]
    exact (exp_one_lt_d9.le.trans (by norm_num)).trans hBR
  have hLB : (L : ℝ) ≤ B := by exact_mod_cast hBL
  have hKB : (K : ℝ) + s + 2 ≤ B := by exact_mod_cast (show K + s + 2 ≤ B by omega)
  have hsR : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hP1B : 4 * (P + 1) ≤ (B : ℝ) := by
    refine le_trans ?_ hBP
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have h2PB : 2 * P + 1 ≤ (B : ℝ) := by linarith
  have hLgE : Lg l * (E + 2) ≤ B :=
    le_trans (Nat.le_mul_of_pos_left _ (by omega)) hBLg
  have hLgB : Lg l ≤ B := le_trans (Nat.le_mul_of_pos_right _ (by omega)) hLgE
  set X : ℝ := ((N : ℝ) + 1) * ((p : ℝ) + 3) with hXdef
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hX1 : 1 ≤ X := one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
  have hthr : ∀ Y : ℝ, Thr N p ρ * log B ≤ Y →
      200 * ((N : ℝ) + 1) ^ 5 * X ^ N * log B ≤ ρ * Y := by
    intro Y hY
    have h1 := mul_le_mul_of_nonneg_left hY hρ0.le
    refine le_trans (le_of_eq ?_) h1
    simp only [Thr, ← hXdef]
    field_simp
  have hN1 : (1 : ℝ) ≤ (N : ℝ) + 1 := by linarith
  have hXN : 1 ≤ X ^ N := one_le_pow₀ hX1
  have hbig : ∀ Y : ℝ, Thr N p ρ * log B ≤ Y → ∀ c : ℝ, c ≤ 200 * ((N : ℝ) + 1) ^ 5 →
      c * log B ≤ ρ * Y := by
    intro Y hY c hc
    refine le_trans (mul_le_mul_of_nonneg_right (hc.trans ?_) (by linarith)) (hthr Y hY)
    exact le_mul_of_one_le_right (by positivity) hXN
  have hpow5 : (N : ℝ) + 1 ≤ ((N : ℝ) + 1) ^ 5 := le_self_pow₀ hN1 (by norm_num)
  have hpow25 : ((N : ℝ) + 1) ^ 2 ≤ ((N : ℝ) + 1) ^ 5 := pow_le_pow_right₀ hN1 (by norm_num)
  have hY0 : ∀ Y : ℝ, Thr N p ρ * log B ≤ Y → 0 < Y := by
    intro Y hY
    have h1 := hbig Y hY 1 (by linarith [one_le_pow₀ hN1 (n := 5)])
    have h2 : 0 < ρ * Y := lt_of_lt_of_le (by linarith) h1
    exact pos_of_mul_pos_right h2 hρ0.le
  -- sizes
  set G0 : ℕ := 4 * (N + 1) ^ 2 with hG0
  have hG01 : 1 ≤ G0 := Nat.one_le_iff_ne_zero.2 (by positivity)
  have hGexp : Gexp N = G0 * 16 ^ N := rfl
  have hBBG : B ≤ B ^ Gexp N := by
    refine Nat.le_self_pow ?_ B
    rw [hGexp]
    exact Nat.mul_ne_zero (by omega) (pow_ne_zero _ (by norm_num))
  have hBG0 : B ≤ B ^ G0 := Nat.le_self_pow (by omega) B
  have hlogBf : log ((B ^ G0 : ℕ) : ℝ) = (G0 : ℝ) * log B := by
    rw [Nat.cast_pow, log_pow]
  have hRelG : ∀ σ ∈ Rel, ∀ j, |σ j| ≤ ((B ^ Gexp N : ℕ) : ℤ) := fun σ hσ j =>
    (hRel σ hσ j).trans (by exact_mod_cast hBBG)
  have hdmin0 : 0 < dmin N p ρ C9 := by
    refine div_pos hρ0 (mul_pos (mul_pos (by norm_num) (by linarith)) ?_)
    exact mul_pos (by linarith) (by linarith)
  have hdmin1 : dmin N p ρ C9 ≤ 1 := by
    rw [dmin, div_le_one (mul_pos (mul_pos (by norm_num) (by linarith))
      (mul_pos (by linarith) (by linarith)))]
    have h1 : 2 * (C9 + 1) ≤ 2 * (C9 + 1) * ((p : ℝ) + 1) :=
      le_mul_of_one_le_right (by linarith) (by linarith)
    have h2 : 2 * (C9 + 1) * ((p : ℝ) + 1) ≤ 8 * N * (2 * (C9 + 1) * ((p : ℝ) + 1)) :=
      le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) (by linarith)
    linarith
  have hmmax0 : 0 ≤ mmax N p (dmin N p ρ C9) := by
    refine mul_nonneg (div_nonneg (by positivity) (sq_nonneg _)) (log_nonneg ?_)
    rw [le_div_iff₀ hdmin0]
    have h1 : (1 : ℝ) ≤ (N : ℝ) * ((p : ℝ) + 2) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    linarith
  -- steps which no point takes
  have vac : (∀ Y : ℝ, Thr N p ρ * log B ≤ Y → ∀ H : Point l L P C2 lc R δ0 ρ bs θ i0 Y,
        HasType S bs θ μ C9 Y κ H.v → (fun j => (H.v j : ℚ)) ∈ sol Rel → False) →
      ∃ (Rel' : Finset (Fin (s + h) → ℤ)) (ys : Finset ℝ), Rel ⊆ Rel' ∧
        (∀ σ ∈ Rel', ∀ j, |σ j| ≤ ((B ^ Gexp N : ℕ) : ℤ)) ∧
        (ys.card : ℝ) ≤ mmax N p (dmin N p ρ C9) ∧ (∀ y ∈ ys, 0 ≤ y) ∧
        ∀ Y : ℝ, Thr N p ρ * log B ≤ Y →
          (∀ y ∈ ys, ¬(y ≤ Y ∧ Y < Omg N p ρ C9 * y)) →
          ∀ H : Point l L P C2 lc R δ0 ρ bs θ i0 Y, HasType S bs θ μ C9 Y κ H.v →
            (fun j => (H.v j : ℚ)) ∈ sol Rel →
            (fun j => (H.v j : ℚ)) ∈ sol Rel' ∧
              Module.finrank ℚ (sol Rel') < Module.finrank ℚ (sol Rel) := by
    intro hF
    refine ⟨Rel, ∅, Subset.rfl, hRelG, ?_, fun y hy => absurd hy (notMem_empty y),
      fun Y hY _ H ht hv => (hF Y hY H ht hv).elim⟩
    rw [card_empty, Nat.cast_zero]; exact hmmax0
  set allzero : Prop := ∀ i : Fin s, κ (Sum.inl (Sum.inl i)) none = none with hallzero
  set F : (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := Fd κ bs θ is i0 with hFdef
  set qF : Fin (s + h) → ℤ := qFd l κ bs e is i0 with hqFdef
  have hqF : ∀ w, ∑ j, (qF j : ℚ) * w j = (Lg l : ℚ) * F w := fun w =>
    qFd_spec hl κ bs e θ hθ is i0 w
  have hqFle : ∀ j, |qF j| ≤ (Lg l : ℤ) * ((E : ℤ) + 2) := fun j => qFd_le κ bs e E he is i0 j
  have hFv : ∀ (Y : ℝ) (v : Fin (s + h) → ℤ), HasType S bs θ μ C9 Y κ v →
      F (fun j => (v j : ℚ)) = qform bs θ (Sum.inr (is, i0)) (fun j => (v j : ℚ)) :=
    fun _ _ ht => Fd_val is i0 ht
  -- the equations of the old space and a basis of it
  obtain ⟨d, free, δ, b, hfinj, hδ0, hbZW', hbqW', hbqfree', hlin', hrankd, hdsh, hbsize, hbound,
    hδsize⟩ := frame (h := h) l hl E N B hB1 hshN (le_trans (by omega) hBN) hLgB
      (le_trans (Nat.mul_le_mul_right _ (by omega)) hBLg) Rel hRel
  set W := sol Rel with hW
  set bZ : Fin d → Fin (s + h) → ℚ := fun f j => (b f j : ℚ) with hbZ
  set bq : Fin d → Fin (s + h) → ℚ := fun f j => (b f j : ℚ) / (δ : ℚ) with hbq
  have hδQ : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ0
  have hbZW : ∀ f, bZ f ∈ W := hbZW'
  have hbqW : ∀ f, bq f ∈ W := hbqW'
  have hbqfree : ∀ f f', bq f (free f') = if f = f' then 1 else 0 := hbqfree'
  have hlin : ∀ (φ : (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ), ∀ w ∈ W, φ w = ∑ f, w (free f) * φ (bq f) := hlin'
  have hbqZ : ∀ f, bq f = (δ : ℚ)⁻¹ • bZ f := by
    intro f
    funext j
    simp only [hbq, hbZ, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  -- the forms of the `u` on `W`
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
  obtain ⟨κt, et, het, hespan, heli⟩ := exists_linearIndependent' ℚ gW
  have : Finite κt := Finite.of_injective et het
  have : Fintype κt := Fintype.ofFinite κt
  set h' := Fintype.card κt with hh'
  let eκ : Fin h' ≃ κt := (Fintype.equivFin κt).symm
  set tt : Fin h' → Fin h := fun a => et (eκ a) with htt
  have hgli : LinearIndependent ℚ (gW ∘ tt) := heli.comp eκ eκ.injective
  have hgsp : Submodule.span ℚ (Set.range (gW ∘ tt)) = H0 := by
    have h1 : Set.range (gW ∘ tt) = Set.range (gW ∘ et) := by
      refine Set.Subset.antisymm (Set.range_subset_iff.2 fun a => ⟨eκ a, rfl⟩)
        (Set.range_subset_iff.2 fun u => ⟨eκ.symm u, ?_⟩)
      simp only [Function.comp, htt, Equiv.apply_symm_apply]
    rw [h1, hespan]
  have hHrank : Module.finrank ℚ H0 = h' := by
    rw [← hgsp, finrank_span_eq_card hgli, Fintype.card_fin]
  have httinj : Function.Injective tt := fun x y hxy =>
    hgli.injective (by simp only [Function.comp, hxy])
  have hh'h : h' ≤ h := by
    have h1 := Fintype.card_le_of_injective tt httinj
    simpa only [Fintype.card_fin] using h1
  have hh'N : h' ≤ N := by omega
  have hnatinj : Function.Injective fun t => Fin.natAdd s (tt t) := fun x y hxy =>
    httinj (Fin.natAdd_injective h s hxy)
  -- the sizes of the numbers `y`
  have hyval : ∀ (Y : ℝ) (H : Point l L P C2 lc R δ0 ρ bs θ i0 Y) (t : Fin h),
      (0 : ℝ) < (H.v (Fin.natAdd s t) : ℝ) ∧
      (H.v (Fin.natAdd s t) : ℝ) = ((L * H.qu t : ℕ) : ℝ) := by
    intro Y H t
    have h1 : (H.v (Fin.natAdd s t) : ℝ) = ((L * H.qu t : ℕ) : ℝ) := by
      rw [H.hy t, Int.cast_natCast]
    refine ⟨?_, h1⟩
    rw [h1]
    exact_mod_cast Nat.pos_of_ne_zero (mul_ne_zero hL (H.hqu0 t))
  have hFbound : ∀ (Y : ℝ) (H : Point l L P C2 lc R δ0 ρ bs θ i0 Y),
      HasType S bs θ μ C9 Y κ H.v →
      |((F (fun j => (H.v j : ℚ)) : ℚ) : ℝ)| ≤ (H.D : ℝ) * L * (2 * P * exp (-(H.c1 + ρ * Y))) := by
    intro Y H ht
    rw [hFv Y H.v ht]
    exact H.hF is i0
  have hFne : ∀ (Y : ℝ) (H : Point l L P C2 lc R δ0 ρ bs θ i0 Y),
      HasType S bs θ μ C9 Y κ H.v → F (fun j => (H.v j : ℚ)) ≠ 0 := by
    intro Y H ht
    rw [hFv Y H.v ht]
    exact type_ne_zero ht _ his
  have hFH : F.comp W.subtype ∈ H0 := hFH0
  -- the difference lies in the span of the forms of the `u`
  rw [← hgsp] at hFH
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hFH
  have haw : ∀ w ∈ W, F w = ∑ t, a t * w (Fin.natAdd s (tt t)) := by
    intro w hw
    have h1 := LinearMap.congr_fun ha ⟨w, hw⟩
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul] at h1
    exact h1.symm
  set Gm : Matrix (Fin d) (Fin h') ℤ := fun f t => b f (Fin.natAdd s (tt t)) with hGm
  set v' : Fin d → ℤ := fun f => ∑ j, qF j * b f j with hv'
  have hv'Q : ∀ f, (v' f : ℚ) = (Lg l : ℚ) * F (bZ f) := by
    intro f
    rw [← hqF]
    simp only [hv', hbZ, Int.cast_sum, Int.cast_mul]
  have heq : ∀ f, ∑ t, ((Lg l : ℚ) * a t) * (Gm f t : ℚ) = (v' f : ℚ) := by
    intro f
    rw [hv'Q, haw _ (hbZW f), mul_sum]
    exact sum_congr rfl fun t _ => by simp only [hGm, hbZ]; ring
  have hGli : LinearIndependent ℚ fun t : Fin h' => fun f => (Gm f t : ℚ) := by
    rw [Fintype.linearIndependent_iff]
    intro y hy
    refine Fintype.linearIndependent_iff.1 hgli y (LinearMap.ext fun w => ?_)
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    have h1 : ∀ t, (y t • (gW ∘ tt) t) w
        = ∑ f, (w.1 (free f) / (δ : ℚ)) * (y t * (Gm f t : ℚ)) := by
      intro t
      rw [LinearMap.smul_apply, smul_eq_mul]
      have h2 : (gW ∘ tt) t w = w.1 (Fin.natAdd s (tt t)) := rfl
      have h3 := hlin (pgF s h (tt t)) w.1 w.2
      rw [pg_apply] at h3
      rw [h2, h3, mul_sum]
      exact sum_congr rfl fun f _ => by rw [pg_apply]; simp only [hbq, hGm]; ring
    rw [sum_congr rfl fun t _ => h1 t, sum_comm]
    refine sum_eq_zero fun f _ => ?_
    have h4 : ∑ t, y t * (Gm f t : ℚ) = 0 := by
      have := congrFun hy f
      rwa [Finset.sum_apply] at this
    rw [← mul_sum, h4, mul_zero]
  have hsolve := solve_small (N := N) (B := B ^ (2 * N + 2)) Gm v' hh'N
    (Nat.one_le_pow _ _ hB1)
    (fun f t => (hbsize f _).trans (by exact_mod_cast Nat.pow_le_pow_right hB1 (by omega)))
    (fun f => (hbound qF hqFle f).trans
      (by exact_mod_cast Nat.pow_le_pow_right hB1 (by omega)))
    hGli (fun t => (Lg l : ℚ) * a t) heq
  have hdetsize : N.factorial * (B ^ (2 * N + 2)) ^ N ≤ B ^ (2 * N * N + 3 * N) := by
    have h1 : N.factorial ≤ B ^ N :=
      (Nat.factorial_le_pow _).trans (Nat.pow_le_pow_left (by omega) _)
    refine (Nat.mul_le_mul_right _ h1).trans (le_of_eq ?_)
    rw [← pow_mul, ← pow_add]
    congr 1
    ring
  have hG0a : 2 * N * N + 3 * N + 1 ≤ G0 := by
    have e1 : 4 * (N + 1) ^ 2 = 4 * (N * N) + 8 * N + 4 := by ring
    have e2 : 2 * N * N = 2 * (N * N) := by ring
    omega
  have hasmall : ∀ t, Small (B ^ G0) (a t) := by
    intro t
    obtain ⟨num, den, hden, hdenb, hnumb, heqa⟩ := hsolve t
    have hLgQ : (Lg l : ℚ) ≠ 0 := by exact_mod_cast hLg0.ne'
    refine ⟨num, (Lg l : ℤ) * den, mul_ne_zero (by exact_mod_cast hLg0.ne') hden, ?_, ?_, ?_⟩
    · rw [abs_mul, Nat.abs_cast]
      have h1 : Lg l * B ^ (2 * N * N + 3 * N) ≤ B ^ G0 := by
        refine (Nat.mul_le_mul_right _ hLgB).trans ?_
        rw [← pow_succ']
        exact Nat.pow_le_pow_right hB1 hG0a
      have h2 : ((N.factorial * (B ^ (2 * N + 2)) ^ N : ℕ) : ℤ)
          ≤ ((B ^ (2 * N * N + 3 * N) : ℕ) : ℤ) := by exact_mod_cast hdetsize
      refine (mul_le_mul_of_nonneg_left (hdenb.trans h2) (Int.natCast_nonneg _)).trans ?_
      exact_mod_cast h1
    · refine hnumb.trans ?_
      exact_mod_cast hdetsize.trans (Nat.pow_le_pow_right hB1 (by omega))
    · push_cast
      rw [mul_comm (Lg l : ℚ) (den : ℚ), ← div_div, ← heqa, mul_div_cancel_left₀ _ hLgQ]
  by_cases hh2 : h' < 2
  · refine vac fun Y hY H ht hv => ?_
    have hY' := hY0 Y hY
    have h1 := haw _ hv
    have hne := hFne Y H ht
    have h01 : h' = 0 ∨ h' = 1 := by omega
    rcases h01 with h0 | h1'
    · apply hne
      rw [h1]
      exact sum_eq_zero fun t _ => absurd t.2 (by omega)
    · set t1 : Fin h' := ⟨0, by omega⟩ with ht1
      have huniv : (univ : Finset (Fin h')) = {t1} := by
        refine Finset.eq_singleton_iff_unique_mem.2 ⟨mem_univ _, fun x _ => ?_⟩
        exact Fin.ext (by have := x.2; simp only [ht1]; omega)
      rw [huniv, sum_singleton] at h1
      have ha0 : a t1 ≠ 0 := by
        intro h0
        apply hne
        rw [h1, h0, zero_mul]
      have halow : 1 ≤ |((a t1 : ℚ) : ℝ)| * ((B ^ G0 : ℕ) : ℝ) := by
        obtain ⟨num, den, hden, hdenb, _, heqa⟩ := hasmall t1
        have hnum : num ≠ 0 := by
          intro h0
          apply ha0
          rw [heqa, h0, Int.cast_zero, zero_div]
        have hdenR : (0 : ℝ) < |(den : ℝ)| := abs_pos.2 (by exact_mod_cast hden)
        have h2 : |((a t1 : ℚ) : ℝ)| = |(num : ℝ)| / |(den : ℝ)| := by
          rw [heqa]; push_cast; rw [abs_div]
        have h3 : (1 : ℝ) ≤ |(num : ℝ)| := by exact_mod_cast Int.one_le_abs hnum
        have h4 : |(den : ℝ)| ≤ ((B ^ G0 : ℕ) : ℝ) := by exact_mod_cast hdenb
        rw [h2, div_mul_eq_mul_div, one_le_div hdenR]
        exact h4.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) h3)
      set y1 : ℝ := (H.v (Fin.natAdd s (tt t1)) : ℝ) with hy1
      have hy10 : 0 < y1 := (hyval Y H (tt t1)).1
      have h5 : |((F (fun j => (H.v j : ℚ)) : ℚ) : ℝ)| = |((a t1 : ℚ) : ℝ)| * y1 := by
        rw [h1]
        push_cast
        rw [abs_mul, abs_of_pos hy10]
      have h6 := hFbound Y H ht
      rw [h5] at h6
      have hDLR : (0 : ℝ) < (H.D : ℝ) * L :=
        mul_pos (by exact_mod_cast Nat.pos_of_ne_zero H.hD0) hLR
      have h7 : |((a t1 : ℚ) : ℝ)| * ((H.D : ℝ) * L * exp (-H.c1))
          ≤ (H.D : ℝ) * L * (2 * P * exp (-(H.c1 + ρ * Y))) :=
        (mul_le_mul_of_nonneg_left (H.hulo (tt t1)) (abs_nonneg _)).trans h6
      have h8 : |((a t1 : ℚ) : ℝ)| ≤ 2 * P * exp (-(ρ * Y)) := by
        have e1 : exp (-(H.c1 + ρ * Y)) = exp (-H.c1) * exp (-(ρ * Y)) := by
          rw [← exp_add]; congr 1; ring
        rw [e1] at h7
        have h9 : ((H.D : ℝ) * L * exp (-H.c1)) * |((a t1 : ℚ) : ℝ)|
            ≤ ((H.D : ℝ) * L * exp (-H.c1)) * (2 * P * exp (-(ρ * Y))) := by
          refine le_trans (le_of_eq (by ring)) (h7.trans (le_of_eq (by ring)))
        exact le_of_mul_le_mul_left h9 (mul_pos hDLR (exp_pos _))
      have h10 : exp (ρ * Y) ≤ 2 * P * ((B ^ G0 : ℕ) : ℝ) := by
        have h11 := halow.trans (mul_le_mul_of_nonneg_right h8 (Nat.cast_nonneg _))
        have e1 : 2 * P * exp (-(ρ * Y)) * ((B ^ G0 : ℕ) : ℝ)
            = (2 * P * ((B ^ G0 : ℕ) : ℝ)) * exp (-(ρ * Y)) := by ring
        rw [e1, exp_neg] at h11
        have h12 := (le_mul_inv_iff₀ (exp_pos _)).1 h11
        rwa [one_mul] at h12
      have h13 : 2 * P * ((B ^ G0 : ℕ) : ℝ) < exp (ρ * Y) := by
        have h14 : 2 * P * ((B ^ G0 : ℕ) : ℝ) ≤ (B : ℝ) ^ G0 * B - (B : ℝ) ^ G0 := by
          rw [Nat.cast_pow]
          have h15 := mul_le_mul_of_nonneg_right (show 2 * P ≤ (B : ℝ) - 1 by linarith)
            (pow_nonneg hBR0.le G0)
          have e1 : ((B : ℝ) - 1) * (B : ℝ) ^ G0 = (B : ℝ) ^ G0 * B - (B : ℝ) ^ G0 := by ring
          linarith
        have h16 : (B : ℝ) ^ (G0 + 1) ≤ exp (ρ * Y) := by
          have hG0R : ((G0 : ℝ) + 1) ≤ 200 * ((N : ℝ) + 1) ^ 5 := by
            have h17 : (G0 : ℝ) = 4 * ((N : ℝ) + 1) ^ 2 := by simp only [hG0]; push_cast; ring
            have h18 : 1 ≤ ((N : ℝ) + 1) ^ 5 := one_le_pow₀ hN1
            rw [h17]
            linarith
          have h19 := hbig Y hY _ hG0R
          rw [← exp_log (pow_pos hBR0 (G0 + 1)), log_pow, exp_le_exp]
          push_cast
          linarith
        have h20 : (0 : ℝ) < (B : ℝ) ^ G0 := pow_pos hBR0 _
        rw [pow_succ] at h16
        linarith
      exact absurd h10 (not_le.2 h13)
  · push Not at hh2
    by_cases ham : ∃ m, a m ≠ 0
    swap
    · refine vac fun Y _ H ht hv => hFne Y H ht ?_
      rw [haw _ hv]
      refine sum_eq_zero fun t _ => ?_
      have h1 : a t = 0 := by
        by_contra h0
        exact ham ⟨t, h0⟩
      rw [h1, zero_mul]
    obtain ⟨m, hm⟩ := ham
    exact step_A_big l hl hs L hL P hP0 C2 lc hC20 hlcAll R T δ0 hR hT1 hT2 hTR hTb hδ0pos hδ1 K ρ μ C9 hρ hμ0 hμ hC9 hK bs θ E e he hθ i0 hIT B hBN hBLg hBL hBC hBP Rel hRel κ is his hrel h' tt hgli a haw hasmall m hm hh2 hh'N

end TwoPrimesFlag
