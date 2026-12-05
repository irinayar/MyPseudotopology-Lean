import LeanCheck.TwoPrimesCountFormsA

/-!
# TwoPrimes: the step of the descent, first case

Recorded sizes which no point has.
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

set_option maxHeartbeats 4000000 in
-- sizes which no point has
lemma step_A_bad {s h : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s) (L : ℕ) (hL : L ≠ 0)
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
    (h' : ℕ) (tt : Fin h' → Fin h)
    (hgli0 : LinearIndependent ℚ fun t => (pgF s h (tt t)).comp (sol Rel).subtype)
    (a : Fin h' → ℚ)
    (haw0 : ∀ w ∈ sol Rel, (Fd κ bs θ is i0) w = ∑ t, a t * w (Fin.natAdd s (tt t)))
    (hasmall : ∀ t, Small (B ^ (4 * (s + K + 1) ^ 2)) (a t))
    (m : Fin h') (hm : a m ≠ 0) (hh2 : 2 ≤ h') (hh'N : h' ≤ s + K)
    (hbad : ¬goodA κ μ C9 ρ (primes l) tt m is i0) :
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
  set W := sol Rel with hW
  set gW : Fin h → Module.Dual ℚ W := fun t => (pgF s h t).comp W.subtype with hgW
  have hgli : LinearIndependent ℚ (gW ∘ tt) := hgli0
  have haw : ∀ w ∈ W, F w = ∑ t, a t * w (Fin.natAdd s (tt t)) := haw0
  have httinj : Function.Injective tt := fun x y hxy =>
    hgli.injective (by simp only [Function.comp, hxy])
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
  set Linf : Fin h' → Fin h' → ℚ := LinfA a m with hLinf
  set Lp : ℕ → Fin h' → Fin h' → ℚ := fun _ t => Pi.single t 1 with hLp
  obtain ⟨hLinf_li, hLp_li, hsmall, hsmall1⟩ :=
    formsA a m hm (B ^ G0) (Nat.one_le_pow _ _ hB1) hasmall
  set qi : Fin h' → Idx s h := qiA tt m is i0 with hqi
  set qp : ℕ → Fin h' → Idx s h := fun _ t => Sum.inl (Sum.inr (tt t)) with hqp
  set ainf : Fin h' → ℝ := fun t => kv κ μ (qi t) none with hainf
  set ap : ℕ → Fin h' → ℝ := fun r t => kv κ μ (qp r t) (some r) with hap
  have hvals : ∀ (Y : ℝ) (H : Point l L P C2 lc R δ0 ρ bs θ i0 Y),
      HasType S bs θ μ C9 Y κ H.v → (fun j => (H.v j : ℚ)) ∈ W →
      (∀ t, ev (Linf t) (fun u => H.v (Fin.natAdd s (tt u)))
          = qform bs θ (qi t) (fun j => (H.v j : ℚ))) ∧
      (∀ r t, ev (Lp r t) (fun u => H.v (Fin.natAdd s (tt u)))
          = qform bs θ (qp r t) (fun j => (H.v j : ℚ))) ∧
      (∀ t, qform bs θ (qi t) (fun j => (H.v j : ℚ)) ≠ 0) ∧
      (∀ r t, qform bs θ (qp r t) (fun j => (H.v j : ℚ)) ≠ 0) := by
    intro Y H ht hv
    obtain ⟨h1, h2, h3, h4⟩ := valsA hL is his tt a m H ht (haw _ hv)
    exact ⟨h1, fun _ t => h2 t, h3, fun _ t => h4 t⟩
  change ¬((∀ t, |ainf t| ≤ C9 + 1) ∧ (∀ r ∈ S, ∀ t, |ap r t| ≤ C9 + 1) ∧
    ∑ t, ainf t + ∑ r ∈ S, ∑ t, ap r t ≤ -(ρ / 2)) at hbad
  refine vac fun Y hY H ht hv => hbad ?_
  have hY' := hY0 Y hY
  obtain ⟨_, _, hnzi, hnzp⟩ := hvals Y H ht hv
  refine ⟨fun t => ?_, fun r hr t => ?_, ?_⟩
  · obtain ⟨k, hk, _, _, hkb⟩ := type_some ht (qi t) none (fun r hr => by simp at hr) hS
      (hnzi t)
    simp only [hainf, kv, hk, Option.getD_some]
    exact hkb
  · obtain ⟨k, hk, _, _, hkb⟩ := type_some ht (qp r t) (some r)
      (fun r' hr' => by cases hr'; exact hr) hS (hnzp r t)
    simp only [hap, kv, hk, Option.getD_some]
    exact hkb
  · set y : Fin h' → ℝ := fun t => (H.v (Fin.natAdd s (tt t)) : ℝ) with hy
    have hy0 : ∀ t, 0 < y t := fun t => (hyval Y H (tt t)).1
    set pr : Fin h' → ℝ := fun t =>
      ∏ r ∈ S, (padicNorm r (H.v (Fin.natAdd s (tt t)) : ℚ) : ℝ) with hpr
    have hpr0 : ∀ t, 0 ≤ pr t := fun t => prod_nonneg fun r hr => by
      have : Fact r.Prime := ⟨hS r hr⟩
      exact_mod_cast padicNorm.nonneg _
    have hAt : ∀ t, y t * pr t ≤ L := by
      intro t
      have h1 := abs_mul_prod_padic S hS L (H.qu (tt t)) (H.hqu0 _) (H.hqusupp _)
      have e1 : y t = ((L * H.qu (tt t) : ℕ) : ℝ) := (hyval Y H (tt t)).2
      have e2 : pr t = ∏ r ∈ S, (padicNorm r ((L * H.qu (tt t) : ℕ) : ℚ) : ℝ) := by
        refine prod_congr rfl fun r _ => ?_
        rw [H.hy (tt t), Int.cast_natCast]
      rw [e1, e2]
      exact h1
    have hFnn : 0 ≤ |((F (fun j => (H.v j : ℚ)) : ℚ) : ℝ)| := abs_nonneg _
    have hprodinf : ∏ t, nrm none (qform bs θ (qi t) (fun j => (H.v j : ℚ)))
        = |((F (fun j => (H.v j : ℚ)) : ℚ) : ℝ)| * ∏ t ∈ univ.erase m, y t := by
      rw [← mul_prod_erase _ _ (mem_univ m)]
      congr 1
      · simp only [hqi, qiA, if_pos, nrm]
        rw [hFv Y H.v ht]
      · refine prod_congr rfl fun t htm => ?_
        simp only [hqi, qiA, if_neg (mem_erase.1 htm).1, nrm]
        change |((H.v (Fin.natAdd s (tt t)) : ℚ) : ℝ)| = _
        rw [Rat.cast_intCast, abs_of_pos (hy0 t)]
    have hprodp : ∏ r ∈ S, ∏ t, nrm (some r) (qform bs θ (qp r t) (fun j => (H.v j : ℚ)))
        = pr m * ∏ t ∈ univ.erase m, pr t := by
      rw [prod_comm, ← mul_prod_erase _ _ (mem_univ m)]
      rfl
    have hrest : ∏ t ∈ univ.erase m, (y t * pr t) ≤ (L : ℝ) ^ (h' - 1) := by
      have h1 := Finset.prod_le_prod₀ (s := univ.erase m) (f := fun t => y t * pr t)
        (g := fun _ => (L : ℝ)) (fun t _ => mul_nonneg (hy0 t).le (hpr0 t))
        (fun t _ => hAt t)
      rwa [prod_const, card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin] at h1
    have hDLR : (0 : ℝ) < (H.D : ℝ) * L :=
      mul_pos (by exact_mod_cast Nat.pos_of_ne_zero H.hD0) hLR
    have hFpr : |((F (fun j => (H.v j : ℚ)) : ℚ) : ℝ)| * pr m
        ≤ 2 * P * L * exp (-(ρ * Y)) := by
      have h1 : pr m ≤ L / y m := by
        rw [le_div_iff₀ (hy0 m), mul_comm]
        exact hAt m
      have h2 : (H.D : ℝ) * L * exp (-H.c1) ≤ y m := H.hulo (tt m)
      have h3 : L / y m ≤ L / ((H.D : ℝ) * L * exp (-H.c1)) :=
        div_le_div_of_nonneg_left hLR.le (mul_pos hDLR (exp_pos _)) h2
      refine (mul_le_mul (hFbound Y H ht) (h1.trans h3) (hpr0 m)
        (mul_nonneg hDLR.le (mul_nonneg (by linarith) (exp_pos _).le))).trans (le_of_eq ?_)
      have e1 : exp (-(H.c1 + ρ * Y)) = exp (-H.c1) * exp (-(ρ * Y)) := by
        rw [← exp_add]; congr 1; ring
      have hD0R : (H.D : ℝ) ≠ 0 := by exact_mod_cast H.hD0
      rw [e1]
      field_simp
    set Xb : ℝ := (L : ℝ) ^ h' * (2 * P + 1) * exp (-(ρ * Y)) with hXb
    have hXb0 : 0 < Xb :=
      mul_pos (mul_pos (pow_pos hLR _) (by linarith)) (exp_pos _)
    have hprod : (∏ t, nrm none (qform bs θ (qi t) (fun j => (H.v j : ℚ))))
        * ∏ r ∈ S, ∏ t, nrm (some r) (qform bs θ (qp r t) (fun j => (H.v j : ℚ))) ≤ Xb := by
      rw [hprodinf, hprodp]
      have e1 : |((F (fun j => (H.v j : ℚ)) : ℚ) : ℝ)| * (∏ t ∈ univ.erase m, y t)
            * (pr m * ∏ t ∈ univ.erase m, pr t)
          = (|((F (fun j => (H.v j : ℚ)) : ℚ) : ℝ)| * pr m)
            * ∏ t ∈ univ.erase m, (y t * pr t) := by
        rw [prod_mul_distrib]; ring
      rw [e1]
      refine (mul_le_mul hFpr hrest
        (prod_nonneg fun t _ => mul_nonneg (hy0 t).le (hpr0 t))
        (mul_nonneg (mul_nonneg (by linarith) hLR.le) (exp_pos _).le)).trans ?_
      have e2 : (L : ℝ) ^ h' = L * (L : ℝ) ^ (h' - 1) := by
        rw [← pow_succ']
        congr 1
        omega
      have e3 : 2 * P * L * exp (-(ρ * Y)) * (L : ℝ) ^ (h' - 1)
          = (L : ℝ) ^ h' * (2 * P) * exp (-(ρ * Y)) := by rw [e2]; ring
      rw [e3, hXb]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (by linarith) (pow_nonneg hLR.le _)) (exp_pos _).le
    have hsk := sum_kv (S := S) hS ht qi qp hnzi (fun r _ t => hnzp r t) Xb hXb0 hprod
    have hlogX : log Xb ≤ ((N : ℝ) + 1) * log B - ρ * Y := by
      rw [hXb, log_mul (mul_pos (pow_pos hLR _) (by linarith)).ne' (exp_pos _).ne',
        log_mul (pow_pos hLR _).ne' (by linarith : (2 * P + 1 : ℝ) ≠ 0), log_pow, log_exp]
      have h1 : log (L : ℝ) ≤ log B := log_le_log hLR hLB
      have h2 : log (2 * P + 1) ≤ log B := log_le_log (by linarith) h2PB
      have h3 : (h' : ℝ) * log (L : ℝ) ≤ (N : ℝ) * log B :=
        mul_le_mul (by exact_mod_cast hh'N) h1
          (log_nonneg (by exact_mod_cast Nat.pos_of_ne_zero hL)) (Nat.cast_nonneg _)
      linarith
    have hmu : (h' : ℝ) * (S.card + 1) * (μ * Y) ≤ ρ / 4 * Y := by
      have h1 : (h' : ℝ) * (S.card + 1) * μ ≤ ρ / 4 := by
        refine le_trans ?_ hμ
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ ?_) hμ0.le
        · exact_mod_cast hh'N
        · positivity
      have h2 := mul_le_mul_of_nonneg_right h1 hY'.le
      linarith
    have hsm1 : ((N : ℝ) + 1) * log B ≤ ρ / 4 * Y := by
      have h1 := hbig Y hY (4 * ((N : ℝ) + 1)) (by
        have := hpow5
        linarith [one_le_pow₀ hN1 (n := 5)])
      linarith
    have hfin : (∑ t, kv κ μ (qi t) none + ∑ r ∈ S, ∑ t, kv κ μ (qp r t) (some r)) * Y
        ≤ -(ρ / 2) * Y := by
      refine hsk.trans ?_
      linarith
    exact le_of_mul_le_mul_right hfin hY'

end TwoPrimesFlag
