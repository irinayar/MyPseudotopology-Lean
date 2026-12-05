import LeanCheck.TwoPrimesCountBase

/-!
# TwoPrimes: the step of the descent

`step_ones`: an equation of the old space has coefficients of non-zero sum.
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

set_option maxHeartbeats 4000000 in
-- the equations of the old space with coefficients of non-zero sum
lemma step_ones {s h : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s) (L : ℕ) (hL : L ≠ 0)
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
    (hrel2 : ¬((¬∀ i : Fin s, κ (Sum.inl (Sum.inl i)) none = none) →
      ∀ σ ∈ Rel, ∑ i, σ (Fin.castAdd h i) = 0)) :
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
  refine vac fun Y hY H ht hv => ?_
  obtain ⟨hnaz, hrel2⟩ := Classical.not_imp.1 hrel2
  push Not at hrel2
  obtain ⟨σ, hσ, hsum⟩ := hrel2
  have hY' := hY0 Y hY
  set u : Fin h → ℚ := fun t => (H.v (Fin.natAdd s t) : ℚ) / ((H.D : ℚ) * L) with hu
  have hDL : (H.D : ℚ) * (L : ℚ) ≠ 0 :=
    mul_ne_zero (by exact_mod_cast H.hD0) (by exact_mod_cast hL)
  have hDLR : (0 : ℝ) < (H.D : ℝ) * L :=
    mul_pos (by exact_mod_cast Nat.pos_of_ne_zero H.hD0) hLR
  have hrelv : (∑ i, (σ (Fin.castAdd h i) : ℚ) * H.γ i)
      + ∑ t, (σ (Fin.natAdd s t) : ℚ) * u t = 0 := by
    have h1 := hv σ hσ
    rw [Fin.sum_univ_add] at h1
    simp only [H.hxq] at h1
    have h2 : ((H.D : ℚ) * L) * ((∑ i, (σ (Fin.castAdd h i) : ℚ) * H.γ i)
        + ∑ t, (σ (Fin.natAdd s t) : ℚ) * u t) = 0 := by
      rw [mul_add, mul_sum, mul_sum, ← h1]
      congr 1
      · exact sum_congr rfl fun i _ => by ring
      · refine sum_congr rfl fun t _ => ?_
        have hDq : (H.D : ℚ) ≠ 0 := by exact_mod_cast H.hD0
        have hLq : (L : ℚ) ≠ 0 := by exact_mod_cast hL
        simp only [hu]
        field_simp
    exact (mul_eq_zero.1 h2).resolve_left hDL
  set d0 : ℝ := exp (-(H.c0 + ρ * Y)) with hd0
  have hd00 : 0 < d0 := exp_pos _
  have huc : ∀ t, |((u t : ℚ) : ℝ)| ≤ d0 := by
    intro t
    have h1 : (0 : ℝ) ≤ (H.v (Fin.natAdd s t) : ℝ) := by
      exact_mod_cast (show (0 : ℤ) ≤ H.v (Fin.natAdd s t) by
        rw [H.hy t]; exact Int.natCast_nonneg _)
    have e1 : ((u t : ℚ) : ℝ) = (H.v (Fin.natAdd s t) : ℝ) / ((H.D : ℝ) * L) := by
      simp only [hu]; push_cast; rfl
    rw [e1, abs_of_nonneg (div_nonneg h1 hDLR.le), div_le_iff₀ hDLR, mul_comm]
    exact H.huhi t
  set cs : Fin s → ℚ := fun i => (σ (Fin.castAdd h i) : ℚ) with hcs
  have hsum1 : (1 : ℝ) ≤ |((∑ i, cs i : ℚ) : ℝ)| := by
    have e1 : (∑ i, cs i : ℚ) = ((∑ i, σ (Fin.castAdd h i) : ℤ) : ℚ) := by
      rw [Int.cast_sum]
    rw [e1, Rat.cast_intCast, ← Int.cast_abs]
    exact_mod_cast Int.one_le_abs hsum
  have hsig : ∀ j, |(σ j : ℝ)| ≤ B := fun j => by exact_mod_cast hRel σ hσ j
  have hid : (H.γ i0 : ℝ) * ((∑ i, cs i : ℚ) : ℝ)
      = ∑ i, (cs i : ℝ) * ((H.γ i0 : ℝ) - H.γ i)
        - ∑ t, (σ (Fin.natAdd s t) : ℝ) * (u t : ℝ) := by
    have h2 : ∑ i, (cs i : ℝ) * (H.γ i : ℝ)
        + ∑ t, (σ (Fin.natAdd s t) : ℝ) * (u t : ℝ) = 0 := by
      have := congrArg (fun q : ℚ => (q : ℝ)) hrelv
      simpa only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_zero, Rat.cast_intCast,
        hcs] using this
    have h3 : ∑ i, (cs i : ℝ) * ((H.γ i0 : ℝ) - H.γ i)
        = (H.γ i0 : ℝ) * ((∑ i, cs i : ℚ) : ℝ) - ∑ i, (cs i : ℝ) * (H.γ i : ℝ) := by
      rw [Rat.cast_sum, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun i _ => by ring
    linarith only [h2, h3]
  set A : ℝ := (s : ℝ) * (B * (2 * P)) + (K : ℝ) * B with hA
  have hγ0 : |(H.γ i0 : ℝ)| ≤ A * d0 := by
    have h1 : |(H.γ i0 : ℝ)| * 1 ≤ |(H.γ i0 : ℝ) * ((∑ i, cs i : ℚ) : ℝ)| := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hsum1 (abs_nonneg _)
    rw [mul_one, hid] at h1
    refine h1.trans ((abs_sub _ _).trans ?_)
    have h2 : |∑ i, (cs i : ℝ) * ((H.γ i0 : ℝ) - H.γ i)| ≤ (s : ℝ) * (B * (2 * P * d0)) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h3 : ∀ i ∈ (univ : Finset (Fin s)),
          |(cs i : ℝ) * ((H.γ i0 : ℝ) - H.γ i)| ≤ B * (2 * P * d0) := by
        intro i _
        rw [abs_mul]
        refine mul_le_mul ?_ (H.hγclose i0 i) (abs_nonneg _) hBR0.le
        simp only [hcs, Rat.cast_intCast]
        exact hsig _
      refine (sum_le_sum h3).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have h4 : |∑ t, (σ (Fin.natAdd s t) : ℝ) * (u t : ℝ)| ≤ (K : ℝ) * (B * d0) := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have h5 : ∀ t ∈ (univ : Finset (Fin h)),
          |(σ (Fin.natAdd s t) : ℝ) * (u t : ℝ)| ≤ B * d0 := by
        intro t _
        rw [abs_mul]
        exact mul_le_mul (hsig _) (huc t) (abs_nonneg _) hBR0.le
      refine (sum_le_sum h5).trans ?_
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hK) (mul_nonneg hBR0.le hd00.le)
    have e1 : A * d0 = (s : ℝ) * (B * (2 * P * d0)) + (K : ℝ) * (B * d0) := by
      rw [hA]; ring
    rw [e1]
    exact add_le_add h2 h4
  have hγi : ∀ i, |(H.γ i : ℝ)| ≤ (A + 2 * P) * d0 := by
    intro i
    have h6 := H.hγclose i i0
    have h7 := abs_sub_abs_le_abs_sub (H.γ i : ℝ) (H.γ i0)
    rw [← hd0] at h6
    have e1 : (A + 2 * P) * d0 = A * d0 + 2 * P * d0 := by ring
    linarith only [h6, h7, e1, hγ0]
  have hex : ∃ i, H.γ i ≠ 0 := by
    obtain ⟨i, hi⟩ := not_forall.1 hnaz
    refine ⟨i, fun h0 => ?_⟩
    have h1 := type_ne_zero ht (Sum.inl (Sum.inl i)) hi
    apply h1
    change (H.v (Fin.castAdd h i) : ℚ) = 0
    rw [H.hxq, h0, mul_zero]
  obtain ⟨i, hi⟩ := hex
  have hlow : 1 ≤ |(H.γ i : ℝ)| * ((L : ℝ) * exp H.c0) := by
    have h1 := InLat.one_le (H.hγlat i) hi
      (mul_ne_zero hL (pow_ne_zero _ (hl0 i)))
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _))
    rw [Nat.cast_mul]
    refine mul_le_mul_of_nonneg_left ?_ hLR.le
    have hli : (0 : ℝ) < l i := by exact_mod_cast Nat.pos_of_ne_zero (hl0 i)
    have h2 : (H.m0 i : ℝ) * log (l i) ≤ H.c0 := (le_div_iff₀ (hlog i)).1 (H.hm0 i)
    rw [Nat.cast_pow, ← exp_log (pow_pos hli (H.m0 i)), log_pow, exp_le_exp]
    exact h2
  have hAB : (L : ℝ) * (A + 2 * P) ≤ (B : ℝ) ^ 4 := by
    have hsB : (s : ℝ) * (2 * P) + K ≤ (B : ℝ) * B := by
      have h1 : (s : ℝ) * (2 * P) ≤ (B : ℝ) * (B - 1) :=
        mul_le_mul (by linarith) (by linarith) (by linarith) hBR0.le
      have e1 : (B : ℝ) * (B - 1) = B * B - B := by ring
      linarith
    have h3 : A + 2 * P ≤ 3 * (B : ℝ) ^ 3 := by
      have e1 : A = (B : ℝ) * ((s : ℝ) * (2 * P) + K) := by rw [hA]; ring
      have h4 := mul_le_mul_of_nonneg_left hsB hBR0.le
      have h5 : (B : ℝ) ≤ (B : ℝ) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
      have e2 : (B : ℝ) * (B * B) = (B : ℝ) ^ 3 := by ring
      linarith [pow_nonneg hBR0.le 3]
    have h6 : 0 ≤ A + 2 * P := by
      rw [hA]
      have h7 : 0 ≤ (s : ℝ) * (B * (2 * P)) :=
        mul_nonneg hsR (mul_nonneg hBR0.le (by linarith))
      have h8 : 0 ≤ (K : ℝ) * B := mul_nonneg hKR hBR0.le
      linarith
    have h9 : (L : ℝ) * (A + 2 * P) ≤ (B : ℝ) * (3 * (B : ℝ) ^ 3) :=
      mul_le_mul hLB h3 h6 hBR0.le
    have h10 : (B : ℝ) * (3 * (B : ℝ) ^ 3) ≤ (B : ℝ) ^ 4 * 3 := le_of_eq (by ring)
    have h11 : (L : ℝ) * (A + 2 * P) ≤ (B : ℝ) * (B : ℝ) ^ 3 := by
      have h12 : A + 2 * P ≤ (B : ℝ) ^ 3 := by
        have e1 : A = (B : ℝ) * ((s : ℝ) * (2 * P) + K) := by rw [hA]; ring
        have h13 : (s : ℝ) * (2 * P) + K ≤ (B : ℝ) * B - B := by
          have h1 : (s : ℝ) * (2 * P) ≤ (B - 2) * (B - 1) :=
            mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith)
          have e3 : ((B : ℝ) - 2) * (B - 1) = B * B - 3 * B + 2 := by ring
          linarith
        have h4 := mul_le_mul_of_nonneg_left h13 hBR0.le
        have e2 : (B : ℝ) * (B * B - B) = (B : ℝ) ^ 3 - B * B := by ring
        have h14 : (B : ℝ) ≤ (B : ℝ) * B := le_mul_of_one_le_left hBR0.le (by linarith)
        linarith
      exact mul_le_mul hLB h12 h6 hBR0.le
    exact h11.trans (le_of_eq (by ring))
  have h20 : exp (ρ * Y) ≤ (B : ℝ) ^ 4 := by
    have h1 := hlow.trans (mul_le_mul_of_nonneg_right (hγi i)
      (mul_nonneg hLR.le (exp_pos _).le))
    have e1 : (A + 2 * P) * d0 * ((L : ℝ) * exp H.c0) = (L * (A + 2 * P)) * exp (-(ρ * Y)) := by
      have e2 : d0 * exp H.c0 = exp (-(ρ * Y)) := by
        rw [hd0, ← exp_add]; congr 1; ring
      rw [← e2]; ring
    rw [e1, exp_neg] at h1
    have h2 := (le_mul_inv_iff₀ (exp_pos _)).1 h1
    rw [one_mul] at h2
    exact h2.trans hAB
  have h21 : (B : ℝ) ^ 4 < exp (ρ * Y) := by
    have h1 := hbig Y hY 5 (by linarith [one_le_pow₀ hN1 (n := 5)])
    rw [← exp_log (pow_pos hBR0 4), log_pow, exp_lt_exp]
    push_cast
    linarith
  exact absurd h20 (not_le.2 h21)

end TwoPrimesFlag
