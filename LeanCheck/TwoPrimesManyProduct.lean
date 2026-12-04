import LeanCheck.TwoPrimesManyForms

/-!
# TwoPrimes: the product of the linear forms at one height
-/

namespace TwoPrimesFlag

open Finset Real Filter TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

/-- The product of the values at the places at infinity and at the primes, for the forms of the
theorem on few changes. -/
lemma product_bound {s h' k : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (L D : ℕ) (hD0 : D ≠ 0)
    (hDsupp : D.primeFactors ⊆ primes l) (P : ℝ) (hP0 : 0 ≤ P) (c0 c1w : ℝ)
    (m0 : Fin s → ℕ) (hdvd0 : ∀ i, l i ^ m0 i ∣ D) (hm0 : ∀ i, (m0 i : ℝ) ≤ c0 / log (l i))
    (γ : Fin s → ℚ) (x zg : Fin s → ℤ) (hx : ∀ i, x i = ((D / l i ^ m0 i : ℕ) : ℤ) * zg i)
    (C2 lc : ℝ) (hC20 : 0 < C2)
    (hγb : ∀ i, |(γ i : ℝ)| ≤ C2 * exp (-(lc * c0)))
    (hxq : ∀ i, (x i : ℚ) = (D : ℚ) * (L : ℚ) * γ i)
    (q : Fin h' → ℕ) (hq0 : ∀ a, q a ≠ 0) (hqsupp : ∀ a, (q a).primeFactors ⊆ primes l)
    (lev : Fin s → Fin k) (hblock : ∀ t : Fin k, (univ.filter fun j => lev j = t).Nonempty)
    (ir : ℕ → Fin k → Fin s)
    (hirmin : ∀ r t, expoF l _ (hblock t) r
      = ((l (ir r t)).factorization r : ℝ) / log (l (ir r t)))
    (hk1 : 1 ≤ k) (t0 : Fin k) (j0 : Fin s) (z : Fin k → ℝ) (hz0 : ∀ t, 0 ≤ z t)
    (hzt0 : z t0 = |(x j0 : ℝ)|)
    (hzt : ∀ t, t ≠ t0 → z t ≤ (D : ℝ) * L * (2 * P * exp (-c1w))) :
    ((∏ a, ((L * q a : ℕ) : ℝ)) * ∏ t, z t)
      * ∏ r ∈ primes l, ((∏ a, (padicNorm r ((L * q a : ℕ) : ℚ) : ℝ))
          * ∏ t, (padicNorm r (x (ir r t) : ℚ) : ℝ))
      ≤ ((L : ℝ) ^ h' * ((L : ℝ) ^ k * C2 * (2 * P) ^ (k - 1)))
        * exp ((∑ t, lamB l lev t - lc) * c0 - ((k : ℝ) - 1) * c1w) := by
  classical
  have hl0 : ∀ i, l i ≠ 0 := fun i => by have := hl i; omega
  have hlog : ∀ i, 0 < log (l i) := fun i =>
    log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have hDR : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD0
  have hLR : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hDL0 : (0 : ℝ) ≤ (D : ℝ) * L := mul_nonneg hDR.le hLR
  have hnnp : ∀ (r : ℕ) (w : ℚ), r ∈ primes l → (0 : ℝ) ≤ (padicNorm r w : ℝ) := by
    intro r w hr
    have : Fact r.Prime := ⟨primes_prime l r hr⟩
    exact_mod_cast padicNorm.nonneg w
  -- the forms of the `u`
  have hgpart : (∏ a, ((L * q a : ℕ) : ℝ))
      * (∏ r ∈ primes l, ∏ a, (padicNorm r ((L * q a : ℕ) : ℚ) : ℝ)) ≤ (L : ℝ) ^ h' := by
    rw [Finset.prod_comm, ← prod_mul_distrib]
    refine (Finset.prod_le_prod₀ (g := fun _ => (L : ℝ)) (fun a _ => ?_) fun a _ => ?_).trans
      (le_of_eq ?_)
    · exact mul_nonneg (Nat.cast_nonneg _) (prod_nonneg fun r hr => hnnp r _ hr)
    · exact abs_mul_prod_padic (primes l) (primes_prime l) L _ (hq0 a) (hqsupp a)
    · rw [prod_const, card_univ, Fintype.card_fin]
  have hxR : ∀ i, (x i : ℝ) = (D : ℝ) * L * (γ i : ℝ) := by
    intro i
    have := congrArg (fun w : ℚ => (w : ℝ)) (hxq i)
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast] using this
  -- the place at infinity
  have hinfb : (∏ t, z t) ≤ ((D : ℝ) * L * (C2 * exp (-(lc * c0))))
      * ((D : ℝ) * L * (2 * P * exp (-c1w))) ^ (k - 1) := by
    rw [← mul_prod_erase _ _ (mem_univ t0)]
    refine mul_le_mul ?_ ?_ (prod_nonneg fun t _ => hz0 t)
      (mul_nonneg hDL0 (mul_nonneg hC20.le (exp_pos _).le))
    · rw [hzt0, hxR, abs_mul, abs_of_nonneg hDL0]
      exact mul_le_mul_of_nonneg_left (hγb _) hDL0
    · have hcard' : (univ.erase t0).card = k - 1 := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      rw [← hcard', ← prod_const]
      exact Finset.prod_le_prod₀ (fun t _ => hz0 t) fun t ht => hzt t (mem_erase.1 ht).1
  -- the primes
  have hpb : ∀ r ∈ primes l, ∀ t : Fin k, (padicNorm r (x (ir r t) : ℚ) : ℝ)
      ≤ exp ((c0 * expoF l _ (hblock t) r - (D.factorization r : ℝ)) * log r) := by
    intro r hr t
    have hrp : r.Prime := primes_prime l r hr
    have : Fact r.Prime := ⟨hrp⟩
    set j := ir r t with hj
    set w : ℕ := D / l j ^ m0 j with hw
    have hw0 : w ≠ 0 := by
      rw [hw, Nat.div_ne_zero_iff]
      exact ⟨pow_ne_zero _ (hl0 j), Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) (hdvd0 j)⟩
    have hrR : (0 : ℝ) < r := by exact_mod_cast hrp.pos
    have h1 : padicNorm r (x j : ℚ) ≤ padicNorm r (w : ℚ) := by
      have e : (x j : ℚ) = (w : ℚ) * (zg j : ℚ) := by
        rw [hx j, Int.cast_mul, Int.cast_natCast, ← hw]
      rw [e, padicNorm.mul]
      exact mul_le_of_le_one_right (padicNorm.nonneg _) (padicNorm.of_int _)
    have h2 : padicNorm r (w : ℚ) = (r : ℚ) ^ (-(w.factorization r : ℤ)) := by
      rw [padicNorm.eq_zpow_of_nonzero (by exact_mod_cast hw0), padicValRat.of_nat,
        Nat.factorization_def w hrp]
    have hfac : w.factorization r + m0 j * (l j).factorization r = D.factorization r := by
      have h3 := Nat.factorization_div (hdvd0 j)
      have h4 := (Nat.factorization_le_iff_dvd (pow_ne_zero _ (hl0 j)) hD0).2 (hdvd0 j) r
      have h5 : w.factorization r = D.factorization r - (l j ^ m0 j).factorization r := by
        rw [hw, h3, Finsupp.tsub_apply]
      rw [Nat.factorization_pow] at h4 h5
      simp only [Finsupp.smul_apply, smul_eq_mul] at h4 h5
      omega
    have h6 : (padicNorm r (w : ℚ) : ℝ) = exp (-(w.factorization r : ℝ) * log r) := by
      rw [h2, Rat.cast_zpow, Rat.cast_natCast, ← rpow_intCast, rpow_def_of_pos hrR]
      congr 1
      push_cast
      ring
    have h7 : (m0 j : ℝ) * ((l j).factorization r : ℝ) ≤ c0 * expoF l _ (hblock t) r := by
      rw [hirmin r t, ← hj]
      refine le_trans (mul_le_mul_of_nonneg_right (hm0 j) (Nat.cast_nonneg _)) (le_of_eq ?_)
      ring
    refine le_trans ((Rat.cast_le (K := ℝ)).2 h1) ?_
    rw [h6, exp_le_exp]
    refine mul_le_mul_of_nonneg_right ?_ (log_natCast_nonneg r)
    have h10 : (w.factorization r : ℝ) + (m0 j : ℝ) * ((l j).factorization r : ℝ)
        = (D.factorization r : ℝ) := by exact_mod_cast hfac
    linarith only [h7, h10]
  have hlogD : log D = ∑ r ∈ primes l, (D.factorization r : ℝ) * log r := by
    have hsupp : D.factorization.support ⊆ primes l := by
      rw [Nat.support_factorization]; exact hDsupp
    rw [log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ hsupp _ (fun r _ => by simp)]
  have hlam : ∀ t, lamB l lev t = ∑ r ∈ primes l, expoF l _ (hblock t) r * log r := by
    intro t
    rw [lamB, dif_pos (hblock t)]
    rfl
  have hxprod : (∏ r ∈ primes l, ∏ t, (padicNorm r (x (ir r t) : ℚ) : ℝ))
      ≤ exp (c0 * (∑ t, lamB l lev t) - k * log D) := by
    have h1 : (∏ r ∈ primes l, ∏ t, (padicNorm r (x (ir r t) : ℚ) : ℝ))
        ≤ ∏ r ∈ primes l, ∏ t,
            exp ((c0 * expoF l _ (hblock t) r - (D.factorization r : ℝ)) * log r) := by
      refine Finset.prod_le_prod₀ (fun r hr => prod_nonneg fun t _ => hnnp r _ hr) fun r hr => ?_
      exact Finset.prod_le_prod₀ (fun t _ => hnnp r _ hr) fun t _ => hpb r hr t
    refine h1.trans (le_of_eq ?_)
    simp only [← exp_sum]
    congr 1
    have e : ∀ r, ∑ t, (c0 * expoF l _ (hblock t) r - (D.factorization r : ℝ)) * log r
        = c0 * (∑ t, expoF l _ (hblock t) r * log r)
          - k * ((D.factorization r : ℝ) * log r) := by
      intro r
      rw [mul_sum]
      have : (k : ℝ) * ((D.factorization r : ℝ) * log r)
          = ∑ _t : Fin k, (D.factorization r : ℝ) * log r := by
        rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [this, ← sum_sub_distrib]
      exact sum_congr rfl fun t _ => by ring
    simp only [e, sum_sub_distrib, ← mul_sum]
    rw [hlogD, sum_comm]
    simp only [hlam]
  -- together
  have hB0 : 0 ≤ ∏ r ∈ primes l, ∏ t, (padicNorm r (x (ir r t) : ℚ) : ℝ) :=
    prod_nonneg fun r hr => prod_nonneg fun t _ => hnnp r _ hr
  have hrest : (∏ t, z t) * (∏ r ∈ primes l, ∏ t, (padicNorm r (x (ir r t) : ℚ) : ℝ))
      ≤ ((L : ℝ) ^ k * C2 * (2 * P) ^ (k - 1))
        * exp ((∑ t, lamB l lev t - lc) * c0 - ((k : ℝ) - 1) * c1w) := by
    refine (mul_le_mul hinfb hxprod hB0 ?_).trans (le_of_eq ?_)
    · exact mul_nonneg (mul_nonneg hDL0 (mul_nonneg hC20.le (exp_pos _).le))
        (pow_nonneg (mul_nonneg hDL0 (mul_nonneg (by linarith only [hP0]) (exp_pos _).le)) _)
    have hkk : k = (k - 1) + 1 := by omega
    have hcast : (((k - 1 : ℕ)) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub hk1, Nat.cast_one]
    have hDk : exp (k * log D) = (D : ℝ) ^ k := by rw [exp_nat_mul, exp_log hDR]
    have e2 : ((D : ℝ) * L) ^ k = ((D : ℝ) * L) ^ (k - 1) * ((D : ℝ) * L) := by
      rw [← pow_succ, ← hkk]
    have e1 : ((D : ℝ) * L * (C2 * exp (-(lc * c0))))
          * ((D : ℝ) * L * (2 * P * exp (-c1w))) ^ (k - 1)
        = (D : ℝ) ^ k * ((L : ℝ) ^ k * C2 * (2 * P) ^ (k - 1))
          * (exp (-(lc * c0)) * exp (-c1w) ^ (k - 1)) := by
      have e4 : ((D : ℝ) * L * (2 * P * exp (-c1w))) ^ (k - 1)
          = ((D : ℝ) * L) ^ (k - 1) * ((2 * P) ^ (k - 1) * exp (-c1w) ^ (k - 1)) := by
        rw [mul_pow, mul_pow (2 * P)]
      have e3 : (D : ℝ) ^ k * (L : ℝ) ^ k = ((D : ℝ) * L) ^ (k - 1) * ((D : ℝ) * L) := by
        rw [← mul_pow, e2]
      rw [e4]
      linear_combination (-(C2 * (2 * P) ^ (k - 1) * exp (-(lc * c0)) * exp (-c1w) ^ (k - 1))) * e3
    have e5 : exp ((∑ t, lamB l lev t - lc) * c0 - ((k : ℝ) - 1) * c1w)
        = exp (-(lc * c0)) * exp (-c1w) ^ (k - 1) * exp (c0 * ∑ t, lamB l lev t) := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add, hcast]
      congr 1
      ring
    rw [e1, e5, exp_sub, hDk]
    have hDk0 : (D : ℝ) ^ k ≠ 0 := pow_ne_zero _ hDR.ne'
    field_simp
  have hsplit : (∏ r ∈ primes l, ((∏ a, (padicNorm r ((L * q a : ℕ) : ℚ) : ℝ))
        * ∏ t, (padicNorm r (x (ir r t) : ℚ) : ℝ)))
      = (∏ r ∈ primes l, ∏ a, (padicNorm r ((L * q a : ℕ) : ℚ) : ℝ))
        * ∏ r ∈ primes l, ∏ t, (padicNorm r (x (ir r t) : ℚ) : ℝ) := prod_mul_distrib
  rw [hsplit]
  have hrest0 : 0 ≤ (∏ t, z t) * (∏ r ∈ primes l, ∏ t, (padicNorm r (x (ir r t) : ℚ) : ℝ)) :=
    mul_nonneg (prod_nonneg fun t _ => hz0 t) hB0
  have h9 := mul_le_mul hgpart hrest hrest0 (pow_nonneg hLR _)
  calc ((∏ a, ((L * q a : ℕ) : ℝ)) * ∏ t, z t)
        * ((∏ r ∈ primes l, ∏ a, (padicNorm r ((L * q a : ℕ) : ℚ) : ℝ))
          * ∏ r ∈ primes l, ∏ t, (padicNorm r (x (ir r t) : ℚ) : ℝ))
      = ((∏ a, ((L * q a : ℕ) : ℝ))
          * (∏ r ∈ primes l, ∏ a, (padicNorm r ((L * q a : ℕ) : ℚ) : ℝ)))
        * ((∏ t, z t) * ∏ r ∈ primes l, ∏ t, (padicNorm r (x (ir r t) : ℚ) : ℝ)) := by ring
    _ ≤ (L : ℝ) ^ h' * (((L : ℝ) ^ k * C2 * (2 * P) ^ (k - 1))
          * exp ((∑ t, lamB l lev t - lc) * c0 - ((k : ℝ) - 1) * c1w)) := h9
    _ = _ := by ring

end TwoPrimesFlag
