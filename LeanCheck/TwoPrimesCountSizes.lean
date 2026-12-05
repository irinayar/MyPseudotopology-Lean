import LeanCheck.TwoPrimesCountMain

/-!
# TwoPrimes: bounds for the counting
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

lemma le_exp_self (x : ℝ) : x ≤ exp x := le_trans (by linarith) (add_one_le_exp x)

lemma pow_le_exp (x : ℝ) (hx : 0 ≤ x) (n : ℕ) : x ^ n ≤ exp ((n : ℝ) * x) := by
  rw [exp_nat_mul]
  exact pow_le_pow_left₀ hx (le_exp_self x) n

/-- A non-zero integer is at least the inverse of its `r`-adic norm. -/
lemma one_le_abs_mul_padic (r : ℕ) [Fact r.Prime] (z : ℤ) (hz : z ≠ 0) :
    (1 : ℝ) ≤ |(z : ℝ)| * (padicNorm r (z : ℚ) : ℝ) := by
  have hr : r.Prime := Fact.out
  have hzq : (z : ℚ) ≠ 0 := by exact_mod_cast hz
  have h1 : padicNorm r (z : ℚ) = (r : ℚ) ^ (-(padicValInt r z : ℤ)) := by
    rw [padicNorm.eq_zpow_of_nonzero hzq, padicValRat.of_int]
  have h2 : ((r : ℤ) ^ padicValInt r z) ∣ z := padicValInt_dvd z
  have h3 : ((r : ℤ) ^ padicValInt r z) ≤ |z| :=
    Int.le_of_dvd (abs_pos.2 hz) ((dvd_abs _ _).2 h2)
  have h4 : (r : ℝ) ^ padicValInt r z ≤ |(z : ℝ)| := by exact_mod_cast h3
  have h5 : (0 : ℝ) < (r : ℝ) ^ padicValInt r z := pow_pos (by exact_mod_cast hr.pos) _
  rw [h1, Rat.cast_zpow, Rat.cast_natCast, zpow_neg, zpow_natCast, ← div_eq_mul_inv,
    one_le_div h5]
  exact h4

set_option maxHeartbeats 4000000 in
-- the bound for the number of intervals of one step
lemma mmax_le (s p K N : ℕ) (δ0 C9 ρ k2 a1 cΩ cm : ℝ) (hsR : (2 : ℝ) ≤ s) (hδ0pos : 0 < δ0)
    (hδC : δ0 ≤ C9) (hC90 : 0 ≤ C9) (hρ : ρ = δ0 / ((K : ℝ) + 1)) (hk2 : k2 = (K : ℝ) + 2)
    (hN : N = s + K) (ha1 : a1 = 16 * s * (C9 + 1) * ((p : ℝ) + 1) / δ0)
    (hcΩ : cΩ = 3 * s * ((p : ℝ) + 2) * a1)
    (hcm : cm = 100000 + (s : ℝ) * 4 + 10 * s + 2 * a1 + cΩ + 20) :
    0 ≤ mmax N p (dmin N p ρ C9) ∧ mmax N p (dmin N p ρ C9) ≤ exp (cm * k2) := by
  have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  have hk22 : 2 ≤ k2 := by rw [hk2]; linarith
  have hk21 : 1 ≤ k2 := by linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hNR : (N : ℝ) = (s : ℝ) + K := by rw [hN]; push_cast; rfl
  have hNs : (N : ℝ) ≤ s * k2 := by
    have h1 : (K : ℝ) * 1 ≤ (K : ℝ) * s := mul_le_mul_of_nonneg_left (by linarith) hKR
    have e1 : (s : ℝ) * k2 = (K : ℝ) * s + 2 * s := by rw [hk2]; ring
    rw [hNR, e1]
    linarith
  have hN2 : (2 : ℝ) ≤ N := by rw [hNR]; linarith
  have hρ0 : 0 < ρ := by rw [hρ]; exact div_pos hδ0pos hK1
  have ha10 : 0 ≤ a1 := by
    rw [ha1]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hδ0pos.le
  have hcΩ0 : 0 ≤ cΩ := by
    rw [hcΩ]; exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) ha10
  have hdmin : 0 < dmin N p ρ C9 := by
    refine div_pos hρ0 (mul_pos (mul_pos (by norm_num) (by linarith)) ?_)
    exact mul_pos (by linarith) (by linarith)
  have hdinv : 1 / dmin N p ρ C9 ≤ a1 * k2 ^ 2 := by
    have e1 : 1 / dmin N p ρ C9
        = (N : ℝ) * ((K : ℝ) + 1) * (16 * (C9 + 1) * ((p : ℝ) + 1) / δ0) := by
      have h0 : (N : ℝ) ≠ 0 := by linarith
      have h1 : C9 + 1 ≠ 0 := by linarith
      have h2 : (p : ℝ) + 1 ≠ 0 := by linarith
      rw [dmin, hρ]
      field_simp
      ring
    have h3 : (N : ℝ) * ((K : ℝ) + 1) ≤ (s * k2) * k2 :=
      mul_le_mul hNs (by rw [hk2]; linarith) hK1.le (mul_nonneg (by linarith) (by linarith))
    have h4 : 0 ≤ 16 * (C9 + 1) * ((p : ℝ) + 1) / δ0 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hδ0pos.le
    rw [e1]
    refine (mul_le_mul_of_nonneg_right h3 h4).trans (le_of_eq ?_)
    rw [ha1]; ring
  have harg1 : 1 ≤ 3 * ((N : ℝ) * ((p : ℝ) + 2)) / dmin N p ρ C9 := by
    have h1 : dmin N p ρ C9 ≤ 1 := by
      rw [dmin, div_le_one (mul_pos (mul_pos (by norm_num) (by linarith))
        (mul_pos (by linarith) (by linarith)))]
      have h2 : ρ ≤ δ0 := by rw [hρ]; exact div_le_self hδ0pos.le (by linarith)
      have h3 : δ0 ≤ C9 := hδC
      have h4 : 2 * (C9 + 1) ≤ 2 * (C9 + 1) * ((p : ℝ) + 1) :=
        le_mul_of_one_le_right (by linarith) (by linarith)
      have h5 : 2 * (C9 + 1) * ((p : ℝ) + 1)
          ≤ 8 * N * (2 * (C9 + 1) * ((p : ℝ) + 1)) :=
        le_mul_of_one_le_left (mul_nonneg (by linarith) (by linarith)) (by linarith)
      linarith
    rw [le_div_iff₀ hdmin]
    have h6 : (1 : ℝ) ≤ (N : ℝ) * ((p : ℝ) + 2) :=
      one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    linarith
  constructor
  · exact mul_nonneg (div_nonneg (by positivity) (sq_nonneg _)) (log_nonneg harg1)
  have hlogle : log (3 * ((N : ℝ) * ((p : ℝ) + 2)) / dmin N p ρ C9) ≤ cΩ * k2 ^ 3 := by
    refine (log_le_self (le_trans zero_le_one harg1)).trans ?_
    rw [div_eq_mul_one_div]
    have h1 : 3 * ((N : ℝ) * ((p : ℝ) + 2)) ≤ 3 * ((s * k2) * ((p : ℝ) + 2)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hNs (by linarith)) (by norm_num)
    refine (mul_le_mul h1 hdinv (div_nonneg zero_le_one hdmin.le)
      (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by linarith) (by linarith))
        (by linarith)))).trans (le_of_eq ?_)
    rw [hcΩ]; ring
  have e2 : mmax N p (dmin N p ρ C9) = 100000 * 2 ^ (2 * N) * (N : ℝ) ^ 10
      * (1 / dmin N p ρ C9) ^ 2 * log (3 * ((N : ℝ) * ((p : ℝ) + 2)) / dmin N p ρ C9) := by
    rw [mmax, div_pow, one_pow]; ring
  have f1 : (100000 : ℝ) ≤ exp (100000 * k2) :=
    (le_mul_of_one_le_right (by norm_num) hk21).trans (le_exp_self _)
  have f2 : (2 : ℝ) ^ (2 * N) ≤ exp (s * 4 * k2) := by
    refine (pow_le_exp 2 (by norm_num) _).trans (exp_le_exp.2 ?_)
    push_cast
    have e3 : (s : ℝ) * 4 * k2 = 4 * (s * k2) := by ring
    rw [e3]; linarith
  have f3 : (N : ℝ) ^ 10 ≤ exp (10 * s * k2) := by
    refine (pow_le_exp _ (Nat.cast_nonneg _) _).trans (exp_le_exp.2 ?_)
    push_cast
    have e3 : 10 * (s : ℝ) * k2 = 10 * (s * k2) := by ring
    rw [e3]; linarith
  have f4 : (1 / dmin N p ρ C9) ^ 2 ≤ exp ((2 * a1 + 4) * k2) := by
    refine (pow_le_pow_left₀ (div_nonneg zero_le_one hdmin.le) hdinv 2).trans ?_
    have h1 : (a1 * k2 ^ 2) ^ 2 = a1 ^ 2 * k2 ^ 4 := by ring
    have h2 : a1 ^ 2 ≤ exp (2 * a1) := (pow_le_exp a1 ha10 2).trans_eq (by push_cast; rfl)
    have h3 : k2 ^ 4 ≤ exp (4 * k2) :=
      (pow_le_exp k2 (by linarith) 4).trans_eq (by push_cast; rfl)
    rw [h1]
    refine (mul_le_mul h2 h3 (pow_nonneg (by linarith) _) (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    have h4 : 2 * a1 * 1 ≤ 2 * a1 * k2 := mul_le_mul_of_nonneg_left hk21 (by linarith)
    have e3 : (2 * a1 + 4) * k2 = 2 * a1 * k2 + 4 * k2 := by ring
    rw [e3]; linarith
  have f5 : cΩ * k2 ^ 3 ≤ exp ((cΩ + 3) * k2) := by
    have h1 : cΩ ≤ exp (cΩ * k2) :=
      (le_mul_of_one_le_right hcΩ0 hk21).trans (le_exp_self _)
    have h3 : k2 ^ 3 ≤ exp (3 * k2) :=
      (pow_le_exp k2 (by linarith) 3).trans_eq (by push_cast; rfl)
    refine (mul_le_mul h1 h3 (pow_nonneg (by linarith) _) (exp_pos _).le).trans ?_
    rw [← exp_add, exp_le_exp]
    exact le_of_eq (by ring)
  have hlog0 := log_nonneg harg1
  rw [e2]
  have g1 := mul_le_mul f1 f2 (by positivity) (exp_pos _).le
  have g2 := mul_le_mul g1 f3 (by positivity) (mul_pos (exp_pos _) (exp_pos _)).le
  have g3 := mul_le_mul g2 f4 (sq_nonneg _)
    (mul_pos (mul_pos (exp_pos _) (exp_pos _)) (exp_pos _)).le
  have g4 := mul_le_mul g3 (hlogle.trans f5) hlog0
    (mul_pos (mul_pos (mul_pos (exp_pos _) (exp_pos _)) (exp_pos _)) (exp_pos _)).le
  refine g4.trans ?_
  rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  have e4 : cm * k2 = 100000 * k2 + s * 4 * k2 + 10 * s * k2 + (2 * a1 + 4) * k2
      + (cΩ + 3) * k2 + 13 * k2 := by rw [hcm]; ring
  rw [e4]
  linarith

set_option maxHeartbeats 4000000 in
-- the bound for the ratio of the intervals
lemma omg_le (s p K N : ℕ) (δ0 C9 ρ k2 a1 cΩ : ℝ) (hsR : (2 : ℝ) ≤ s) (hδ0pos : 0 < δ0)
    (hC90 : 0 ≤ C9) (hρ : ρ = δ0 / ((K : ℝ) + 1)) (hk2 : k2 = (K : ℝ) + 2) (hN : N = s + K)
    (ha1 : a1 = 16 * s * (C9 + 1) * ((p : ℝ) + 1) / δ0) (hcΩ : cΩ = 3 * s * ((p : ℝ) + 2) * a1) :
    Omg N p ρ C9 ≤ cΩ * k2 ^ 3 := by
  have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  have hk22 : 2 ≤ k2 := by rw [hk2]; linarith
  have hk21 : 1 ≤ k2 := by linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hNR : (N : ℝ) = (s : ℝ) + K := by rw [hN]; push_cast; rfl
  have hNs : (N : ℝ) ≤ s * k2 := by
    have h1 : (K : ℝ) * 1 ≤ (K : ℝ) * s := mul_le_mul_of_nonneg_left (by linarith) hKR
    have e1 : (s : ℝ) * k2 = (K : ℝ) * s + 2 * s := by rw [hk2]; ring
    rw [hNR, e1]
    linarith
  have hN2 : (2 : ℝ) ≤ N := by rw [hNR]; linarith
  have hρ0 : 0 < ρ := by rw [hρ]; exact div_pos hδ0pos hK1
  have ha10 : 0 ≤ a1 := by
    rw [ha1]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hδ0pos.le
  have hdmin : 0 < dmin N p ρ C9 := by
    refine div_pos hρ0 (mul_pos (mul_pos (by norm_num) (by linarith)) ?_)
    exact mul_pos (by linarith) (by linarith)
  have hdinv : 1 / dmin N p ρ C9 ≤ a1 * k2 ^ 2 := by
    have e1 : 1 / dmin N p ρ C9
        = (N : ℝ) * ((K : ℝ) + 1) * (16 * (C9 + 1) * ((p : ℝ) + 1) / δ0) := by
      have h0 : (N : ℝ) ≠ 0 := by linarith
      have h1 : C9 + 1 ≠ 0 := by linarith
      have h2 : (p : ℝ) + 1 ≠ 0 := by linarith
      rw [dmin, hρ]
      field_simp
      ring
    have h3 : (N : ℝ) * ((K : ℝ) + 1) ≤ (s * k2) * k2 :=
      mul_le_mul hNs (by rw [hk2]; linarith) hK1.le (mul_nonneg (by linarith) (by linarith))
    have h4 : 0 ≤ 16 * (C9 + 1) * ((p : ℝ) + 1) / δ0 :=
      div_nonneg (mul_nonneg (by linarith) (by linarith)) hδ0pos.le
    rw [e1]
    refine (mul_le_mul_of_nonneg_right h3 h4).trans (le_of_eq ?_)
    rw [ha1]; ring
  have harg : 0 ≤ 3 * ((N : ℝ) * ((p : ℝ) + 2)) :=
    mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have h1 : log (3 * ((N : ℝ) * ((p : ℝ) + 2))) ≤ 3 * ((s * k2) * ((p : ℝ) + 2)) :=
    (log_le_self harg).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hNs (by linarith)) (by norm_num))
  rw [Omg, div_eq_mul_one_div]
  refine (mul_le_mul h1 hdinv (div_nonneg zero_le_one hdmin.le)
    (mul_nonneg (by norm_num) (mul_nonneg (mul_nonneg (by linarith) (by linarith))
      (by linarith)))).trans (le_of_eq ?_)
  rw [hcΩ]; ring

set_option maxHeartbeats 4000000 in
-- the number of the data
lemma card_data_le {s : ℕ} (l : Fin s → ℕ) (K N p En Bk : ℕ) (C9 M μ k2 a2 : ℝ) (hs0 : 0 < s)
    (hsR : (2 : ℝ) ≤ s) (hp : p = (primes l).card) (hC90 : 0 ≤ C9) (hM1 : 1 ≤ M)
    (hμ : μ = 1 / (M * k2 ^ 2)) (hμ0 : 0 < μ) (hk2 : k2 = (K : ℝ) + 2) (hN : N = s + K)
    (ha2 : a2 = 2 * (C9 + 1) * M + 4) (hBk : Bk = ⌈(C9 + 1) / μ⌉₊) :
    (Fintype.card (Σ pat : (Σ h : Fin (K + 1), (Fin (h : ℕ) → Fin s × (Finset.Icc (-(En : ℤ)) En))),
        (Idx s (pat.1 : ℕ) → Option (primes l) → Option (Finset.Icc (-(Bk : ℤ)) Bk))) : ℝ)
      ≤ exp (((s : ℝ) * (2 * (En : ℝ) + 1) + 1) * k2
        + 2 * (s : ℝ) ^ 2 * ((p : ℝ) + 1) * (a2 / log 2 + 2) * k2 * log k2) := by
  classical
  have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  have hk22 : 2 ≤ k2 := by rw [hk2]; linarith
  have hk21 : 1 ≤ k2 := by linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hNR : (N : ℝ) = (s : ℝ) + K := by rw [hN]; push_cast; rfl
  have hNs : (N : ℝ) ≤ s * k2 := by
    have h1 : (K : ℝ) * 1 ≤ (K : ℝ) * s := mul_le_mul_of_nonneg_left (by linarith) hKR
    have e1 : (s : ℝ) * k2 = (K : ℝ) * s + 2 * s := by rw [hk2]; ring
    rw [hNR, e1]
    linarith
  have hN2 : (2 : ℝ) ≤ N := by rw [hNR]; linarith
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hlogk : log 2 ≤ log k2 := log_le_log two_pos hk22
  have hlogk0 : 0 < log k2 := lt_of_lt_of_le hlog2 hlogk
  have ha24 : 4 ≤ a2 := by
    have : 0 ≤ 2 * (C9 + 1) * M := mul_nonneg (by linarith) (by linarith)
    rw [ha2]; linarith
  set S := primes l with hSdef
  set Pat := Σ h : Fin (K + 1), (Fin (h : ℕ) → Fin s × (Finset.Icc (-(En : ℤ)) En)) with hPat
  set Data := Σ pat : Pat, (Idx s (pat.1 : ℕ) → Option S → Option (Finset.Icc (-(Bk : ℤ)) Bk)) with hData
  have hIdx : ∀ h, h ≤ K → ((Fintype.card (Idx s h) : ℝ)) ≤ 2 * (s : ℝ) ^ 2 * k2 := by
    intro h hh
    have e1 : Fintype.card (Idx s h) = (s + h) + s * s := by
      simp only [Idx, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
    rw [e1]
    push_cast
    have h1 : (s : ℝ) + h ≤ (s : ℝ) ^ 2 * k2 := by
      have h2 : (h : ℝ) ≤ K := by exact_mod_cast hh
      have h3 : (s : ℝ) * k2 ≤ (s : ℝ) ^ 2 * k2 := by
        refine mul_le_mul_of_nonneg_right ?_ (by linarith)
        exact le_self_pow₀ (by linarith) (by norm_num)
      have h4 := hNs
      rw [hNR] at h4
      linarith
    have h5 : (s : ℝ) * s ≤ (s : ℝ) ^ 2 * k2 := by
      have h6 : (s : ℝ) * s = (s : ℝ) ^ 2 * 1 := by ring
      rw [h6]
      exact mul_le_mul_of_nonneg_left hk21 (sq_nonneg _)
    have e2 : 2 * (s : ℝ) ^ 2 * k2 = (s : ℝ) ^ 2 * k2 + (s : ℝ) ^ 2 * k2 := by ring
    rw [e2]; linarith
  have hBkR : (2 * (Bk : ℝ) + 2) ≤ a2 * k2 ^ 2 := by
    have h1 : (Bk : ℝ) ≤ (C9 + 1) / μ + 1 :=
      by rw [hBk]; exact (Nat.ceil_lt_add_one (div_nonneg (by linarith) hμ0.le)).le
    have h2 : (C9 + 1) / μ = (C9 + 1) * M * k2 ^ 2 := by
      rw [hμ, div_div_eq_mul_div, div_one, mul_assoc]
    have h3 : 1 ≤ k2 ^ 2 := one_le_pow₀ hk21
    have e1 : a2 * k2 ^ 2 = 2 * ((C9 + 1) * M * k2 ^ 2) + 4 * k2 ^ 2 := by rw [ha2]; ring
    rw [e1, ← h2]
    linarith
  have hTScard : ∀ h, h ≤ K → (Fintype.card (Idx s h → Option S → Option (Finset.Icc (-(Bk : ℤ)) Bk)) : ℝ)
      ≤ exp (2 * (s : ℝ) ^ 2 * ((p : ℝ) + 1) * (a2 / log 2 + 2) * k2 * log k2) := by
    intro h hh
    have e1 : Fintype.card (Idx s h → Option S → Option (Finset.Icc (-(Bk : ℤ)) Bk)) = (2 * Bk + 2) ^ ((p + 1) * Fintype.card (Idx s h)) := by
      have e2 : Fintype.card (Finset.Icc (-(Bk : ℤ)) Bk) = 2 * Bk + 1 := by
        rw [Fintype.card_coe, Int.card_Icc]
        omega
      have e3 : Fintype.card S = p := by rw [Fintype.card_coe, hp]
      rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_option, Fintype.card_option,
        e2, e3, ← pow_mul]
    rw [e1]
    push_cast
    have hb0 : (0 : ℝ) < a2 * k2 ^ 2 := mul_pos (by linarith) (pow_pos (by linarith) _)
    refine (pow_le_pow_left₀ (by positivity) hBkR _).trans ?_
    rw [← exp_log (pow_pos hb0 _), exp_le_exp, log_pow]
    have h1 : log (a2 * k2 ^ 2) ≤ (a2 / log 2 + 2) * log k2 := by
      rw [log_mul (by linarith) (pow_ne_zero _ (by linarith)), log_pow]
      have h2 : log a2 ≤ a2 / log 2 * log k2 := by
        refine (log_le_self (by linarith)).trans ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hlog2]
        exact mul_le_mul_of_nonneg_left hlogk (by linarith)
      have e5 : (a2 / log 2 + 2) * log k2 = a2 / log 2 * log k2 + 2 * log k2 := by ring
      rw [e5]
      push_cast
      linarith
    have h3 : (((p + 1) * Fintype.card (Idx s h) : ℕ) : ℝ)
        ≤ ((p : ℝ) + 1) * (2 * (s : ℝ) ^ 2 * k2) := by
      push_cast
      exact mul_le_mul_of_nonneg_left (hIdx h hh) (by linarith)
    have h4 : 0 ≤ log (a2 * k2 ^ 2) :=
      log_nonneg (one_le_mul_of_one_le_of_one_le (by linarith) (one_le_pow₀ hk21))
    refine (mul_le_mul h3 h1 h4 (mul_nonneg (by linarith)
      (mul_nonneg (by positivity) (by linarith)))).trans (le_of_eq ?_)
    ring
  set eD : ℝ := (s : ℝ) * (2 * (En : ℝ) + 1) with heD
  have heD0 : 0 ≤ eD := mul_nonneg (by linarith) (by positivity)
  have hPatcard : (Fintype.card Pat : ℝ) ≤ exp ((eD + 1) * k2) := by
    have e1 : Fintype.card Pat = ∑ h : Fin (K + 1), (s * (2 * En + 1)) ^ (h : ℕ) := by
      have e2 : Fintype.card (Finset.Icc (-(En : ℤ)) En) = 2 * En + 1 := by
        rw [Fintype.card_coe, Int.card_Icc]
        omega
      rw [Fintype.card_sigma]
      exact sum_congr rfl fun h _ => by
        rw [Fintype.card_fun, Fintype.card_prod, e2, Fintype.card_fin, Fintype.card_fin]
    have hbase : 1 ≤ s * (2 * En + 1) := Nat.mul_pos hs0 (by omega)
    have h1 : Fintype.card Pat ≤ (K + 1) * (s * (2 * En + 1)) ^ K := by
      rw [e1]
      refine (sum_le_sum fun h _ => Nat.pow_le_pow_right hbase
        (Nat.le_of_lt_succ h.2)).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
    have h2 : (Fintype.card Pat : ℝ) ≤ ((K : ℝ) + 1) * eD ^ K := by
      have : (Fintype.card Pat : ℝ) ≤ (((K + 1) * (s * (2 * En + 1)) ^ K : ℕ) : ℝ) := by
        exact_mod_cast h1
      refine this.trans (le_of_eq ?_)
      rw [heD]; push_cast; rfl
    have h3 : (K : ℝ) + 1 ≤ exp k2 := le_trans (by rw [hk2]; linarith) (le_exp_self k2)
    have h4 : eD ^ K ≤ exp (eD * k2) := by
      refine (pow_le_exp eD heD0 K).trans (exp_le_exp.2 ?_)
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by rw [hk2]; linarith) heD0
    refine h2.trans ((mul_le_mul h3 h4 (pow_nonneg heD0 _) (exp_pos _).le).trans ?_)
    rw [← exp_add, exp_le_exp]
    exact le_of_eq (by ring)
  set tD : ℝ := 2 * (s : ℝ) ^ 2 * ((p : ℝ) + 1) * (a2 / log 2 + 2) with htD
  have hDatacard : (Fintype.card Data : ℝ) ≤ exp ((eD + 1) * k2 + tD * k2 * log k2) := by
    have e1 : Fintype.card Data = ∑ pat : Pat, Fintype.card (Idx s (pat.1 : ℕ) → Option S → Option (Finset.Icc (-(Bk : ℤ)) Bk)) :=
      Fintype.card_sigma
    have h1 : (Fintype.card Data : ℝ) ≤ (Fintype.card Pat : ℝ) * exp (tD * k2 * log k2) := by
      rw [e1, Nat.cast_sum]
      refine (sum_le_sum fun pat _ => hTScard _ (Nat.le_of_lt_succ pat.1.2)).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]
    refine h1.trans ?_
    rw [exp_add]
    exact mul_le_mul_of_nonneg_right hPatcard (exp_pos _).le
  have hN1 : (N : ℝ) + 1 ≤ exp (((s : ℝ) + 1) * k2) := by
    refine le_trans ?_ (le_exp_self _)
    have e1 : ((s : ℝ) + 1) * k2 = s * k2 + k2 := by ring
    rw [e1]; linarith
  exact hDatacard

set_option maxHeartbeats 4000000 in
-- the thresholds of the heights
lemma thr_le (s p K N Bc B0 : ℕ) (δ0 ρ k2 cT : ℝ) (hsR : (2 : ℝ) ≤ s) (hδ0pos : 0 < δ0)
    (hρ : ρ = δ0 / ((K : ℝ) + 1)) (hk2 : k2 = (K : ℝ) + 2) (hN : N = s + K)
    (hB0 : B0 = Bc * (K + 2)) (hB02 : 2 ≤ B0)
    (hcT : cT = 200 + 5 * ((s : ℝ) + 1) + ((s : ℝ) + 1) * ((p : ℝ) + 3) * s
      + (4 * ((s : ℝ) + 1) ^ 2 + 16 * s) * s + 1 / δ0 + 1 + (Bc : ℝ) + 1)
    (n : ℕ) (hn : n ≤ N) :
    Thr N p ρ * log ((B0 ^ Gexp N ^ n : ℕ) : ℝ) ≤ exp (cT * k2 ^ 2) := by
  classical
  have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  have hk22 : 2 ≤ k2 := by rw [hk2]; linarith
  have hk21 : 1 ≤ k2 := by linarith
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hNR : (N : ℝ) = (s : ℝ) + K := by rw [hN]; push_cast; rfl
  have hNs : (N : ℝ) ≤ s * k2 := by
    have h1 : (K : ℝ) * 1 ≤ (K : ℝ) * s := mul_le_mul_of_nonneg_left (by linarith) hKR
    have e1 : (s : ℝ) * k2 = (K : ℝ) * s + 2 * s := by rw [hk2]; ring
    rw [hNR, e1]
    linarith
  have hN2 : (2 : ℝ) ≤ N := by rw [hNR]; linarith
  have hρ0 : 0 < ρ := by rw [hρ]; exact div_pos hδ0pos hK1
  set G : ℕ := Gexp N with hG
  have hG1 : 1 ≤ G := by
    rw [hG, Gexp]
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (by positivity) (pow_ne_zero _ (by norm_num)))
  set Bd : ℕ → ℕ := fun n => B0 ^ G ^ n with hBd
  change Thr N p ρ * log ((Bd n : ℕ) : ℝ) ≤ _
  have hlogBd : log (Bd n) = ((G ^ n : ℕ) : ℝ) * log B0 := by
    simp only [hBd]
    rw [Nat.cast_pow, log_pow]
  have hB0R : (1 : ℝ) ≤ B0 := by exact_mod_cast le_trans (by norm_num) hB02
  have hlogB00 : 0 ≤ log (B0 : ℝ) := log_nonneg hB0R
  have f1 : (200 : ℝ) ≤ exp (200 * k2 ^ 2) :=
    (le_mul_of_one_le_right (by norm_num) (one_le_pow₀ hk21)).trans (le_exp_self _)
  have hk2sq : k2 ≤ k2 ^ 2 := le_self_pow₀ hk21 (by norm_num)
  have hNk : (N : ℝ) + 1 ≤ ((s : ℝ) + 1) * k2 := by
    have e1 : ((s : ℝ) + 1) * k2 = s * k2 + k2 := by ring
    rw [e1]; linarith
  have f2 : ((N : ℝ) + 1) ^ 5 ≤ exp (5 * ((s : ℝ) + 1) * k2 ^ 2) := by
    refine (pow_le_exp _ (by positivity) _).trans (exp_le_exp.2 ?_)
    push_cast
    have h1 := hNk.trans (mul_le_mul_of_nonneg_left hk2sq (by linarith : (0 : ℝ) ≤ s + 1))
    have e1 : 5 * ((s : ℝ) + 1) * k2 ^ 2 = 5 * (((s : ℝ) + 1) * k2 ^ 2) := by ring
    rw [e1]; linarith
  have f3 : (((N : ℝ) + 1) * ((p : ℝ) + 3)) ^ N
      ≤ exp (((s : ℝ) + 1) * ((p : ℝ) + 3) * s * k2 ^ 2) := by
    refine (pow_le_exp _ (mul_nonneg (by positivity) (by linarith)) _).trans
      (exp_le_exp.2 ?_)
    have h1 : ((N : ℝ) + 1) * ((p : ℝ) + 3) ≤ (((s : ℝ) + 1) * k2) * ((p : ℝ) + 3) :=
      mul_le_mul_of_nonneg_right hNk (by linarith)
    refine (mul_le_mul hNs h1 (mul_nonneg (by positivity) (by linarith))
      (mul_nonneg (by linarith) (by linarith))).trans (le_of_eq ?_)
    ring
  have f4 : ((G ^ n : ℕ) : ℝ) ≤ exp ((4 * ((s : ℝ) + 1) ^ 2 + 16 * s) * s * k2 ^ 2) := by
    have h1 : ((G ^ n : ℕ) : ℝ) ≤ (G : ℝ) ^ N := by
      rw [Nat.cast_pow]
      exact pow_le_pow_right₀ (by exact_mod_cast hG1) hn
    have h2 : (G : ℝ) ≤ exp ((4 * ((s : ℝ) + 1) ^ 2 + 16 * s) * k2) := by
      have e1 : (G : ℝ) = (4 * ((N : ℝ) + 1) ^ 2) * 16 ^ N := by
        rw [hG, Gexp]; push_cast; rfl
      have h3 : 4 * ((N : ℝ) + 1) ^ 2 ≤ exp (4 * ((s : ℝ) + 1) ^ 2 * k2) := by
        have h4 : ((N : ℝ) + 1) ^ 2 ≤ (((s : ℝ) + 1) * k2) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hNk 2
        have h5 : 4 * ((N : ℝ) + 1) ^ 2 ≤ (4 * ((s : ℝ) + 1) ^ 2) * k2 ^ 2 := by
          refine (mul_le_mul_of_nonneg_left h4 (by norm_num)).trans (le_of_eq ?_)
          ring
        have h6 : k2 ^ 2 ≤ exp k2 * exp k2 := by
          rw [sq]
          exact mul_le_mul (le_exp_self _) (le_exp_self _) (by linarith) (exp_pos _).le
        have h7 : ∀ c : ℝ, 4 ≤ c → c * k2 ^ 2 ≤ exp (c * k2) := by
          intro c hc
          have h8 : c * k2 ^ 2 ≤ (c * k2 / 2) * (c * k2 / 2) := by
            have h9 : c * 4 ≤ c * c := mul_le_mul_of_nonneg_left hc (by linarith)
            have e2 : (c * k2 / 2) * (c * k2 / 2) = (c * c) * k2 ^ 2 / 4 := by ring
            have h10 := mul_le_mul_of_nonneg_right h9 (sq_nonneg k2)
            rw [e2]
            linarith
          have h11 : c * k2 / 2 ≤ exp (c * k2 / 2) := le_exp_self _
          have h12 : 0 ≤ c * k2 / 2 :=
            div_nonneg (mul_nonneg (by linarith) (by linarith)) (by norm_num)
          refine h8.trans ((mul_le_mul h11 h11 h12 (exp_pos _).le).trans (le_of_eq ?_))
          rw [← exp_add]; congr 1; ring
        refine h5.trans (h7 _ ?_)
        have : 1 ≤ ((s : ℝ) + 1) ^ 2 := one_le_pow₀ (by linarith)
        linarith
      have h13 : (16 : ℝ) ^ N ≤ exp (16 * s * k2) := by
        refine (pow_le_exp 16 (by norm_num) _).trans (exp_le_exp.2 ?_)
        have e3 : 16 * (s : ℝ) * k2 = 16 * (s * k2) := by ring
        rw [e3]
        linarith
      rw [e1]
      refine (mul_le_mul h3 h13 (pow_nonneg (by norm_num) _) (exp_pos _).le).trans
        (le_of_eq ?_)
      rw [← exp_add]; congr 1; ring
    refine h1.trans ((pow_le_pow_left₀ (Nat.cast_nonneg _) h2 N).trans ?_)
    rw [← exp_nat_mul, exp_le_exp]
    refine (mul_le_mul_of_nonneg_right hNs (mul_nonneg (by positivity)
      (by linarith))).trans (le_of_eq ?_)
    ring
  have f5 : 1 / ρ ≤ exp ((1 / δ0 + 1) * k2 ^ 2) := by
    have e1 : 1 / ρ = (1 / δ0) * ((K : ℝ) + 1) := by
      rw [hρ, one_div_div]; ring
    have h1 : 1 / δ0 ≤ exp (1 / δ0 * k2 ^ 2) :=
      (le_mul_of_one_le_right (div_nonneg zero_le_one hδ0pos.le)
        (one_le_pow₀ hk21)).trans (le_exp_self _)
    have h2 : (K : ℝ) + 1 ≤ exp (k2 ^ 2) :=
      le_trans (by rw [hk2] at hk2sq ⊢; linarith) (le_exp_self _)
    rw [e1]
    refine (mul_le_mul h1 h2 hK1.le (exp_pos _).le).trans (le_of_eq ?_)
    rw [← exp_add]; congr 1; ring
  have f6 : log (B0 : ℝ) ≤ exp (((Bc : ℝ) + 1) * k2 ^ 2) := by
    have h1 : log (B0 : ℝ) ≤ B0 := log_le_self (Nat.cast_nonneg _)
    have h2 : (B0 : ℝ) = (Bc : ℝ) * k2 := by rw [hB0, hk2]; push_cast; rfl
    have h3 : (Bc : ℝ) ≤ exp ((Bc : ℝ) * k2 ^ 2) :=
      (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hk21)).trans (le_exp_self _)
    have h4 : k2 ≤ exp (k2 ^ 2) := hk2sq.trans (le_exp_self _)
    refine (h1.trans_eq h2).trans ((mul_le_mul h3 h4 (by linarith) (exp_pos _).le).trans
      (le_of_eq ?_))
    rw [← exp_add]; congr 1; ring
  have e1 : Thr N p ρ * log (Bd n) = 200 * ((N : ℝ) + 1) ^ 5
      * (((N : ℝ) + 1) * ((p : ℝ) + 3)) ^ N * ((G ^ n : ℕ) : ℝ) * (1 / ρ) * log B0 := by
    rw [hlogBd, Thr]; ring
  rw [e1]
  have g1 := mul_le_mul f1 f2 (by positivity) (exp_pos _).le
  have g2 := mul_le_mul g1 f3 (pow_nonneg (mul_nonneg (by positivity) (by linarith)) _)
    (mul_pos (exp_pos _) (exp_pos _)).le
  have g3 := mul_le_mul g2 f4 (Nat.cast_nonneg _)
    (mul_pos (mul_pos (exp_pos _) (exp_pos _)) (exp_pos _)).le
  have g4 := mul_le_mul g3 f5 (div_nonneg zero_le_one hρ0.le)
    (mul_pos (mul_pos (mul_pos (exp_pos _) (exp_pos _)) (exp_pos _)) (exp_pos _)).le
  have g5 := mul_le_mul g4 f6 hlogB00 (mul_pos (mul_pos (mul_pos (mul_pos (exp_pos _)
    (exp_pos _)) (exp_pos _)) (exp_pos _)) (exp_pos _)).le
  refine g5.trans ?_
  rw [← exp_add, ← exp_add, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  refine le_of_eq ?_
  rw [hcT]; ring

end TwoPrimesFlag
