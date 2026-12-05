import LeanCheck.TwoPrimesCountBase

/-!
# TwoPrimes: the step of the descent, second case

The application of the hypothesis.
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

set_option maxHeartbeats 4000000 in
-- the application of the hypothesis
lemma generic_good {s h : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s) (L : ℕ) (hL : L ≠ 0)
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
    (d : ℕ) (hd2 : 2 ≤ d) (hdN : d ≤ s + K) (qi : Fin d → Idx s h) (qp : ℕ → Fin d → Idx s h)
    (hindi : LinearIndependent ℚ fun a => (qform bs θ (qi a)).comp (sol Rel).subtype)
    (hindp : ∀ r, LinearIndependent ℚ fun a => (qform bs θ (qp r a)).comp (sol Rel).subtype)
    (hrank : Module.finrank ℚ (sol Rel) = d)
    (hg0 : (∀ a, |kv κ μ (qi a) none| ≤ C9 + 1) ∧
      (∀ r ∈ primes l, ∀ a, |kv κ μ (qp r a) (some r)| ≤ C9 + 1) ∧
      ∑ a, kv κ μ (qi a) none + ∑ r ∈ primes l, ∑ a, kv κ μ (qp r a) (some r)
        ≤ -((R - T) / 4 / 2 / 2))
    (hnzi0 : ∀ (Y : ℝ) (H : Point l L P C2 lc R δ0 ρ bs θ i0 Y), HasType (primes l) bs θ μ C9 Y κ H.v →
      ∀ a, qform bs θ (qi a) (fun j => (H.v j : ℚ)) ≠ 0)
    (hnzp0 : ∀ (Y : ℝ) (H : Point l L P C2 lc R δ0 ρ bs θ i0 Y), HasType (primes l) bs θ μ C9 Y κ H.v →
      ∀ r a, qform bs θ (qp r a) (fun j => (H.v j : ℚ)) ≠ 0) :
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
  obtain ⟨d0, free, δ, b, hfinj, hδ0, hbZW', hbqW', hbqfree', hlin', hrankd0, hdsh, hbsize, hbound,
    hδsize⟩ := frame (h := h) l hl E N B hB1 hshN (le_trans (by omega) hBN) hLgB
      (le_trans (Nat.mul_le_mul_right _ (by omega)) hBLg) Rel hRel
  have hd0 : d0 = d := hrankd0.symm.trans hrank
  subst hd0
  set W := sol Rel with hW
  set bZ : Fin d0 → Fin (s + h) → ℚ := fun f j => (b f j : ℚ) with hbZ
  set bq : Fin d0 → Fin (s + h) → ℚ := fun f j => (b f j : ℚ) / (δ : ℚ) with hbq
  have hδQ : (δ : ℚ) ≠ 0 := by exact_mod_cast hδ0
  have hbZW : ∀ f, bZ f ∈ W := hbZW'
  have hbqW : ∀ f, bq f ∈ W := hbqW'
  have hbqfree : ∀ f f', bq f (free f') = if f = f' then 1 else 0 := hbqfree'
  have hlin : ∀ (φ : (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ), ∀ w ∈ W, φ w = ∑ f, w (free f) * φ (bq f) := hlin'
  have hbqZ : ∀ f, bq f = (δ : ℚ)⁻¹ • bZ f := by
    intro f
    funext j
    simp only [hbq, hbZ, Pi.smul_apply, smul_eq_mul, div_eq_inv_mul]
  set Linf : Fin d0 → Fin d0 → ℚ := fun a f => qform bs θ (qi a) (bq f) with hLinf
  set Lp : ℕ → Fin d0 → Fin d0 → ℚ := fun r a f => qform bs θ (qp r a) (bq f) with hLp
  have hcoordli : ∀ φ : Fin d0 → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ,
      (LinearIndependent ℚ fun a => (φ a).comp W.subtype) →
      LinearIndependent ℚ fun (a : Fin d0) (f : Fin d0) => φ a (bq f) := by
    intro φ hφ
    rw [Fintype.linearIndependent_iff]
    intro y hy
    refine Fintype.linearIndependent_iff.1 hφ y (LinearMap.ext fun w => ?_)
    rw [LinearMap.sum_apply, LinearMap.zero_apply]
    have h1 : ∀ a, (y a • (φ a).comp W.subtype) w = ∑ f, w.1 (free f) * (y a * φ a (bq f)) := by
      intro a
      rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.comp_apply, Submodule.coe_subtype,
        hlin _ w.1 w.2, mul_sum]
      exact sum_congr rfl fun f _ => by ring
    rw [sum_congr rfl fun a _ => h1 a, sum_comm]
    refine sum_eq_zero fun f _ => ?_
    have h2 : ∑ a, y a * φ a (bq f) = 0 := by
      have := congrFun hy f
      simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using this
    rw [← mul_sum, h2, mul_zero]
  have hcsmall : ∀ (q : Idx s h) (f : Fin d0), Small (B ^ G0) (qform bs θ q (bq f)) := by
    intro q f
    have hLgQ : (Lg l : ℚ) ≠ 0 := by exact_mod_cast hLg0.ne'
    have h2N : 2 * N + 1 ≤ G0 := by
      have e1 : 4 * (N + 1) ^ 2 = 4 * (N * N) + 8 * N + 4 := by ring
      omega
    refine ⟨∑ j, qc l bs e q j * b f j, (Lg l : ℤ) * δ,
      mul_ne_zero (by exact_mod_cast hLg0.ne') hδ0,
      hδsize.trans (by exact_mod_cast Nat.pow_le_pow_right hB1 h2N),
      (hbound _ (qc_le bs e E he q) f).trans
        (by exact_mod_cast Nat.pow_le_pow_right hB1 h2N), ?_⟩
    have h1 : ((∑ j, qc l bs e q j * b f j : ℤ) : ℚ) = (Lg l : ℚ) * qform bs θ q (bZ f) := by
      rw [← qc_spec hl bs e θ hθ q]
      simp only [hbZ, Int.cast_sum, Int.cast_mul]
    rw [h1, hbqZ, map_smul, smul_eq_mul]
    push_cast
    field_simp
  have hLinf_li : LinearIndependent ℚ Linf := hcoordli (fun a => qform bs θ (qi a)) hindi
  have hLp_li : ∀ r ∈ S, LinearIndependent ℚ (Lp r) := fun r _ =>
    hcoordli (fun a => qform bs θ (qp r a)) (hindp r)
  have hsmall : ∀ a f, Small (B ^ G0) (Linf a f) := fun a f => hcsmall _ _
  have hsmallp : ∀ r ∈ S, ∀ a f, Small (B ^ G0) (Lp r a f) := fun r _ a f => hcsmall _ _
  set ainf : Fin d0 → ℝ := fun a => kv κ μ (qi a) none with hainf
  set ap : ℕ → Fin d0 → ℝ := fun r a => kv κ μ (qp r a) (some r) with hap
  have hg : (∀ t, |ainf t| ≤ C9 + 1) ∧ (∀ r ∈ S, ∀ t, |ap r t| ≤ C9 + 1) ∧
      ∑ t, ainf t + ∑ r ∈ S, ∑ t, ap r t ≤ -(δ1 / 2 / 2) := hg0
  have hnzi := hnzi0
  have hnzp := hnzp0
  obtain ⟨hg1, hg2, hg3⟩ := hg
  have hkB : d0 ≤ B ^ G0 := le_trans (by omega) hBG0
  have h2Bf : 2 ≤ B ^ G0 := le_trans (by omega) hBG0
  have hεC : δ1 / 2 ≤ 2 * (C9 + 1) := by linarith
  obtain ⟨m', A, ys, hA0, hAb, hys0, hyscard, hmain⟩ :=
    weighted S hS hIT d0 hd2 Linf Lp hLinf_li hLp_li (B ^ G0) hkB h2Bf hsmall hsmallp
      ainf ap C9 (δ1 / 2) hC90 (half_pos hδ10) hεC hg1 hg2 hg3
  set row : Fin m' → Fin (s + h) → ℤ := fun i j =>
    ∑ f, if j = free f then A i f else 0 with hrow
  have hdR : (d0 : ℝ) ≤ N := by exact_mod_cast hdN
  have hd2R : (2 : ℝ) ≤ d0 := by exact_mod_cast hd2
  set C11 : ℝ := 2 * (C9 + 1) * (S.card + 1) with hC11
  have hC11pos : 0 < C11 := by
    have h0 : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
    exact mul_pos (show (0 : ℝ) < 2 * (C9 + 1) by linarith)
      (show (0 : ℝ) < (S.card : ℝ) + 1 by linarith)
  have hρd0 : ρ * d0 ≤ δ1 * N := mul_le_mul hρδ1 hdR (Nat.cast_nonneg _) hδ10.le
  have hδle : dmin N p ρ C9 ≤ δ1 / 2 / (4 * d0 * C11) := by
    rw [dmin]
    have e1 : 2 * (C9 + 1) * ((p : ℝ) + 1) = C11 := rfl
    rw [e1, div_le_div_iff₀ (mul_pos (mul_pos (by norm_num) (by linarith)) hC11pos)
      (mul_pos (mul_pos (by norm_num) (by linarith)) hC11pos)]
    have h1 := mul_le_mul_of_nonneg_right hρd0 (show (0 : ℝ) ≤ 4 * C11 by linarith)
    have e2 : ρ * (4 * d0 * C11) = ρ * d0 * (4 * C11) := by ring
    have e3 : δ1 / 2 * (8 * N * C11) = δ1 * N * (4 * C11) := by ring
    linarith
  have hδ1' : δ1 / 2 / (4 * d0 * C11) ≤ 1 := by
    rw [div_le_one (mul_pos (mul_pos (by norm_num) (by linarith)) hC11pos)]
    have h1 : 2 * (C9 + 1) ≤ C11 := le_mul_of_one_le_right (by linarith) (by
      have := Nat.cast_nonneg (α := ℝ) S.card; linarith)
    have h2 : C11 ≤ 4 * d0 * C11 := le_mul_of_one_le_left hC11pos.le (by linarith)
    linarith
  refine ⟨Rel ∪ univ.image row, ys, subset_union_left, ?_, ?_, hys0, ?_⟩
  · intro σ hσ j
    rcases mem_union.1 hσ with hσ | hσ
    · exact hRelG σ hσ j
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hσ
      refine row_le _ hfinj _ _ (Int.natCast_nonneg _) (fun f => (hAb i f).trans ?_) j
      have h1 : (B ^ G0) ^ 16 ^ d0 ≤ B ^ Gexp N := by
        rw [← pow_mul, hGexp]
        exact Nat.pow_le_pow_right hB1
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hdN))
      exact_mod_cast h1
  · exact hyscard.trans (mmax_mono N p d0 hd2 hdN _ _ hdmin0 hδle hδ1')
  · intro Y hY hout H ht hv
    have hY' := hY0 Y hY
    set z : Fin d0 → ℤ := fun f => H.v (free f) with hz
    have hev : ∀ φ : (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ,
        ev (fun f => φ (bq f)) z = φ (fun j => (H.v j : ℚ)) := by
      intro φ
      rw [hlin φ _ hv]
      unfold ev
      exact sum_congr rfl fun f _ => mul_comm _ _
    have hzero : ∀ i, ∑ f, (A i f : ℚ) * (z f : ℚ) = 0 := by
      refine hmain Y hY'.le ?_ ?_ z ?_ ?_
      · rw [hlogBf, div_le_iff₀ (div_pos (half_pos hδ10)
          (mul_pos (mul_pos (by norm_num) (by linarith)) hC11pos))]
        have e1 : C11 * Y * (δ1 / 2 / (4 * d0 * C11)) = δ1 / 2 * Y / (4 * d0) := by
          have h0 : (d0 : ℝ) ≠ 0 := by linarith
          field_simp
        rw [e1, le_div_iff₀ (by linarith : (0 : ℝ) < 4 * d0)]
        have h1 : ((4 * d0 ^ 2 * (d0 * (S.card + 3)) ^ d0 : ℕ) : ℝ)
            ≤ 4 * ((N : ℝ) + 1) ^ 2 * X ^ N := by
          push_cast
          try rw [← hpdef]
          have h2 : (d0 : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
          have h3 : ((d0 : ℝ) * ((p : ℝ) + 3)) ^ d0 ≤ X ^ N := by
            refine (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
              (mul_le_mul_of_nonneg_right (show (d0 : ℝ) ≤ (N : ℝ) + 1 by linarith)
                (show (0 : ℝ) ≤ (p : ℝ) + 3 by linarith)) d0).trans ?_
            exact pow_le_pow_right₀ hX1 hdN
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3
            (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) _) (by positivity)
        have hG0R : (G0 : ℝ) = 4 * ((N : ℝ) + 1) ^ 2 := by
          simp only [hG0]; push_cast; ring
        have h4 : ((4 * d0 ^ 2 * (d0 * (S.card + 3)) ^ d0 : ℕ) : ℝ) * ((G0 : ℝ) * log B) * (4 * d0)
            ≤ (4 * ((N : ℝ) + 1) ^ 2 * X ^ N) * ((4 * ((N : ℝ) + 1) ^ 2) * log B)
              * (4 * ((N : ℝ) + 1)) := by
          rw [hG0R]
          refine mul_le_mul (mul_le_mul_of_nonneg_right h1
            (mul_nonneg (by positivity) (by linarith))) (by linarith) (by positivity) ?_
          exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
            (mul_nonneg (by positivity) (by linarith))
        have h5 : (4 * ((N : ℝ) + 1) ^ 2 * X ^ N) * ((4 * ((N : ℝ) + 1) ^ 2) * log B)
              * (4 * ((N : ℝ) + 1)) ≤ ρ * Y / 2 := by
          have e2 : (4 * ((N : ℝ) + 1) ^ 2 * X ^ N) * ((4 * ((N : ℝ) + 1) ^ 2) * log B)
                * (4 * ((N : ℝ) + 1))
              = 64 * (((N : ℝ) + 1) ^ 5 * X ^ N * log B) := by ring
          have h6 := hthr Y hY
          have e3 : 200 * ((N : ℝ) + 1) ^ 5 * X ^ N * log B
              = 200 * (((N : ℝ) + 1) ^ 5 * X ^ N * log B) := by ring
          have h7 : 0 ≤ ((N : ℝ) + 1) ^ 5 * X ^ N * log B :=
            mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _)) (by linarith)
          rw [e2]
          rw [e3] at h6
          linarith
        have h8 : ρ * Y / 2 ≤ δ1 / 2 * Y := by
          have := mul_le_mul_of_nonneg_right hρδ1 hY'.le
          linarith
        exact (h4.trans h5).trans h8
      · intro y hy hcon
        refine hout y hy ⟨hcon.1, lt_of_lt_of_le hcon.2
          (mul_le_mul_of_nonneg_right ?_ (hys0 y hy))⟩
        rw [Omg]
        refine div_le_div₀ (log_nonneg ?_) (log_le_log ?_ ?_) hdmin0 hδle
        · have h1 : (1 : ℝ) ≤ (N : ℝ) * ((p : ℝ) + 2) :=
            one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
          linarith
        · exact mul_pos (by norm_num) (mul_pos (by linarith) (by linarith))
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hdR (by linarith))
            (by norm_num)
      · intro a
        have h1 : ev (Linf a) z = qform bs θ (qi a) (fun j => (H.v j : ℚ)) := hev _
        rw [h1]
        obtain ⟨k1, hk1', hup, _, _⟩ := type_some ht (qi a) none
          (fun r hr => by simp at hr) hS (hnzi Y H ht _)
        simp only [hainf, kv, hk1', Option.getD_some]
        exact hup
      · intro r hr a
        have h1 : ev (Lp r a) z = qform bs θ (qp r a) (fun j => (H.v j : ℚ)) := hev _
        rw [h1]
        obtain ⟨k1, hk1', hup, _, _⟩ := type_some ht (qp r a) (some r)
          (fun r' hr' => by cases hr'; exact hr) hS (hnzp Y H ht _ _)
        simp only [hap, kv, hk1', Option.getD_some]
        exact hup
    constructor
    · intro σ hσ
      rcases mem_union.1 hσ with hσ | hσ
      · exact hv σ hσ
      · obtain ⟨i, _, rfl⟩ := mem_image.1 hσ
        simp only [hrow]
        rw [sum_row]
        exact hzero i
    · obtain ⟨i, f0, hif⟩ := hA0
      refine sol_lt Rel _ (bq f0) (hbqW f0) (row i) (mem_image_of_mem _ (mem_univ i)) ?_
      simp only [hrow]
      rw [sum_row, sum_eq_single f0]
      · rw [hbqfree, if_pos rfl, mul_one]
        exact_mod_cast hif
      · intro f _ hf
        rw [hbqfree, if_neg (Ne.symm hf), mul_zero]
      · intro h; exact absurd (mem_univ f0) h

end TwoPrimesFlag
