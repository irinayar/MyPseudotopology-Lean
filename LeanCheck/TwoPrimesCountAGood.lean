import LeanCheck.TwoPrimesCountFormsA

/-!
# TwoPrimes: the step of the descent, first case

The application of the hypothesis when the recorded sizes are admissible.
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

set_option maxHeartbeats 4000000 in
-- the application of the hypothesis
lemma step_A_good {s h : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s) (L : ℕ) (hL : L ≠ 0)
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
    (hg0 : goodA κ μ C9 ρ (primes l) tt m is i0) :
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
  have hg : (∀ t, |ainf t| ≤ C9 + 1) ∧ (∀ r ∈ S, ∀ t, |ap r t| ≤ C9 + 1) ∧
      ∑ t, ainf t + ∑ r ∈ S, ∑ t, ap r t ≤ -(ρ / 2) := hg0
  obtain ⟨hg1, hg2, hg3⟩ := hg
  have hkB : h' ≤ B ^ G0 := le_trans (by omega) hBG0
  have h2Bf : 2 ≤ B ^ G0 := le_trans (by omega) hBG0
  obtain ⟨m', A, ys, hA0, hAb, hys0, hyscard, hmain⟩ :=
    weighted S hS hIT h' hh2 Linf Lp hLinf_li (fun _ _ => hLp_li) (B ^ G0) hkB h2Bf hsmall
      (fun _ _ t j => hsmall1 t j) ainf ap C9 ρ hC90 hρ0 hρC hg1 hg2 hg3
  set row : Fin m' → Fin (s + h) → ℤ := fun i j =>
    ∑ t, if j = Fin.natAdd s (tt t) then A i t else 0 with hrow
  have hh'R : (h' : ℝ) ≤ N := by exact_mod_cast hh'N
  have hh'2R : (2 : ℝ) ≤ h' := by exact_mod_cast hh2
  set C11 : ℝ := 2 * (C9 + 1) * (S.card + 1) with hC11
  have hC11pos : 0 < C11 := mul_pos (by linarith) (by positivity)
  have hδle : dmin N p ρ C9 ≤ ρ / (4 * h' * C11) := by
    rw [dmin]
    refine div_le_div_of_nonneg_left hρ0.le (mul_pos (mul_pos (by norm_num) (by linarith))
      hC11pos) ?_
    simp only [hC11, ← hpdef]
    refine mul_le_mul_of_nonneg_right (by linarith) (mul_nonneg (by linarith) (by positivity))
  have hδ1' : ρ / (4 * h' * C11) ≤ 1 := by
    rw [div_le_one (mul_pos (mul_pos (by norm_num) (by linarith)) hC11pos)]
    have h1 : 2 * (C9 + 1) ≤ C11 := le_mul_of_one_le_right (by linarith) (by
      have := Nat.cast_nonneg (α := ℝ) S.card; linarith)
    have h2 : C11 ≤ 4 * h' * C11 := le_mul_of_one_le_left hC11pos.le (by linarith)
    linarith
  refine ⟨Rel ∪ univ.image row, ys, subset_union_left, ?_, ?_, hys0, ?_⟩
  · intro σ hσ j
    rcases mem_union.1 hσ with hσ | hσ
    · exact hRelG σ hσ j
    · obtain ⟨i, _, rfl⟩ := mem_image.1 hσ
      refine row_le _ hnatinj _ _ (Int.natCast_nonneg _) (fun t => (hAb i t).trans ?_) j
      have h1 : (B ^ G0) ^ 16 ^ h' ≤ B ^ Gexp N := by
        rw [← pow_mul, hGexp]
        exact Nat.pow_le_pow_right hB1
          (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) hh'N))
      exact_mod_cast h1
  · refine hyscard.trans ?_
    exact mmax_mono N p h' hh2 hh'N _ _ hdmin0 hδle hδ1'
  · intro Y hY hout H ht hv
    have hY' := hY0 Y hY
    obtain ⟨hevi, hevp, hnzi, hnzp⟩ := hvals Y H ht hv
    set z : Fin h' → ℤ := fun u => H.v (Fin.natAdd s (tt u)) with hz
    have hzero : ∀ i, ∑ t, (A i t : ℚ) * (z t : ℚ) = 0 := by
      refine hmain Y hY'.le ?_ ?_ z ?_ ?_
      · rw [hlogBf, div_le_iff₀ (div_pos hρ0 (mul_pos (mul_pos (by norm_num) (by linarith))
          hC11pos))]
        have e1 : C11 * Y * (ρ / (4 * h' * C11)) = ρ * Y / (4 * h') := by
          have h0 : (h' : ℝ) ≠ 0 := by linarith
          field_simp
        rw [e1, le_div_iff₀ (by linarith : (0 : ℝ) < 4 * h')]
        have h1 : ((4 * h' ^ 2 * (h' * (S.card + 3)) ^ h' : ℕ) : ℝ)
            ≤ 4 * ((N : ℝ) + 1) ^ 2 * X ^ N := by
          push_cast
          try rw [← hpdef]
          have h2 : (h' : ℝ) ^ 2 ≤ ((N : ℝ) + 1) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) (by linarith) 2
          have h3 : ((h' : ℝ) * ((p : ℝ) + 3)) ^ h' ≤ X ^ N := by
            refine (pow_le_pow_left₀ (mul_nonneg (Nat.cast_nonneg _) (by linarith))
              (mul_le_mul_of_nonneg_right (show (h' : ℝ) ≤ (N : ℝ) + 1 by linarith)
                (show (0 : ℝ) ≤ (p : ℝ) + 3 by linarith)) h').trans ?_
            exact pow_le_pow_right₀ hX1 hh'N
          exact mul_le_mul (mul_le_mul_of_nonneg_left h2 (by norm_num)) h3
            (pow_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) _) (by positivity)
        have hG0R : (G0 : ℝ) = 4 * ((N : ℝ) + 1) ^ 2 := by
          simp only [hG0]; push_cast; ring
        have h4 : ((4 * h' ^ 2 * (h' * (S.card + 3)) ^ h' : ℕ) : ℝ) * ((G0 : ℝ) * log B)
              * (4 * h')
            ≤ (4 * ((N : ℝ) + 1) ^ 2 * X ^ N) * ((4 * ((N : ℝ) + 1) ^ 2) * log B)
              * (4 * ((N : ℝ) + 1)) := by
          rw [hG0R]
          refine mul_le_mul (mul_le_mul_of_nonneg_right h1
            (mul_nonneg (by positivity) (by linarith))) (by linarith) (by positivity) ?_
          exact mul_nonneg (mul_nonneg (by positivity) (pow_nonneg (by linarith) _))
            (mul_nonneg (by positivity) (by linarith))
        refine h4.trans (le_trans ?_ (hthr Y hY))
        have e2 : (4 * ((N : ℝ) + 1) ^ 2 * X ^ N) * ((4 * ((N : ℝ) + 1) ^ 2) * log B)
              * (4 * ((N : ℝ) + 1))
            = 64 * ((N : ℝ) + 1) ^ 5 * X ^ N * log B := by ring
        rw [e2]
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (by norm_num) (by positivity))
          (pow_nonneg (by linarith) _)) (by linarith)
      · intro y hy hcon
        refine hout y hy ⟨hcon.1, lt_of_lt_of_le hcon.2
          (mul_le_mul_of_nonneg_right ?_ (hys0 y hy))⟩
        rw [Omg]
        refine div_le_div₀ (log_nonneg ?_) (log_le_log ?_ ?_) hdmin0 hδle
        · have h1 : (1 : ℝ) ≤ (N : ℝ) * ((p : ℝ) + 2) :=
            one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
          linarith
        · exact mul_pos (by norm_num) (mul_pos (by linarith) (by linarith))
        · exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh'R (by linarith))
            (by norm_num)
      · intro t
        rw [hevi t]
        obtain ⟨k, hk, hup, _, _⟩ := type_some ht (qi t) none (fun r hr => by simp at hr) hS
          (hnzi t)
        simp only [hainf, kv, hk, Option.getD_some]
        exact hup
      · intro r hr t
        rw [hevp r t]
        obtain ⟨k, hk, hup, _, _⟩ := type_some ht (qp r t) (some r)
          (fun r' hr' => by cases hr'; exact hr) hS (hnzp r t)
        simp only [hap, kv, hk, Option.getD_some]
        exact hup
    constructor
    · intro σ hσ
      rcases mem_union.1 hσ with hσ | hσ
      · exact hv σ hσ
      · obtain ⟨i, _, rfl⟩ := mem_image.1 hσ
        simp only [hrow]
        rw [sum_row]
        exact hzero i
    · obtain ⟨i, t0, hit⟩ := hA0
      obtain ⟨w, hw⟩ := surj_of_indep (gW ∘ tt) hgli (Pi.single t0 1)
      refine sol_lt Rel _ w.1 w.2 (row i) (mem_image_of_mem _ (mem_univ i)) ?_
      simp only [hrow]
      rw [sum_row]
      have h1 : ∀ t, w.1 (Fin.natAdd s (tt t)) = (Pi.single t0 (1 : ℚ) : Fin h' → ℚ) t := hw
      rw [sum_eq_single t0]
      · rw [h1, Pi.single_eq_same, mul_one]
        exact_mod_cast hit
      · intro t _ ht'
        rw [h1, Pi.single_eq_of_ne ht', mul_zero]
      · intro h; exact absurd (mem_univ t0) h

end TwoPrimesFlag
