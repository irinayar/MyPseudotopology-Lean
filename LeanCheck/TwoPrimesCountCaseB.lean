import LeanCheck.TwoPrimesCountGeneric
import LeanCheck.TwoPrimesCountFlagB
import LeanCheck.TwoPrimesCountProdB

/-!
# TwoPrimes: the step of the descent, second case

`step_B`: there are several classes.
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

set_option maxHeartbeats 4000000 in
-- the case of several classes
lemma step_B {s h : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s) (L : ℕ) (hL : L ≠ 0)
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
    (hFH0 : ¬(Fd κ bs θ is i0).comp (sol Rel).subtype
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
  have hFH : ¬F.comp W.subtype ∈ H0 := hFH0
  have hnaz : ¬allzero := by
    intro h0
    apply hFH
    have e1 : F.comp W.subtype = (pthF bs θ is).comp W.subtype - (pthF bs θ i0).comp W.subtype := by
      rw [hFdef, Fd_zero bs θ is i0 h0]
      exact LinearMap.ext fun z => rfl
    rw [e1]
    exact H0.sub_mem (hθH _) (hθH _)
  have hFl : F = FlF bs θ is i0 := by rw [hFdef]; exact Fd_ne bs θ is i0 hnaz
  have hones : Fin.append (fun _ : Fin s => (1 : ℚ)) (fun _ : Fin h => (0 : ℚ)) ∈ W := by
    intro σ hσ
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, mul_one, mul_zero, sum_const_zero, add_zero]
    exact_mod_cast hrel hnaz σ hσ
  have hdN0 : d ≤ N := le_trans hdsh hshN
  obtain ⟨k, lev, ig, t0, hk2, hdk, hig, hindp0, hindi0⟩ :=
    flagB hs0 bs θ W tt hgli hgsp hones is i0 (by rw [← hFl]; exact hFH)
  rw [hrankd] at hdk
  have hblock : ∀ t : Fin k, (univ.filter fun j => lev j = t).Nonempty := fun t =>
    ⟨ig t, mem_filter.2 ⟨mem_univ _, hig t⟩⟩
  have hmin : ∀ (r : ℕ) (t : Fin k), ∃ j, lev j = t ∧
      expoF l _ (hblock t) r = ((l j).factorization r : ℝ) / log (l j) := by
    intro r t
    obtain ⟨j, hj, he'⟩ := exists_mem_eq_inf' (hblock t)
      fun j => ((l j).factorization r : ℝ) / log (l j)
    exact ⟨j, (mem_filter.1 hj).2, he'⟩
  choose ir hirlev hirmin using hmin
  have hqiF : ∀ a, qform bs θ (qiB tt ig t0 a)
      = Fin.append (fun a => pgF s h (tt a))
          (fun t => if t = t0 then pfF s h (ig t0) else FlF bs θ (ig t) (ig t0)) a := by
    intro a
    refine Fin.addCases (fun a => ?_) (fun t => ?_) a
    · simp only [qiB, Fin.append_left]
      rfl
    · simp only [qiB, Fin.append_right]
      split_ifs <;> rfl
  have hqpF : ∀ r a, qform bs θ (qpB tt ir r a)
      = Fin.append (fun a => pgF s h (tt a)) (fun t => pfF s h (ir r t)) a := by
    intro r a
    refine Fin.addCases (fun a => ?_) (fun t => ?_) a
    · simp only [qpB, Fin.append_left]
      rfl
    · simp only [qpB, Fin.append_right]
      rfl
  have hindi : LinearIndependent ℚ fun a => (qform bs θ (qiB tt ig t0 a)).comp (sol Rel).subtype := by
    simp only [hqiF]
    exact hindi0
  have hindp : ∀ r, LinearIndependent ℚ fun a =>
      (qform bs θ (qpB tt ir r a)).comp (sol Rel).subtype := by
    intro r
    simp only [hqpF]
    exact hindp0 (ir r) (hirlev r)
  have hd2 : 2 ≤ h' + k := by omega
  have hdN : h' + k ≤ s + K := by rw [← hdk]; exact hdN0
  refine generic_step l hl hs L hL P hP0 C2 lc hC20 hlcAll R T δ0 hR hT1 hT2 hTR hTb hδ0pos hδ1 K ρ μ C9 hρ hμ0 hμ hC9 hK bs θ E e he hθ i0 hIT B hBN hBLg hBL hBC hBP Rel hRel κ (h' + k) hd2 hdN (qiB tt ig t0) (qpB tt ir) hindi hindp
    (hrankd.trans hdk) ?_
  intro Y hY H ht _ _
  have hY' := hY0 Y hY
  set Kf : ℝ := (L : ℝ) ^ h' * ((L : ℝ) ^ k * C2 * (2 * P) ^ (k - 1)) with hKf
  have hKf0 : 0 ≤ Kf := mul_nonneg (pow_nonneg hLR.le _)
    (mul_nonneg (mul_nonneg (pow_nonneg hLR.le _) hC20.le) (pow_nonneg (by linarith) _))
  have hpr := prodB hl hL hP0 hC20 hlcAll H T hT1 hT2 hTR hTb hδ0pos hδ1 hρ0 hY' hk2 tt lev ig hig
    t0 ir hblock hirmin
  refine ⟨(Kf + 1) * exp (-(δ1 * Y)), mul_pos (by linarith) (exp_pos _), hpr, ?_⟩
  have hdN' : h' + k ≤ N := hdN
  have hlogKf : log (Kf + 1) ≤ 3 * (N : ℝ) * log B := by
    have hKfB : Kf ≤ (B : ℝ) ^ (2 * N) := by
      have h1 : Kf ≤ (B : ℝ) ^ h' * ((B : ℝ) ^ k * B * (B : ℝ) ^ (k - 1)) := by
        refine mul_le_mul (pow_le_pow_left₀ hLR.le hLB _) ?_
          (mul_nonneg (mul_nonneg (pow_nonneg hLR.le _) hC20.le)
            (pow_nonneg (by linarith) _)) (pow_nonneg hBR0.le _)
        refine mul_le_mul (mul_le_mul (pow_le_pow_left₀ hLR.le hLB _) hBC hC20.le
          (pow_nonneg hBR0.le _)) (pow_le_pow_left₀ (by linarith) (by linarith) _)
          (pow_nonneg (by linarith) _) (mul_nonneg (pow_nonneg hBR0.le _) hBR0.le)
      refine h1.trans ?_
      have e1 : (B : ℝ) ^ h' * ((B : ℝ) ^ k * B * (B : ℝ) ^ (k - 1))
          = (B : ℝ) ^ (h' + (k + 1 + (k - 1))) := by
        rw [pow_add, pow_add, pow_add, pow_one]
      rw [e1]
      exact pow_le_pow_right₀ (by linarith) (by omega)
    have h2 : Kf + 1 ≤ (B : ℝ) ^ (3 * N) := by
      have h3 : (1 : ℝ) ≤ (B : ℝ) ^ (2 * N) := one_le_pow₀ (by linarith)
      have h4 : (B : ℝ) ^ (2 * N) * 2 ≤ (B : ℝ) ^ (3 * N) := by
        have h5 : (2 : ℝ) ≤ (B : ℝ) ^ N :=
          le_trans (by linarith) (le_self_pow₀ (by linarith : (1 : ℝ) ≤ B) (by omega))
        have e2 : (B : ℝ) ^ (3 * N) = (B : ℝ) ^ (2 * N) * (B : ℝ) ^ N := by
          rw [← pow_add]; congr 1; omega
        rw [e2]
        exact mul_le_mul_of_nonneg_left h5 (pow_nonneg hBR0.le _)
      linarith
    have h6 := log_le_log (by linarith : 0 < Kf + 1) h2
    rw [log_pow] at h6
    push_cast at h6
    exact h6
  rw [log_mul (by linarith : Kf + 1 ≠ 0) (exp_pos _).ne', log_exp]
  change log (Kf + 1) + -(δ1 * Y) ≤ 3 * (N : ℝ) * log B - δ1 * Y
  linarith

end TwoPrimesFlag
