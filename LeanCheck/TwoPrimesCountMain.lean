import LeanCheck.TwoPrimesCountOnes
import LeanCheck.TwoPrimesCountCaseA
import LeanCheck.TwoPrimesCountCaseB

/-!
# TwoPrimes: the step of the descent

`step`: one step of the descent, in all cases.
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

set_option maxHeartbeats 4000000 in
-- one step of the descent
lemma step {s h : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s) (L : ℕ) (hL : L ≠ 0)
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
    (κ : Idx s h → Option ℕ → Option ℤ) :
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
  -- the difference which does not vanish
  by_cases hκne : ∃ i, κ (Sum.inr (i, i0)) none ≠ none
  swap
  · refine vac fun Y _ H ht _ => ?_
    obtain ⟨i, hi⟩ := H.hne
    refine hi (type_zero ht (Sum.inr (i, i0)) ?_)
    by_contra h0
    exact hκne ⟨i, h0⟩
  obtain ⟨is, his⟩ := hκne
  by_cases hrel : (¬∀ i : Fin s, κ (Sum.inl (Sum.inl i)) none = none) →
      ∀ σ ∈ Rel, ∑ i, σ (Fin.castAdd h i) = 0
  swap
  · exact step_ones l hl hs L hL P hP0 C2 lc hC20 hlcAll R T δ0 hR hT1 hT2 hTR hTb hδ0pos hδ1 K ρ μ C9 hρ hμ0 hμ hC9 hK bs θ E e he hθ i0 hIT B hBN hBLg hBL hBC hBP Rel hRel κ hrel
  by_cases hFH : (Fd κ bs θ is i0).comp (sol Rel).subtype
        ∈ Submodule.span ℚ (Set.range fun t => (pgF s h t).comp (sol Rel).subtype)
  · exact step_A l hl hs L hL P hP0 C2 lc hC20 hlcAll R T δ0 hR hT1 hT2 hTR hTb hδ0pos hδ1 K ρ μ C9 hρ hμ0 hμ hC9 hK bs θ E e he hθ i0 hIT B hBN hBLg hBL hBC hBP Rel hRel κ is his hrel hFH
  · exact step_B l hl hs L hL P hP0 C2 lc hC20 hlcAll R T δ0 hR hT1 hT2 hTR hTb hδ0pos hδ1 K ρ μ C9 hρ hμ0 hμ hC9 hK bs θ E e he hθ i0 hIT B hBN hBLg hBL hBC hBP Rel hRel κ is his hrel hFH

end TwoPrimesFlag
