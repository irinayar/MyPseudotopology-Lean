import LeanCheck.TwoPrimesCountSizes
import LeanCheck.TwoPrimesCountGlue

/-!
# TwoPrimes: the data, and the number of all the intervals
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

/-- The finite data which determine a descent: the pattern of the marks and the type. -/
abbrev TData {s : ℕ} (l : Fin s → ℕ) (K En Bk : ℕ) : Type :=
  Σ pat : (Σ h : Fin (K + 1), (Fin (h : ℕ) → Fin s × (Finset.Icc (-(En : ℤ)) En))),
    (Idx s (pat.1 : ℕ) → Option (primes l) → Option (Finset.Icc (-(Bk : ℤ)) Bk))

set_option maxHeartbeats 4000000 in
-- the union over all data and all depths
lemma count_K {s : ℕ} [DecidableEq ℝ] (l : Fin s → ℕ) (K N p En Bk : ℕ)
    (δ0 C9 M μ ρ k2 a1 cΩ cm a2 cD Cf : ℝ) (hs0 : 0 < s) (hsR : (2 : ℝ) ≤ s)
    (hp : p = (primes l).card) (hδ0pos : 0 < δ0) (hδC : δ0 ≤ C9) (hC90 : 0 ≤ C9) (hM1 : 1 ≤ M)
    (hμ : μ = 1 / (M * k2 ^ 2)) (hμ0 : 0 < μ) (hρ : ρ = δ0 / ((K : ℝ) + 1))
    (hk2 : k2 = (K : ℝ) + 2) (hN : N = s + K)
    (ha1 : a1 = 16 * s * (C9 + 1) * ((p : ℝ) + 1) / δ0) (hcΩ : cΩ = 3 * s * ((p : ℝ) + 2) * a1)
    (hcm : cm = 100000 + (s : ℝ) * 4 + 10 * s + 2 * a1 + cΩ + 20)
    (ha2 : a2 = 2 * (C9 + 1) * M + 4) (hBk : Bk = ⌈(C9 + 1) / μ⌉₊)
    (hcD : cD = (s : ℝ) * (2 * (En : ℝ) + 1)
      + 2 * (s : ℝ) ^ 2 * ((p : ℝ) + 1) * (a2 / log 2 + 2) + 1)
    (hCf : (cD + cm + s + 2) / log 2 + cD ≤ Cf)
    (zs : TData l K En Bk → ℕ → Finset ℝ)
    (hc : ∀ d n, ((zs d n).card : ℝ) ≤ mmax N p (dmin N p ρ C9)) :
    ((univ.biUnion fun d : TData l K En Bk => (range (N + 1)).biUnion fun n => zs d n).card : ℝ)
      ≤ exp (Cf * k2 * log k2) := by
  have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hk22 : 2 ≤ k2 := by rw [hk2]; linarith
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have ha10 : 0 ≤ a1 := by
    rw [ha1]
    exact div_nonneg (mul_nonneg (mul_nonneg (by linarith) (by linarith)) (by linarith)) hδ0pos.le
  have hcΩ0 : 0 ≤ cΩ := by
    rw [hcΩ]; exact mul_nonneg (mul_nonneg (by linarith) (by linarith)) ha10
  have hcm0 : 0 ≤ cm := by rw [hcm]; linarith
  have ha24 : 4 ≤ a2 := by
    have : 0 ≤ 2 * (C9 + 1) * M := mul_nonneg (by linarith) (by linarith)
    rw [ha2]; linarith
  obtain ⟨hmm0, hmm⟩ := mmax_le s p K N δ0 C9 ρ k2 a1 cΩ cm hsR hδ0pos hδC hC90 hρ hk2 hN ha1
    hcΩ hcm
  obtain ⟨eD, heD⟩ : ∃ x : ℝ, x = (s : ℝ) * (2 * (En : ℝ) + 1) := ⟨_, rfl⟩
  obtain ⟨tD, htD⟩ : ∃ x : ℝ, x = 2 * (s : ℝ) ^ 2 * ((p : ℝ) + 1) * (a2 / log 2 + 2) := ⟨_, rfl⟩
  have heD0 : 0 ≤ eD := by
    rw [heD]; exact mul_nonneg (by linarith) (by positivity)
  have hD : (Fintype.card (TData l K En Bk) : ℝ)
      ≤ exp ((eD + 1) * k2 + tD * k2 * log k2) := by
    rw [heD, htD]
    exact card_data_le l K N p En Bk C9 M μ k2 a2 hs0 hsR hp hC90 hM1 hμ hμ0 hk2 hN ha2 hBk
  have hN1 : (N : ℝ) + 1 ≤ exp (((s : ℝ) + 1) * k2) := by
    refine le_trans ?_ (le_exp_self _)
    have e1 : ((s : ℝ) + 1) * k2 = s * k2 + k2 := by ring
    have h1 : (K : ℝ) * 1 ≤ (K : ℝ) * s := mul_le_mul_of_nonneg_left (by linarith) hKR
    have e2 : (s : ℝ) * k2 = (K : ℝ) * s + 2 * s := by rw [hk2]; ring
    have e3 : (N : ℝ) = (s : ℝ) + K := by rw [hN]; push_cast; rfl
    rw [e1, e2, e3]; linarith
  have htD0 : 0 ≤ tD := by
    rw [htD]
    exact mul_nonneg (mul_nonneg (by positivity) (by linarith))
      (add_nonneg (div_nonneg (by linarith) hlog2.le) (by norm_num))
  have htDcD : eD + tD + 1 = cD := by rw [hcD, heD, htD]
  have h2 : (eD + 1 + ((s : ℝ) + 1) + cm) / log 2 + tD ≤ Cf := by
    have h3 : (eD + 1 + ((s : ℝ) + 1) + cm) / log 2 ≤ (cD + cm + s + 2) / log 2 :=
      div_le_div_of_nonneg_right (by linarith) hlog2.le
    have h4 : tD ≤ cD := by linarith
    linarith
  exact count_total zs N (mmax N p (dmin N p ρ C9)) eD tD cm k2 (s : ℝ) Cf hmm0 hmm hc hD hN1
    heD0 htD0 (Nat.cast_nonneg _) hcm0 hk22 h2

end TwoPrimesFlag
