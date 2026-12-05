import LeanCheck.TwoPrimesCountSizes

/-!
# TwoPrimes: the descent, the union of the intervals, and the sizes at the start
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

/-- A chain of subspaces which contain a vector and decrease cannot be longer than the dimension. -/
lemma descent_contra {M : ℕ} (seq : ℕ → Finset (Fin M → ℤ)) (N : ℕ) (hMN : M ≤ N)
    (h0 : seq 0 = ∅) (vq : Fin M → ℚ)
    (hstep : ∀ n, n ≤ N → vq ∈ sol (seq n) →
      vq ∈ sol (seq (n + 1)) ∧
        Module.finrank ℚ (sol (seq (n + 1))) < Module.finrank ℚ (sol (seq n))) : False := by
  have h : ∀ n, n ≤ N + 1 → vq ∈ sol (seq n) ∧ Module.finrank ℚ (sol (seq n)) + n ≤ M := by
    intro n
    induction n with
    | zero =>
      intro _
      constructor
      · rw [h0]
        exact fun σ hσ => absurd hσ (notMem_empty σ)
      · have h1 := Submodule.finrank_le (sol (seq 0))
        rw [Module.finrank_fin_fun] at h1
        omega
    | succ n ih =>
      intro hn
      obtain ⟨hv, hr⟩ := ih (by omega)
      obtain ⟨hv', hlt⟩ := hstep n (by omega) hv
      exact ⟨hv', by omega⟩
  have := (h (N + 1) le_rfl).2
  omega

/-- The number of all the intervals. -/
lemma count_total {D : Type*} [Fintype D] [DecidableEq ℝ] (ys : D → ℕ → Finset ℝ) (N : ℕ)
    (m eD tD cm k2 sR Cf : ℝ) (hm0 : 0 ≤ m) (hm : m ≤ exp (cm * k2))
    (hc : ∀ d n, ((ys d n).card : ℝ) ≤ m)
    (hD : (Fintype.card D : ℝ) ≤ exp ((eD + 1) * k2 + tD * k2 * log k2))
    (hN1 : (N : ℝ) + 1 ≤ exp ((sR + 1) * k2)) (heD0 : 0 ≤ eD) (htD0 : 0 ≤ tD) (hsR0 : 0 ≤ sR)
    (hcm0 : 0 ≤ cm) (hk2 : 2 ≤ k2) (hCf : (eD + 1 + (sR + 1) + cm) / log 2 + tD ≤ Cf) :
    ((univ.biUnion fun d => (range (N + 1)).biUnion fun n => ys d n).card : ℝ)
      ≤ exp (Cf * k2 * log k2) := by
  classical
  have hlog2 : 0 < log 2 := log_pos one_lt_two
  have hlogk : log 2 ≤ log k2 := log_le_log two_pos hk2
  have hlogk0 : 0 < log k2 := lt_of_lt_of_le hlog2 hlogk
  set U := univ.biUnion fun d => (range (N + 1)).biUnion fun n => ys d n with hU
  have h2 : U.card ≤ ∑ d : D, ∑ n ∈ range (N + 1), (ys d n).card := by
    rw [hU]
    exact card_biUnion_le.trans (sum_le_sum fun d _ => card_biUnion_le)
  have h1 : (U.card : ℝ) ≤ ∑ d : D, ∑ n ∈ range (N + 1), ((ys d n).card : ℝ) := by
    exact_mod_cast h2
  have h3 : ∀ d ∈ (univ : Finset D), ∑ n ∈ range (N + 1), ((ys d n).card : ℝ)
      ≤ ((N : ℝ) + 1) * m := by
    intro d _
    refine (sum_le_sum fun n _ => hc d n).trans (le_of_eq ?_)
    rw [sum_const, card_range, nsmul_eq_mul]
    push_cast
    rfl
  have hcard1 : (U.card : ℝ) ≤ (Fintype.card D : ℝ) * (((N : ℝ) + 1) * m) := by
    refine h1.trans ((sum_le_sum h3).trans (le_of_eq ?_))
    rw [sum_const, card_univ, nsmul_eq_mul]
  have htot : (U.card : ℝ)
      ≤ exp ((eD + 1) * k2 + tD * k2 * log k2 + (sR + 1) * k2 + cm * k2) := by
    refine hcard1.trans ?_
    have g1 := mul_le_mul hN1 hm hm0 (exp_pos _).le
    refine (mul_le_mul hD g1 (mul_nonneg (by positivity) hm0) (exp_pos _).le).trans ?_
    rw [← exp_add, ← exp_add, exp_le_exp]
    exact le_of_eq (by ring)
  refine htot.trans (exp_le_exp.2 ?_)
  have hlin : ∀ c : ℝ, 0 ≤ c → c * k2 ≤ c / log 2 * k2 * log k2 := by
    intro c hc'
    have h4 : c * k2 * log 2 ≤ c * k2 * log k2 :=
      mul_le_mul_of_nonneg_left hlogk (mul_nonneg hc' (by linarith))
    have e1 : c / log 2 * k2 * log k2 = (c * k2 * log k2) / log 2 := by ring
    rw [e1, le_div_iff₀ hlog2]
    exact h4
  have hsum0 : 0 ≤ eD + 1 + (sR + 1) + cm := by linarith
  have h4 := hlin _ hsum0
  have h5 := mul_le_mul_of_nonneg_right hCf (mul_nonneg (show 0 ≤ k2 by linarith) hlogk0.le)
  have e2 : Cf * k2 * log k2 = Cf * (k2 * log k2) := by ring
  have e3 : ((eD + 1 + (sR + 1) + cm) / log 2 + tD) * (k2 * log k2)
      = (eD + 1 + (sR + 1) + cm) / log 2 * k2 * log k2 + tD * k2 * log k2 := by ring
  have e4 : (eD + 1 + (sR + 1) + cm) * k2 = (eD + 1) * k2 + (sR + 1) * k2 + cm * k2 := by ring
  rw [e2]
  rw [e3] at h5
  rw [e4] at h4
  linarith

/-- The bound for the entries at the start of the descent. -/
lemma B0_facts (s K En L l' Bc B0 : ℕ) (C2 P : ℝ) (hs0 : 0 < s) (hP0 : 0 ≤ P)
    (hBc : Bc = (s + 1) * (l' * (En + 2) + 1) + L + ⌈C2⌉₊ + 4 * (⌈P⌉₊ + 1) * (s + 1))
    (hB0 : B0 = Bc * (K + 2)) :
    s + K + 2 ≤ B0 ∧ (s + K + 2) * (l' * (En + 2)) ≤ B0 ∧ L ≤ B0 ∧ C2 ≤ (B0 : ℝ) ∧
      4 * (P + 1) * ((s : ℝ) + K + 2) ≤ (B0 : ℝ) ∧ 2 ≤ B0 := by
  have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hsR : (0 : ℝ) ≤ s := Nat.cast_nonneg _
  have hBcB : Bc ≤ B0 := by rw [hB0]; exact Nat.le_mul_of_pos_right _ (by omega)
  have h2 : s + K + 2 ≤ (s + 1) * (K + 2) := by
    have e1 : (s + 1) * (K + 2) = s * K + 2 * s + K + 2 := by ring
    omega
  have h1 : s + 1 ≤ Bc := by
    have : s + 1 ≤ (s + 1) * (l' * (En + 2) + 1) := Nat.le_mul_of_pos_right _ (by omega)
    omega
  have hB0N : s + K + 2 ≤ B0 := by
    rw [hB0]
    exact h2.trans (Nat.mul_le_mul_right _ h1)
  have hB0Lg : (s + K + 2) * (l' * (En + 2)) ≤ B0 := by
    refine (Nat.mul_le_mul_right _ h2).trans ?_
    have e1 : (s + 1) * (K + 2) * (l' * (En + 2)) = ((s + 1) * (l' * (En + 2))) * (K + 2) := by
      ring
    rw [e1, hB0]
    refine Nat.mul_le_mul_right _ ?_
    have : (s + 1) * (l' * (En + 2)) ≤ (s + 1) * (l' * (En + 2) + 1) :=
      Nat.mul_le_mul_left _ (Nat.le_succ _)
    omega
  have hB0L : L ≤ B0 := le_trans (by omega) hBcB
  have hB0C : C2 ≤ (B0 : ℝ) := by
    refine (Nat.le_ceil C2).trans ?_
    exact_mod_cast le_trans (show ⌈C2⌉₊ ≤ Bc by omega) hBcB
  have hB0P : 4 * (P + 1) * ((s : ℝ) + K + 2) ≤ (B0 : ℝ) := by
    have h3 : P ≤ (⌈P⌉₊ : ℝ) := Nat.le_ceil P
    have h4 : 4 * (⌈P⌉₊ + 1) * (s + 1) * (K + 2) ≤ B0 := by
      rw [hB0]
      exact Nat.mul_le_mul_right _ (by omega)
    have h5 : ((4 * (⌈P⌉₊ + 1) * (s + 1) * (K + 2) : ℕ) : ℝ) ≤ B0 := by exact_mod_cast h4
    refine le_trans ?_ h5
    push_cast
    have h6 : (s : ℝ) + K + 2 ≤ ((s : ℝ) + 1) * ((K : ℝ) + 2) := by
      have h7 : 0 ≤ (s : ℝ) * K := mul_nonneg hsR hKR
      have e1 : ((s : ℝ) + 1) * ((K : ℝ) + 2) = (s : ℝ) * K + 2 * s + K + 2 := by ring
      rw [e1]; linarith
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add h3 le_rfl)
      (by norm_num : (0 : ℝ) ≤ 4)) h6 (by linarith) ?_) (le_of_eq (by ring))
    exact mul_nonneg (by norm_num) (by positivity)
  exact ⟨hB0N, hB0Lg, hB0L, hB0C, hB0P, by omega⟩

/-- The rounding is fine enough. -/
lemma mu_small (s K p : ℕ) (δ0 ρ μ M k2 : ℝ) (hs0 : 0 < s) (hδ0pos : 0 < δ0)
    (hM : M = 4 * s * ((p : ℝ) + 1) / δ0 + 1) (hM1 : 1 ≤ M) (hk2 : k2 = (K : ℝ) + 2)
    (hρ : ρ = δ0 / ((K : ℝ) + 1)) (hμ : μ = 1 / (M * k2 ^ 2)) :
    ((s + K : ℕ) : ℝ) * ((p : ℝ) + 1) * μ ≤ ρ / 4 := by
  have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast hs0
  have hp0 : (0 : ℝ) ≤ p := Nat.cast_nonneg _
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  have hk21 : 1 ≤ k2 := by rw [hk2]; linarith
  have hMk : 1 ≤ M * k2 ^ 2 := one_le_mul_of_one_le_of_one_le hM1 (one_le_pow₀ hk21)
  have h1 : ((s + K : ℕ) : ℝ) ≤ s * ((K : ℝ) + 1) := by
    have h2 : (K : ℝ) * 1 ≤ (K : ℝ) * s := mul_le_mul_of_nonneg_left hsR hKR
    have e1 : (s : ℝ) * ((K : ℝ) + 1) = (K : ℝ) * s + s := by ring
    rw [e1]
    push_cast
    linarith
  have h3 : 4 * s * ((p : ℝ) + 1) ≤ M * δ0 := by
    have e1 : M * δ0 = 4 * s * ((p : ℝ) + 1) + δ0 := by
      rw [hM]; field_simp
    rw [e1]; linarith
  have h4 : ((K : ℝ) + 1) ^ 2 ≤ k2 ^ 2 := pow_le_pow_left₀ hK1.le (by rw [hk2]; linarith) 2
  rw [hμ, hρ, mul_one_div, div_div, div_le_div_iff₀ (lt_of_lt_of_le one_pos hMk)
    (mul_pos hK1 (by norm_num))]
  calc ((s + K : ℕ) : ℝ) * ((p : ℝ) + 1) * (((K : ℝ) + 1) * 4)
      ≤ (s * ((K : ℝ) + 1)) * ((p : ℝ) + 1) * (((K : ℝ) + 1) * 4) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1 (by linarith)) ?_
        exact mul_nonneg hK1.le (by norm_num)
    _ = (4 * s * ((p : ℝ) + 1)) * ((K : ℝ) + 1) ^ 2 := by ring
    _ ≤ (M * δ0) * k2 ^ 2 := mul_le_mul h3 h4 (sq_nonneg _)
        (mul_nonneg (by linarith) hδ0pos.le)
    _ = δ0 * (M * k2 ^ 2) := by ring

end TwoPrimesFlag
