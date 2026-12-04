import LeanCheck.TwoPrimesCompletions

/-!
# TwoPrimes: constants and thresholds written out

* `gy_unitBound`, `three_ratio_gy`: from the theorem of Gyory and Yu in its original form (maximum with `π`)
  as a hypothesis, the form with `1` and the constant `CS`, and the ratio below two with `CS`.
* `several_elem_explicit`: the elementary bound for pairwise coprime bases with its constant.
* `several_golden_explicit`: the bound below the golden ratio, the constant explicit in the distance once two
  numbers depending on the bases are given.
* `window_explicit`, `never_empty_explicit`, `two_coprime_explicit`: from which height on.
* `third_join_235`: the last join in the example of the bases `2, 3, 5`.
-/

namespace TwoPrimesExplicit

open Finset Real TwoPrimesDigits TwoPrimesBeyondGolden TwoPrimesSeveralGolden TwoPrimesNoCommonPrime
  TwoPrimesExactRatio TwoPrimesExactTree TwoPrimesTreeRatio TwoPrimesCompletions TwoPrimesThreeRatio

/-! ## The theorem of Gyory and Yu in its original form -/

/-- `max (log a) 1`. -/
noncomputable def lnStar (a : ℝ) : ℝ := max (log a) 1

/-- The part of the constant which both forms share: `P_S (1 + ln* R_S / ln* P_S) R_S`. -/
noncomputable def common (S : Finset ℕ) : ℝ :=
  (S.sup id : ℕ) * (1 + lnStar (∏ p ∈ S, log p) / lnStar (S.sup id : ℕ)) * ∏ p ∈ S, log p

/-- The constant `C_S`. -/
noncomputable def CS (S : Finset ℕ) : ℝ := (16 * ((S.card : ℝ) + 1)) ^ (2 * (S.card + 1 + 3)) * common S

/-- **The theorem of Gyory and Yu over the rationals, as stated there** (a hypothesis): with `σ = |S| + 1` the
factor `σ^(2σ+3.5) 2^(7σ+27) log (2σ)` and the maximum taken with `π`.  The theorem is about a non-empty
set `S` of primes; the proposition is not claimed for other sets (for the empty set it is false). -/
def GYOriginal (S : Finset ℕ) : Prop :=
  ∀ a b x y : ℚ, a ≠ 0 → b ≠ 0 → SUnit S x → SUnit S y → a * x + b * y = 1 →
    max (height x) (height y)
      < (((S.card : ℝ) + 1) ^ (2 * (S.card + 1) + 3) * Real.sqrt ((S.card : ℝ) + 1)
          * 2 ^ (7 * (S.card + 1) + 27) * log (2 * ((S.card : ℝ) + 1)) * common S)
        * max (max (height a) (height b)) π

lemma common_nonneg {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) : 0 ≤ common S := by
  have hR : 0 ≤ ∏ p ∈ S, log (p : ℝ) := prod_nonneg fun p _ => log_natCast_nonneg p
  have h1 : 0 ≤ lnStar (∏ p ∈ S, log (p : ℝ)) / lnStar (S.sup id : ℕ) :=
    div_nonneg (le_trans zero_le_one (le_max_right _ _)) (le_trans zero_le_one (le_max_right _ _))
  exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (by linarith)) hR

/-- The comparison of the two factors, for `σ ≥ 4`. -/
lemma factor_le (n : ℕ) (hn : 4 ≤ n) :
    π * ((n : ℝ) ^ (2 * n + 3) * Real.sqrt n * 2 ^ (7 * n + 27) * log (2 * n))
      ≤ (16 * (n : ℝ)) ^ (2 * (n + 3)) := by
  have hnR : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have hsq : Real.sqrt n ≤ n := by
    rw [Real.sqrt_le_left (by linarith)]
    have := mul_le_mul_of_nonneg_left hnR (show (0 : ℝ) ≤ n by linarith)
    nlinarith
  have hlog : log (2 * (n : ℝ)) ≤ 2 * n := log_le_self (by linarith)
  have hlog0 : 0 ≤ log (2 * (n : ℝ)) := log_nonneg (by linarith)
  have hpi : π ≤ 4 := pi_le_four
  have h2 : (2 : ℝ) ≤ 2 ^ (n - 3) := by
    have := pow_le_pow_right₀ (one_le_two (α := ℝ)) (show 1 ≤ n - 3 by omega)
    rwa [pow_one] at this
  have e : (16 * (n : ℝ)) ^ (2 * (n + 3))
      = (n : ℝ) ^ (2 * n + 3) * 2 ^ (7 * n + 27) * (2 ^ (n - 3) * (n : ℝ) ^ 3) := by
    have e1 : (16 : ℝ) = 2 ^ 4 := by norm_num
    have e2 : 4 * (2 * (n + 3)) = (7 * n + 27) + (n - 3) := by omega
    have e3 : 2 * (n + 3) = (2 * n + 3) + 3 := by omega
    rw [mul_pow, e1, ← pow_mul, e2, pow_add]
    conv_lhs => rw [e3, pow_add]
    ring
  rw [e]
  have key : π * Real.sqrt n * log (2 * n) ≤ 2 ^ (n - 3) * (n : ℝ) ^ 3 := by
    have h3 : π * Real.sqrt n * log (2 * n) ≤ 4 * n * (2 * n) :=
      mul_le_mul (mul_le_mul hpi hsq (Real.sqrt_nonneg _) (by norm_num)) hlog hlog0
        (mul_nonneg (by norm_num) (by linarith))
    have h4 : 4 * (n : ℝ) * (2 * n) ≤ 2 * (n : ℝ) ^ 3 := by
      have := mul_le_mul_of_nonneg_right hnR (sq_nonneg (n : ℝ))
      nlinarith
    have h5 : 2 * (n : ℝ) ^ 3 ≤ 2 ^ (n - 3) * (n : ℝ) ^ 3 :=
      mul_le_mul_of_nonneg_right h2 (pow_nonneg (by linarith) 3)
    linarith
  have hpos : 0 ≤ (n : ℝ) ^ (2 * n + 3) * 2 ^ (7 * n + 27) :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) _) (pow_nonneg (by norm_num) _)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left key hpos)
  ring

/-- **The form which is used** follows from the original one, when `S` has at least three primes. -/
theorem gy_unitBound {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) (h3 : 3 ≤ S.card) (H : GYOriginal S) :
    UnitBound S (CS S) := by
  intro a b x y ha hb hx hy hxy
  have h := H a b x y ha hb hx hy hxy
  have hc := common_nonneg hS
  have hf := factor_le (S.card + 1) (by omega)
  rw [Nat.cast_add, Nat.cast_one] at hf
  set m : ℝ := max (max (height a) (height b)) 1 with hm
  have hm1 : 1 ≤ m := le_max_right _ _
  have hpi1 : (1 : ℝ) ≤ π := le_trans one_le_two two_le_pi
  have hmM : max (max (height a) (height b)) π ≤ π * m := by
    have h1 : max (height a) (height b) ≤ m := le_max_left _ _
    have h2 : m ≤ π * m := le_mul_of_one_le_left (by linarith) hpi1
    have h4 : π ≤ π * m := le_mul_of_one_le_right (by linarith) hm1
    exact max_le (le_trans h1 h2) h4
  set n : ℝ := (S.card : ℝ) + 1 with hn
  set K : ℝ := n ^ (2 * (S.card + 1) + 3) * Real.sqrt n * 2 ^ (7 * (S.card + 1) + 27) * log (2 * n)
    with hK
  have hn1 : 1 ≤ n := by
    have : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    linarith
  have hK0 : 0 ≤ K := by
    rw [hK]
    have h5 : 0 ≤ n := by linarith
    exact mul_nonneg (mul_nonneg (mul_nonneg (pow_nonneg h5 _) (Real.sqrt_nonneg _))
      (pow_nonneg (by norm_num) _)) (log_nonneg (by linarith))
  refine lt_of_lt_of_le h (le_trans (mul_le_mul_of_nonneg_left hmM (mul_nonneg hK0 hc)) ?_)
  have e : K * common S * (π * m) = (π * K) * common S * m := by ring
  rw [e, CS]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hf hc) (by linarith)

/-- **The ratio below two with the constant `C_S`**, from the original theorem. -/
theorem three_ratio_gy (l : Fin 3 → ℕ) (hl : ∀ i, 2 ≤ l i)
    (hco : Pairwise fun a b => Nat.Coprime (l a) (l b)) (H : GYOriginal (∏ i, l i).primeFactors)
    (P : ℝ) (hP : ∀ i, (l i : ℝ) ≤ P) (ξ : ℝ) (α : Fin 3 → ℕ → ℚ) (hα : ∀ i, Approx (l i) ξ (α i)) (Y : ℝ)
    (hY : 2 * (CS (∏ i, l i).primeFactors + 1) * log (2 * (∏ i, ((l i : ℝ) - 1)) * P) ≤ Y)
    (hdist : ∀ z : ℤ, exp (-Y) ≤ |ξ - z / ∏ i, ((l i : ℝ) - 1)|) :
    ∃ i j, IsMark (α i) j ∧ Y < (j : ℝ) * log (l i) ∧
      (j : ℝ) * log (l i) ≤ (2 - 1 / (2 * (CS (∏ i, l i).primeFactors + 1))) * Y := by
  set S := (∏ i, l i).primeFactors with hS
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have h3 : 3 ≤ S.card := by
    have hex : ∀ i : Fin 3, ∃ r : ℕ, r.Prime ∧ r ∣ l i := fun i => by
      obtain ⟨r, hr, hd⟩ := Nat.exists_prime_and_dvd (show l i ≠ 1 by have := hl i; omega)
      exact ⟨r, hr, hd⟩
    choose r hr hd using hex
    have hinj : Function.Injective r := by
      intro i j hij
      by_contra hne
      have h1 := Nat.dvd_gcd (hd i) (hij ▸ hd j)
      rw [(hco hne).gcd_eq_one] at h1
      exact (hr i).one_lt.ne' (Nat.dvd_one.1 h1)
    have hsub : univ.image r ⊆ S := by
      intro x hx
      obtain ⟨i, -, rfl⟩ := mem_image.1 hx
      rw [hS, Nat.mem_primeFactors]
      exact ⟨hr i, (hd i).trans (dvd_prod_of_mem l (mem_univ i)),
        Finset.prod_ne_zero_iff.2 fun k _ => by have := hl k; omega⟩
    have h4 := card_le_card hsub
    rwa [card_image_of_injective _ hinj, card_univ, Fintype.card_fin] at h4
  have hC0 : 0 ≤ CS S :=
    mul_nonneg (pow_nonneg (mul_nonneg (by norm_num)
      (add_nonneg (Nat.cast_nonneg _) zero_le_one)) _) (common_nonneg hSp)
  exact three_ratio l hl hco (CS S) hC0 (gy_unitBound hSp h3 H) P hP ξ α hα Y hY hdist

/-! ## The elementary bound with its constant -/

/-- **Pairwise coprime bases:** the constant is `s + log (B / log 2) / log lam0` with
`B = max 1 (log (P / δ)) + log (2 G P)`, where `P` is the sum of the bases and `G` the product of the numbers
`l t - 1`. -/
theorem several_elem_explicit {s : ℕ} (hs : 2 ≤ s) (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t)
    (hco : Pairwise fun a b => Nat.Coprime (l a) (l b)) (lam0 : ℝ) (h1 : 1 < lam0)
    (hroot : lam0 ^ s = lam0 + 1) (δ : ℝ) (hδ : 0 < δ) (ξ : ℝ) (hξ : Irrational ξ)
    (hdist : ∀ z : ℤ, δ ≤ |ξ - z / ∏ t, ((l t : ℝ) - 1)|) (α : Fin s → ℕ → ℚ)
    (hα : ∀ t, Approx (l t) ξ (α t)) (n : ℕ) (hn : 1 ≤ n) :
    log n / log lam0 - (s + log ((max 1 (log ((∑ t, (l t : ℝ)) / δ))
        + log (2 * (∏ t, ((l t : ℝ) - 1)) * ∑ t, (l t : ℝ))) / log 2) / log lam0)
      ≤ ((∑ t, (marks (α t) n).card : ℕ) : ℝ) := by
  obtain ⟨G, hG⟩ : ∃ G : ℝ, G = ∏ t, ((l t : ℝ) - 1) := ⟨_, rfl⟩
  obtain ⟨P, hP⟩ : ∃ P : ℝ, P = ∑ t, (l t : ℝ) := ⟨_, rfl⟩
  obtain ⟨c0, hc0⟩ : ∃ c0 : ℝ, c0 = log (2 * G * P) := ⟨_, rfl⟩
  rw [← hG, ← hP, ← hc0]
  have hlR : ∀ t, (2 : ℝ) ≤ l t := fun t => by exact_mod_cast hl t
  have hP2 : 2 ≤ P := by
    rw [hP]
    exact le_trans (hlR ⟨0, by omega⟩) (single_le_sum
      (f := fun t => (l t : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ _))
  have hG1 : 1 ≤ G := by
    rw [hG]
    refine prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun t _ => ?_
    have := hlR t
    linarith
  have hGP : 1 ≤ 2 * G * P := by
    have h2 : (1 : ℝ) * 2 ≤ G * P := mul_le_mul hG1 hP2 (by norm_num) (by linarith)
    have e : 2 * G * P = 2 * (G * P) := by ring
    linarith
  have hc00 : 0 ≤ c0 := by rw [hc0]; exact log_nonneg hGP
  obtain ⟨v, hmono, hv0, hvge, hv1, hrec, -, hcount⟩ :=
    setup hs l hl hco hδ hξ hdist α hα G P c0 hG hP hc0
  have hvpos : ∀ i, (0 : ℝ) < v i := fun i => by
    exact_mod_cast (show 0 < v i by have := hvge i; omega)
  obtain ⟨z, hz⟩ : ∃ z : ℕ → ℝ, z = fun i => log (v i) := ⟨_, rfl⟩
  have hzv : ∀ i, z i = log (v i) := fun i => by rw [hz]
  have hz0 : z 0 = 0 := by rw [hzv, hv0, Nat.cast_one, log_one]
  have hz1 : z 1 ≤ log (P / δ) := by rw [hzv]; exact log_le_log (hvpos 1) hv1
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = max 1 (log (P / δ)) + c0 := ⟨_, rfl⟩
  have hmax1 := le_max_left (1 : ℝ) (log (P / δ))
  have hmaxl := le_max_right (1 : ℝ) (log (P / δ))
  have hB0 : 0 < B := by linarith
  have hpow : ∀ k, B ≤ B * lam0 ^ k := fun k => le_mul_of_one_le_right hB0.le (one_le_pow₀ h1.le)
  have hPδ : 0 < P / δ := div_pos (by linarith) hδ
  have hgrow : ∀ j, z j + c0 ≤ B * lam0 ^ (j + s - 1) := by
    intro j
    induction j using Nat.strong_induction_on with
    | _ j ih =>
      have small : z j ≤ max 1 (log (P / δ)) → z j + c0 ≤ B * lam0 ^ (j + s - 1) := fun hj =>
        le_trans (by linarith) (hpow _)
      rcases Nat.lt_or_ge j 2 with hj | hj
      · refine small ?_
        rcases (show j = 0 ∨ j = 1 by omega) with e | e
        · rw [e, hz0]; linarith
        · rw [e]; linarith
      by_cases hbig : P / δ < v j
      swap
      · refine small (le_trans ?_ hmaxl)
        rw [hzv]
        exact log_le_log (hvpos j) (not_lt.1 hbig)
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have h2 : z (i + 1) ≤ z (i + 2 - s) + z (i + 1 - s) + c0 := by
        rw [hzv, hzv, hzv]; exact hrec i (by omega) hbig
      -- a bound for the two earlier heights
      have bound : ∀ a k : ℕ, a < i + 1 → a + s - 1 = k ∨ (a = 0 ∧ True) → z a + c0 ≤ B * lam0 ^ k := by
        intro a k ha hk
        rcases hk with hk | ⟨hk, -⟩
        · have := ih a ha
          rwa [hk] at this
        · rw [hk, hz0, zero_add]
          exact le_trans (by linarith) (hpow _)
      have h3 : z (i + 2 - s) + c0 ≤ B * lam0 ^ (i + 1) := by
        refine bound _ _ (by omega) ?_
        rcases Nat.lt_or_ge (i + 1) s with h5 | h5
        · exact Or.inr ⟨by omega, trivial⟩
        · exact Or.inl (by omega)
      have h4 : z (i + 1 - s) + c0 ≤ B * lam0 ^ i := by
        refine bound _ _ (by omega) ?_
        rcases Nat.lt_or_ge (i + 1) s with h5 | h5
        · exact Or.inr ⟨by omega, trivial⟩
        · exact Or.inl (by omega)
      have e : lam0 ^ (i + 1) + lam0 ^ i = lam0 ^ (i + s) := by
        rw [pow_succ, pow_add, hroot]; ring
      have e2 : i + 1 + s - 1 = i + s := by omega
      rw [e2, ← e, mul_add]
      linarith
  obtain ⟨V, hV⟩ : ∃ V : ℕ, V = 2 ^ n := ⟨_, rfl⟩
  have hexM : ∃ M, V < v (M + 1) := ⟨V, by have := hvge (V + 1); omega⟩
  classical
  set M := Nat.find hexM with hMdef
  have hMspec : V < v (M + 1) := Nat.find_spec hexM
  have hMle : ∀ i, 1 ≤ i → i ≤ M → v i ≤ 2 ^ n := by
    intro i hi hiM
    have h2 := Nat.find_min hexM (show i - 1 < M by omega)
    have e : i - 1 + 1 = i := by omega
    rw [e] at h2
    omega
  have hc := hcount n M hMle
  have hl2 : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hzV : (n : ℝ) * log 2 < z (M + 1) := by
    have a : (V : ℝ) < v (M + 1) := by exact_mod_cast hMspec
    have b := log_lt_log (by exact_mod_cast (show 0 < V by rw [hV]; positivity)) a
    rw [hV, Nat.cast_pow, log_pow] at b
    rw [hzv]
    exact b
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hlam : 0 < lam0 := by linarith
  have hllam : 0 < log lam0 := log_pos h1
  have hfin : (n : ℝ) * log 2 < B * lam0 ^ (M + s) := by
    have h2 := hgrow (M + 1)
    have e : M + 1 + s - 1 = M + s := by omega
    rw [e] at h2
    linarith
  have hlogs := log_lt_log (mul_pos hnR hl2) hfin
  rw [log_mul hnR.ne' hl2.ne', log_mul hB0.ne' (pow_pos hlam _).ne', log_pow, Nat.cast_add] at hlogs
  have hres : log n / log lam0 - (s + log (B / log 2) / log lam0) ≤ (M : ℝ) := by
    rw [log_div hB0.ne' hl2.ne', sub_le_iff_le_add, div_le_iff₀ hllam]
    have e : ((M : ℝ) + ((s : ℝ) + (log B - log (log 2)) / log lam0)) * log lam0
        = ((M : ℝ) + s) * log lam0 + (log B - log (log 2)) := by
      field_simp
      ring
    rw [e]
    linarith
  rw [hB] at hres
  exact le_trans hres (by exact_mod_cast hc)

variable {s : ℕ}

/-! ## The bound below the golden ratio, with the constant visible -/

set_option maxHeartbeats 2000000 in
-- the proof of the bound for several bases, with the constant kept
/-- **With the theorem of Matveev as a hypothesis.**  `μ` and `T0` depend only on the bases; the constant of
the lower bound is then this explicit expression in the lower bound `δ` for the distance. -/
theorem several_golden_explicit (hM : Matveev) {s : ℕ} (hs : 2 ≤ s) (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t)
    (hco : Pairwise fun a b => Nat.Coprime (l a) (l b)) (lam0 : ℝ) (h1 : 1 < lam0)
    (hroot : lam0 ^ s = lam0 + 1) :
    ∃ μ T0 : ℝ, 1 < μ ∧ μ < lam0 ∧ ∀ δ : ℝ, 0 < δ → ∀ ξ : ℝ, Irrational ξ →
      (∀ z : ℤ, δ ≤ |ξ - z / ∏ t, ((l t : ℝ) - 1)|) →
      ∀ α : Fin s → ℕ → ℚ, (∀ t, Approx (l t) ξ (α t)) → ∀ n : ℕ, 1 ≤ n →
      log n / log μ - (-(log (log 2) / log μ)
          + log (2 ^ (s + 3) * (2 * max (max 1 (log ((∑ t, (l t : ℝ)) / δ) + 1)) T0
              + 2 * log (2 * (∏ t, ((l t : ℝ) - 1)) * ∑ t, (l t : ℝ))) / (lam0 - 1)) / log μ
          + (((s ^ 2 + 1 : ℕ) : ℝ) + 1))
        ≤ ((∑ t, (marks (α t) n).card : ℕ) : ℝ) := by
  set G : ℝ := ∏ t, ((l t : ℝ) - 1) with hG
  set P : ℝ := ∑ t, (l t : ℝ) with hP
  set c0 : ℝ := log (2 * G * P) with hc0
  have hlR : ∀ t, (2 : ℝ) ≤ l t := fun t => by exact_mod_cast hl t
  have hP2 : 2 ≤ P := le_trans (hlR ⟨0, by omega⟩) (single_le_sum
    (f := fun t => (l t : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ _))
  have hG1 : 1 ≤ G := by
    rw [hG]
    refine prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun t _ => ?_
    have := hlR t
    linarith
  have hGP : 1 ≤ 2 * G * P := by nlinarith
  have hc00 : 0 ≤ c0 := log_nonneg hGP
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hθ0 : 0 < gapθ s := by
    unfold gapθ
    exact div_pos one_pos (mul_pos (by linarith) (by positivity))
  have hθ1 : gapθ s ≤ 1 := by
    unfold gapθ
    rw [div_le_one (mul_pos (by linarith) (by positivity))]
    have h2 : (1 : ℝ) ≤ 2 ^ (s ^ 2 + 2) := one_le_pow₀ (by norm_num)
    have := mul_le_mul (show (1 : ℝ) ≤ s by linarith) h2 zero_le_one (by linarith)
    linarith
  -- one pair of constants for all ordered pairs of bases
  have hpair : ∀ p : Fin s × Fin s, ∃ e : ℝ × ℝ, 0 < e.1 ∧ e.1 ≤ gapθ s / 8 ∧
      (p.1 ≠ p.2 → ∀ (N M f : ℤ) (a m : ℕ) (z : ℝ), N ≠ 0 → M ≠ 0 → f ≠ 0 →
        N * (l p.1 : ℤ) ^ a + f * (l p.2 : ℤ) ^ m = M → |(f : ℝ)| ≤ 2 * G * P →
        |(N : ℝ)| ≤ exp (e.1 * z + 2 * G * P) →
        |(M : ℝ)| ≤ exp (2 * G * P - gapθ s * z) * (l p.2 : ℝ) ^ m →
        (a : ℝ) * log (l p.1) ≤ z → (m : ℝ) * log (l p.2) ≤ z → z < e.2) := by
    intro p
    by_cases h : p.1 = p.2
    · exact ⟨(gapθ s / 8, 0), by positivity, le_rfl, fun h' => absurd h h'⟩
    · have hcop : Nat.Coprime (l p.2) (l p.1) := hco (Ne.symm h)
      obtain ⟨ε, Z, hε0, hεθ, hsm⟩ := small_next hM (l p.2) (l p.1) (hl _) (hl _) hcop
        (bakerTwo_of_matveev hM _ _ (hl _) (hl _) hcop) (2 * G * P) hGP (gapθ s) hθ0 hθ1
      exact ⟨(ε, Z), hε0, hεθ, fun _ => hsm⟩
  choose e he0 heθ hsm using hpair
  haveI : Nonempty (Fin s × Fin s) := ⟨(⟨0, by omega⟩, ⟨0, by omega⟩)⟩
  set ε : ℝ := univ.inf' univ_nonempty fun p => (e p).1 with hε
  set Z : ℝ := univ.sup' univ_nonempty fun p => (e p).2 with hZ
  have hε0 : 0 < ε := by
    rw [hε, lt_inf'_iff]
    exact fun p _ => he0 p
  have hεθ : ε ≤ gapθ s := by
    refine le_trans (inf'_le (fun p => (e p).1) (mem_univ (⟨0, by omega⟩, ⟨0, by omega⟩))) ?_
    exact le_trans (heθ _) (by linarith)
  have hsmall : ∀ w o : Fin s, w ≠ o → ∀ (N M f : ℤ) (a m : ℕ) (z : ℝ), N ≠ 0 → M ≠ 0 → f ≠ 0 →
      N * (l w : ℤ) ^ a + f * (l o : ℤ) ^ m = M → |(f : ℝ)| ≤ 2 * G * P →
      |(N : ℝ)| ≤ exp (ε * z + 2 * G * P) →
      |(M : ℝ)| ≤ exp (2 * G * P - gapθ s * z) * (l o : ℝ) ^ m →
      (a : ℝ) * log (l w) ≤ z → (m : ℝ) * log (l o) ≤ z → z < Z := by
    intro w o hwo N M f a m z hN hM0 hf hid hfK hNs hMs haz hmz
    have hz : 0 ≤ z := le_trans (mul_nonneg (Nat.cast_nonneg _)
      (log_nonneg (by have := hlR w; linarith))) haz
    have h2 : exp (ε * z + 2 * G * P) ≤ exp ((e (w, o)).1 * z + 2 * G * P) := by
      refine exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_right
        (inf'_le (fun p => (e p).1) (mem_univ (w, o))) hz
      linarith
    exact lt_of_lt_of_le (hsm (w, o) hwo N M f a m z hN hM0 hf hid hfK (le_trans hNs h2) hMs haz hmz)
      (le_sup' (fun p => (e p).2) (mem_univ (w, o)))
  obtain ⟨μ, T0, hμ1, hμlam, hgr⟩ := growth hs h1 hroot hε0 hc00
  refine ⟨μ, max T0 Z, hμ1, hμlam, fun δ hδ ξ hξ hdist α hα n hn => ?_⟩
  set T : ℝ := max (max 1 (log (P / δ) + 1)) (max T0 Z) with hT
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hTP : log (P / δ) + 1 ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hTT0 : T0 ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have hTZ : Z ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
  set W : ℝ := 2 ^ (s + 3) * (2 * T + 2 * c0) / (lam0 - 1) with hW
  have hW0 : 0 < W := by
    rw [hW]; exact div_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  obtain ⟨v, hmono, hv0, hvge, hv1, hrec, hgapv, hcount⟩ :=
    setup hs l hl hco hδ hξ hdist α hα G P c0 hG hP hc0
  have hvpos : ∀ i, (0 : ℝ) < v i := fun i => by
    exact_mod_cast (show 0 < v i by have := hvge i; omega)
  have hzmono : Monotone fun i => log (v i) := fun i j h =>
    log_le_log (hvpos i) (by exact_mod_cast hmono.monotone h)
  have hz0 : ∀ i, 0 ≤ log (v i) := fun i => log_nonneg (by
    exact_mod_cast (show 1 ≤ v i by have := hvge i; omega))
  obtain ⟨J, hJ1, hJge, hJle, hbig⟩ := first_index hs hmono hv0 hvge
    (div_pos (by linarith) hδ) hv1 hrec hT1 hTP
  have hgrow := hgr (fun i => log (v i)) T J hTT0 hzmono hz0 hJge hJle
    (fun i hi => hrec i (by omega) (hbig i hi))
    (fun i hi => hgapv ε Z (gapθ s) hsmall hε0.le hεθ i (by omega)
      (le_trans hTZ (le_trans hJge (hzmono (show J ≤ i + 1 by omega)))) (hbig i hi))
  set V : ℕ := 2 ^ n with hV
  have hexM : ∃ M, V < v (M + 1) := ⟨V, by have := hvge (V + 1); omega⟩
  classical
  set M := Nat.find hexM with hMdef
  have hMspec : V < v (M + 1) := Nat.find_spec hexM
  have hMle : ∀ i, 1 ≤ i → i ≤ M → v i ≤ 2 ^ n := by
    intro i hi hiM
    have := Nat.find_min hexM (show i - 1 < M by omega)
    have e : i - 1 + 1 = i := by omega
    rw [e] at this
    omega
  have hc := hcount n M hMle
  have hzV : (n : ℝ) * log 2 < log (v (M + 1)) := by
    have a : (V : ℝ) < v (M + 1) := by exact_mod_cast hMspec
    have b := log_lt_log (by exact_mod_cast (show 0 < V by rw [hV]; positivity)) a
    rw [hV, Nat.cast_pow, log_pow] at b
    exact b
  have h := count_bound (K := s ^ 2 + 1) (M := M) hμ1 hW0 hn (lt_of_lt_of_le hzV (hgrow (M + 1)))
  exact le_trans h (by exact_mod_cast hc)

/-! ## At the ratio, with an explicit height -/

set_option maxHeartbeats 1000000 in
-- the proof for the ratio of a tree, with the height kept
/-- Along a tree with node numbers at most `R > 1`: the interval `(Y, R Y]` is not empty as soon as `Y` is
not negative, `log (l i) ≤ (R - 1) Y` for every base and `exp (-(R Y)) ≤ {ξ}`. -/
theorem never_empty_explicit (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (T : TwoPrimesNoCommonPrime.Tree s)
    (hG : T.gcdOf l = 1) (R : ℝ) (hR : T.CostLe l R) (ξ : ℝ) (hξ : ∀ z : ℤ, ξ ≠ z) (Y : ℝ) (hY0 : 0 ≤ Y)
    (hYl : ∀ i, log (l i) ≤ (R - 1) * Y) (hYθ : exp (-(R * Y)) ≤ Int.fract ξ) :
    ¬ Empty l ξ Y (R * Y) := by
  intro hempty
  have hR1 : 1 < R := one_lt_of_costLe hl T hG hR
  have hθ : 0 < Int.fract ξ := Int.fract_pos.2 (hξ _)
  set n : Fin s → ℕ := fun i => ⌊Y / log (l i)⌋₊ with hn
  have hlog : ∀ i, 0 < log (l i) := fun i =>
    log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have kspec : ∀ i, (n i : ℝ) * log (l i) ≤ Y := by
    intro i
    have h1 : (n i : ℝ) ≤ Y / log (l i) := Nat.floor_le (div_nonneg hY0 (hlog i).le)
    rwa [le_div_iff₀ (hlog i)] at h1
  set α : Fin s → ℚ := fun i => (⌊ξ * (l i : ℝ) ^ n i⌋ : ℚ) / (l i : ℚ) ^ n i with hα
  have hαlat : ∀ i, InLat (l i ^ n i) (α i) := by
    intro i
    refine ⟨⌊ξ * (l i : ℝ) ^ n i⌋, ?_⟩
    have h0 : (l i : ℚ) ^ n i ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show l i ≠ 0 by have := hl i; omega))
    rw [hα, Nat.cast_pow, div_mul_cancel₀ _ h0]
  have hclose : ∀ i, 0 ≤ ξ - (α i : ℝ) ∧ ξ - (α i : ℝ) < exp (-(R * Y)) := by
    intro i
    have hlR : (2 : ℝ) ≤ l i := by exact_mod_cast hl i
    have hl0 : (0 : ℝ) < l i := by linarith
    set M : ℕ := ⌊R * Y / log (l i)⌋₊ with hM
    have hRY : 0 ≤ R * Y := mul_nonneg (by linarith) hY0
    have hMle : (M : ℝ) * log (l i) ≤ R * Y := by
      have h1 : (M : ℝ) ≤ R * Y / log (l i) := Nat.floor_le (div_nonneg hRY (hlog i).le)
      rwa [le_div_iff₀ (hlog i)] at h1
    have hMlt : R * Y < ((M : ℝ) + 1) * log (l i) := by
      have h1 : R * Y / log (l i) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
      rwa [div_lt_iff₀ (hlog i)] at h1
    have hstep : n i + 1 ≤ M := by
      refine Nat.le_floor ?_
      rw [le_div_iff₀ (hlog i), Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      have h1 : log (l i) ≤ (R - 1) * Y := hYl i
      have h2 := kspec i
      have e : (R - 1) * Y = R * Y - Y := by ring
      linarith
    have hz : ∀ k, n i < k → k ≤ M + 1 → digit (l i) ξ k = 0 := by
      intro k hk hkM
      have hpos : ∀ k, n i < k → k ≤ M → Y < (k : ℝ) * log (l i) ∧ (k : ℝ) * log (l i) ≤ R * Y := by
        intro k hk hkM
        constructor
        · have h1 : Y / log (l i) < (n i : ℝ) + 1 := Nat.lt_floor_add_one _
          rw [div_lt_iff₀ (hlog i)] at h1
          have h2 : (n i : ℝ) + 1 ≤ k := by exact_mod_cast hk
          exact lt_of_lt_of_le h1 (mul_le_mul_of_nonneg_right h2 (hlog i).le)
        · have h2 : (k : ℝ) ≤ M := by exact_mod_cast hkM
          exact le_trans (mul_le_mul_of_nonneg_right h2 (hlog i).le) hMle
      rcases Nat.lt_or_ge M k with h | h
      · have e : k = M + 1 := by omega
        obtain ⟨h1, h2⟩ := hpos M (by omega) le_rfl
        rw [e]; exact (hempty i M h1 h2).2
      · obtain ⟨h1, h2⟩ := hpos k hk h
        exact (hempty i k h1 h2).1
    have hfl := floor_of_zero (l := l i) (n := n i) (M := M + 1) (ξ := ξ) (by omega) hz
    have hpn : (0 : ℝ) < (l i : ℝ) ^ n i := pow_pos hl0 _
    have hpM : (0 : ℝ) < (l i : ℝ) ^ (M + 1) := pow_pos hl0 _
    have hαR : (α i : ℝ) = (⌊ξ * (l i : ℝ) ^ n i⌋ : ℝ) / (l i : ℝ) ^ n i := by
      rw [hα]; push_cast; rfl
    have hαM : (α i : ℝ) = (⌊ξ * (l i : ℝ) ^ (M + 1)⌋ : ℝ) / (l i : ℝ) ^ (M + 1) := by
      rw [hαR, hfl]
      have e : (l i : ℝ) ^ (M + 1) = (l i : ℝ) ^ (M + 1 - n i) * (l i : ℝ) ^ n i := by
        rw [← pow_add]; congr 1; omega
      push_cast
      rw [e, mul_div_mul_left _ _ (pow_ne_zero _ hl0.ne')]
    have h1 := Int.floor_le (ξ * (l i : ℝ) ^ (M + 1))
    have h2 := Int.lt_floor_add_one (ξ * (l i : ℝ) ^ (M + 1))
    constructor
    · rw [hαM, sub_nonneg, div_le_iff₀ hpM]; exact h1
    · have h3 : ξ - (α i : ℝ) < ((l i : ℝ) ^ (M + 1))⁻¹ := by
        have h4 : ξ < (α i : ℝ) + ((l i : ℝ) ^ (M + 1))⁻¹ := by
          have e : (α i : ℝ) + ((l i : ℝ) ^ (M + 1))⁻¹
              = ((⌊ξ * (l i : ℝ) ^ (M + 1)⌋ : ℝ) + 1) / (l i : ℝ) ^ (M + 1) := by
            rw [hαM]; field_simp
          rw [e, lt_div_iff₀ hpM]; exact h2
        linarith
      refine lt_of_lt_of_le h3 ?_
      have e : (l i : ℝ) ^ (M + 1) = exp (((M : ℝ) + 1) * log (l i)) := by
        conv_lhs => rw [← exp_log hl0]
        rw [← exp_nat_mul]
        push_cast
        ring_nf
      rw [e, ← exp_neg]
      exact exp_le_exp.2 (neg_le_neg hMlt.le)
  have hne : ∀ i : Fin s, l i ^ n i ≠ 0 := fun i => pow_ne_zero _ (by have := hl i; omega)
  have hmerge : ∀ U : TwoPrimesNoCommonPrime.Tree s, U.CostLe l R →
      ∃ β : ℚ, (∀ i ∈ U.leaves, α i = β) ∧ InLat (U.gcdOf (fun i => l i ^ n i)) β ∧
        0 ≤ ξ - (β : ℝ) ∧ ξ - (β : ℝ) < exp (-(R * Y)) := by
    intro U
    induction U with
    | leaf i =>
      intro _
      refine ⟨α i, fun j hj => ?_, hαlat i, hclose i⟩
      rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_singleton] at hj
      rw [hj]
    | node A B ihA ihB =>
      intro hcost
      obtain ⟨a, ha1, ha2, ha3, ha4⟩ := ihA hcost.1
      obtain ⟨b, hb1, hb2, hb3, hb4⟩ := ihB hcost.2.1
      set ga := A.gcdOf (fun i => l i ^ n i) with hga
      set gb := B.gcdOf (fun i => l i ^ n i) with hgb
      have hga0 : ga ≠ 0 := gcdOf_ne_zero hne A
      have hgb0 : gb ≠ 0 := gcdOf_ne_zero hne B
      have hab : a = b := by
        by_contra hab
        have hm0 : Nat.lcm ga gb ≠ 0 := Nat.lcm_ne_zero hga0 hgb0
        have hlat : InLat (Nat.lcm ga gb) (a - b) :=
          InLat.sub (ha2.mono (Nat.dvd_lcm_left _ _)) (hb2.mono (Nat.dvd_lcm_right _ _))
        have h1 := hlat.one_le (sub_ne_zero.2 hab) hm0
        have hmpos : (0 : ℝ) < Nat.lcm ga gb := by exact_mod_cast Nat.pos_of_ne_zero hm0
        have hm : (Nat.lcm ga gb : ℝ) ≤ exp (R * Y) := by
          have h2 := le_trans (log_lcm_le hl n hY0 kspec A B)
            (mul_le_mul_of_nonneg_right hcost.2.2 hY0)
          rw [← exp_log hmpos]
          exact exp_le_exp.2 h2
        have hd : |((a - b : ℚ) : ℝ)| < exp (-(R * Y)) := by
          rw [Rat.cast_sub, abs_lt]
          constructor <;> linarith
        have h3 : |((a - b : ℚ) : ℝ)| * (Nat.lcm ga gb : ℝ) < 1 := by
          refine lt_of_lt_of_le (mul_lt_mul_of_pos_right hd hmpos) ?_
          refine le_trans (mul_le_mul_of_nonneg_left hm (exp_pos _).le) ?_
          rw [← exp_add, neg_add_cancel, exp_zero]
        exact absurd h1 (not_le.2 h3)
      subst hab
      refine ⟨a, fun i hi => ?_, ?_, ha3, ha4⟩
      · rw [TwoPrimesNoCommonPrime.Tree.leaves, mem_union] at hi
        rcases hi with h | h
        · exact ha1 i h
        · exact hb1 i h
      · have h4 := InLat.gcd (L := 1) (a := ga) (b := gb) (x := a) (by rwa [one_mul]) (by rwa [one_mul])
        rw [one_mul] at h4
        exact h4
  obtain ⟨β, -, hlat, h0, h1⟩ := hmerge T hR
  rw [gcdOf_pow n T hG] at hlat
  obtain ⟨z, hz⟩ := hlat
  rw [Nat.cast_one, mul_one] at hz
  have hβ : (β : ℝ) = (z : ℝ) := by exact_mod_cast hz
  rw [hβ] at h0 h1
  have h2 : exp (-(R * Y)) ≤ Int.fract ξ := hYθ
  have h6 : exp (-(R * Y)) ≤ 1 := le_trans h2 (Int.fract_lt_one ξ).le
  have hfl : ⌊ξ⌋ = z := Int.floor_eq_iff.2 ⟨by linarith, by linarith⟩
  have h7 : Int.fract ξ = ξ - (z : ℝ) := by rw [← Int.self_sub_floor, hfl]
  linarith

/-! ## From which height on -/

/-- Above the least cost: every `(Y, R Y]` with `Y` beyond an explicit height holds both kinds of marks. -/
theorem window_explicit {l : Fin s → ℕ} (hF : Family l) (P : ℝ) (hP : ∀ i, (l i : ℝ) ≤ P) (ξ δ R Y : ℝ)
    (hδ : 0 < δ) (hdist : ∀ z : ℤ, δ ≤ |ξ - z / (Lc l : ℝ)|) (hY0 : 0 ≤ Y) (hYδ : -log δ ≤ Y)
    (hYR : log (2 * P * (Lc l : ℝ)) ≤ (R - rhoStar l) * Y) :
    (∃ i j, 1 ≤ j ∧ digit (l i) ξ j ≠ digit (l i) ξ (j + 1) ∧ Y < (j : ℝ) * log (l i) ∧
        (j : ℝ) * log (l i) ≤ R * Y) ∧
    (∃ i j, 1 ≤ j ∧ digit (l i) ξ j ≠ 0 ∧ Y < (j : ℝ) * log (l i) ∧ (j : ℝ) * log (l i) ≤ R * Y) := by
  have hexp : exp (-Y) ≤ δ := by
    have h1 := exp_le_exp.2 (show -Y ≤ log δ by linarith)
    rwa [exp_log hδ] at h1
  obtain ⟨⟨i, j, a1, a2, a3, a4⟩, ⟨i', j', b1, b2, b3, b4⟩⟩ :=
    window_at_rhoStar hF P hP ξ Y hY0 (fun z => le_trans hexp (hdist z))
  have e : rhoStar l * Y + log (2 * P * (Lc l : ℝ)) ≤ R * Y := by
    have h : (R - rhoStar l) * Y = R * Y - rhoStar l * Y := by ring
    linarith
  exact ⟨⟨i, j, a1, a2, a3, le_trans a4 e⟩, ⟨i', j', b1, b2, b3, le_trans b4 e⟩⟩

/-- **Two coprime bases `p < q`:** for a non-integer, `(Y, 2 Y]` is not empty when `Y ≥ log q` and
`exp (-(2 Y)) ≤ {ξ}`. -/
theorem two_coprime_explicit (p q : ℕ) (hp : 2 ≤ p) (hpq : p ≤ q) (hco : Nat.Coprime p q) (ξ : ℝ)
    (hξ : ∀ z : ℤ, ξ ≠ z) (Y : ℝ) (hY : log q ≤ Y) (hθ : exp (-(2 * Y)) ≤ Int.fract ξ) :
    ¬ Empty ![p, q] ξ Y (2 * Y) := by
  have hq : 2 ≤ q := le_trans hp hpq
  have hl : ∀ i : Fin 2, 2 ≤ (![p, q] : Fin 2 → ℕ) i := by
    intro i
    fin_cases i <;> simpa
  have hY0 : 0 ≤ Y := le_trans (log_natCast_nonneg q) hY
  refine never_empty_explicit ![p, q] hl (.node (.leaf 0) (.leaf 1)) ?_ 2 ⟨trivial, trivial, ?_⟩ ξ hξ Y
    hY0 (fun i => ?_) hθ
  · change Nat.gcd ((![p, q] : Fin 2 → ℕ) 0) ((![p, q] : Fin 2 → ℕ) 1) = 1
    simpa using hco
  · rw [rho_eq]
    exact rhoS_le_two hl (leaves_ne _) (leaves_ne _)
  · have h1 : log ((![p, q] : Fin 2 → ℕ) i : ℝ) ≤ log q := by
      have h2 : (![p, q] : Fin 2 → ℕ) i ≤ q := by
        fin_cases i
        · simpa using hpq
        · simp
      exact log_le_log (by exact_mod_cast (show 0 < (![p, q] : Fin 2 → ℕ) i by have := hl i; omega))
        (by exact_mod_cast h2)
    linarith

/-- In the example of the bases `2, 3, 5` the third base joins the first two with `rho = 1`. -/
theorem third_join_235 : rhoS ![2, 3, 5] {0, 1} {2} = 1 := by
  have hl : ∀ t : Fin 3, 2 ≤ (![2, 3, 5] : Fin 3 → ℕ) t := by decide
  have h0 : ∀ r ∈ primes (![2, 3, 5] : Fin 3 → ℕ), expoS ![2, 3, 5] {0, 1} r = 0 := by
    intro r hr
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hne : ({0, 1} : Finset (Fin 3)).Nonempty := ⟨0, mem_insert_self _ _⟩
    rw [expoS, dif_pos hne]
    refine le_antisymm ?_ (expoF_nonneg _ _ r)
    by_cases h2 : r = 2
    · refine le_trans (inf'_le (fun i => (((![2, 3, 5] : Fin 3 → ℕ) i).factorization r : ℝ)
        / log ((![2, 3, 5] : Fin 3 → ℕ) i)) (show (1 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by simp)) ?_
      have z : ((![2, 3, 5] : Fin 3 → ℕ) 1).factorization r = 0 :=
        Nat.factorization_eq_zero_of_not_dvd (by rw [h2]; simp)
      rw [z, Nat.cast_zero, zero_div]
    · refine le_trans (inf'_le (fun i => (((![2, 3, 5] : Fin 3 → ℕ) i).factorization r : ℝ)
        / log ((![2, 3, 5] : Fin 3 → ℕ) i)) (show (0 : Fin 3) ∈ ({0, 1} : Finset (Fin 3)) by simp)) ?_
      have z : ((![2, 3, 5] : Fin 3 → ℕ) 0).factorization r = 0 := by
        refine Nat.factorization_eq_zero_of_not_dvd fun hd => h2 ?_
        exact (Nat.prime_dvd_prime_iff_eq hrp Nat.prime_two).1 (by simpa using hd)
      rw [z, Nat.cast_zero, zero_div]
  rw [rhoS, ← sum_leaf hl 2]
  refine sum_congr rfl fun r hr => ?_
  rw [h0 r hr, max_eq_right]
  · rw [expo_eq]; rfl
  · rw [show ({2} : Finset (Fin 3)) = (TwoPrimesNoCommonPrime.Tree.leaf (2 : Fin 3)).leaves from rfl,
      ← expo_eq]
    exact expo_nonneg _ _ _

end TwoPrimesExplicit
