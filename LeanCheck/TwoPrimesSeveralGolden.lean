import LeanCheck.TwoPrimesBeyondGolden

/-!
# TwoPrimes: digit changes in any number of pairwise coprime bases

Let `l 0, ..., l (s-1)` be pairwise coprime bases and `lam0` the root larger than `1` of `x ^ s = x + 1`.
The total number of digit changes (or of non-zero digits) of an irrational number among the first `n`
digits in these bases is at least `log n / log lam0` minus a constant (`several_elem`, no hypothesis), and
`lam0` can be replaced by a smaller number (`several_golden`, with `Matveev` as hypothesis).
-/

namespace TwoPrimesSeveralGolden

open Finset Real TwoPrimesDigits TwoPrimesBeyondGolden

/-! ## A small integer followed by a small one -/

set_option maxHeartbeats 1000000 in
-- one long argument with the two cited theorems
/-- If `N c^a + f b^m = M` with `f` bounded, then `N` small and `M` small against `b^m` bound `z`. -/
lemma small_next (hM : Matveev) (b c : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c) (hco : Nat.Coprime b c)
    (hB : BakerTwo b c) (K : ℝ) (hK : 1 ≤ K) (θ : ℝ) (hθ0 : 0 < θ) (hθ1 : θ ≤ 1) :
    ∃ ε Z : ℝ, 0 < ε ∧ ε ≤ θ / 8 ∧ ∀ (N M f : ℤ) (a m : ℕ) (z : ℝ), N ≠ 0 → M ≠ 0 → f ≠ 0 →
      N * (c : ℤ) ^ a + f * (b : ℤ) ^ m = M → |(f : ℝ)| ≤ K →
      |(N : ℝ)| ≤ exp (ε * z + K) →
      |(M : ℝ)| ≤ exp (K - θ * z) * (b : ℝ) ^ m →
      (a : ℝ) * log c ≤ z → (m : ℝ) * log b ≤ z → z < Z := by
  obtain ⟨C1, hC1, hMat⟩ := hM
  obtain ⟨κ, hκ, hBak⟩ := hB
  have hbR : (1 : ℝ) < b := by exact_mod_cast (show 1 < b by omega)
  have hcR : (1 : ℝ) < c := by exact_mod_cast (show 1 < c by omega)
  have hb0 : (0 : ℝ) < b := by linarith
  have hc0 : (0 : ℝ) < c := by linarith
  set LB := log (b : ℝ) with hLB
  set LC := log (c : ℝ) with hLC
  have hLB0 : 0 < LB := log_pos hbR
  have hLC0 : 0 < LC := log_pos hcR
  have h2 : (0 : ℝ) < log 2 := log_pos one_lt_two
  set C2 : ℝ := C1 * LC * LB with hC2
  have hC20 : 0 < C2 := by positivity
  set ε : ℝ := min (θ / 8) (θ ^ 2 / (96 * exp 1 * C2 ^ 2)) with hε
  have hden : (0 : ℝ) < 96 * exp 1 * C2 ^ 2 := by positivity
  have hε0 : 0 < ε := lt_min (by linarith) (div_pos (pow_pos hθ0 2) hden)
  have hεθ : ε ≤ θ / 8 := min_le_left _ _
  have hε8 : ε ≤ 1 / 8 := le_trans hεθ (by linarith)
  set W : ℝ := log (1.5 * exp 1 / ε) with hW
  have hW0 : 0 ≤ W := by
    refine log_nonneg ?_
    rw [le_div_iff₀ hε0]
    have := add_one_le_exp (1 : ℝ)
    nlinarith
  have hsmall : C2 * (ε * W) ≤ θ / 4 := by
    have h1 : W ≤ 2 * sqrt (1.5 * exp 1 / ε) := log_le_two_sqrt (by positivity)
    have h2' : ε * sqrt (1.5 * exp 1 / ε) = sqrt (1.5 * exp 1 * ε) := by
      have e : 1.5 * exp 1 * ε = ε ^ 2 * (1.5 * exp 1 / ε) := by field_simp
      rw [e, sqrt_mul (sq_nonneg _), sqrt_sq hε0.le]
    have h3 : sqrt (1.5 * exp 1 * ε) ≤ θ / (8 * C2) := by
      rw [sqrt_le_left (div_nonneg hθ0.le (by positivity))]
      have h4 : ε ≤ θ ^ 2 / (96 * exp 1 * C2 ^ 2) := min_le_right _ _
      have h5 := mul_le_mul_of_nonneg_left h4 (show (0 : ℝ) ≤ 1.5 * exp 1 by positivity)
      have e : 1.5 * exp 1 * (θ ^ 2 / (96 * exp 1 * C2 ^ 2)) = (θ / (8 * C2)) ^ 2 := by
        have := (exp_pos 1).ne'
        field_simp
        ring
      rwa [e] at h5
    have h6 : ε * W ≤ 2 * sqrt (1.5 * exp 1 * ε) := by
      have := mul_le_mul_of_nonneg_left h1 hε0.le
      rw [← h2']
      linarith
    have h7 : ε * W ≤ 2 * (θ / (8 * C2)) := le_trans h6 (by linarith)
    have h8 := mul_le_mul_of_nonneg_left h7 hC20.le
    have e : C2 * (2 * (θ / (8 * C2))) = θ / 4 := by field_simp; ring
    linarith
  set K' : ℝ := K + log K + 1 with hK'
  have hlogK : 0 ≤ log K := log_nonneg hK
  have hlogKle : log K ≤ K := le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hK'1 : 1 ≤ K' := by rw [hK']; linarith
  -- the primes used when the logarithms are dependent
  obtain ⟨r, hr, hrc⟩ := Nat.exists_prime_and_dvd (show c ≠ 1 by omega)
  obtain ⟨r', hr', hrb⟩ := Nat.exists_prime_and_dvd (show b ≠ 1 by omega)
  haveI : Fact r.Prime := ⟨hr⟩
  haveI : Fact r'.Prime := ⟨hr'⟩
  have hrnb : ¬ r ∣ b := fun h => hr.ne_one (Nat.dvd_one.1 (hco ▸ Nat.dvd_gcd h hrc))
  have hr'nc : ¬ r' ∣ c := fun h => hr'.ne_one (Nat.dvd_one.1 (hco ▸ Nat.dvd_gcd hrb h))
  set vc : ℕ := padicValNat r c with hvc
  set vb : ℕ := padicValNat r' b with hvb
  have hvc1 : 1 ≤ vc := one_le_padicValNat_of_dvd (by omega) hrc
  have hvb1 : 1 ≤ vb := one_le_padicValNat_of_dvd (by omega) hrb
  set D : ℝ := (vb + vc) / log 2 + (vc * vb : ℝ) * (1 / LC + 1 / LB) + 1 with hD
  have hD1 : 1 ≤ D := by
    have h1 : 0 ≤ ((vb : ℝ) + vc) / log 2 := div_nonneg (by positivity) h2.le
    have h3 : 0 ≤ (vc * vb : ℝ) * (1 / LC + 1 / LB) := by positivity
    rw [hD]; linarith
  have hD0 : 0 < D := by linarith
  set c_dep : ℝ := log (2 * (vc * vb : ℝ)) + K with hcdep
  set Z : ℝ := max (max (2 * (K + log 4) / θ) K') (max (2 * (log 2 + K + C2 * K' * W) / θ + 1)
    (max (4 * |c_dep| / θ) ((4 * κ / θ) ^ 2 * (2 * exp 1 * D)) + 1)) with hZ
  refine ⟨ε, Z, hε0, hεθ, fun N M f a m z hN hM0 hf hid hfK hNs hMs haz hmz => ?_⟩
  by_contra hcon
  rw [not_lt] at hcon
  have hZle : Z ≤ z := hcon
  rw [hZ, max_le_iff, max_le_iff, max_le_iff] at hZle
  obtain ⟨⟨hz1, hzK'⟩, hz2, hzdep⟩ := hZle
  rw [div_le_iff₀ hθ0] at hz1
  have hz2' : 2 * (log 2 + K + C2 * K' * W) ≤ θ * (z - 1) := by
    have h : 2 * (log 2 + K + C2 * K' * W) / θ ≤ z - 1 := by linarith
    rw [div_le_iff₀ hθ0] at h
    linarith
  have hz0 : 0 < z := lt_of_lt_of_le (by linarith) hzK'
  have hlog4 : 0 < log 4 := log_pos (by norm_num)
  have hθz : 0 < θ * z := mul_pos hθ0 hz0
  have hbm0 : (0 : ℝ) < (b : ℝ) ^ m := pow_pos hb0 _
  have hidR : (N : ℝ) * (c : ℝ) ^ a + (f : ℝ) * (b : ℝ) ^ m = (M : ℝ) := by exact_mod_cast hid
  have hfR : (1 : ℝ) ≤ |(f : ℝ)| := by exact_mod_cast Int.one_le_abs hf
  have hNR : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN
  have hquart : exp (K - θ * z) ≤ 1 / 4 := by
    have h1 : K - θ * z ≤ -log 4 := by linarith
    refine le_trans (exp_le_exp.mpr h1) ?_
    rw [exp_neg, exp_log (by norm_num : (0 : ℝ) < 4)]
    norm_num
  have hMlt : |(M : ℝ)| < |(f : ℝ)| * (b : ℝ) ^ m := by
    refine lt_of_le_of_lt hMs (lt_of_lt_of_le ?_ (le_mul_of_one_le_left hbm0.le hfR))
    calc exp (K - θ * z) * (b : ℝ) ^ m ≤ (1 / 4) * (b : ℝ) ^ m :=
          mul_le_mul_of_nonneg_right hquart hbm0.le
      _ < (b : ℝ) ^ m := by linarith
  have hfr : (f : ℝ) ≠ 0 := by exact_mod_cast hf
  -- `N` and `f` have opposite signs
  have hsign : (0 : ℚ) < ((-N : ℤ) : ℚ) / f := by
    by_contra h
    rw [not_lt] at h
    have h1 : -(N : ℝ) / f ≤ 0 := by
      have : (((-N : ℤ) : ℚ) / f : ℝ) ≤ 0 := by exact_mod_cast h
      push_cast at this
      exact this
    have h3 : 0 ≤ (N : ℝ) * f := by
      have e : (N : ℝ) * f = -((-(N : ℝ) / f) * (f : ℝ) ^ 2) := by field_simp
      rw [e, neg_nonneg]
      exact mul_nonpos_of_nonpos_of_nonneg h1 (sq_nonneg _)
    have h4 : |(f : ℝ)| * (b : ℝ) ^ m ≤ |(M : ℝ)| := by
      have hQ : (0 : ℝ) ≤ (c : ℝ) ^ a := by positivity
      rcases lt_or_gt_of_ne hfr with hf0 | hf0
      · have hN0 : (N : ℝ) ≤ 0 := by
          by_contra hh
          rw [not_le] at hh
          exact absurd h3 (not_le.2 (mul_neg_of_pos_of_neg hh hf0))
        rw [abs_of_neg hf0, ← hidR]
        refine le_trans ?_ (neg_le_abs _)
        have := mul_nonpos_of_nonpos_of_nonneg hN0 hQ
        linarith
      · have hN0 : 0 ≤ (N : ℝ) := nonneg_of_mul_nonneg_left h3 hf0
        rw [abs_of_pos hf0, ← hidR]
        refine le_trans ?_ (le_abs_self _)
        have := mul_nonneg hN0 hQ
        linarith
    exact absurd (lt_of_le_of_lt h4 hMlt) (lt_irrefl _)
  set α1 : ℚ := ((-N : ℤ) : ℚ) / f with hα1
  have hα1R : (0 : ℝ) < (α1 : ℝ) := by exact_mod_cast hsign
  have hα1v : (α1 : ℝ) = -(N : ℝ) / f := by rw [hα1]; push_cast; ring
  set Λ : ℝ := log α1 + (a : ℝ) * LC - (m : ℝ) * LB with hΛ
  have hbm : exp ((m : ℝ) * LB) = (b : ℝ) ^ m := by
    rw [hLB, ← log_pow, exp_log hbm0]
  have hexpΛ : exp Λ - 1 = -(M : ℝ) / ((f : ℝ) * (b : ℝ) ^ m) := by
    have h1 : exp Λ = (α1 : ℝ) * (c : ℝ) ^ a / (b : ℝ) ^ m := by
      rw [hΛ, exp_sub, exp_add, exp_log hα1R, hbm, hLC, ← log_pow, exp_log (pow_pos hc0 _)]
    rw [h1, hα1v, ← hidR]
    field_simp
    ring
  have habs : |exp Λ - 1| ≤ exp (K - θ * z) := by
    have hfb : (b : ℝ) ^ m ≤ |(f : ℝ)| * (b : ℝ) ^ m := le_mul_of_one_le_left hbm0.le hfR
    rw [hexpΛ, abs_div, abs_neg, abs_mul, abs_of_pos hbm0, div_le_iff₀ (by positivity)]
    exact le_trans hMs (mul_le_mul_of_nonneg_left hfb (exp_pos _).le)
  have hΛle : |Λ| ≤ 2 * exp (K - θ * z) := by
    have h1 := abs_log_le_two (le_trans habs hquart)
    rw [log_exp] at h1
    linarith
  have hΛ0 : Λ ≠ 0 := by
    intro h
    rw [h, exp_zero, sub_self] at hexpΛ
    have : -(M : ℝ) = 0 :=
      (div_eq_zero_iff.1 hexpΛ.symm).resolve_right (mul_ne_zero hfr hbm0.ne')
    exact hM0 (by exact_mod_cast neg_eq_zero.1 this)
  have hΛpos : 0 < |Λ| := abs_pos.2 hΛ0
  have hlogΛ : log |Λ| ≤ log 2 + (K - θ * z) := by
    have := log_le_log hΛpos hΛle
    rwa [log_mul two_ne_zero (exp_pos _).ne', log_exp] at this
  -- sizes of the numerator and the denominator
  have hN' : (-N : ℤ) ≠ 0 := neg_ne_zero.2 hN
  have hNnat : log ((-N : ℤ).natAbs : ℝ) ≤ ε * z + K := by
    have h1 : (((-N : ℤ).natAbs : ℕ) : ℝ) = |(N : ℝ)| := by
      rw [Int.natAbs_neg, Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    have := log_le_log (by linarith) hNs
    rwa [log_exp] at this
  have hfnat : log (f.natAbs : ℝ) ≤ log K := by
    have h1 : (f.natAbs : ℝ) = |(f : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
    rw [h1]
    exact log_le_log (by linarith) hfK
  set H : ℝ := ε * z + K + log K with hHdef
  have hεz : 0 ≤ ε * z := (mul_pos hε0 hz0).le
  have hNH : log ((-N : ℤ).natAbs : ℝ) ≤ H := le_trans hNnat (by linarith)
  have hfH : log (f.natAbs : ℝ) ≤ H := le_trans hfnat (by linarith)
  have hHK' : H + 1 = ε * z + K' := by rw [hHdef, hK']; ring
  have hεK' : ε * z + K' ≤ z + K' := by
    have := mul_le_mul_of_nonneg_right hε8 hz0.le
    linarith
  have haz' : (a : ℝ) * LC ≤ z + K' := le_trans haz (by linarith)
  have hmz' : (m : ℝ) * LB ≤ z + K' := le_trans hmz (by linarith)
  by_cases hind : ∀ x : Fin 3 → ℤ,
      ∑ j, (x j : ℝ) * log ((![α1, (c : ℚ), (b : ℚ)] j : ℚ) : ℝ) = 0 → x = 0
  · -- independent logarithms: Matveev
    set A1 : ℝ := max (log (max (-N : ℤ).natAbs f.natAbs : ℕ)) 1 with hA1
    have hA11 : 1 ≤ A1 := le_max_right _ _
    have hA10 : 0 < A1 := by linarith
    have hNf : (1 : ℝ) ≤ (max (-N : ℤ).natAbs f.natAbs : ℕ) := by
      have : 1 ≤ max (-N : ℤ).natAbs f.natAbs :=
        le_trans (Nat.pos_of_ne_zero (Int.natAbs_ne_zero.2 hN')) (le_max_left _ _)
      exact_mod_cast this
    have hlogmax : log (max (-N : ℤ).natAbs f.natAbs : ℕ) ≤ H := by
      rcases le_total (-N : ℤ).natAbs f.natAbs with h | h
      · rw [max_eq_right h]; exact hfH
      · rw [max_eq_left h]; exact hNH
    have hA1le : A1 ≤ ε * z + K' := by
      rw [← hHK']
      have hH0 : 0 ≤ H := le_trans (log_nonneg hNf) hlogmax
      exact max_le (by linarith) (by linarith)
    set B : ℝ := (z + K') / A1 with hBdef
    have hh1 : height α1 ≤ A1 := by
      refine le_trans ?_ (le_max_left _ _)
      unfold height
      have h1 : α1.num.natAbs ≤ (-N : ℤ).natAbs := by
        have : α1.num ∣ (-N : ℤ) := by
          rw [hα1, ← Rat.divInt_eq_div]; exact Rat.num_dvd _ hf
        exact Nat.le_of_dvd (Int.natAbs_pos.2 hN') (Int.natAbs_dvd_natAbs.2 this)
      have h3 : α1.den ≤ f.natAbs := by
        have : (α1.den : ℤ) ∣ f := by
          rw [hα1, ← Rat.divInt_eq_div]; exact Rat.den_dvd _ f
        exact Nat.le_of_dvd (Int.natAbs_pos.2 hf) (Int.natCast_dvd.1 this)
      have h4 : max α1.num.natAbs α1.den ≤ max (-N : ℤ).natAbs f.natAbs := max_le_max h1 h3
      have h5 : 0 < max α1.num.natAbs α1.den := lt_of_lt_of_le α1.den_pos (le_max_right _ _)
      exact log_le_log (by exact_mod_cast h5) (by exact_mod_cast h4)
    have hl1 : |log (α1 : ℝ)| ≤ A1 := by
      refine le_trans ?_ (le_max_left _ _)
      have h1 : (α1 : ℝ) = |(N : ℝ)| / |(f : ℝ)| := by
        rw [← abs_of_pos hα1R, hα1v, abs_div, abs_neg]
      rw [h1, log_div (by linarith : |(N : ℝ)| ≠ 0) (by linarith : |(f : ℝ)| ≠ 0)]
      have e1 : (((-N : ℤ).natAbs : ℕ) : ℝ) = |(N : ℝ)| := by
        rw [Int.natAbs_neg, Nat.cast_natAbs, Int.cast_abs]
      have e2 : (f.natAbs : ℝ) = |(f : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      have a1 : log |(N : ℝ)| ≤ log (max (-N : ℤ).natAbs f.natAbs : ℕ) := by
        rw [← e1]
        exact log_le_log (by rw [e1]; linarith) (by exact_mod_cast le_max_left _ _)
      have a2 : log |(f : ℝ)| ≤ log (max (-N : ℤ).natAbs f.natAbs : ℕ) := by
        rw [← e2]
        exact log_le_log (by rw [e2]; linarith) (by exact_mod_cast le_max_right _ _)
      have a3 := log_nonneg hNR
      have a4 := log_nonneg hfR
      rw [abs_le]; constructor <;> linarith
    have hheight : ∀ n : ℕ, 2 ≤ n → height (n : ℚ) = log n := by
      intro n hn
      unfold height
      rw [Rat.num_natCast, Rat.den_natCast, Int.natAbs_natCast, max_eq_left (by omega : 1 ≤ n)]
    have hAB : A1 ≤ z + K' := le_trans hA1le hεK'
    have hkey := hMat ![α1, (c : ℚ), (b : ℚ)] ![1, (a : ℤ), -(m : ℤ)] ![A1, LC, LB] B
      (by
        intro j
        fin_cases j
        · exact hsign
        · show (0 : ℚ) < (c : ℚ)
          exact_mod_cast (show 0 < c by omega)
        · show (0 : ℚ) < (b : ℚ)
          exact_mod_cast (show 0 < b by omega))
      hind (by show (1 : ℤ) ≠ 0; exact one_ne_zero)
      (by
        intro j
        fin_cases j
        · exact hA10
        · exact hLC0
        · exact hLB0)
      (by
        intro j
        fin_cases j
        · exact hh1
        · show height (c : ℚ) ≤ LC
          rw [hheight c hc]
        · show height (b : ℚ) ≤ LB
          rw [hheight b hb])
      (by
        intro j
        fin_cases j
        · exact hl1
        · show |log (((c : ℚ)) : ℝ)| ≤ LC
          rw [Rat.cast_natCast, abs_of_pos hLC0]
        · show |log (((b : ℚ)) : ℝ)| ≤ LB
          rw [Rat.cast_natCast, abs_of_pos hLB0])
      (by
        intro j
        fin_cases j
        · show |((1 : ℤ) : ℝ)| * A1 / A1 ≤ B
          rw [Int.cast_one, abs_one, one_mul, div_self hA10.ne', hBdef, le_div_iff₀ hA10, one_mul]
          exact hAB
        · show |(((a : ℤ)) : ℝ)| * LC / A1 ≤ B
          rw [Int.cast_natCast, Nat.abs_cast, hBdef]
          exact div_le_div_of_nonneg_right haz' hA10.le
        · show |((-(m : ℤ) : ℤ) : ℝ)| * LB / A1 ≤ B
          rw [Int.cast_neg, abs_neg, Int.cast_natCast, Nat.abs_cast, hBdef]
          exact div_le_div_of_nonneg_right hmz' hA10.le)
    have hsum : ∑ j, ((![1, (a : ℤ), -(m : ℤ)] j : ℤ) : ℝ)
        * log ((![α1, (c : ℚ), (b : ℚ)] j : ℚ) : ℝ) = Λ := by
      rw [Fin.sum_univ_three]
      show ((1 : ℤ) : ℝ) * log (α1 : ℝ) + (((a : ℤ)) : ℝ) * log (((c : ℚ)) : ℝ)
        + ((-(m : ℤ) : ℤ) : ℝ) * log (((b : ℚ)) : ℝ) = Λ
      rw [hΛ, hLC, hLB]
      push_cast
      ring
    rw [hsum] at hkey
    have hkey' : -(C1 * A1 * LC * LB * log (1.5 * exp 1 * B)) < log |Λ| := hkey
    have hmono : A1 * log (1.5 * exp 1 * B) ≤ (ε * z + K') * W := by
      have h1 := xlog_mono hA10 hA1le hεK'
      have e : 1.5 * exp 1 * B = 1.5 * exp 1 * (z + K') / A1 := by rw [hBdef]; ring
      rw [e]
      refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (le_trans hA10.le hA1le))
      have hy0 : 0 < ε * z + K' := lt_of_lt_of_le hA10 hA1le
      refine log_le_log (div_pos (mul_pos (by positivity) (by linarith)) hy0) ?_
      rw [div_le_div_iff₀ hy0 hε0]
      have h2' : (z + K') * ε ≤ ε * z + K' := by
        have h3 : ε * K' ≤ 1 * K' := mul_le_mul_of_nonneg_right (by linarith) (by linarith)
        linarith
      have h4 := mul_le_mul_of_nonneg_left h2' (show (0 : ℝ) ≤ 1.5 * exp 1 by positivity)
      linarith
    have h1 : C1 * A1 * LC * LB * log (1.5 * exp 1 * B) ≤ C2 * ((ε * z + K') * W) := by
      have e : C1 * A1 * LC * LB * log (1.5 * exp 1 * B) = C2 * (A1 * log (1.5 * exp 1 * B)) := by
        rw [hC2]; ring
      rw [e]
      exact mul_le_mul_of_nonneg_left hmono hC20.le
    have h3 : C2 * ((ε * z + K') * W) = (C2 * (ε * W)) * z + C2 * K' * W := by ring
    have h4 := mul_le_mul_of_nonneg_right hsmall hz0.le
    linarith
  · -- dependent logarithms: Baker
    push Not at hind
    obtain ⟨x, hx, hx0⟩ := hind
    have hrel : (x 0 : ℝ) * log (α1 : ℝ) + (x 1 : ℝ) * LC + (x 2 : ℝ) * LB = 0 := by
      rw [Fin.sum_univ_three] at hx
      have hx' : (x 0 : ℝ) * log (α1 : ℝ) + (x 1 : ℝ) * log (((c : ℚ)) : ℝ)
          + (x 2 : ℝ) * log (((b : ℚ)) : ℝ) = 0 := hx
      simpa [hLC, hLB] using hx'
    -- the relation as an identity of rational numbers
    have hQ : α1 ^ (x 0) * (c : ℚ) ^ (x 1) * (b : ℚ) ^ (x 2) = 1 := by
      have hR : (α1 : ℝ) ^ (x 0) * (c : ℝ) ^ (x 1) * (b : ℝ) ^ (x 2) = 1 := by
        have h1 : ∀ (y : ℝ), 0 < y → ∀ n : ℤ, y ^ n = exp ((n : ℝ) * log y) := by
          intro y hy n
          rw [← log_zpow, exp_log (zpow_pos hy _)]
        rw [h1 _ hα1R, h1 _ hc0, h1 _ hb0, ← exp_add, ← exp_add, ← hLC, ← hLB, hrel, exp_zero]
      refine Rat.cast_injective (α := ℝ) ?_
      push_cast
      exact hR
    have hα10 : α1 ≠ 0 := hsign.ne'
    have hcQ : (c : ℚ) ≠ 0 := by exact_mod_cast (show c ≠ 0 by omega)
    have hbQ : (b : ℚ) ≠ 0 := by exact_mod_cast (show b ≠ 0 by omega)
    have hval : ∀ (s : ℕ) [Fact s.Prime],
        x 0 * padicValRat s α1 + x 1 * (padicValNat s c : ℤ) + x 2 * (padicValNat s b : ℤ) = 0 := by
      intro s _
      have h1 := congrArg (padicValRat s) hQ
      rw [padicValRat.mul (mul_ne_zero (zpow_ne_zero _ hα10) (zpow_ne_zero _ hcQ))
          (zpow_ne_zero _ hbQ),
        padicValRat.mul (zpow_ne_zero _ hα10) (zpow_ne_zero _ hcQ),
        padicValRat.zpow, padicValRat.zpow, padicValRat.zpow, padicValRat.of_nat,
        padicValRat.of_nat, padicValRat.one] at h1
      exact h1
    have hvr : x 0 * padicValRat r α1 + x 1 * (vc : ℤ) = 0 := by
      have h1 := hval r
      rw [padicValNat.eq_zero_of_not_dvd hrnb] at h1
      simpa [hvc] using h1
    have hvr' : x 0 * padicValRat r' α1 + x 2 * (vb : ℤ) = 0 := by
      have h1 := hval r'
      rw [padicValNat.eq_zero_of_not_dvd hr'nc] at h1
      simpa [hvb] using h1
    have hx00 : x 0 ≠ 0 := by
      intro h
      rw [h, zero_mul, zero_add] at hvr hvr'
      have h1 : x 1 = 0 := (mul_eq_zero.1 hvr).resolve_right (by omega)
      have h3 : x 2 = 0 := (mul_eq_zero.1 hvr').resolve_right (by omega)
      apply hx0
      funext j
      fin_cases j
      · exact h
      · exact h1
      · exact h3
    set u : ℤ := padicValRat r α1 * vb with hu
    set v : ℤ := padicValRat r' α1 * vc with hv
    set k0 : ℤ := (vc : ℤ) * vb with hk0
    have hk0pos : 0 < k0 := by rw [hk0]; exact mul_pos (by omega) (by omega)
    have hk0R : (0 : ℝ) < (k0 : ℝ) := by exact_mod_cast hk0pos
    have hklog : (k0 : ℝ) * log (α1 : ℝ) = (u : ℝ) * LC + (v : ℝ) * LB := by
      have e1 : (x 0 : ℝ) * (padicValRat r α1 : ℝ) = -((x 1 : ℝ) * vc) := by
        have := congrArg (fun n : ℤ => (n : ℝ)) hvr
        push_cast at this
        linarith
      have e2 : (x 0 : ℝ) * (padicValRat r' α1 : ℝ) = -((x 2 : ℝ) * vb) := by
        have := congrArg (fun n : ℤ => (n : ℝ)) hvr'
        push_cast at this
        linarith
      have h1 : (x 0 : ℝ) * ((k0 : ℝ) * log (α1 : ℝ) - ((u : ℝ) * LC + (v : ℝ) * LB)) = 0 := by
        rw [hk0, hu, hv]
        push_cast
        linear_combination ((vc : ℝ) * vb) * hrel - (vb : ℝ) * LC * e1 - (vc : ℝ) * LB * e2
      have hx0R : (x 0 : ℝ) ≠ 0 := by exact_mod_cast hx00
      have := (mul_eq_zero.1 h1).resolve_left hx0R
      linarith
    set X : ℤ := u + k0 * a with hX
    set Y : ℤ := v - k0 * m with hY
    have hXY : (X : ℝ) * LC + (Y : ℝ) * LB = (k0 : ℝ) * Λ := by
      rw [hX, hY, hΛ]
      push_cast
      linear_combination -hklog
    have hXY0 : ¬(X = 0 ∧ Y = 0) := by
      rintro ⟨h1, h3⟩
      rw [h1, h3] at hXY
      simp only [Int.cast_zero, zero_mul, add_zero] at hXY
      exact (mul_ne_zero hk0R.ne' hΛ0) hXY.symm
    have hlow := hBak X Y hXY0
    -- the coefficients are at most a constant times `z + K'`
    have hzK : 0 < z + K' := by linarith
    have hHz : H ≤ z + K' := by linarith
    have habsv : ∀ (s : ℕ), s.Prime → |(padicValRat s α1 : ℝ)| ≤ (z + K') / log 2 := by
      intro s hs
      rw [le_div_iff₀ h2]
      exact le_trans (abs_padicValRat_le hs hN' hf hNH hfH) hHz
    have haz2 : (a : ℝ) ≤ (z + K') / LC := by
      rw [le_div_iff₀ hLC0]; exact haz'
    have hm' : (m : ℝ) ≤ (z + K') / LB := by
      rw [le_div_iff₀ hLB0]; exact hmz'
    have hk0cast : (k0 : ℝ) = (vc : ℝ) * vb := by rw [hk0]; push_cast; ring
    have hXb : |(X : ℝ)| ≤ D * (z + K') := by
      have e : (X : ℝ) = (padicValRat r α1 : ℝ) * vb + ((vc : ℝ) * vb) * a := by
        rw [hX, hu, hk0]; push_cast; ring
      rw [e]
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_mul, Nat.abs_cast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (vc : ℝ) * vb * a)]
      have h1 := mul_le_mul_of_nonneg_right (habsv r hr) (Nat.cast_nonneg (α := ℝ) vb)
      have h3 := mul_le_mul_of_nonneg_left haz2 (show (0 : ℝ) ≤ (vc : ℝ) * vb by positivity)
      have h4 : (z + K') / log 2 * vb + (vc : ℝ) * vb * ((z + K') / LC)
          = ((vb : ℝ) / log 2 + (vc : ℝ) * vb * (1 / LC)) * (z + K') := by ring
      have h5 : (vb : ℝ) / log 2 + (vc : ℝ) * vb * (1 / LC) ≤ D := by
        rw [hD, add_div, mul_add]
        have a1 : (0 : ℝ) ≤ (vc : ℝ) / log 2 := div_nonneg (Nat.cast_nonneg _) h2.le
        have a2 : (0 : ℝ) ≤ (vc : ℝ) * vb * (1 / LB) := by positivity
        linarith
      have h6 := mul_le_mul_of_nonneg_right h5 hzK.le
      linarith
    have hYb : |(Y : ℝ)| ≤ D * (z + K') := by
      have e : (Y : ℝ) = (padicValRat r' α1 : ℝ) * vc - ((vc : ℝ) * vb) * m := by
        rw [hY, hv, hk0]; push_cast; ring
      rw [e]
      refine le_trans (abs_sub _ _) ?_
      rw [abs_mul, Nat.abs_cast, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (vc : ℝ) * vb * m)]
      have h1 := mul_le_mul_of_nonneg_right (habsv r' hr') (Nat.cast_nonneg (α := ℝ) vc)
      have h3 := mul_le_mul_of_nonneg_left hm' (show (0 : ℝ) ≤ (vc : ℝ) * vb by positivity)
      have h4 : (z + K') / log 2 * vc + (vc : ℝ) * vb * ((z + K') / LB)
          = ((vc : ℝ) / log 2 + (vc : ℝ) * vb * (1 / LB)) * (z + K') := by ring
      have h5 : (vc : ℝ) / log 2 + (vc : ℝ) * vb * (1 / LB) ≤ D := by
        rw [hD, add_div, mul_add]
        have a1 : (0 : ℝ) ≤ (vb : ℝ) / log 2 := div_nonneg (Nat.cast_nonneg _) h2.le
        have a2 : (0 : ℝ) ≤ (vc : ℝ) * vb * (1 / LC) := by positivity
        linarith
      have h6 := mul_le_mul_of_nonneg_right h5 hzK.le
      linarith
    set Q : ℝ := exp 1 * max |(X : ℝ)| |(Y : ℝ)| with hQdef
    have hmax1 : (1 : ℝ) ≤ max |(X : ℝ)| |(Y : ℝ)| := by
      rcases eq_or_ne X 0 with h | h
      · have hY' : Y ≠ 0 := fun h' => hXY0 ⟨h, h'⟩
        exact le_trans (by exact_mod_cast Int.one_le_abs hY') (le_max_right _ _)
      · exact le_trans (by exact_mod_cast Int.one_le_abs h) (le_max_left _ _)
    have hQ0 : 0 < Q := mul_pos (exp_pos 1) (by linarith)
    have hQle : Q ≤ exp 1 * D * (2 * z) := by
      have h1 : max |(X : ℝ)| |(Y : ℝ)| ≤ D * (2 * z) := by
        refine le_trans (max_le hXb hYb) (mul_le_mul_of_nonneg_left (by linarith) hD0.le)
      have := mul_le_mul_of_nonneg_left h1 (exp_pos 1).le
      rw [hQdef]; linarith
    have hup : |(X : ℝ) * LC + (Y : ℝ) * LB| ≤ (k0 : ℝ) * (2 * exp (K - θ * z)) := by
      rw [hXY, abs_mul, abs_of_pos hk0R]
      exact mul_le_mul_of_nonneg_left hΛle hk0R.le
    have hchain := le_trans hlow hup
    have hlogs : -κ * log Q ≤ log (2 * (k0 : ℝ)) + (K - θ * z) := by
      have h1 := log_le_log (rpow_pos_of_pos hQ0 _) hchain
      rw [log_rpow hQ0] at h1
      have e : (k0 : ℝ) * (2 * exp (K - θ * z)) = (2 * (k0 : ℝ)) * exp (K - θ * z) := by ring
      rw [e, log_mul (mul_pos two_pos hk0R).ne' (exp_pos _).ne', log_exp] at h1
      exact h1
    have hcd : log (2 * (k0 : ℝ)) + K = c_dep := by rw [hcdep, hk0cast]
    set T : ℝ := exp 1 * D * (2 * z) with hT
    have hT0 : 0 < T := lt_of_lt_of_le hQ0 hQle
    have hlogQ : log Q ≤ 2 * sqrt T := le_trans (log_le_log hQ0 hQle) (log_le_two_sqrt hT0)
    have hsq : (4 * κ / θ) * sqrt (2 * exp 1 * D) ≤ sqrt z := by
      have h1 : (4 * κ / θ) ^ 2 * (2 * exp 1 * D) ≤ z := by
        have := le_max_right (4 * |c_dep| / θ) ((4 * κ / θ) ^ 2 * (2 * exp 1 * D))
        linarith
      have h3 := sqrt_le_sqrt h1
      rwa [sqrt_mul (sq_nonneg _), sqrt_sq (div_nonneg (by linarith) hθ0.le)] at h3
    have hsT : sqrt T = sqrt (2 * exp 1 * D) * sqrt z := by
      have e : T = (2 * exp 1 * D) * z := by rw [hT]; ring
      rw [e, sqrt_mul (by positivity)]
    have h3 : κ * log Q ≤ θ * z / 2 := by
      have h4 := mul_le_mul_of_nonneg_left hlogQ hκ.le
      have h5 := mul_le_mul_of_nonneg_right hsq (sqrt_nonneg z)
      rw [mul_self_sqrt hz0.le] at h5
      have h7 := mul_le_mul_of_nonneg_left h5 (show 0 ≤ θ / 2 by linarith)
      have h6 : κ * (2 * sqrt T) = θ / 2 * ((4 * κ / θ) * sqrt (2 * exp 1 * D) * sqrt z) := by
        rw [hsT]; field_simp; ring
      linarith
    have h7 : c_dep ≤ θ * (z - 1) / 4 := by
      have a1 := le_max_left (4 * |c_dep| / θ) ((4 * κ / θ) ^ 2 * (2 * exp 1 * D))
      have a3 : 4 * |c_dep| / θ ≤ z - 1 := by linarith
      rw [div_le_iff₀ hθ0] at a3
      have a2 := le_abs_self c_dep
      linarith
    linarith

/-! ## Real sequences: the root, the elementary growth, and the improved growth -/

lemma root_exists {s : ℕ} (hs : 2 ≤ s) : ∃ x : ℝ, 1 < x ∧ x ^ s = x + 1 := by
  have h4 : (4 : ℝ) ≤ 2 ^ s := by
    have := pow_le_pow_right₀ (show (1 : ℝ) ≤ 2 by norm_num) hs
    norm_num at this
    exact this
  have hmem : (0 : ℝ) ∈ Set.Ioo ((fun x : ℝ => x ^ s - x - 1) 1) ((fun x : ℝ => x ^ s - x - 1) 2) := by
    refine ⟨?_, ?_⟩
    · simp
    · show (0 : ℝ) < 2 ^ s - 2 - 1
      linarith
  have hcont : ContinuousOn (fun x : ℝ => x ^ s - x - 1) (Set.Icc 1 2) :=
    (((continuous_pow s).sub continuous_id).sub continuous_const).continuousOn
  obtain ⟨x, hx, h0⟩ := intermediate_value_Ioo (by norm_num : (1 : ℝ) ≤ 2) hcont hmem
  refine ⟨x, hx.1, ?_⟩
  have h : x ^ s - x - 1 = 0 := h0
  linarith

/-- The gap used for `s` bases. -/
noncomputable def gapθ (s : ℕ) : ℝ := 1 / ((s : ℝ) * 2 ^ (s ^ 2 + 2))

/-- Doubling. -/
lemma double_iter {s : ℕ} (hs : 2 ≤ s) {z : ℕ → ℝ} {c0 : ℝ} {J : ℕ} (hmono : Monotone z)
    (hrec : ∀ i, J ≤ i → z (i + 1) ≤ z (i + 2 - s) + z (i + 1 - s) + c0) :
    ∀ k j, J ≤ j → z (j + k) + c0 ≤ 2 ^ k * (z j + c0) := by
  intro k j hj
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := hrec (j + k) (by omega)
    have h2 : z (j + k + 2 - s) ≤ z (j + k) := hmono (by omega)
    have h3 : z (j + k + 1 - s) ≤ z (j + k) := hmono (by omega)
    have e : j + (k + 1) = j + k + 1 := by ring
    rw [e, pow_succ]
    have e2 : (2 : ℝ) ^ k * 2 * (z j + c0) = 2 * (2 ^ k * (z j + c0)) := by ring
    rw [e2]
    linarith

lemma growth_elem {s : ℕ} (hs : 2 ≤ s) {lam0 : ℝ} (h1 : 1 < lam0) (hroot : lam0 ^ s = lam0 + 1)
    {z : ℕ → ℝ} {c0 T : ℝ} {J : ℕ} (hc0 : 0 ≤ c0) (hmono : Monotone z) (hz : ∀ i, 0 ≤ z i)
    (hJ : z J ≤ 2 * T + c0)
    (hrec : ∀ i, J ≤ i → z (i + 1) ≤ z (i + 2 - s) + z (i + 1 - s) + c0) :
    ∀ m, z m ≤ lam0 ^ m * (2 ^ s * (2 * T + 2 * c0)) := by
  set A : ℝ := 2 ^ s * (2 * T + 2 * c0) with hA
  have hbase : z (J + s) + c0 ≤ A := by
    refine le_trans (double_iter hs hmono hrec s J le_rfl) ?_
    exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hA0 : 0 ≤ A := le_trans (add_nonneg (hz _) hc0) hbase
  have key : ∀ m, z m + c0 ≤ lam0 ^ m * A := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      rcases le_or_gt m (J + s) with hm | hm
      · have h2 : z m + c0 ≤ A := le_trans (add_le_add (hmono hm) le_rfl) hbase
        exact le_trans h2 (le_mul_of_one_le_left hA0 (one_le_pow₀ h1.le))
      · obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
        have h2 := hrec i (by omega)
        have a1 := ih (i + 2 - s) (by omega)
        have a2 := ih (i + 1 - s) (by omega)
        have e1 : lam0 ^ (i + 2 - s) = lam0 ^ (i + 1 - s) * lam0 := by
          rw [← pow_succ]; congr 1; omega
        have e2 : lam0 ^ (i + 1) = lam0 ^ (i + 1 - s) * (lam0 + 1) := by
          rw [← hroot, ← pow_add]; congr 1; omega
        have e3 : lam0 ^ (i + 1) * A = lam0 ^ (i + 2 - s) * A + lam0 ^ (i + 1 - s) * A := by
          rw [e1, e2]; ring
        rw [e3]
        linarith
  intro m
  exact le_trans (by linarith) (key m)

/-- Following one of the two terms of the gap inequality `r` times. -/
lemma gap_iter {s : ℕ} (hs : 2 ≤ s) (d : ℕ → ℝ) (e : ℝ) (J m : ℕ)
    (hrec : ∀ n, J ≤ n → n ≤ m → d (n - (s - 1)) - e ≤ d n ∧ d (n - s) - e ≤ d n) :
    ∀ r k n, k ≤ r → J + r * s ≤ n → n ≤ m → d (n - (r * (s - 1) + k)) - r * e ≤ d n := by
  intro r
  induction r with
  | zero =>
    intro k n hk _ _
    have : k = 0 := by omega
    subst this
    simp
  | succ r ih =>
    intro k n hk hn hnm
    have es : (r + 1) * s = r * s + s := by ring
    have es1 : (r + 1) * (s - 1) = r * (s - 1) + (s - 1) := by ring
    have ers : r * (s - 1) + r = r * s := by
      have h : s - 1 + 1 = s := by omega
      calc r * (s - 1) + r = r * (s - 1 + 1) := by ring
        _ = r * s := by rw [h]
    have hcast : ((r + 1 : ℕ) : ℝ) * e = (r : ℝ) * e + e := by push_cast; ring
    have hJn : J ≤ n := le_trans (Nat.le_add_right _ _) hn
    obtain ⟨h1, h2⟩ := hrec n hJn hnm
    rcases Nat.lt_or_ge k (r + 1) with hkr | hkr
    · have h3 := ih k (n - (s - 1)) (by omega) (by omega) (by omega)
      have eidx : n - (s - 1) - (r * (s - 1) + k) = n - ((r + 1) * (s - 1) + k) := by omega
      rw [eidx] at h3
      rw [hcast]
      linarith
    · have hk' : k = r + 1 := by omega
      have h3 := ih r (n - s) le_rfl (by omega) (by omega)
      have eidx : n - s - (r * (s - 1) + r) = n - ((r + 1) * (s - 1) + k) := by omega
      rw [eidx] at h3
      rw [hcast]
      linarith

set_option maxHeartbeats 1000000 in
-- the whole growth argument
/-- If every step either loses `ε z` or is followed by a small gap, the growth rate is below `lam0`. -/
lemma growth {s : ℕ} (hs : 2 ≤ s) {lam0 : ℝ} (h1 : 1 < lam0) (hroot : lam0 ^ s = lam0 + 1)
    {ε : ℝ} (hε0 : 0 < ε) {c0 : ℝ} (hc0 : 0 ≤ c0) :
    ∃ μ T0 : ℝ, 1 < μ ∧ μ < lam0 ∧ ∀ (z : ℕ → ℝ) (T : ℝ) (J : ℕ), T0 ≤ T → Monotone z →
      (∀ i, 0 ≤ z i) → T ≤ z J → z J ≤ 2 * T + c0 →
      (∀ i, J ≤ i → z (i + 1) ≤ z (i + 2 - s) + z (i + 1 - s) + c0) →
      (∀ i, J ≤ i → z (i + 2) ≤ (1 + gapθ s) * z (i + 1) ∨
        ε * z (i + 1) < z (i + 2 - s) + z (i + 1 - s) + c0 - z (i + 1)) →
      ∀ m, z m ≤ μ ^ (m + (s ^ 2 + 1)) * (2 ^ (s + 3) * (2 * T + 2 * c0) / (lam0 - 1)) := by
  have hsR : (2 : ℝ) ≤ s := by exact_mod_cast hs
  have hs0 : (0 : ℝ) < s := by linarith
  set Q : ℝ := 2 ^ (s ^ 2) with hQ
  have hQ1 : 1 ≤ Q := one_le_pow₀ (by norm_num)
  have hQ0 : 0 < Q := by linarith
  set η : ℝ := min (min (1 / (2 * (s : ℝ) ^ 2 * Q)) ε) 1 with hη
  have hη0 : 0 < η := lt_min (lt_min (div_pos one_pos (by positivity)) hε0) one_pos
  have hη1 : η ≤ 1 := min_le_right _ _
  have hηε : η ≤ ε := le_trans (min_le_left _ _) (min_le_right _ _)
  have hηQ : η ≤ 1 / (2 * (s : ℝ) ^ 2 * Q) := le_trans (min_le_left _ _) (min_le_left _ _)
  set J2 : ℕ := s ^ 2 + 1 with hJ2
  set c2 : ℝ := c0 * ∑ k ∈ range J2, lam0 ^ k with hc2
  set Δ : ℝ := η * (lam0 - 1) / 2 with hΔ
  have hΔ0 : 0 < Δ := by rw [hΔ]; exact div_pos (mul_pos hη0 (by linarith)) two_pos
  set ρ : ℝ := lam0 ^ J2 - Δ with hρ
  have hpowJ : lam0 ≤ lam0 ^ J2 := le_self_pow₀ h1.le (by omega)
  have hρ1 : 1 < ρ := by
    have h2 : Δ ≤ (lam0 - 1) / 2 := by
      rw [hΔ]
      have := mul_le_mul_of_nonneg_right hη1 (show 0 ≤ lam0 - 1 by linarith)
      linarith
    rw [hρ]; linarith
  set μ : ℝ := ρ ^ ((J2 : ℝ)⁻¹) with hμ
  have hJ20 : J2 ≠ 0 := by omega
  have hμJ : μ ^ J2 = ρ := rpow_inv_natCast_pow (by linarith) hJ20
  have hμ1 : 1 < μ :=
    one_lt_rpow hρ1 (inv_pos.2 (by exact_mod_cast Nat.pos_of_ne_zero hJ20))
  have hμlam : μ < lam0 := by
    refine lt_of_pow_lt_pow_left₀ J2 (by linarith) ?_
    rw [hμJ, hρ]; linarith
  refine ⟨μ, max (4 * Q * c0 + 1) (c2 / Δ), hμ1, hμlam,
    fun z T J hT hmono hz hTJ hJz hrec hgap => ?_⟩
  have hT1 : 4 * Q * c0 + 1 ≤ T := le_trans (le_max_left _ _) hT
  have hT2 : c2 / Δ ≤ T := le_trans (le_max_right _ _) hT
  set L : ℕ → ℝ := fun i => z (i + 2 - s) + z (i + 1 - s) + c0 - z (i + 1) with hL
  have hL0 : ∀ i, J ≤ i → 0 ≤ L i := fun i hi => by
    have := hrec i hi
    simp only [hL]; linarith
  have hdbl := double_iter hs hmono hrec
  set I : ℕ := J + s ^ 2 + s + 2 with hI
  have hss : s ≤ s ^ 2 := Nat.le_self_pow (by omega) _
  -- every window of `s ^ 2 + 1` steps has a loss
  have hloss : ∀ i, I ≤ i → ∃ k ∈ range J2, η * z (i + 1) ≤ L (i + 1 - s ^ 2 + k) := by
    intro i hi
    by_contra hcon
    push Not at hcon
    set e : ℝ := η * z (i + 1) with he
    have hLe : ∀ j, i + 1 - s ^ 2 ≤ j → j ≤ i + 1 → L j ≤ e := by
      intro j hj1 hj2
      have h := hcon (j - (i + 1 - s ^ 2)) (mem_range.2 (by omega))
      have ej : i + 1 - s ^ 2 + (j - (i + 1 - s ^ 2)) = j := by omega
      rw [ej] at h
      exact h.le
    set d : ℕ → ℝ := fun j => z (j + 1) - z j with hd
    have hd0 : ∀ j, 0 ≤ d j := fun j => by
      have := hmono (Nat.le_succ j)
      simp only [hd]; linarith
    have hstep : ∀ n, i + 1 - s ^ 2 ≤ n → n ≤ i + 1 →
        d (n - (s - 1)) - e ≤ d n ∧ d (n - s) - e ≤ d n := by
      intro n hn1 hn2
      have hnJ : J + 1 ≤ n := by omega
      have hns : s ≤ n := by omega
      have a1 : L (n - 1) = z (n + 1 - s) + z (n - s) + c0 - z n := by
        have e1 : n - 1 + 2 - s = n + 1 - s := by omega
        have e2 : n - 1 + 1 - s = n - s := by omega
        have e3 : n - 1 + 1 = n := by omega
        simp only [hL, e1, e2, e3]
      have a2 : L n = z (n + 2 - s) + z (n + 1 - s) + c0 - z (n + 1) := rfl
      have a3 : d (n - (s - 1)) = z (n + 2 - s) - z (n + 1 - s) := by
        have e1 : n - (s - 1) + 1 = n + 2 - s := by omega
        have e2 : n - (s - 1) = n + 1 - s := by omega
        simp only [hd, e1]
        rw [e2]
      have a4 : d (n - s) = z (n + 1 - s) - z (n - s) := by
        have e1 : n - s + 1 = n + 1 - s := by omega
        simp only [hd, e1]
      have a5 : d n = z (n + 1) - z n := rfl
      have a6 := hL0 (n - 1) (by omega)
      have a7 := hLe n hn1 hn2
      have a8 := hd0 (n - (s - 1))
      have a9 := hd0 (n - s)
      constructor <;> linarith
    have hiter := gap_iter hs d e (i + 1 - s ^ 2) (i + 1) hstep
    set n0 : ℕ := i + 1 - s ^ 2 + s with hn0
    have es2 : (s - 1) * s + s = s ^ 2 := by
      have h : s - 1 + 1 = s := by omega
      calc (s - 1) * s + s = (s - 1 + 1) * s := by ring
        _ = s ^ 2 := by rw [h]; ring
    have es3 : (s - 1) * (s - 1) + (s - 1) = (s - 1) * s := by
      have h : s - 1 + 1 = s := by omega
      calc (s - 1) * (s - 1) + (s - 1) = (s - 1) * (s - 1 + 1) := by ring
        _ = (s - 1) * s := by rw [h]
    have hterm : ∀ k ∈ range s, d (n0 + (s - 1 - k)) - ((s - 1 : ℕ) : ℝ) * e ≤ d (i + 1) := by
      intro k hk
      rw [mem_range] at hk
      have h := hiter (s - 1) k (i + 1) (by omega) (by omega) le_rfl
      have eidx : i + 1 - ((s - 1) * (s - 1) + k) = n0 + (s - 1 - k) := by omega
      rwa [eidx] at h
    have hsum := sum_le_sum hterm
    rw [sum_sub_distrib, sum_const, sum_const, card_range, nsmul_eq_mul, nsmul_eq_mul,
      sum_range_reflect (fun k => d (n0 + k)) s] at hsum
    have htel : ∑ k ∈ range s, d (n0 + k) = z (n0 + s) - z n0 := by
      have h := sum_range_sub (fun k => z (n0 + k)) s
      simp only [Nat.add_zero] at h
      rw [← h]
      refine sum_congr rfl fun k _ => ?_
      simp only [hd]
      rfl
    rw [htel] at hsum
    have hlast : L (n0 + s - 1) = z (n0 + 1) + z n0 + c0 - z (n0 + s) := by
      have e1 : n0 + s - 1 + 2 - s = n0 + 1 := by omega
      have e2 : n0 + s - 1 + 1 - s = n0 := by omega
      have e3 : n0 + s - 1 + 1 = n0 + s := by omega
      simp only [hL]
      rw [e1, e2, e3]
    have hlastle := hLe (n0 + s - 1) (by omega) (by omega)
    have hzn : z (i + 1) ≤ Q * (z (n0 + 1) + c0) := by
      have h := hdbl (i - n0) (n0 + 1) (by omega)
      have e1 : n0 + 1 + (i - n0) = i + 1 := by omega
      rw [e1] at h
      have h2 : (2 : ℝ) ^ (i - n0) ≤ Q := by
        rw [hQ]; exact pow_le_pow_right₀ (by norm_num) (by omega)
      have h3 := mul_le_mul_of_nonneg_right h2 (add_nonneg (hz (n0 + 1)) hc0)
      linarith
    have hzi : T ≤ z (i + 1) := le_trans hTJ (hmono (by omega))
    have hzpos : 0 < z (i + 1) := by
      have : 0 ≤ 4 * Q * c0 := by positivity
      linarith
    have he0 : 0 ≤ e := mul_nonneg hη0.le hzpos.le
    have hs2e : (s : ℝ) ^ 2 * e ≤ z (i + 1) / (2 * Q) := by
      have h := mul_le_mul_of_nonneg_right hηQ hzpos.le
      have h' := mul_le_mul_of_nonneg_left h (sq_nonneg (s : ℝ))
      have e1 : (s : ℝ) ^ 2 * (1 / (2 * (s : ℝ) ^ 2 * Q) * z (i + 1)) = z (i + 1) / (2 * Q) := by
        field_simp
      rw [e1] at h'
      exact h'
    have hsd : z (n0 + 1) - (s : ℝ) ^ 2 * e ≤ (s : ℝ) * d (i + 1) := by
      have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ s), Nat.cast_one]
      rw [hcast] at hsum
      have h2 : (s : ℝ) * (((s : ℝ) - 1) * e) = (s : ℝ) ^ 2 * e - (s : ℝ) * e := by ring
      have h3 : e ≤ (s : ℝ) * e := le_mul_of_one_le_left he0 (by linarith)
      linarith
    have hbig : z (i + 1) / (4 * Q) < z (i + 1) / (2 * Q) - c0 := by
      have h : c0 < z (i + 1) / (4 * Q) := by
        rw [lt_div_iff₀ (by positivity)]
        linarith
      have e1 : z (i + 1) / (2 * Q) = z (i + 1) / (4 * Q) + z (i + 1) / (4 * Q) := by
        field_simp; ring
      linarith
    have hn1 : z (i + 1) / Q - c0 ≤ z (n0 + 1) := by
      have h : z (i + 1) / Q ≤ z (n0 + 1) + c0 := by
        rw [div_le_iff₀ hQ0]; linarith
      linarith
    have hθ : (s : ℝ) * (gapθ s * z (i + 1)) = z (i + 1) / (4 * Q) := by
      have e1 : (2 : ℝ) ^ (s ^ 2 + 2) = 4 * Q := by rw [pow_add, hQ]; ring
      unfold gapθ
      rw [e1]
      field_simp
    have hdgap : gapθ s * z (i + 1) < d (i + 1) := by
      refine lt_of_mul_lt_mul_left ?_ hs0.le
      rw [hθ]
      have e1 : z (i + 1) / Q = z (i + 1) / (2 * Q) + z (i + 1) / (2 * Q) := by
        field_simp; ring
      linarith
    rcases hgap i (by omega) with h | h
    · have : d (i + 1) = z (i + 2) - z (i + 1) := rfl
      linarith
    · have h2 : L i ≤ e := hLe i (by omega) (by omega)
      have h3 : e ≤ ε * z (i + 1) := mul_le_mul_of_nonneg_right hηε hzpos.le
      have h4 : L i = z (i + 2 - s) + z (i + 1 - s) + c0 - z (i + 1) := rfl
      linarith
  -- the weighted sum
  set w : ℕ → ℝ := fun i => ∑ k ∈ range (s - 1), lam0 ^ k * z (i - k)
    + (lam0 ^ (s - 1) - 1) * z (i - (s - 1)) with hw
  have hlam1 : (1 : ℝ) ≤ lam0 := h1.le
  have hcoef : 0 ≤ lam0 ^ (s - 1) - 1 := by
    have := one_le_pow₀ (n := s - 1) hlam1
    linarith
  have es1 : s - 1 + 1 = s := by omega
  have hwS : ∀ i, w i = ∑ k ∈ range s, lam0 ^ k * z (i - k) - z (i - (s - 1)) := by
    intro i
    have h := sum_range_succ (fun k => lam0 ^ k * z (i - k)) (s - 1)
    rw [es1] at h
    simp only [hw]
    rw [h]
    ring
  have hwrec : ∀ i, s ≤ i → w (i + 1) = lam0 * w i + c0 - L i := by
    intro i hi
    have hS : ∑ k ∈ range s, lam0 ^ k * z (i + 1 - k)
        = z (i + 1) + lam0 * ∑ k ∈ range (s - 1), lam0 ^ k * z (i - k) := by
      have h := sum_range_succ' (fun k => lam0 ^ k * z (i + 1 - k)) (s - 1)
      rw [es1] at h
      rw [h, mul_sum, pow_zero, one_mul, Nat.sub_zero, add_comm]
      congr 1
      refine sum_congr rfl fun k _ => ?_
      have e : i + 1 - (k + 1) = i - k := by omega
      rw [e, pow_succ]
      ring
    have e1 : i + 1 - (s - 1) = i + 2 - s := by omega
    have e2 : i - (s - 1) = i + 1 - s := by omega
    have e3 : lam0 * lam0 ^ (s - 1) = lam0 + 1 := by
      rw [← pow_succ', es1, hroot]
    rw [hwS (i + 1), hS, e1]
    simp only [hw, hL, e2]
    linear_combination (-(z (i + 1 - s))) * e3
  have hwz : ∀ i, z i ≤ w i := by
    intro i
    have h := sum_range_succ' (fun k => lam0 ^ k * z (i - k)) (s - 1)
    rw [es1] at h
    have hlast : lam0 ^ (s - 1) * z (i - (s - 1))
        ≤ ∑ k ∈ range (s - 1), lam0 ^ (k + 1) * z (i - (k + 1)) := by
      have es4 : s - 2 + 1 = s - 1 := by omega
      have := single_le_sum (f := fun k => lam0 ^ (k + 1) * z (i - (k + 1)))
        (fun k _ => mul_nonneg (pow_nonneg (by linarith) _) (hz _))
        (show s - 2 ∈ range (s - 1) from mem_range.2 (by omega))
      simp only [es4] at this
      exact this
    have h2 : z (i - (s - 1)) ≤ lam0 ^ (s - 1) * z (i - (s - 1)) :=
      le_mul_of_one_le_left (hz _) (one_le_pow₀ hlam1)
    rw [hwS i, h, pow_zero, one_mul, Nat.sub_zero]
    linarith
  have hq1 : ∑ k ∈ range (s - 1), lam0 ^ k + (lam0 ^ (s - 1) - 1) = 1 / (lam0 - 1) := by
    have h := sum_range_succ (fun k => lam0 ^ k) (s - 1)
    rw [es1, geom_sum_eq (ne_of_gt h1), hroot] at h
    have hne : lam0 - 1 ≠ 0 := by intro h'; linarith
    have e : (lam0 + 1 - 1) / (lam0 - 1) = 1 / (lam0 - 1) + 1 := by field_simp; ring
    rw [e] at h
    linarith
  have hwle : ∀ i, w i ≤ z i / (lam0 - 1) := by
    intro i
    have h2 : ∑ k ∈ range (s - 1), lam0 ^ k * z (i - k) ≤ (∑ k ∈ range (s - 1), lam0 ^ k) * z i := by
      rw [sum_mul]
      exact sum_le_sum fun k _ =>
        mul_le_mul_of_nonneg_left (hmono (Nat.sub_le _ _)) (pow_nonneg (by linarith) _)
    have h3 := mul_le_mul_of_nonneg_left (hmono (Nat.sub_le i (s - 1))) hcoef
    have e : z i / (lam0 - 1)
        = (∑ k ∈ range (s - 1), lam0 ^ k) * z i + (lam0 ^ (s - 1) - 1) * z i := by
      rw [← add_mul, hq1]; ring
    rw [e]
    simp only [hw]
    linarith
  have hwmono : Monotone w := by
    intro i j hij
    simp only [hw]
    refine add_le_add (sum_le_sum fun k _ => ?_) ?_
    · exact mul_le_mul_of_nonneg_left (hmono (Nat.sub_le_sub_right hij _)) (pow_nonneg (by linarith) _)
    · exact mul_le_mul_of_nonneg_left (hmono (Nat.sub_le_sub_right hij _)) hcoef
  have hwn : ∀ a, J ≤ a → s ≤ a → ∀ n, w (a + n)
      ≤ lam0 ^ n * w a + c0 * ∑ k ∈ range n, lam0 ^ k - ∑ k ∈ range n, L (a + k) := by
    intro a haJ has n
    induction n with
    | zero => simp
    | succ n ih =>
      have h := hwrec (a + n) (by omega)
      have e : a + (n + 1) = a + n + 1 := by ring
      rw [e, h, sum_range_succ (fun k => L (a + k)) n, geom_sum_succ, pow_succ']
      have h2 := mul_le_mul_of_nonneg_left ih (show 0 ≤ lam0 by linarith)
      have h3 : ∑ k ∈ range n, L (a + k) ≤ lam0 * ∑ k ∈ range n, L (a + k) :=
        le_mul_of_one_le_left (sum_nonneg fun k _ => hL0 _ (by omega)) hlam1
      have e2 : lam0 * (lam0 ^ n * w a + c0 * ∑ k ∈ range n, lam0 ^ k - ∑ k ∈ range n, L (a + k))
          = lam0 * lam0 ^ n * w a + c0 * (lam0 * ∑ k ∈ range n, lam0 ^ k)
            - lam0 * ∑ k ∈ range n, L (a + k) := by ring
      rw [e2] at h2
      have e3 : c0 * (lam0 * ∑ i ∈ range n, lam0 ^ i + 1)
          = c0 * (lam0 * ∑ i ∈ range n, lam0 ^ i) + c0 := by ring
      rw [e3]
      linarith
  have hblock : ∀ i, I ≤ i → w (i + 1 - s ^ 2 + J2) ≤ ρ * w (i + 1 - s ^ 2) := by
    intro i hi
    set a : ℕ := i + 1 - s ^ 2 with ha
    have haJ : J ≤ a := by omega
    have has : s ≤ a := by omega
    have h := hwn a haJ has J2
    obtain ⟨k, hk, hLk⟩ := hloss i hi
    have h2 : η * z (i + 1) ≤ ∑ k ∈ range J2, L (a + k) :=
      le_trans hLk (single_le_sum (f := fun k => L (a + k)) (fun j _ => hL0 _ (by omega)) hk)
    have h3 : (lam0 - 1) * w a ≤ z (i + 1) := by
      have h4 := le_trans (hwle a) (div_le_div_of_nonneg_right (hmono (show a ≤ i + 1 by omega))
        (by linarith : (0 : ℝ) ≤ lam0 - 1))
      rw [le_div_iff₀ (by linarith : (0 : ℝ) < lam0 - 1)] at h4
      linarith
    have h5 := mul_le_mul_of_nonneg_left h3 hη0.le
    have h6 : c2 ≤ Δ * w a := by
      have a1 : T ≤ w a := le_trans (le_trans hTJ (hmono haJ)) (hwz a)
      have a2 : c2 / Δ ≤ w a := le_trans hT2 a1
      rw [div_le_iff₀ hΔ0] at a2
      linarith
    have e : ρ * w a = lam0 ^ J2 * w a - Δ * w a := by rw [hρ]; ring
    have e2 : η * ((lam0 - 1) * w a) = 2 * (Δ * w a) := by rw [hΔ]; ring
    linarith
  set a0 : ℕ := J + s + 3 with ha0
  have hiter : ∀ k, w (a0 + J2 * k) ≤ ρ ^ k * w a0 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      set i : ℕ := a0 + J2 * k + s ^ 2 - 1 with hi
      have hIi : I ≤ i := by omega
      have e1 : i + 1 - s ^ 2 = a0 + J2 * k := by omega
      have h := hblock i hIi
      rw [e1] at h
      have e2 : a0 + J2 * (k + 1) = a0 + J2 * k + J2 := by ring
      rw [e2, pow_succ', mul_assoc]
      exact le_trans h (mul_le_mul_of_nonneg_left ih (by linarith))
  set W : ℝ := 2 ^ (s + 3) * (2 * T + 2 * c0) / (lam0 - 1) with hW
  have hza0 : z a0 ≤ 2 ^ (s + 3) * (2 * T + 2 * c0) := by
    have h := hdbl (s + 3) J le_rfl
    have e : J + (s + 3) = a0 := by omega
    rw [e] at h
    have h2 : (2 : ℝ) ^ (s + 3) * (z J + c0) ≤ 2 ^ (s + 3) * (2 * T + 2 * c0) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    linarith
  have hwa0 : w a0 ≤ W :=
    le_trans (hwle a0) (div_le_div_of_nonneg_right hza0 (by linarith : (0 : ℝ) ≤ lam0 - 1))
  have hW0 : 0 ≤ W := le_trans (le_trans (hz a0) (hwz a0)) hwa0
  intro m
  rcases le_or_gt m a0 with hm | hm
  · have h2 : z m ≤ W := le_trans (hmono hm) (le_trans (hwz a0) hwa0)
    exact le_trans h2 (le_mul_of_one_le_left hW0 (one_le_pow₀ hμ1.le))
  · set k : ℕ := (m - a0) / J2 + 1 with hk
    have hJ2pos : 0 < J2 := Nat.pos_of_ne_zero hJ20
    have hdm := Nat.div_add_mod (m - a0) J2
    have hml := Nat.mod_lt (m - a0) hJ2pos
    have ek : J2 * k = J2 * ((m - a0) / J2) + J2 := by rw [hk]; ring
    have h2 : m ≤ a0 + J2 * k := by omega
    have h3 : J2 * k ≤ m + J2 := by omega
    have h4 : z m ≤ w (a0 + J2 * k) := le_trans (hmono h2) (hwz _)
    have h5 : ρ ^ k = μ ^ (J2 * k) := by rw [pow_mul, hμJ]
    have h6 : μ ^ (J2 * k) ≤ μ ^ (m + J2) := pow_le_pow_right₀ hμ1.le h3
    refine le_trans h4 (le_trans (hiter k) ?_)
    rw [h5]
    exact mul_le_mul h6 hwa0 (le_trans (hz a0) (hwz a0)) (pow_nonneg (by linarith) _)

/-- From a bound for the `M+1`-st height to a bound for the number of marks. -/
lemma count_bound {lam W : ℝ} {K n M : ℕ} (h1 : 1 < lam) (hW : 0 < W) (hn : 1 ≤ n)
    (h : (n : ℝ) * log 2 < lam ^ (M + 1 + K) * W) :
    log n / log lam - (-(log (log 2) / log lam) + log W / log lam + ((K : ℝ) + 1)) ≤ (M : ℝ) := by
  have hlog2 : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hloglam : 0 < log lam := log_pos h1
  have h2 := log_lt_log (mul_pos (by linarith) hlog2) h
  rw [log_mul (by linarith : (n : ℝ) ≠ 0) hlog2.ne',
    log_mul (pow_pos (by linarith : (0 : ℝ) < lam) _).ne' hW.ne', log_pow] at h2
  have e : log n / log lam - (-(log (log 2) / log lam) + log W / log lam + ((K : ℝ) + 1))
      = (log n + log (log 2) - log W) / log lam - ((K : ℝ) + 1) := by ring
  rw [e, sub_le_iff_le_add, div_le_iff₀ hloglam]
  have e2 : ((M + 1 + K : ℕ) : ℝ) = (M : ℝ) + ((K : ℝ) + 1) := by push_cast; ring
  rw [e2] at h2
  linarith

/-! ## The marks of all the bases -/

set_option maxHeartbeats 2000000 in
-- the enumeration of the marks of all the bases
lemma setup {s : ℕ} (hs : 2 ≤ s) (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t)
    (hco : Pairwise fun a b => Nat.Coprime (l a) (l b)) {δ : ℝ} (hδ : 0 < δ) {ξ : ℝ}
    (hξ : Irrational ξ) (hdist : ∀ z : ℤ, δ ≤ |ξ - z / ∏ t, ((l t : ℝ) - 1)|)
    (α : Fin s → ℕ → ℚ) (hα : ∀ t, Approx (l t) ξ (α t)) (G P c0 : ℝ)
    (hG : G = ∏ t, ((l t : ℝ) - 1)) (hP : P = ∑ t, (l t : ℝ)) (hc0 : c0 = log (2 * G * P)) :
    ∃ v : ℕ → ℕ, StrictMono v ∧ v 0 = 1 ∧ (∀ i, i + 1 ≤ v i) ∧ (v 1 : ℝ) ≤ P / δ ∧
      (∀ i, 1 ≤ i → P / δ < v (i + 1) →
        log (v (i + 1)) ≤ log (v (i + 2 - s)) + log (v (i + 1 - s)) + c0) ∧
      (∀ ε Z θ : ℝ, (∀ w o : Fin s, w ≠ o → ∀ (N M f : ℤ) (a m : ℕ) (z : ℝ), N ≠ 0 → M ≠ 0 → f ≠ 0 →
          N * (l w : ℤ) ^ a + f * (l o : ℤ) ^ m = M → |(f : ℝ)| ≤ 2 * G * P →
          |(N : ℝ)| ≤ exp (ε * z + 2 * G * P) →
          |(M : ℝ)| ≤ exp (2 * G * P - θ * z) * (l o : ℝ) ^ m →
          (a : ℝ) * log (l w) ≤ z → (m : ℝ) * log (l o) ≤ z → z < Z) →
        0 ≤ ε → ε ≤ θ → ∀ i, 1 ≤ i → Z ≤ log (v (i + 1)) → P / δ < v (i + 1) →
          log (v (i + 2)) ≤ (1 + θ) * log (v (i + 1)) ∨
          ε * log (v (i + 1))
            < log (v (i + 2 - s)) + log (v (i + 1 - s)) + c0 - log (v (i + 1))) ∧
      (∀ n M : ℕ, (∀ i, 1 ≤ i → i ≤ M → v i ≤ 2 ^ n) → M ≤ ∑ t, (marks (α t) n).card) := by
  haveI : Nonempty (Fin s) := ⟨⟨0, by omega⟩⟩
  have hlR : ∀ t, (2 : ℝ) ≤ l t := fun t => by exact_mod_cast hl t
  have hlP : ∀ t, (l t : ℝ) ≤ P := fun t => by
    rw [hP]
    exact single_le_sum (f := fun t => (l t : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ t)
  have hP2 : 2 ≤ P := le_trans (hlR ⟨0, by omega⟩) (hlP _)
  have hG1 : 1 ≤ G := by
    rw [hG]
    refine prod_induction _ (fun x : ℝ => 1 ≤ x) (fun a b ha hb => one_le_mul_of_one_le_of_one_le ha hb)
      le_rfl fun t _ => ?_
    have := hlR t
    linarith
  have hGP : 1 ≤ 2 * G * P := by nlinarith
  have hc00 : 0 ≤ c0 := by rw [hc0]; exact log_nonneg hGP
  have hc0K : c0 ≤ 2 * G * P := by
    rw [hc0]
    refine le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith)
  have hexpc0 : exp c0 = 2 * G * P := by rw [hc0, exp_log (by linarith)]
  -- the integer heights of the marks
  set S : ℕ → Prop := fun V => V = 1 ∨ ∃ t k, IsMark (α t) k ∧ V = l t ^ k with hS
  have hSinf : (setOf S).Infinite := by
    refine Set.infinite_of_forall_exists_gt fun a => ?_
    set t0 : Fin s := ⟨0, by omega⟩
    obtain ⟨k, hk, hm⟩ := exists_mark_gt (hl t0) hξ (hα t0) a
    refine ⟨l t0 ^ k, Or.inr ⟨t0, k, hm, rfl⟩, lt_trans hk ?_⟩
    exact Nat.lt_pow_self (by have := hl t0; omega)
  set v : ℕ → ℕ := Nat.nth S with hv
  have hvmono : StrictMono v := Nat.nth_strictMono hSinf
  have hvS : ∀ i, S (v i) := fun i => Nat.nth_mem_of_infinite hSinf i
  have hpow2 : ∀ t k, 1 ≤ k → 2 ≤ l t ^ k := fun t k hk =>
    le_trans (hl t) (Nat.le_self_pow (by omega) _)
  have hS1 : ∀ x, S x → 1 ≤ x := by
    rintro x (h | ⟨t, k, hm, h⟩)
    · omega
    · have := hpow2 t k hm.1; omega
  have hv0 : v 0 = 1 := by
    rw [hv, Nat.nth_zero]
    refine le_antisymm (Nat.sInf_le (show (1 : ℕ) ∈ setOf S from Or.inl rfl)) ?_
    exact le_csInf hSinf.nonempty fun x hx => hS1 x hx
  have hv2 : ∀ i, 1 ≤ i → 2 ≤ v i := by
    intro i hi
    have := hvmono (show 0 < i by omega)
    rw [hv0] at this; omega
  have hvge : ∀ i, i + 1 ≤ v i := by
    intro i
    induction i with
    | zero => rw [hv0]
    | succ i ih =>
      have h2' : v i < v (i + 1) := hvmono (Nat.lt_succ_self i)
      omega
  have hvpos : ∀ i, (0 : ℝ) < v i := fun i => by
    exact_mod_cast (show 0 < v i by have := hvge i; omega)
  have hidx : ∀ x, S x → ∃ j, v j = x := by
    intro x hx
    classical
    exact ⟨Nat.count S x, Nat.nth_count hx⟩
  have hnext : ∀ i x, S x → v i < x → v (i + 1) ≤ x := by
    intro i x hx hlt
    obtain ⟨j, rfl⟩ := hidx x hx
    exact hvmono.monotone (hvmono.lt_iff_lt.1 hlt)
  have hdata : ∀ i, 1 ≤ i → ∃ t : Fin s, ∃ k, IsMark (α t) k ∧ v i = l t ^ k := by
    intro i hi
    rcases hvS i with h | h
    · have := hv2 i hi; omega
    · exact h
  have huniq : ∀ (t t' : Fin s) (k j : ℕ), 1 ≤ k → l t ^ k = l t' ^ j → t = t' := by
    intro t t' k j hk h
    by_contra hne
    have hc : Nat.Coprime (l t ^ k) (l t' ^ j) := (hco hne).pow _ _
    rw [← h, Nat.coprime_self] at hc
    have := hpow2 t k hk; omega
  choose! bt kk hmk hvk using hdata
  classical
  set kp : Fin s → ℕ → ℕ := fun t i => Nat.findGreatest
    (fun j => (j = 0 ∨ IsMark (α t) j) ∧ l t ^ j ≤ v i) (v i) with hkp
  have kp_spec : ∀ t i, (kp t i = 0 ∨ IsMark (α t) (kp t i)) ∧ l t ^ kp t i ≤ v i := by
    intro t i
    have h0 : (0 = 0 ∨ IsMark (α t) 0) ∧ l t ^ 0 ≤ v i :=
      ⟨Or.inl rfl, by rw [pow_zero]; have := hvge i; omega⟩
    exact Nat.findGreatest_spec (P := fun j => (j = 0 ∨ IsMark (α t) j) ∧ l t ^ j ≤ v i)
      (Nat.zero_le (v i)) h0
  have kp_max : ∀ t i j, IsMark (α t) j → l t ^ j ≤ v i → j ≤ kp t i := by
    intro t i j hj hle
    refine Nat.le_findGreatest ?_ ⟨Or.inr hj, hle⟩
    have : j < l t ^ j := Nat.lt_pow_self (by have := hl t; omega)
    omega
  have nm : ∀ t i j, IsMark (α t) j → l t ^ j < v (i + 1) → j ≤ kp t i := by
    intro t i j hj hlt
    refine kp_max t i j hj ?_
    by_contra h
    have := hnext i (l t ^ j) (Or.inr ⟨t, j, hj, rfl⟩) (not_le.1 h)
    omega
  have hclose : ∀ t i, |ξ - (α t (kp t i) : ℝ)| ≤ P / v (i + 1) := by
    intro t i
    exact le_trans (close_of_no_mark (hl t) (hα t) (hv2 (i + 1) (by omega)) (nm t i))
      (div_le_div_of_nonneg_right (hlP t) (hvpos _).le)
  -- the integer attached to two bases
  set Gq : ℚ := ∏ t, ((l t : ℚ) - 1) with hGq
  have hGqR : (Gq : ℝ) = G := by rw [hGq, hG]; push_cast; rfl
  have hl1q : ∀ t, (l t : ℚ) - 1 ≠ 0 := fun t h => by
    have : (2 : ℚ) ≤ l t := by exact_mod_cast hl t
    linarith
  have hsplit : ∀ a b : Fin s, a ≠ b → ∃ R : ℤ,
      Gq = ((l a : ℚ) - 1) * ((l b : ℚ) - 1) * (R : ℚ) := by
    intro a b hab
    refine ⟨∏ t ∈ (univ.erase a).erase b, ((l t : ℤ) - 1), ?_⟩
    have h1 := mul_prod_erase univ (fun t => (l t : ℚ) - 1) (mem_univ a)
    have h2 := mul_prod_erase (univ.erase a) (fun t => (l t : ℚ) - 1)
      (mem_erase.2 ⟨hab.symm, mem_univ b⟩)
    rw [hGq, ← h1, ← h2]
    push_cast
    ring
  have hint : ∀ a b : Fin s, a ≠ b → ∀ k m : ℕ, ∃ N : ℤ,
      (N : ℚ) = Gq * (l a : ℚ) ^ k * (l b : ℚ) ^ m * (α a k - α b m) := by
    intro a b hab k m
    obtain ⟨r, hr⟩ := (hα a).num k
    obtain ⟨s', hs'⟩ := (hα b).num m
    obtain ⟨N, hN⟩ := anchor_int (hl a) (hl b) hr hs'
    obtain ⟨R, hR⟩ := hsplit a b hab
    refine ⟨N * R, ?_⟩
    push_cast
    rw [hN, hR]
    ring
  have hnz : ∀ a b : Fin s, a ≠ b → ∀ (k m V : ℕ), 0 < V → P / δ < V →
      |ξ - (α a k : ℝ)| ≤ P / V → ∀ N : ℤ,
      (N : ℚ) = Gq * (l a : ℚ) ^ k * (l b : ℚ) ^ m * (α a k - α b m) → N ≠ 0 := by
    intro a b hab k m V hV hbig hc N hN h0
    have heq : α a k = α b m := by
      rw [h0, Int.cast_zero] at hN
      have hne : Gq * (l a : ℚ) ^ k * (l b : ℚ) ^ m ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero ?_ (pow_ne_zero _ ?_)) (pow_ne_zero _ ?_)
        · rw [hGq]; exact prod_ne_zero_iff.2 fun t _ => hl1q t
        · exact_mod_cast (show l a ≠ 0 by have := hl a; omega)
        · exact_mod_cast (show l b ≠ 0 by have := hl b; omega)
      exact sub_eq_zero.1 ((mul_eq_zero.1 hN.symm).resolve_left hne)
    obtain ⟨r, hr⟩ := (hα a).num k
    obtain ⟨s', hs'⟩ := (hα b).num m
    rw [← heq] at hs'
    obtain ⟨y, hy⟩ := common_value (hl a) (hl b) (hco hab) hr hs'
    obtain ⟨R, hR⟩ := hsplit a b hab
    have hR0 : (R : ℚ) ≠ 0 := by
      intro h
      rw [h, mul_zero] at hR
      rw [hGq] at hR
      exact (prod_ne_zero_iff.2 fun t _ => hl1q t) hR
    have h2 : α a k = ((y * R : ℤ) : ℚ) / Gq := by
      rw [hy, hR]
      push_cast
      rw [mul_div_mul_right _ _ hR0]
    have h3 : (α a k : ℝ) = ((y * R : ℤ) : ℝ) / G := by
      have := congrArg (fun q : ℚ => (q : ℝ)) h2
      simp only [Rat.cast_div, Rat.cast_intCast] at this
      rw [this, hGqR]
    have h4 := hdist (y * R)
    rw [← hG, ← h3] at h4
    have h5 := le_trans h4 hc
    have hVR : (0 : ℝ) < V := by exact_mod_cast hV
    rw [le_div_iff₀ hVR] at h5
    rw [div_lt_iff₀ hδ] at hbig
    linarith
  have hsize : ∀ (a b : Fin s) (k m V : ℕ), 0 < V → |ξ - (α a k : ℝ)| ≤ P / V →
      |ξ - (α b m : ℝ)| ≤ P / V → ∀ N : ℤ,
      (N : ℚ) = Gq * (l a : ℚ) ^ k * (l b : ℚ) ^ m * (α a k - α b m) →
      |(N : ℝ)| * V ≤ 2 * G * P * (l a : ℝ) ^ k * (l b : ℝ) ^ m := by
    intro a b k m V hV h1 h2 N hN
    have hVR : (0 : ℝ) < V := by exact_mod_cast hV
    have e : (N : ℝ) = G * (l a : ℝ) ^ k * (l b : ℝ) ^ m * ((α a k : ℝ) - (α b m : ℝ)) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) hN
      simp only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_sub, Rat.cast_pow, Rat.cast_natCast]
        at this
      rw [this, hGqR]
    have hd : |(α a k : ℝ) - (α b m : ℝ)| ≤ 2 * P / V := by
      have h3 := abs_sub_le (α a k : ℝ) ξ (α b m : ℝ)
      rw [abs_sub_comm (α a k : ℝ) ξ] at h3
      have e2 : 2 * P / (V : ℝ) = P / V + P / V := by ring
      linarith
    have h4 : 0 ≤ G * (l a : ℝ) ^ k * (l b : ℝ) ^ m := by
      have : (0 : ℝ) ≤ G := by linarith
      positivity
    rw [e, abs_mul, abs_of_nonneg h4]
    have h5 := mul_le_mul_of_nonneg_left hd h4
    have h6 := mul_le_mul_of_nonneg_right h5 hVR.le
    refine le_trans h6 (le_of_eq ?_)
    field_simp
  -- the two bases with the oldest marks
  set u : Fin s → ℕ → ℕ := fun t i => l t ^ kp t i with hu
  have hu1 : ∀ t i, 1 ≤ u t i := fun t i => Nat.one_le_pow _ _ (by have := hl t; omega)
  have hupos : ∀ t i, (0 : ℝ) < u t i := fun t i => by
    exact_mod_cast (show 0 < u t i by have := hu1 t i; omega)
  have hSu : ∀ t i, S (u t i) := by
    intro t i
    rcases (kp_spec t i).1 with h | h
    · left
      show l t ^ kp t i = 1
      rw [h, pow_zero]
    · exact Or.inr ⟨t, _, h, rfl⟩
  have hpigeon : ∀ (i c : ℕ) (A : Finset (Fin s)), (∀ t ∈ A, v c < u t i) → A.card ≤ i - c := by
    intro i c A hA
    choose idx hidx' using fun t => hidx (u t i) (hSu t i)
    have hbig : ∀ t ∈ A, 2 ≤ u t i := by
      intro t ht
      have := hA t ht
      have := hvge c
      omega
    have h := Finset.card_le_card_of_injOn (s := A) (t := Ioc c i) idx (fun t ht => by
      rw [mem_coe] at ht
      rw [mem_coe, mem_Ioc]
      refine ⟨hvmono.lt_iff_lt.1 ?_, hvmono.le_iff_le.1 ?_⟩
      · rw [hidx' t]; exact hA t ht
      · rw [hidx' t]; exact (kp_spec t i).2) (fun a ha b hb hab => by
      rw [mem_coe] at ha hb
      have h1 : u a i = u b i := by rw [← hidx' a, ← hidx' b, hab]
      refine huniq a b (kp a i) (kp b i) ?_ h1
      by_contra h0
      have h2 : kp a i = 0 := by omega
      have h3 := hbig a ha
      simp only [hu, h2, pow_zero] at h3
      omega)
    rwa [Nat.card_Ioc] at h
  have htwo : ∀ i, ∃ a b : Fin s, a ≠ b ∧ u a i ≤ v (i + 1 - s) ∧ u b i ≤ v (i + 2 - s) := by
    intro i
    obtain ⟨a, -, ha⟩ := exists_min_image univ (fun t => u t i) univ_nonempty
    have hne : (univ.erase a).Nonempty := by
      rw [← card_pos, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
      omega
    obtain ⟨b, hb, hbmin⟩ := exists_min_image (univ.erase a) (fun t => u t i) hne
    refine ⟨a, b, (ne_of_mem_erase hb).symm, ?_, ?_⟩
    · by_contra h
      rw [not_le] at h
      have h1 := hpigeon i (i + 1 - s) univ fun t _ => lt_of_lt_of_le h (ha t (mem_univ t))
      rw [card_univ, Fintype.card_fin] at h1
      omega
    · by_contra h
      rw [not_le] at h
      have h1 := hpigeon i (i + 2 - s) (univ.erase a) fun t ht => lt_of_lt_of_le h (hbmin t ht)
      rw [card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin] at h1
      omega
  have hlogu : ∀ t i j, u t i ≤ v j → log (u t i) ≤ log (v j) := fun t i j h =>
    log_le_log (hupos t i) (by exact_mod_cast h)
  have hlogupow : ∀ t i, log (u t i) = (kp t i : ℝ) * log (l t) := by
    intro t i
    simp only [hu]
    rw [Nat.cast_pow, log_pow]
  -- the logarithm of a product
  have hlogbound : ∀ (N : ℤ), N ≠ 0 → ∀ x y V : ℝ, 0 < x → 0 < y → 0 < V →
      |(N : ℝ)| * V ≤ 2 * G * P * x * y → log |(N : ℝ)| ≤ c0 + log x + log y - log V := by
    intro N hN x y V hx hy hV h
    have hN1 : (1 : ℝ) ≤ |(N : ℝ)| := by exact_mod_cast Int.one_le_abs hN
    have h2GP : (0 : ℝ) < 2 * G * P := by linarith
    have h1 := log_le_log (mul_pos (by linarith) hV) h
    rw [log_mul (by linarith : |(N : ℝ)| ≠ 0) hV.ne', log_mul (mul_pos h2GP hx).ne' hy.ne',
      log_mul h2GP.ne' hx.ne', ← hc0] at h1
    linarith
  refine ⟨v, hvmono, hv0, hvge, ?_, ?_, ?_, ?_⟩
  · -- the first mark is early
    set t0 : Fin s := ⟨0, by omega⟩
    have hbase : |ξ - (α t0 0 : ℝ)| ≤ P / v 1 := by
      refine le_trans (close_of_no_mark (hl t0) (hα t0) (hv2 1 le_rfl) fun j hj hlt => ?_)
        (div_le_div_of_nonneg_right (hlP t0) (hvpos 1).le)
      have h1 := hnext 0 _ (Or.inr ⟨t0, j, hj, rfl⟩) (by rw [hv0]; have := hpow2 t0 j hj.1; omega)
      simp only [Nat.zero_add] at h1
      omega
    obtain ⟨r, hr⟩ := (hα t0).num 0
    set R : ℤ := ∏ t ∈ univ.erase t0, ((l t : ℤ) - 1) with hRdef
    have hR : Gq = ((l t0 : ℚ) - 1) * (R : ℚ) := by
      have h1 := mul_prod_erase univ (fun t => (l t : ℚ) - 1) (mem_univ t0)
      rw [hGq, ← h1, hRdef]
      push_cast
      rfl
    have hR0 : (R : ℚ) ≠ 0 := by
      intro h
      rw [h, mul_zero, hGq] at hR
      exact (prod_ne_zero_iff.2 fun t _ => hl1q t) hR
    have h2 : α t0 0 = ((r * R : ℤ) : ℚ) / Gq := by
      rw [hr, hR, pow_zero, one_mul]
      push_cast
      rw [mul_div_mul_right _ _ hR0]
    have h3 : (α t0 0 : ℝ) = ((r * R : ℤ) : ℝ) / G := by
      have := congrArg (fun q : ℚ => (q : ℝ)) h2
      simp only [Rat.cast_div, Rat.cast_intCast] at this
      rw [this, hGqR]
    have h4 := hdist (r * R)
    rw [← hG, ← h3] at h4
    have h5 := le_trans h4 hbase
    rw [le_div_iff₀ (hvpos 1)] at h5
    rw [le_div_iff₀ hδ]
    linarith
  · -- the elementary recursion
    intro i hi hbig
    obtain ⟨a, b, hab, ha, hb⟩ := htwo i
    obtain ⟨N, hN⟩ := hint a b hab (kp a i) (kp b i)
    have hV : 0 < v (i + 1) := by have := hvge (i + 1); omega
    have hN0 := hnz a b hab _ _ _ hV hbig (hclose a i) N hN
    have h1 := hsize a b _ _ _ hV (hclose a i) (hclose b i) N hN
    have h2 := hlogbound N hN0 _ _ _ (pow_pos (by have := hlR a; linarith) _)
      (pow_pos (by have := hlR b; linarith) _) (hvpos (i + 1)) h1
    have h3 : 0 ≤ log |(N : ℝ)| := log_nonneg (by exact_mod_cast Int.one_le_abs hN0)
    rw [log_pow, log_pow, ← hlogupow a i, ← hlogupow b i] at h2
    have h4 := hlogu a i _ ha
    have h5 := hlogu b i _ hb
    linarith
  · -- a small slack is followed by a small gap
    intro ε Z θ hsm hε0 hεθ i hi hZ hbig
    by_contra hcon
    push Not at hcon
    obtain ⟨hgapc, hLc⟩ := hcon
    set zz : ℝ := log (v (i + 1)) with hzz
    have hzz0 : 0 ≤ zz := log_nonneg (by
      exact_mod_cast (show 1 ≤ v (i + 1) by have := hvge (i + 1); omega))
    have hθ0 : 0 ≤ θ := le_trans hε0 hεθ
    have hzz2 : zz ≤ log (v (i + 2)) := log_le_log (hvpos _)
      (by exact_mod_cast (hvmono (Nat.lt_succ_self (i + 1))).le)
    have hV1 : 0 < v (i + 1) := by have := hvge (i + 1); omega
    have hV2 : 0 < v (i + 2) := by have := hvge (i + 2); omega
    have hbig2 : P / δ < v (i + 2) :=
      lt_trans hbig (by exact_mod_cast hvmono (Nat.lt_succ_self (i + 1)))
    obtain ⟨a, b, hab, ha, hb⟩ := htwo i
    have hslack : c0 + log (u a i) + log (u b i) - zz ≤ ε * zz := by
      have h4 := hlogu a i _ ha
      have h5 := hlogu b i _ hb
      linarith
    obtain ⟨hmw, hvw⟩ : IsMark (α (bt (i + 1))) (kk (i + 1)) ∧ v (i + 1) = l (bt (i + 1)) ^ kk (i + 1) :=
      ⟨hmk (i + 1) (by omega), hvk (i + 1) (by omega)⟩
    set w : Fin s := bt (i + 1) with hwdef
    -- the marks of a base other than `w` stay where they are
    have hstay : ∀ t, t ≠ w → |ξ - (α t (kp t i) : ℝ)| ≤ P / v (i + 2) := by
      intro t ht
      refine le_trans (close_of_no_mark (hl t) (hα t) (hv2 (i + 2) (by omega)) fun j hj hlt => ?_)
        (div_le_div_of_nonneg_right (hlP t) (hvpos _).le)
      refine nm t i j hj ?_
      have h1 : l t ^ j ≤ v (i + 1) := by
        by_contra h
        have := hnext (i + 1) _ (Or.inr ⟨t, j, hj, rfl⟩) (not_le.1 h)
        have e : i + 1 + 1 = i + 2 := by ring
        rw [e] at this
        omega
      refine lt_of_le_of_ne h1 fun h => ?_
      rw [hvw] at h
      exact ht (huniq t w j _ hj.1 h)
    by_cases hw : w = a ∨ w = b
    · -- the next mark belongs to one of the two bases
      obtain ⟨o, howne, hpair⟩ : ∃ o, w ≠ o ∧
          log (u w i) + log (u o i) = log (u a i) + log (u b i) := by
        rcases hw with h | h
        · exact ⟨b, h ▸ hab, by rw [h]⟩
        · exact ⟨a, h ▸ hab.symm, by rw [h, add_comm]⟩
      set k := kp w i with hk
      set k' := kk (i + 1) with hk'
      set m := kp o i with hm
      have hkk' : k < k' := by
        have h1 : l w ^ k < l w ^ k' := by
          rw [← hvw]
          exact lt_of_le_of_lt (kp_spec w i).2 (hvmono (Nat.lt_succ_self i))
        exact (Nat.pow_lt_pow_iff_right (by have := hl w; omega)).1 h1
      have hconst : α w (k' - 1) = α w k := by
        refine const_of_no_mark _ (by omega) fun j h1 h2 hmj => ?_
        have h3 : l w ^ j < v (i + 1) := by
          rw [hvw]
          exact (Nat.pow_lt_pow_iff_right (by have := hl w; omega)).2
            (by have := hmw.1; omega)
        have := nm w i j hmj h3
        omega
      obtain ⟨e, he, hstep⟩ := (hα w).step k' hmw.1
      rw [hconst] at hstep
      have he0 : e ≠ 0 := by
        intro h
        rw [h, Int.cast_zero, zero_div, sub_eq_zero] at hstep
        exact hmw.2 (by rw [hconst]; exact hstep)
      have hclosew : |ξ - (α w k' : ℝ)| ≤ P / v (i + 2) := by
        refine le_trans (close_of_no_mark (hl w) (hα w) (hv2 (i + 2) (by omega)) fun j hj hlt => ?_)
          (div_le_div_of_nonneg_right (hlP w) (hvpos _).le)
        have h1 : l w ^ j ≤ v (i + 1) := by
          by_contra h
          have := hnext (i + 1) _ (Or.inr ⟨w, j, hj, rfl⟩) (not_le.1 h)
          have e : i + 1 + 1 = i + 2 := by ring
          rw [e] at this
          omega
        rw [hvw] at h1
        exact (Nat.pow_le_pow_iff_right (by have := hl w; omega)).1 h1
      have hclosew1 : |ξ - (α w k' : ℝ)| ≤ P / v (i + 1) :=
        le_trans hclosew (div_le_div_of_nonneg_left (by linarith) (hvpos _)
          (by exact_mod_cast (hvmono (Nat.lt_succ_self (i + 1))).le))
      obtain ⟨N, hN⟩ := hint w o howne k m
      obtain ⟨M, hMv⟩ := hint w o howne k' m
      have hN0 := hnz w o howne _ _ _ hV1 hbig (hclose w i) N hN
      have hM0 := hnz w o howne _ _ _ hV2 hbig2 hclosew M hMv
      set R : ℤ := ∏ t ∈ univ.erase w, ((l t : ℤ) - 1) with hRdef
      have hR : Gq = ((l w : ℚ) - 1) * (R : ℚ) := by
        have h1 := mul_prod_erase univ (fun t => (l t : ℚ) - 1) (mem_univ w)
        rw [hGq, ← h1, hRdef]
        push_cast
        rfl
      have hR0 : R ≠ 0 := by
        rw [hRdef]
        refine prod_ne_zero_iff.2 fun t _ => ?_
        have := hl t
        omega
      set f : ℤ := e * R with hf
      have hf0 : f ≠ 0 := mul_ne_zero he0 hR0
      set a' : ℕ := k' - k with ha'
      have hid : N * (l w : ℤ) ^ a' + f * (l o : ℤ) ^ m = M := by
        have hq : (N : ℚ) * (l w : ℚ) ^ a' + (f : ℚ) * (l o : ℚ) ^ m = (M : ℚ) := by
          have hpow : (l w : ℚ) ^ k' = (l w : ℚ) ^ k * (l w : ℚ) ^ a' := by
            rw [← pow_add, ha', Nat.add_sub_cancel' hkk'.le]
          have hden : (((l w : ℚ) - 1) * (l w : ℚ) ^ k') ≠ 0 :=
            mul_ne_zero (hl1q w) (pow_ne_zero _
              (by exact_mod_cast (show l w ≠ 0 by have := hl w; omega)))
          have hs' : (α w k' - α w k) * (((l w : ℚ) - 1) * (l w : ℚ) ^ k') = (e : ℚ) := by
            rw [hstep]
            exact div_mul_cancel₀ _ hden
          rw [hpow] at hs'
          rw [hN, hMv, hf, hpow]
          push_cast
          rw [hR]
          linear_combination (-((R : ℚ) * (l o : ℚ) ^ m)) * hs'
        exact_mod_cast hq
      have hfK : |(f : ℝ)| ≤ 2 * G * P := by
        have hRR : G = ((l w : ℝ) - 1) * (R : ℝ) := by
          have h1 := congrArg (fun q : ℚ => (q : ℝ)) hR
          simp only [Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast, Rat.cast_one,
            Rat.cast_intCast] at h1
          rw [← hGqR]
          exact h1
        have hw1 : (0 : ℝ) < (l w : ℝ) - 1 := by have := hlR w; linarith
        have hRpos : (0 : ℝ) ≤ (R : ℝ) := by
          by_contra h
          rw [not_le] at h
          have := mul_neg_of_pos_of_neg hw1 h
          linarith
        have h2 : |(f : ℝ)| = |(e : ℝ)| * (R : ℝ) := by
          rw [hf]; push_cast
          rw [abs_mul, abs_of_nonneg hRpos]
        have h3 := mul_le_mul_of_nonneg_right he hRpos
        have h4 : ((l w : ℝ) - 1) ^ 2 * (R : ℝ) = ((l w : ℝ) - 1) * G := by rw [hRR]; ring
        have h5 : ((l w : ℝ) - 1) * G ≤ P * G :=
          mul_le_mul_of_nonneg_right (by have := hlP w; linarith) (by linarith)
        have h6 : 0 ≤ P * G := mul_nonneg (by linarith) (by linarith)
        rw [h2]
        linarith
      have hNs : |(N : ℝ)| ≤ exp (ε * zz + 2 * G * P) := by
        have h1 := hsize w o _ _ _ hV1 (hclose w i) (hclose o i) N hN
        have h2 := hlogbound N hN0 _ _ _ (pow_pos (by have := hlR w; linarith) _)
          (pow_pos (by have := hlR o; linarith) _) (hvpos (i + 1)) h1
        rw [log_pow, log_pow, ← hk, ← hm] at h2
        rw [← hlogupow w i, ← hlogupow o i] at h2
        have h3 : log |(N : ℝ)| ≤ ε * zz + 2 * G * P := by linarith
        have h4 := exp_le_exp.mpr h3
        rwa [exp_log (abs_pos.2 (by exact_mod_cast hN0))] at h4
      have hMs : |(M : ℝ)| ≤ exp (2 * G * P - θ * zz) * (l o : ℝ) ^ m := by
        have h1 := hsize w o _ _ _ hV2 hclosew (hstay o howne.symm) M hMv
        have h2 := hlogbound M hM0 _ _ _ (pow_pos (by have := hlR w; linarith) _)
          (pow_pos (by have := hlR o; linarith) _) (hvpos (i + 2)) h1
        have e1 : log ((l w : ℝ) ^ k') = zz := by
          simp only [hzz]
          rw [hvw, Nat.cast_pow]
        rw [e1] at h2
        have hlo : (0 : ℝ) < (l o : ℝ) ^ m := pow_pos (by have := hlR o; linarith) _
        have h3 : log |(M : ℝ)| ≤ (2 * G * P - θ * zz) + log ((l o : ℝ) ^ m) := by linarith
        have h4 := exp_le_exp.mpr h3
        rwa [exp_log (abs_pos.2 (by exact_mod_cast hM0)), exp_add, exp_log hlo] at h4
      have haz : (a' : ℝ) * log (l w) ≤ zz := by
        have e1 : zz = (k' : ℝ) * log (l w) := by
          simp only [hzz]
          rw [hvw, Nat.cast_pow, log_pow]
        rw [e1]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le k' k)
          (log_nonneg (by have := hlR w; linarith))
      have hmz : (m : ℝ) * log (l o) ≤ zz := by
        rw [← hlogupow o i]
        exact hlogu o i (i + 1) (le_trans (kp_spec o i).2 (hvmono (Nat.lt_succ_self i)).le)
      have := hsm w o howne N M f a' m zz hN0 hM0 hf0 hid hfK hNs hMs haz hmz
      linarith
    · -- the next mark belongs to a third base
      rw [not_or] at hw
      obtain ⟨N, hN⟩ := hint a b hab (kp a i) (kp b i)
      have hca := hstay a (Ne.symm hw.1)
      have hcb := hstay b (Ne.symm hw.2)
      have hN0 := hnz a b hab _ _ _ hV2 hbig2 hca N hN
      have h1 := hsize a b _ _ _ hV2 hca hcb N hN
      have h2 := hlogbound N hN0 _ _ _ (pow_pos (by have := hlR a; linarith) _)
        (pow_pos (by have := hlR b; linarith) _) (hvpos (i + 2)) h1
      have h3 : 0 ≤ log |(N : ℝ)| := log_nonneg (by exact_mod_cast Int.one_le_abs hN0)
      rw [log_pow, log_pow, ← hlogupow a i, ← hlogupow b i] at h2
      have h4 := mul_le_mul_of_nonneg_right hεθ hzz0
      linarith
  · -- counting
    intro n M hM
    have hmem : ∀ i ∈ Icc 1 M, kk i ∈ marks (α (bt i)) n := by
      intro i hi
      rw [mem_Icc] at hi
      have h1 := hmk i hi.1
      have h2' : l (bt i) ^ kk i ≤ l (bt i) ^ n := by
        rw [← hvk i hi.1]
        exact le_trans (hM i hi.1 hi.2) (Nat.pow_le_pow_left (hl _) n)
      have h4 : kk i ≤ n := (Nat.pow_le_pow_iff_right (by have := hl (bt i); omega)).1 h2'
      unfold marks
      rw [mem_filter, mem_Icc]
      exact ⟨⟨h1.1, h4⟩, h1.2⟩
    have hsum := card_eq_sum_card_fiberwise (s := Icc 1 M) (t := univ) (f := bt)
      (fun _ _ => mem_univ _)
    have hpart : ∀ t : Fin s, ((Icc 1 M).filter (fun i => bt i = t)).card ≤ (marks (α t) n).card := by
      intro t
      refine Finset.card_le_card_of_injOn kk (fun i hi => ?_) (fun i hi j hj hij => ?_)
      · rw [mem_coe, mem_filter] at hi
        rw [mem_coe, ← hi.2]
        exact hmem i hi.1
      · rw [mem_coe, mem_filter, mem_Icc] at hi hj
        have h1 := hvk i hi.1.1
        have h2' := hvk j hj.1.1
        rw [hi.2, hij] at h1
        rw [hj.2] at h2'
        exact hvmono.injective (h1.trans h2'.symm)
    have h := sum_le_sum (s := univ) fun t _ => hpart t
    rw [← hsum, Nat.card_Icc] at h
    omega

/-! ## The theorems -/

/-- The threshold index. -/
lemma first_index {s : ℕ} (hs : 2 ≤ s) {v : ℕ → ℕ} (hmono : StrictMono v) (hv0 : v 0 = 1)
    (hvge : ∀ i, i + 1 ≤ v i) {P δ c0 T : ℝ} (hPδ : 0 < P / δ) (hv1 : (v 1 : ℝ) ≤ P / δ)
    (hrec : ∀ i, 1 ≤ i → P / δ < v (i + 1) →
      log (v (i + 1)) ≤ log (v (i + 2 - s)) + log (v (i + 1 - s)) + c0)
    (hT1 : 1 ≤ T) (hTP : log (P / δ) + 1 ≤ T) :
    ∃ J : ℕ, 1 ≤ J ∧ T ≤ log (v J) ∧ log (v J) ≤ 2 * T + c0 ∧
      (∀ i, J ≤ i → P / δ < v (i + 1)) := by
  have hvpos : ∀ i, (0 : ℝ) < v i := fun i => by
    exact_mod_cast (show 0 < v i by have := hvge i; omega)
  have hzmono : Monotone fun i => log (v i) := fun i j h =>
    log_le_log (hvpos i) (by exact_mod_cast hmono.monotone h)
  have hbig_of : ∀ i, T ≤ log (v i) → P / δ < v i := by
    intro i hi
    exact (log_lt_log_iff hPδ (hvpos i)).1 (by linarith)
  have hunb : ∃ i, T ≤ log (v i) := by
    obtain ⟨i, hi⟩ := exists_nat_gt (exp T)
    refine ⟨i, ?_⟩
    have h1 : exp T ≤ (v i : ℝ) := by
      refine le_trans hi.le ?_
      exact_mod_cast (show i ≤ v i by have := hvge i; omega)
    have h2 := log_le_log (exp_pos T) h1
    rwa [log_exp] at h2
  classical
  set J := Nat.find hunb with hJ
  have hJspec : T ≤ log (v J) := Nat.find_spec hunb
  have hJmin : ∀ i, i < J → log (v i) < T := fun i hi => not_le.1 (Nat.find_min hunb hi)
  have h0 : log (v 0) < T := by rw [hv0]; simp; linarith
  have h1' : log (v 1) < T := by
    have := log_le_log (hvpos 1) hv1
    linarith
  have hJ2 : 2 ≤ J := by
    by_contra h
    rw [not_le] at h
    have : J = 0 ∨ J = 1 := by omega
    rcases this with h | h
    · rw [h] at hJspec; linarith
    · rw [h] at hJspec; linarith
  refine ⟨J, by omega, hJspec, ?_, fun i hi => ?_⟩
  · have hg := hrec (J - 1) (by omega) (by
      have e : J - 1 + 1 = J := by omega
      rw [e]; exact hbig_of J hJspec)
    have e1 : J - 1 + 1 = J := by omega
    have e2 : J - 1 + 2 - s = J + 1 - s := by omega
    have e3 : J - 1 + 1 - s = J - s := by omega
    rw [e2, e3, e1] at hg
    have a0 : log (v (J - 1)) < T := hJmin (J - 1) (by omega)
    have a1 : log (v (J + 1 - s)) ≤ log (v (J - 1)) := hzmono (by omega)
    have a2 : log (v (J - s)) ≤ log (v (J - 1)) := hzmono (by omega)
    linarith
  · refine hbig_of (i + 1) (le_trans hJspec (hzmono (by omega)))

/-- **Any number of bases, elementary bound.**  `lam0` is a root larger than `1` of `x ^ s = x + 1`. -/
theorem several_elem {s : ℕ} (hs : 2 ≤ s) (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t)
    (hco : Pairwise fun a b => Nat.Coprime (l a) (l b)) (lam0 : ℝ) (h1 : 1 < lam0)
    (hroot : lam0 ^ s = lam0 + 1) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ ξ : ℝ, Irrational ξ →
      (∀ z : ℤ, δ ≤ |ξ - z / ∏ t, ((l t : ℝ) - 1)|) →
      ∀ α : Fin s → ℕ → ℚ, (∀ t, Approx (l t) ξ (α t)) → ∀ n : ℕ, 1 ≤ n →
      log n / log lam0 - C ≤ ((∑ t, (marks (α t) n).card : ℕ) : ℝ) := by
  intro δ hδ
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
  set T : ℝ := max 1 (log (P / δ) + 1) with hT
  have hT1 : 1 ≤ T := le_max_left _ _
  have hTP : log (P / δ) + 1 ≤ T := le_max_right _ _
  set W : ℝ := 2 ^ s * (2 * T + 2 * c0) with hW
  have hW0 : 0 < W := by
    rw [hW]; exact mul_pos (by positivity) (by linarith)
  refine ⟨-(log (log 2) / log lam0) + log W / log lam0 + (((0 : ℕ) : ℝ) + 1),
    fun ξ hξ hdist α hα n hn => ?_⟩
  obtain ⟨v, hmono, hv0, hvge, hv1, hrec, -, hcount⟩ :=
    setup hs l hl hco hδ hξ hdist α hα G P c0 hG hP hc0
  have hvpos : ∀ i, (0 : ℝ) < v i := fun i => by
    exact_mod_cast (show 0 < v i by have := hvge i; omega)
  have hzmono : Monotone fun i => log (v i) := fun i j h =>
    log_le_log (hvpos i) (by exact_mod_cast hmono.monotone h)
  have hz0 : ∀ i, 0 ≤ log (v i) := fun i => log_nonneg (by
    exact_mod_cast (show 1 ≤ v i by have := hvge i; omega))
  obtain ⟨J, hJ1, -, hJle, hbig⟩ := first_index hs hmono hv0 hvge
    (div_pos (by linarith) hδ) hv1 hrec hT1 hTP
  have hgrow := growth_elem hs h1 hroot (z := fun i => log (v i)) (c0 := c0) (T := T) (J := J)
    hc00 hzmono hz0 hJle (fun i hi => hrec i (by omega) (hbig i hi))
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
  have h := count_bound (K := 0) (M := M) h1 hW0 hn (lt_of_lt_of_le hzV (hgrow (M + 1)))
  exact le_trans h (by exact_mod_cast hc)

/-- **Any number of bases, beyond the elementary bound.** -/
theorem several_golden (hM : Matveev) {s : ℕ} (hs : 2 ≤ s) (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t)
    (hco : Pairwise fun a b => Nat.Coprime (l a) (l b)) (lam0 : ℝ) (h1 : 1 < lam0)
    (hroot : lam0 ^ s = lam0 + 1) :
    ∃ lam : ℝ, 1 < lam ∧ lam < lam0 ∧ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ ξ : ℝ, Irrational ξ →
      (∀ z : ℤ, δ ≤ |ξ - z / ∏ t, ((l t : ℝ) - 1)|) →
      ∀ α : Fin s → ℕ → ℚ, (∀ t, Approx (l t) ξ (α t)) → ∀ n : ℕ, 1 ≤ n →
      log n / log lam - C ≤ ((∑ t, (marks (α t) n).card : ℕ) : ℝ) := by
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
  refine ⟨μ, hμ1, hμlam, fun δ hδ => ?_⟩
  set T : ℝ := max (max 1 (log (P / δ) + 1)) (max T0 Z) with hT
  have hT1 : 1 ≤ T := le_trans (le_max_left _ _) (le_max_left _ _)
  have hTP : log (P / δ) + 1 ≤ T := le_trans (le_max_right _ _) (le_max_left _ _)
  have hTT0 : T0 ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have hTZ : Z ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
  set W : ℝ := 2 ^ (s + 3) * (2 * T + 2 * c0) / (lam0 - 1) with hW
  have hW0 : 0 < W := by
    rw [hW]; exact div_pos (mul_pos (by positivity) (by linarith)) (by linarith)
  refine ⟨-(log (log 2) / log μ) + log W / log μ + (((s ^ 2 + 1 : ℕ) : ℝ) + 1),
    fun ξ hξ hdist α hα n hn => ?_⟩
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

/-! ## Digit changes and non-zero digits -/

/-- Digit changes and non-zero digits, with the number `lam` below `lam0`. -/
theorem several_golden_digits (hM : Matveev) {s : ℕ} (hs : 2 ≤ s) (l : Fin s → ℕ)
    (hl : ∀ t, 2 ≤ l t) (hco : Pairwise fun a b => Nat.Coprime (l a) (l b)) (lam0 : ℝ)
    (h1 : 1 < lam0) (hroot : lam0 ^ s = lam0 + 1) :
    ∃ lam : ℝ, 1 < lam ∧ lam < lam0 ∧ ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ ξ : ℝ, Irrational ξ →
      (∀ z : ℤ, δ ≤ |ξ - z / ∏ t, ((l t : ℝ) - 1)|) → ∀ n : ℕ, 1 ≤ n →
      log n / log lam - C ≤ ((∑ t, DC (l t) ξ n : ℕ) : ℝ) ∧
      log n / log lam - C ≤ ((∑ t, NZ (l t) ξ n : ℕ) : ℝ) := by
  obtain ⟨lam, a1, a2, h⟩ := several_golden hM hs l hl hco lam0 h1 hroot
  refine ⟨lam, a1, a2, fun δ hδ => ?_⟩
  obtain ⟨C, hC⟩ := h δ hδ
  refine ⟨C, fun ξ hξ hdist n hn => ⟨?_, ?_⟩⟩
  · have := hC ξ hξ hdist (fun t => alphaDC (l t) ξ) (fun t => approxDC (hl t) ξ) n hn
    simp only [card_marks_DC (hl _)] at this
    exact this
  · have := hC ξ hξ hdist (fun t => alphaNZ (l t) ξ) (fun t => approxNZ (hl t) ξ) n hn
    simp only [card_marks_NZ (hl _)] at this
    exact this

/-- Digit changes and non-zero digits, elementary bound. -/
theorem several_elem_digits {s : ℕ} (hs : 2 ≤ s) (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t)
    (hco : Pairwise fun a b => Nat.Coprime (l a) (l b)) (lam0 : ℝ) (h1 : 1 < lam0)
    (hroot : lam0 ^ s = lam0 + 1) :
    ∀ δ : ℝ, 0 < δ → ∃ C : ℝ, ∀ ξ : ℝ, Irrational ξ →
      (∀ z : ℤ, δ ≤ |ξ - z / ∏ t, ((l t : ℝ) - 1)|) → ∀ n : ℕ, 1 ≤ n →
      log n / log lam0 - C ≤ ((∑ t, DC (l t) ξ n : ℕ) : ℝ) ∧
      log n / log lam0 - C ≤ ((∑ t, NZ (l t) ξ n : ℕ) : ℝ) := by
  intro δ hδ
  obtain ⟨C, hC⟩ := several_elem hs l hl hco lam0 h1 hroot δ hδ
  refine ⟨C, fun ξ hξ hdist n hn => ⟨?_, ?_⟩⟩
  · have := hC ξ hξ hdist (fun t => alphaDC (l t) ξ) (fun t => approxDC (hl t) ξ) n hn
    simp only [card_marks_DC (hl _)] at this
    exact this
  · have := hC ξ hξ hdist (fun t => alphaNZ (l t) ξ) (fun t => approxNZ (hl t) ξ) n hn
    simp only [card_marks_NZ (hl _)] at this
    exact this

end TwoPrimesSeveralGolden
