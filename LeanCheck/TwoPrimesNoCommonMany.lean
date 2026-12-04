import LeanCheck.TwoPrimesManyDigits

/-!
# TwoPrimes: bases with no common prime

For bases with no prime dividing all of them the common grid is fixed, and the statements hold for
every irrational number: Theorem 6.11 (a) is the case `K = 0` of `many_changes_irrational`, and
Corollary 6.14 is `dc_ratio_irrational`, `nz_ratio_irrational`.

The subspace theorem is the **hypothesis** `SubspaceThm`.
-/

namespace TwoPrimesFlag

open Finset Real Filter TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

variable {s : ℕ}

/-- With no prime dividing all the bases the common grid does not depend on the height. -/
lemma gAll_eq_one {l : Fin s → ℕ} (hg : (univ : Finset (Fin s)).gcd l = 1) (Y : ℝ) :
    gAll l Y = 1 := by
  refine Nat.eq_one_iff_not_exists_prime_dvd.2 fun p hp hdvd => ?_
  have h1 : p ∣ (univ : Finset (Fin s)).gcd l := by
    refine Finset.dvd_gcd fun i hi => ?_
    exact hp.dvd_of_dvd_pow (hdvd.trans (gcdA_dvd l univ Y hi))
  rw [hg, Nat.dvd_one] at h1
  exact hp.one_lt.ne' h1

/-- An irrational number has a positive distance from `L⁻¹ ℤ`. -/
lemma irrational_far {ξ : ℝ} (hξ : Irrational ξ) {L : ℕ} (hL : L ≠ 0) :
    ∃ d : ℝ, 0 < d ∧ ∀ z : ℤ, d ≤ |ξ - (z : ℝ) / (L : ℝ)| := by
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have h1 : Irrational (ξ * (L : ℝ)) := hξ.mul_natCast hL
  set m := ⌊ξ * (L : ℝ)⌋ with hm
  have h2 : (m : ℝ) < ξ * L := lt_of_le_of_ne (Int.floor_le _) (h1.ne_int m).symm
  have h3 : ξ * L < (m : ℝ) + 1 := Int.lt_floor_add_one _
  set d : ℝ := min (ξ * L - m) ((m : ℝ) + 1 - ξ * L) with hd
  have hd0 : 0 < d := lt_min (by linarith) (by linarith)
  refine ⟨d / L, div_pos hd0 hLR, fun z => ?_⟩
  have e : ξ - (z : ℝ) / (L : ℝ) = (ξ * L - z) / L := by
    field_simp
  rw [e, abs_div, abs_of_pos hLR]
  refine div_le_div_of_nonneg_right ?_ hLR.le
  rcases le_or_gt z m with h4 | h4
  · have h5 : (z : ℝ) ≤ m := by exact_mod_cast h4
    refine le_trans (min_le_left _ _) (le_trans ?_ (le_abs_self _))
    linarith
  · have h5 : (m : ℝ) + 1 ≤ z := by exact_mod_cast h4
    refine le_trans (min_le_right _ _) (le_trans ?_ (neg_le_abs _))
    linarith

/-- Every late window holds more than `K` digit changes (Theorem 6.11 (a) for `K = 0`). -/
theorem many_changes_irrational (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (hg : (univ : Finset (Fin s)).gcd l = 1) (ξ : ℝ)
    (hξ : Irrational ξ) (R : ℝ) (hR : 1 < R) (habove : Above l R) (K : ℕ) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ F : Finset (Fin s × ℕ), F.card ≤ K →
      ¬ ∀ (i : Fin s) (k : ℕ), Y < (k : ℝ) * log (l i) → (k : ℝ) * log (l i) ≤ R * Y →
        digit (l i) ξ k ≠ digit (l i) ξ (k + 1) → (i, k) ∈ F := by
  set P : ℝ := ∑ i, (l i : ℝ) with hP
  have hPb : ∀ i, (l i : ℝ) ≤ P := fun i =>
    single_le_sum (f := fun i => (l i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  set β : ℝ := (1 + R) / 2 with hβ
  have hβ1 : 1 < β := by rw [hβ]; linarith
  have hβR : β < R := by rw [hβ]; linarith
  obtain ⟨Y1, h1⟩ := more_changes l hl hs hST R hR habove K β hβR P hPb
  obtain ⟨d, hd0, hd⟩ := irrational_far hξ (Lc_ne_zero l hl)
  have htend : Tendsto (fun Y : ℝ => P * exp (-(β * Y))) atTop (nhds (P * 0)) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (lt_trans one_pos hβ1))).const_mul P
  rw [mul_zero] at htend
  obtain ⟨Y2, h2⟩ := eventually_atTop.1 (htend.eventually_lt_const hd0)
  refine ⟨max Y1 Y2, fun Y hY F hF hall => ?_⟩
  obtain ⟨z, hz⟩ := h1 Y (le_trans (le_max_left _ _) hY) ξ F hF hall
  rw [gAll_eq_one hg, Nat.cast_one, mul_one] at hz
  exact absurd (le_trans (hd z) hz) (not_le.2 (h2 Y (le_trans (le_max_right _ _) hY)))

/-- Every late window holds more than `K` non-zero digits. -/
theorem many_nonzero_irrational (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (hg : (univ : Finset (Fin s)).gcd l = 1) (ξ : ℝ)
    (hξ : Irrational ξ) (R : ℝ) (hR : 1 < R) (habove : Above l R) (K : ℕ) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ F : Finset (Fin s × ℕ), F.card ≤ K →
      ¬ ∀ (i : Fin s) (k : ℕ), Y < (k : ℝ) * log (l i) → (k : ℝ) * log (l i) ≤ R * Y →
        digit (l i) ξ k ≠ 0 → (i, k) ∈ F := by
  set P : ℝ := ∑ i, (l i : ℝ) with hP
  have hPb : ∀ i, (l i : ℝ) ≤ P := fun i =>
    single_le_sum (f := fun i => (l i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  set β : ℝ := (1 + R) / 2 with hβ
  have hβ1 : 1 < β := by rw [hβ]; linarith
  have hβR : β < R := by rw [hβ]; linarith
  obtain ⟨Y1, h1⟩ := more_nonzero l hl hs hST R hR habove K β hβR P hPb
  obtain ⟨d, hd0, hd⟩ := irrational_far hξ one_ne_zero
  have htend : Tendsto (fun Y : ℝ => P * exp (-(β * Y))) atTop (nhds (P * 0)) :=
    (tendsto_exp_neg_atTop_nhds_zero.comp
      (tendsto_id.const_mul_atTop (lt_trans one_pos hβ1))).const_mul P
  rw [mul_zero] at htend
  obtain ⟨Y2, h2⟩ := eventually_atTop.1 (htend.eventually_lt_const hd0)
  refine ⟨max Y1 Y2, fun Y hY F hF hall => ?_⟩
  obtain ⟨z, hz⟩ := h1 Y (le_trans (le_max_left _ _) hY) ξ F hF hall
  rw [gAll_eq_one hg, Nat.cast_one] at hz
  have h3 := hd z
  rw [Nat.cast_one] at h3
  exact absurd (le_trans h3 hz) (not_le.2 (h2 Y (le_trans (le_max_right _ _) hY)))

/-- **Corollary 6.14**: the number of digit changes of all the bases, divided by `log n`, tends to
infinity, for every irrational number. -/
theorem dc_ratio_irrational (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (hg : (univ : Finset (Fin s)).gcd l = 1) (ξ : ℝ)
    (hξ : Irrational ξ) :
    Tendsto (fun n : ℕ => (∑ i, (DC (l i) ξ n : ℝ)) / log n) atTop atTop := by
  obtain ⟨R, hR, habove⟩ := exists_above hl hs
  exact ratio_atTop l hl (by omega) (fun i k => digit (l i) ξ k ≠ digit (l i) ξ (k + 1)) R hR
    (fun K => many_changes_irrational l hl hs hST hg ξ hξ R hR habove K)

/-- **Corollary 6.14**, non-zero digits. -/
theorem nz_ratio_irrational (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (hg : (univ : Finset (Fin s)).gcd l = 1) (ξ : ℝ)
    (hξ : Irrational ξ) :
    Tendsto (fun n : ℕ => (∑ i, (NZ (l i) ξ n : ℝ)) / log n) atTop atTop := by
  obtain ⟨R, hR, habove⟩ := exists_above hl hs
  exact ratio_atTop l hl (by omega) (fun i k => digit (l i) ξ k ≠ 0) R hR
    (fun K => many_nonzero_irrational l hl hs hST hg ξ hξ R hR habove K)

end TwoPrimesFlag
