import LeanCheck.TwoPrimesCountSizes

/-!
# TwoPrimes: the type of a point
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

/-- A recorded table of sizes as a type. -/
noncomputable def toKS {s h : ℕ} (S : Finset ℕ) {Bk : ℕ}
    (t : Idx s h → Option S → Option (Finset.Icc (-(Bk : ℤ)) Bk)) :
    Idx s h → Option ℕ → Option ℤ := fun q pl =>
  match pl with
  | none => (t q none).map Subtype.val
  | some r => if hr : r ∈ S then (t q (some ⟨r, hr⟩)).map Subtype.val else none

set_option maxHeartbeats 4000000 in
-- the type of a point with integer values of bounded size
lemma mkType {s h : ℕ} (l : Fin s → ℕ) (bs : Fin h → Fin s) (θ : Fin h → ℚ) (μ C9 Y : ℝ)
    (hY0 : 0 < Y) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1) (hC90 : 0 ≤ C9) (Bk : ℕ) (hBk : Bk = ⌈(C9 + 1) / μ⌉₊)
    (v : Fin (s + h) → ℤ) (hint : ∀ q : Idx s h, ∃ z : ℤ, qform bs θ q (fun j => (v j : ℚ)) = (z : ℚ))
    (hsize : ∀ q : Idx s h, |((qform bs θ q (fun j => (v j : ℚ)) : ℚ) : ℝ)| ≤ exp (C9 * Y)) :
    ∃ tv : Idx s h → Option (primes l) → Option (Finset.Icc (-(Bk : ℤ)) Bk),
      HasType (primes l) bs θ μ C9 Y (toKS (primes l) tv) v := by
  classical
  set S := primes l with hSdef
  set vq : Fin (s + h) → ℚ := fun j => (v j : ℚ) with hvq
  change ∀ q : Idx s h, ∃ z : ℤ, qform bs θ q vq = (z : ℚ) at hint
  change ∀ q : Idx s h, |((qform bs θ q vq : ℚ) : ℝ)| ≤ exp (C9 * Y) at hsize
  have hlognrm : ∀ (q : Idx s h) (pl : Option ℕ), (∀ r, pl = some r → r ∈ S) →
      qform bs θ q vq ≠ 0 →
      0 < nrm pl (qform bs θ q vq) ∧ |log (nrm pl (qform bs θ q vq))| ≤ C9 * Y := by
    intro q pl hpl hnz
    obtain ⟨z, hz⟩ := hint q
    have hz0 : z ≠ 0 := by
      intro h0
      apply hnz
      rw [hz, h0, Int.cast_zero]
    have h1 : (1 : ℝ) ≤ |(z : ℝ)| := by exact_mod_cast Int.one_le_abs hz0
    have h2 : |(z : ℝ)| ≤ exp (C9 * Y) := by
      have := hsize q
      rwa [hz, Rat.cast_intCast] at this
    have h3 : log |(z : ℝ)| ≤ C9 * Y := by
      have := log_le_log (lt_of_lt_of_le one_pos h1) h2
      rwa [log_exp] at this
    have h4 : 0 ≤ log |(z : ℝ)| := log_nonneg h1
    cases pl with
    | none =>
      have e1 : nrm none (qform bs θ q vq) = |(z : ℝ)| := by
        simp only [nrm, hz, Rat.cast_intCast]
      rw [e1, abs_of_nonneg h4]
      exact ⟨lt_of_lt_of_le one_pos h1, h3⟩
    | some r =>
      have hrS := hpl r rfl
      have : Fact r.Prime := ⟨primes_prime l r hrS⟩
      have hpos : (0 : ℝ) < nrm (some r) (qform bs θ q vq) := by
        have h5 : padicNorm r (qform bs θ q vq) ≠ 0 := fun h0 =>
          hnz (padicNorm.zero_of_padicNorm_eq_zero h0)
        have h6 := lt_of_le_of_ne (padicNorm.nonneg (p := r) (qform bs θ q vq)) (Ne.symm h5)
        simp only [nrm]
        exact_mod_cast h6
      have hle1 : nrm (some r) (qform bs θ q vq) ≤ 1 := by
        simp only [nrm, hz]
        exact_mod_cast padicNorm.of_int (p := r) z
      have hge : |(z : ℝ)|⁻¹ ≤ nrm (some r) (qform bs θ q vq) := by
        have h7 := one_le_abs_mul_padic r z hz0
        rw [inv_le_iff_one_le_mul₀' (lt_of_lt_of_le one_pos h1)]
        simp only [nrm, hz]
        exact h7
      refine ⟨hpos, ?_⟩
      rw [abs_of_nonpos (log_nonpos hpos.le hle1)]
      have h9 := log_le_log (inv_pos.2 (lt_of_lt_of_le one_pos h1)) hge
      rw [log_inv] at h9
      linarith
  -- the type of the point
  have hmem : ∀ (q : Idx s h) (pl : Option ℕ), (∀ r, pl = some r → r ∈ S) →
      qform bs θ q vq ≠ 0 →
      ⌈log (nrm pl (qform bs θ q vq)) / (Y * μ)⌉ ∈ Finset.Icc (-(Bk : ℤ)) Bk := by
    intro q pl hpl hnz
    obtain ⟨_, hb⟩ := hlognrm q pl hpl hnz
    have hYμ : 0 < Y * μ := mul_pos hY0 hμ0
    have h1 : |log (nrm pl (qform bs θ q vq)) / (Y * μ)| ≤ C9 / μ := by
      rw [abs_div, abs_of_pos hYμ, div_le_div_iff₀ hYμ hμ0]
      refine (mul_le_mul_of_nonneg_right hb hμ0.le).trans (le_of_eq ?_)
      ring
    have h2 : C9 / μ ≤ (Bk : ℝ) :=
      (div_le_div_of_nonneg_right (show C9 ≤ C9 + 1 by linarith) hμ0.le).trans
        (by rw [hBk]; exact Nat.le_ceil _)
    have h3 := abs_le.1 (h1.trans h2)
    refine Finset.mem_Icc.2 ⟨?_, ?_⟩
    · have h4 : ((-(Bk : ℤ) : ℤ) : ℝ) ≤ (⌈log (nrm pl (qform bs θ q vq)) / (Y * μ)⌉ : ℝ) := by
        rw [Int.cast_neg, Int.cast_natCast]
        exact h3.1.trans (Int.le_ceil _)
      exact_mod_cast h4
    · rw [Int.ceil_le, Int.cast_natCast]
      exact h3.2
  set tv : Idx s h → Option S → Option (Finset.Icc (-(Bk : ℤ)) Bk) := fun q pl =>
    if hz : qform bs θ q vq = 0 then none
    else some ⟨⌈log (nrm (pl.map Subtype.val) (qform bs θ q vq)) / (Y * μ)⌉,
      hmem q (pl.map Subtype.val) (fun r hr => by
        obtain ⟨a, _, ha⟩ := Option.map_eq_some_iff.1 hr
        rw [← ha]; exact a.2) hz⟩ with htv
  have htype : HasType S bs θ μ C9 Y (toKS S tv) v := by
    intro q pl hpl
    have hκ : toKS S tv q pl = (if qform bs θ q vq = 0 then none
        else some ⌈log (nrm pl (qform bs θ q vq)) / (Y * μ)⌉) := by
      cases pl with
      | none =>
        simp only [toKS, htv]
        split_ifs <;> rfl
      | some r =>
        have hrS := hpl r rfl
        simp only [toKS, htv, dif_pos hrS]
        split_ifs <;> rfl
    rw [hκ]
    by_cases hz : qform bs θ q vq = 0
    · rw [if_pos hz]; exact hz
    rw [if_neg hz]
    obtain ⟨hpos, hb⟩ := hlognrm q pl hpl hz
    have hYμ : 0 < Y * μ := mul_pos hY0 hμ0
    set a : ℝ := log (nrm pl (qform bs θ q vq)) / (Y * μ) with ha
    have halog : a * (Y * μ) = log (nrm pl (qform bs θ q vq)) := div_mul_cancel₀ _ hYμ.ne'
    have h1 : a ≤ (⌈a⌉ : ℝ) := Int.le_ceil a
    have h2 : (⌈a⌉ : ℝ) - 1 < a := by
      have := Int.ceil_lt_add_one a
      linarith
    refine ⟨hz, ?_, ?_, ?_⟩
    · change nrm pl (qform bs θ q vq) ≤ _
      rw [← exp_log hpos, exp_le_exp, ← halog]
      refine (mul_le_mul_of_nonneg_right h1 hYμ.le).trans (le_of_eq ?_)
      ring
    · change _ ≤ nrm pl (qform bs θ q vq)
      rw [← exp_log hpos, exp_le_exp, ← halog]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right h2.le hYμ.le)
      ring
    · have h3 : |a * μ| ≤ C9 := by
        have e1 : a * μ = log (nrm pl (qform bs θ q vq)) / Y := by
          rw [ha]
          field_simp
        rw [e1, abs_div, abs_of_pos hY0, div_le_iff₀ hY0]
        exact hb
      have h4 : |(⌈a⌉ : ℝ) * μ - a * μ| ≤ 1 := by
        rw [← sub_mul, abs_mul, abs_of_pos hμ0]
        have h5 : |(⌈a⌉ : ℝ) - a| ≤ 1 := abs_le.2 ⟨by linarith, by linarith⟩
        exact (mul_le_mul h5 hμ1 hμ0.le zero_le_one).trans_eq (mul_one 1)
      have h6 := abs_sub_abs_le_abs_sub ((⌈a⌉ : ℝ) * μ) (a * μ)
      linarith
  exact ⟨tv, htype⟩

end TwoPrimesFlag
