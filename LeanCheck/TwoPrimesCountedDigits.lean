import LeanCheck.TwoPrimesCounted

/-!
# TwoPrimes: Theorem 6.25 of the article, for digit changes and for non-zero digits

`counted_dc`, `counted_nz` are `counted` applied to the two kinds of cuts: the marks are the places
`j` with `digit j ≠ digit (j + 1)`, with the cuts `alphaDC`, or the places with `digit j ≠ 0`, with
the truncations `alphaNZ`.

The interval form of the quantitative subspace theorem is the **hypothesis** `IntervalThm`.
The statements do not say that `C` can be computed.
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

variable {s : ℕ}

/-- **Theorem 6.25**, digit changes. -/
theorem counted_dc (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s) (hIT : IntervalThm (primes l))
    (R : ℝ) (hR : 1 < R) (habove : Above l R) (β : ℝ) (hβR : β < R) (P : ℝ)
    (hP : ∀ i, (l i : ℝ) ≤ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, ∃ ys : Finset ℝ,
      (ys.card : ℝ) ≤ exp (C * ((K : ℝ) + 2) * log ((K : ℝ) + 2)) ∧
      ∀ Y : ℝ, exp (C * ((K : ℝ) + 2) ^ 2) ≤ Y →
        (∀ y ∈ ys, ¬(y ≤ Y ∧ Y < C * ((K : ℝ) + 2) ^ 3 * y)) →
        ∀ ξ : ℝ, ∀ F : Finset (Fin s × ℕ), F.card ≤ K →
          (∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) → (j : ℝ) * log (l i) ≤ R * Y →
            digit (l i) ξ j ≠ digit (l i) ξ (j + 1) → (i, j) ∈ F) →
          ∃ c : ℝ, Y ≤ c ∧ c ≤ R * Y ∧ ∃ T : ℚ,
            (∀ i, alphaDC (l i) ξ ⌊c / log (l i)⌋₊ = T) ∧ |ξ - (T : ℝ)| ≤ P * exp (-(β * Y)) := by
  obtain ⟨C, hC, hc⟩ :=
    counted l hl hs hIT (Lc l) (Lc_ne_zero l hl) R hR habove β hβR P hP
  refine ⟨C, hC, fun K => ?_⟩
  obtain ⟨ys, hys, hmain⟩ := hc K
  refine ⟨ys, hys, fun Y hY hout ξ F hF hall => ?_⟩
  have hY0 : 0 ≤ Y := le_trans (exp_pos _).le hY
  refine hmain Y hY hout ξ (fun i => alphaDC (l i) ξ) (fun i => approxDC (hl i) ξ)
    (fun i n => inLat_approx l hl i (approxDC (hl i) ξ) n) F hF ?_
  intro i j h1 h2 h0
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h5 | h5
    · rw [h5, Nat.cast_zero, zero_mul] at h1
      exact absurd h1 (not_lt.2 hY0)
    · exact h5
  refine hall i j h1 h2 fun heq => h0 ?_
  rw [alphaDC_sub (hl i) ξ hj, ← heq, sub_self, Int.cast_zero, zero_div]

/-- **Theorem 6.25**, non-zero digits. -/
theorem counted_nz (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s) (hIT : IntervalThm (primes l))
    (R : ℝ) (hR : 1 < R) (habove : Above l R) (β : ℝ) (hβR : β < R) (P : ℝ)
    (hP : ∀ i, (l i : ℝ) ≤ P) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : ℕ, ∃ ys : Finset ℝ,
      (ys.card : ℝ) ≤ exp (C * ((K : ℝ) + 2) * log ((K : ℝ) + 2)) ∧
      ∀ Y : ℝ, exp (C * ((K : ℝ) + 2) ^ 2) ≤ Y →
        (∀ y ∈ ys, ¬(y ≤ Y ∧ Y < C * ((K : ℝ) + 2) ^ 3 * y)) →
        ∀ ξ : ℝ, ∀ F : Finset (Fin s × ℕ), F.card ≤ K →
          (∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) → (j : ℝ) * log (l i) ≤ R * Y →
            digit (l i) ξ j ≠ 0 → (i, j) ∈ F) →
          ∃ c : ℝ, Y ≤ c ∧ c ≤ R * Y ∧ ∃ T : ℚ,
            (∀ i, alphaNZ (l i) ξ ⌊c / log (l i)⌋₊ = T) ∧ |ξ - (T : ℝ)| ≤ P * exp (-(β * Y)) := by
  obtain ⟨C, hC, hc⟩ := counted l hl hs hIT 1 one_ne_zero R hR habove β hβR P hP
  refine ⟨C, hC, fun K => ?_⟩
  obtain ⟨ys, hys, hmain⟩ := hc K
  refine ⟨ys, hys, fun Y hY hout ξ F hF hall => ?_⟩
  have hY0 : 0 ≤ Y := le_trans (exp_pos _).le hY
  have hlat : ∀ (i : Fin s) (n : ℕ), InLat (1 * l i ^ n) (alphaNZ (l i) ξ n) := by
    intro i n
    refine ⟨⌊ξ * (l i : ℝ) ^ n⌋, ?_⟩
    have h0 : ((l i : ℚ)) ^ n ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (show l i ≠ 0 by have := hl i; omega))
    simp only [alphaNZ, one_mul, Nat.cast_pow]
    rw [div_mul_cancel₀ _ h0]
  refine hmain Y hY hout ξ (fun i => alphaNZ (l i) ξ) (fun i => approxNZ (hl i) ξ) hlat F hF ?_
  intro i j h1 h2 h0
  have hj : 1 ≤ j := by
    rcases Nat.eq_zero_or_pos j with h5 | h5
    · rw [h5, Nat.cast_zero, zero_mul] at h1
      exact absurd h1 (not_lt.2 hY0)
    · exact h5
  refine hall i j h1 h2 fun heq => h0 ?_
  rw [alphaNZ_sub (hl i) ξ hj, heq, Int.cast_zero, zero_div]

end TwoPrimesFlag
