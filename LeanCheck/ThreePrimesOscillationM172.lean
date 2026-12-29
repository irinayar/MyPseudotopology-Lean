import Mathlib

/-!
# ThreePrimesOscillationM172: the oscillation of the normalised active sum

Claude, Monday 2026-12-28 (Phoenix), checking ChatGPT's audit Hourly282259R01. With `a = √n`, `h = ⌊a⌋ + 1`, `b = 3/2`, the
active sum satisfies `S'(n)/b^a = b^{h-a-⌊√(h²-n)⌋} + T(n)`, `T(n) → 0`; its limit points are `0` (along squares) and `b^{-l}`,
`l ≥ 1` (along `n = h² - l²`), so the upper limit is `2/3` and the asymptotic early-level constant is `4992/1207`.

* `gap_antitone` (`t - √(t²-n)` decreases), `lead_sqrt` (`√(h²-(h²-l²)) = l`), `excess_eq` (`h - √n = (h²-n)/(h+√n)`),
  `second_level` (`(h+1)² - a² ≥ 2a+1`), `asymptotic_constant`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesOscillationM172

/-- `t ↦ t - √(t² - n)` is antitone on `t ≥ √n` (for `n ≥ 0`): the exponent of the active sum decreases in `j`. -/
theorem gap_antitone (n s t : ℝ) (hn : 0 ≤ n) (hs : n ≤ s ^ 2) (hs0 : 0 ≤ s) (hst : s ≤ t) :
    t - Real.sqrt (t ^ 2 - n) ≤ s - Real.sqrt (s ^ 2 - n) := by
  have ht0 : 0 ≤ t := le_trans hs0 hst
  -- Write both sides as n / (x + √(x² - n)).
  have key : ∀ x : ℝ, 0 ≤ x → n ≤ x ^ 2 →
      (x - Real.sqrt (x ^ 2 - n)) * (x + Real.sqrt (x ^ 2 - n)) = n := by
    intro x _ hx
    have := Real.sq_sqrt (show (0 : ℝ) ≤ x ^ 2 - n by linarith)
    nlinarith
  have hts : n ≤ t ^ 2 := le_trans hs (by nlinarith)
  have hsq : Real.sqrt (s ^ 2 - n) ≤ Real.sqrt (t ^ 2 - n) :=
    Real.sqrt_le_sqrt (by nlinarith)
  have ks := key s hs0 hs
  have kt := key t ht0 hts
  have hS : 0 ≤ Real.sqrt (s ^ 2 - n) := Real.sqrt_nonneg _
  have hT : 0 ≤ Real.sqrt (t ^ 2 - n) := Real.sqrt_nonneg _
  have hle1 : Real.sqrt (s ^ 2 - n) ≤ s := by
    rw [Real.sqrt_le_left hs0]; linarith
  have hle2 : Real.sqrt (t ^ 2 - n) ≤ t := by
    rw [Real.sqrt_le_left ht0]; linarith
  by_cases h0 : s + Real.sqrt (s ^ 2 - n) = 0
  · have : s = 0 := by linarith
    subst this
    have : n = 0 := by nlinarith
    subst this
    simp
    rw [Real.sqrt_sq ht0]
  · have hpos : 0 < s + Real.sqrt (s ^ 2 - n) := lt_of_le_of_ne (by linarith) (Ne.symm h0)
    nlinarith [mul_le_mul_of_nonneg_left (add_le_add hst hsq) (sub_nonneg.mpr hle2)]

/-- At `n = h² - l²` (`0 ≤ l ≤ h`) the leading level has `√(h² - n) = l` exactly. -/
theorem lead_sqrt (h l : ℕ) (hl : l ≤ h) : Nat.sqrt (h ^ 2 - (h ^ 2 - l ^ 2)) = l := by
  have : l ^ 2 ≤ h ^ 2 := Nat.pow_le_pow_left hl 2
  rw [Nat.sub_sub_self this, sq, Nat.sqrt_eq]

/-- `h - a = (h² - n)/(h + a)` for `a = √n`, `n ≥ 0`, `h > 0`: the excess tends to `0` along a bounded gap. -/
theorem excess_eq (n h : ℝ) (hn : 0 ≤ n) (hh : 0 < h) :
    h - Real.sqrt n = (h ^ 2 - n) / (h + Real.sqrt n) := by
  have hs := Real.sq_sqrt hn
  have hpos : 0 < h + Real.sqrt n := by have := Real.sqrt_nonneg n; linarith
  rw [eq_div_iff (ne_of_gt hpos)]
  nlinarith

/-- The second level is far: if `h ≥ a` then `(h+1)² - a² ≥ 2a + 1`. -/
theorem second_level (a h : ℝ) (ha : 0 ≤ a) (hh : a ≤ h) : 2 * a + 1 ≤ (h + 1) ^ 2 - a ^ 2 := by
  nlinarith

/-- The asymptotic early-level constant: `(7488/1207)·(2/3) = 4992/1207 < 4.136`, against `44304/1207` uniformly. -/
theorem asymptotic_constant :
    (7488 / 1207 : ℚ) * (2 / 3) = 4992 / 1207 ∧ (4992 / 1207 : ℚ) < 4136 / 1000 ∧
    (4992 / 1207 : ℚ) * 71 / 8 = 44304 / 1207 := by
  norm_num

end ThreePrimesOscillationM172
