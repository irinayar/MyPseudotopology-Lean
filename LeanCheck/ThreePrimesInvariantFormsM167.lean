import Mathlib

/-!
# ThreePrimesInvariantFormsM167: the two forms of the induction invariant of M165; certified integer square roots

Claude, Monday 2026-12-28 (Phoenix). ChatGPT's audit Hourly281833R01 notes that one sentence of the M165 report
states the step condition `x(2A - 16B) ≤ 10B` for the multiplicative form `A(1 - B/9^n)`, while it belongs to the
additive form `A - B/9^n` (with `B = A/8`); the multiplicative form proved in M165 has `B = 1/8`.

* `step_iff` (the step of the additive invariant iff `x (2A - 16B) ≤ 10B`, for `x > 1/2`), `step_holds` (`B = A/8`);
* `additive_eq_mult` (`A - (A/8)/9^n = A (1 - 1/(8·9^n))`), `base_exact` (`A (71/72) = 19/17`),
  `mixed_base_fails` (`A (1 - A/72) < 19/17`: mixing the conventions breaks the base case);
* `sqrt_cert`, `exponents_six` (`k_j = ⌊√(j²-6)⌋ = 1, 3, 4, 5` for `j = 3..6`).

No `sorry`, no new axiom.
-/

namespace ThreePrimesInvariantFormsM167

/-- The step of the additive invariant `P ≤ A - B/9^n`: with `x = 9^{n+1}` (so `9^n = x/9`),
multiplying `A - 9B/x` by the new factor `(2x+1)/(2x-1)` gives at most `A - B/x` iff `x (2A - 16B) ≤ 10B`. -/
theorem step_iff (A B x : ℝ) (hx : 1 / 2 < x) :
    (A - 9 * B / x) * ((2 * x + 1) / (2 * x - 1)) ≤ A - B / x ↔ x * (2 * A - 16 * B) ≤ 10 * B := by
  have hx0 : 0 < x := by linarith
  have hd : 0 < 2 * x - 1 := by linarith
  have e1 : (A - 9 * B / x) * ((2 * x + 1) / (2 * x - 1)) = (A * x - 9 * B) * (2 * x + 1) / (x * (2 * x - 1)) := by
    field_simp
  have e2 : A - B / x = (A * x - B) * (2 * x - 1) / (x * (2 * x - 1)) := by
    rw [eq_div_iff (by positivity)]
    field_simp
  rw [e1, e2, div_le_div_iff_of_pos_right (by positivity)]
  have d : (A * x - 9 * B) * (2 * x + 1) - (A * x - B) * (2 * x - 1) = x * (2 * A - 16 * B) - 10 * B := by ring
  constructor <;> intro h <;> linarith

/-- With `B = A/8` the criterion holds for every `x > 1/2` and every `A ≥ 0`. -/
theorem step_holds (A x : ℝ) (hA : 0 ≤ A) (hx : 1 / 2 < x) :
    (A - 9 * (A / 8) / x) * ((2 * x + 1) / (2 * x - 1)) ≤ A - (A / 8) / x := by
  rw [step_iff A (A / 8) x hx]
  have : x * (2 * A - 16 * (A / 8)) = 0 := by ring
  rw [this]; linarith

/-- The additive form with `B = A/8` is the multiplicative form `A (1 - 1/(8·9^n))` proved in M165. -/
theorem additive_eq_mult (A : ℝ) (n : ℕ) : A - (A / 8) / 9 ^ n = A * (1 - 1 / (8 * 9 ^ n)) := by
  field_simp

/-- Base case `n = 1`: `A (1 - 1/72) = 19/17` exactly for `A = 1368/1207`. -/
theorem base_exact : (1368 / 1207 : ℚ) * (1 - 1 / 72) = 19 / 17 := by norm_num

/-- Mixing the conventions (multiplicative form with `B = A/8`) breaks the base case:
`A (1 - A/72) < 19/17`. -/
theorem mixed_base_fails : (1368 / 1207 : ℚ) * (1 - (1368 / 1207) / 72) < 19 / 17 := by norm_num

/-- Certificate for the integer square roots `k_j = ⌊√(j² - n)⌋`: `k² ≤ j² - n < (k+1)²` determines `k`. -/
theorem sqrt_cert (j k n : ℕ) (h1 : k * k ≤ j * j - n) (h2 : j * j - n < (k + 1) * (k + 1)) :
    Nat.sqrt (j * j - n) = k :=
  Nat.eq_sqrt.mpr ⟨h1, h2⟩ |>.symm

/-- `n = 6`, `j = 3, ..., 6`: `k_j = 1, 3, 4, 5`, so the exponents `j - k_j` are `2, 1, 1, 1`. -/
theorem exponents_six :
    Nat.sqrt (3 * 3 - 6) = 1 ∧ Nat.sqrt (4 * 4 - 6) = 3 ∧ Nat.sqrt (5 * 5 - 6) = 4 ∧ Nat.sqrt (6 * 6 - 6) = 5 :=
  ⟨sqrt_cert 3 1 6 (by norm_num) (by norm_num), sqrt_cert 4 3 6 (by norm_num) (by norm_num),
   sqrt_cert 5 4 6 (by norm_num) (by norm_num), sqrt_cert 6 5 6 (by norm_num) (by norm_num)⟩

end ThreePrimesInvariantFormsM167
