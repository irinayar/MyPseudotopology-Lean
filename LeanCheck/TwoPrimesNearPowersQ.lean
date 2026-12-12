import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# TwoPrimesCollatz: the lemma behind the closed formulas for `A_min` at the multipliers `2^m ± r`

For reals `0 < a < b` and `c > 0` with `a b < c (b − a)` (in the draft `c = ln 2`):
* `A₁ = ⌈c / b⌉` satisfies `c ≤ A₁ b` and `A₁ a < c`;
* `A₀ = ⌊c / b⌋ + 1` satisfies `c < A₀ b` and `A₀ a < c`.

Proof: `A₁, A₀ ≤ c / b + 1`, so `A a ≤ a c / b + a < c`, the last step being `a b < c (b − a)`.
No cited theorem is used. (The inequalities for the logarithms in the proposition itself are not formalized.)
-/

namespace TwoPrimesNearPowersQ

theorem lemma_ab (a b c : ℝ) (hc : 0 < c) (ha : 0 < a) (hab : a < b) (h : a * b < c * (b - a)) :
    c ≤ (⌈c / b⌉₊ : ℝ) * b ∧ (⌈c / b⌉₊ : ℝ) * a < c ∧
    c < ((⌊c / b⌋₊ + 1 : ℕ) : ℝ) * b ∧ ((⌊c / b⌋₊ + 1 : ℕ) : ℝ) * a < c := by
  have hb : 0 < b := lt_trans ha hab
  have key : ∀ A : ℝ, A ≤ c / b + 1 → A * a < c := by
    intro A hA
    have h1 : A * a ≤ (c / b + 1) * a := by nlinarith
    have h2 : (c / b + 1) * a < c := by
      have e : (c / b + 1) * a = (a * c + a * b) / b := by field_simp
      rw [e, div_lt_iff₀ hb]
      nlinarith
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have := Nat.le_ceil (c / b)
    calc c = (c / b) * b := by field_simp
      _ ≤ (⌈c / b⌉₊ : ℝ) * b := by nlinarith
  · exact key _ (Nat.ceil_lt_add_one (by positivity)).le
  · have := Nat.lt_floor_add_one (c / b)
    push_cast
    calc c = (c / b) * b := by field_simp
      _ < ((⌊c / b⌋₊ : ℝ) + 1) * b := by nlinarith
  · push_cast
    exact key _ (by have := Nat.floor_le (show 0 ≤ c / b by positivity); linarith)

end TwoPrimesNearPowersQ
