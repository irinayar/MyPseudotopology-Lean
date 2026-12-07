import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-!
# TwoPrimes: a different ratio for each base, two coprime bases

Corollary on a different ratio for each base in TwoPrimesVI, for two coprime bases.  With `λ = 1` for each base and
`λ = 0` for the pair, the value of the finest partition is `2 - (R₁ + R₂) + max R₁ R₂ = 2 - min R₁ R₂`, the value of
the partition into one set is `0`, so `V = max (2 - min R₁ R₂) 0`, and the quotient `V / R_*` is `(2 - R₁) / R₂` (arithmetic only, not the Hausdorff dimension theorem)
for `R₁ ≤ R₂ < 2`.  No hypothesis beyond the stated inequalities is used.
-/

namespace TwoPrimesFlag

theorem perbase_two_finest (R₁ R₂ : ℝ) : 2 - (R₁ + R₂) + max R₁ R₂ = 2 - min R₁ R₂ := by
  rcases le_total R₁ R₂ with h | h
  · rw [max_eq_right h, min_eq_left h]; ring
  · rw [max_eq_left h, min_eq_right h]; ring

theorem perbase_two_value (R₁ R₂ : ℝ) :
    max (2 - (R₁ + R₂) + max R₁ R₂) (0 - max R₁ R₂ + max R₁ R₂) = max (2 - min R₁ R₂) 0 := by
  rw [perbase_two_finest]
  simp

theorem perbase_two_dim (R₁ R₂ : ℝ) (h12 : R₁ ≤ R₂) (h2 : R₂ < 2) :
    max (2 - (R₁ + R₂) + max R₁ R₂) (0 - max R₁ R₂ + max R₁ R₂) / max R₁ R₂ = (2 - R₁) / R₂ := by
  rw [perbase_two_value, min_eq_left h12, max_eq_right h12, max_eq_left (by linarith : (0 : ℝ) ≤ 2 - R₁)]

/-- Two bases with any `λ` of the pair: `V = max (2 - min R₁ R₂) λ`. -/
theorem perbase_two_general (R₁ R₂ lam : ℝ) :
    max (2 - (R₁ + R₂) + max R₁ R₂) (lam - max R₁ R₂ + max R₁ R₂) = max (2 - min R₁ R₂) lam := by
  rw [perbase_two_finest]
  congr 1
  ring

/-- Two bases, `R₁ ≤ R₂`: the quotient `V / R_*` is `max (2 - R₁) λ / R₂` (arithmetic only). -/
theorem perbase_two_general_quot (R₁ R₂ lam : ℝ) (h12 : R₁ ≤ R₂) :
    max (2 - (R₁ + R₂) + max R₁ R₂) (lam - max R₁ R₂ + max R₁ R₂) / max R₁ R₂ = max (2 - R₁) lam / R₂ := by
  rw [perbase_two_general, min_eq_left h12, max_eq_right h12]

end TwoPrimesFlag
