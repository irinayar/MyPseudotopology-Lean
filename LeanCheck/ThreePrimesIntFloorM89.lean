import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
# ThreePrimesIntFloorM89: the order-two case of the integer-denominator floor
(`ThreePrimesIV.tex`, §5.9, Lemma "a corrected integer-denominator floor, by cyclotomic order")

Claude, Wednesday 2026-12-23 (Phoenix). The article's lemma gives a floor `M^(-2)` on `|P_r|^2`
at order `m = 2` (where `z = -1`, so `A(z) = A(-1)` is already an ordinary integer, with no
conjugate-pairing or resultant argument needed), and a sharper floor `M^(-φ(m))` for `m > 2` (via a
resultant/conjugate-pairing argument over the cyclotomic field). This module formalises only the
elementary `m = 2` case, which needs nothing beyond integer polynomial evaluation; the `m > 2` case
needs the field norm of `A(ζ)` in the cyclotomic field `ℚ(ζ_m)` (that the norm of a nonzero
algebraic integer is a nonzero rational integer), which has not yet been assembled here and is left
for a later module.

No `sorry`, no new axiom.
-/

namespace ThreePrimesIntFloorM89

/-- For a polynomial `A` with integer coefficients, `A.eval (-1)` is an ordinary integer, so if it
is nonzero its absolute value is at least `1`: the order-`2` case of the article's lemma, before
dividing by the common denominator `M`. -/
theorem int_floor_order_two (A : Polynomial ℤ) (h : A.eval (-1) ≠ 0) :
    1 ≤ |A.eval (-1)| := Int.one_le_abs h

/-- Dividing a nonzero integer numerator by a positive denominator `M`: with `P = a / M` (the
article's `P_r` at a frequency of exact order `2`, `a = A.eval (-1)` an integer), `P^2 ≥ 1/M^2 =
M⁻²`, matching the article's stated floor for `m = 2`. Stated for a general nonzero integer `a`,
since `int_floor_order_two` above already reduces the article's `A.eval (-1)` to exactly this. -/
theorem rat_floor_order_two (a M : ℤ) (hM : 0 < M) (ha : a ≠ 0) :
    (1 : ℚ) / (M : ℚ) ^ 2 ≤ ((a : ℚ) / (M : ℚ)) ^ 2 := by
  have hM' : (0 : ℚ) < (M : ℚ) := by exact_mod_cast hM
  have h0 : 1 ≤ |a| := Int.one_le_abs ha
  have h1 : (1 : ℚ) ≤ |(a : ℚ)| := by
    have : ((1 : ℤ) : ℚ) ≤ ((|a| : ℤ) : ℚ) := by exact_mod_cast h0
    simpa using this
  have h2 : (1 : ℚ) ≤ (a : ℚ) ^ 2 := by
    rw [← sq_abs]
    calc (1 : ℚ) = 1 ^ 2 := (one_pow 2).symm
    _ ≤ |(a : ℚ)| ^ 2 := by gcongr
  rw [div_pow]
  gcongr

end ThreePrimesIntFloorM89
