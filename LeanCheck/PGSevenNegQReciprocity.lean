import Mathlib

/-!
# A general reciprocity fact behind `PGSevenUfailsMod7/Mod11/Mod19`

For a fixed prime `q ≡ 3 (mod 4)` and any odd prime `p ≠ q`, `-q` is a square modulo `p` iff `p` is
a square modulo `q`. This is the single fact that made the sign cancellation in
`PGSevenUfailsMod7.legendreSym_neg_seven`, `PGSevenUfailsMod11.legendreSym_neg_eleven` and
`PGSevenUfailsMod19.legendreSym_neg_nineteen` work without a case split on `p mod 4`: in each of
those, `q ∈ {7, 11, 19}` is `≡ 3 (mod 4)`, so `⌊q/2⌋` is odd, so `1 + ⌊q/2⌋` is even, so the
exponent `⌊p/2⌋ * (1 + ⌊q/2⌋)` is even regardless of the parity of `⌊p/2⌋`. The same applies to
every other prime `q ≡ 3 (mod 4)` that is the (absolute value of the) discriminant of a binary
quadratic form `x^2 + xy + ((q+1)/4)y^2` of class number one, in particular `q = 43, 67, 163`;
this module proves the general fact once, instead of repeating the three-module pattern for each
such `q`. It does not by itself give new propositions for PGseven: the pair family, the
Chinese-remainder avoidance, and the numerical verification for `q = 43, 67, 163` are not
attempted here.
-/

set_option autoImplicit false

namespace PG
namespace SevenNegQReciprocity

private theorem self_inverse_pow (n : ℕ) : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by
  rw [← pow_add, show n + n = 2 * n by ring, pow_mul]
  norm_num

/-- For a fixed prime `q ≡ 3 (mod 4)` and any odd prime `p ≠ q`, `-q` is a square modulo `p` iff
`p` is a square modulo `q`. Generalizes the `q = 7, 11, 19` cases used elsewhere. -/
theorem legendreSym_neg_of_three_mod_four {p q : ℕ} [Fact p.Prime] [Fact q.Prime]
    (hp2 : p ≠ 2) (hq2 : q ≠ 2) (hq4 : q % 4 = 3) (hpq : p ≠ q) :
    legendreSym p (-(q : ℤ)) = legendreSym q (p : ℤ) := by
  have hp : p.Prime := Fact.out
  have hq : q.Prime := Fact.out
  have h1 : legendreSym p (-(q : ℤ)) = legendreSym p (-1 : ℤ) * legendreSym p (q : ℤ) := by
    have e : (-(q : ℤ)) = (-1) * (q : ℤ) := by ring
    rw [e]; exact legendreSym.mul p (-1) (q : ℤ)
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left hp2
  have h2 : legendreSym p (-1 : ℤ) = (-1 : ℤ) ^ (p / 2) := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_eq_neg_one_pow hodd]
  have h3 : legendreSym q (p : ℤ) = (-1 : ℤ) ^ (p / 2 * (q / 2)) * legendreSym p (q : ℤ) :=
    legendreSym.quadratic_reciprocity' hp2 hq2
  have hc := self_inverse_pow (p / 2 * (q / 2))
  have h4 : legendreSym p (q : ℤ) = (-1 : ℤ) ^ (p / 2 * (q / 2)) * legendreSym q (p : ℤ) := by
    rw [h3, ← mul_assoc, hc, one_mul]
  rw [h1, h2, h4, ← mul_assoc, ← pow_add]
  -- q ≡ 3 (mod 4) makes ⌊q/2⌋ odd, so 1 + ⌊q/2⌋ is even, so ⌊p/2⌋ * (1 + ⌊q/2⌋) is even.
  obtain ⟨j, hj⟩ : ∃ j, q / 2 = 2 * j + 1 := ⟨q / 4, by omega⟩
  have hexp : p / 2 + p / 2 * (q / 2) = 2 * (p / 2 * (j + 1)) := by rw [hj]; ring
  rw [hexp, pow_mul]
  norm_num

end SevenNegQReciprocity
end PG
