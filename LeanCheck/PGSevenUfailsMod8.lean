import Mathlib
import LeanCheck.PGSixPrimes

/-!
# PGseven, Proposition `prop:Ufailsmod8`: core number-theoretic fact

If an odd prime `p` divides a primitive value of `x^2 + 2y^2` (that is, `gcd(x,y) = 1`), then
`p ≡ 1` or `3 (mod 8)`. This is the key input to `prop:Ufailsmod8`; the Chinese-remainder
avoidance step and the pair family are not yet formalized here.
-/

set_option autoImplicit false

namespace PG
namespace SevenUfailsMod8

open PG.PrimesSix

/-- If an odd prime `p` divides `b ^ 2 + 2 * a ^ 2` with `p ∤ a`, then `p ≡ 1` or `3 (mod 8)`. -/
theorem one_or_three_mod_eight_of_dvd_sq_add_two_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a b : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (h : (p : ℤ) ∣ b ^ 2 + 2 * a ^ 2) : p % 8 = 1 ∨ p % 8 = 3 := by
  have hsq : IsSquare (-(2 : ZMod p)) := by
    simpa using isSquare_of_dvd_sq_add hp a b 2 ha h
  have : Fact p.Prime := ⟨hp⟩
  exact (ZMod.exists_sq_eq_neg_two_iff hp2).mp (by simpa using hsq)

end SevenUfailsMod8
end PG
