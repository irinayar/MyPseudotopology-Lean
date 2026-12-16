import Mathlib
import LeanCheck.PGSixPrimes

/-!
# PGseven, Proposition `prop:Ufails`: property (U) fails when `P` contains almost all primes `1 mod 4`

Core number-theoretic fact only, in this first module: if a prime `p ≠ 2` divides a primitive
value of `x^2 + y^2` (that is, `gcd(x,y) = 1`), then `p ≡ 1 (mod 4)`. This is the key input to
`prop:Ufails`; the Chinese-remainder avoidance step and the construction of the pair family
`n_b = 2b^2 - 2b + 1`, `n_b + 4 = (b-2)^2 + (b+1)^2` are not yet formalized here.
-/

set_option autoImplicit false

namespace PG
namespace SevenUfails

open PG.PrimesSix

/-- If an odd prime `p` divides `b ^ 2 + a ^ 2` with `p ∤ a`, then `p ≡ 1 (mod 4)`. -/
theorem one_mod_four_of_dvd_sq_add_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (a b : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (h : (p : ℤ) ∣ b ^ 2 + a ^ 2) : p % 4 = 1 := by
  have hsq : IsSquare (-(1 : ZMod p)) := by
    have h' : (p : ℤ) ∣ b ^ 2 + (1 : ℤ) * a ^ 2 := by simpa using h
    simpa using isSquare_of_dvd_sq_add hp a b 1 ha h'
  have : Fact p.Prime := ⟨hp⟩
  have hne3 : p % 4 ≠ 3 := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq
  have hodd : p % 2 = 1 := (Nat.Prime.eq_two_or_odd hp).resolve_left hp2
  omega

end SevenUfails
end PG
