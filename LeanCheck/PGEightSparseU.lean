import Mathlib
import LeanCheck.PGSixPrimes

/-!
# PGeight, Theorem `thm:sparseU`: core number-theoretic fact

For a positive integer `D`, an even `z`, and a prime `r`: every prime factor `p ∤ z` of
`1 + D * z ^ 2`, and every prime factor `p ∤ z` of `r ^ 2 + D * z ^ 2`, makes `-D` a square
modulo `p`. Both are direct instances of `PGSixPrimes.isSquare_of_dvd_sq_add`; no reciprocity
step is needed here, since the article's set of "good" primes `P` is defined directly as the
primes `p` with `-D` a square modulo `p`. The Chinese-remainder avoidance of the finite
exceptional set, the sieve argument for an infinite exceptional set, and the choice of `r`
avoiding its own finitely many bad residues are not formalized here.
-/

set_option autoImplicit false

namespace PG
namespace EightSparseU

open PG.PrimesSix

/-- Every prime factor `p ∤ z` of `1 + D * z ^ 2` makes `-D` a square modulo `p`. -/
theorem isSquare_neg_of_dvd_one_add {p : ℕ} (hp : p.Prime) (D z : ℤ)
    (hz : ¬ (p : ℤ) ∣ z) (h : (p : ℤ) ∣ 1 + D * z ^ 2) : IsSquare (-(D : ZMod p)) := by
  have h' : (p : ℤ) ∣ (1 : ℤ) ^ 2 + D * z ^ 2 := by simpa using h
  exact isSquare_of_dvd_sq_add hp z 1 D hz h'

/-- Every prime factor `p ∤ z` of `r ^ 2 + D * z ^ 2` makes `-D` a square modulo `p`. -/
theorem isSquare_neg_of_dvd_rsq_add {p : ℕ} (hp : p.Prime) (D z r : ℤ)
    (hz : ¬ (p : ℤ) ∣ z) (h : (p : ℤ) ∣ r ^ 2 + D * z ^ 2) : IsSquare (-(D : ZMod p)) :=
  isSquare_of_dvd_sq_add hp z r D hz h

end EightSparseU
end PG
