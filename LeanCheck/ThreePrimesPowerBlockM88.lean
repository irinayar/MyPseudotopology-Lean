import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# ThreePrimesPowerBlockM88: the article's own `F` is literally a cyclotomic polynomial
(`ThreePrimesIV.tex`, §5.9, Corollary "the prime-power generalisation")

Claude, Wednesday 2026-12-23 (Phoenix). The article's proof of this corollary asserts, in passing,
that its own polynomial `F(X) = ∑_{k<p} X^(k*m)` (`m = p^(n)`, a prime power `p`) is -- "up to this
substitution" -- the `p^(n+1)`-th cyclotomic polynomial, and goes on to prove this by hand via the
Eisenstein criterion. Mathlib already contains this exact identity directly, as a named general
theorem (`Polynomial.cyclotomic_prime_pow_eq_geom_sum`); this module records the identity in the
article's own notation and confirms it needs no separate derivation here.

This is only the identity used to IDENTIFY `F` with a cyclotomic polynomial, not the full
block-equality criterion of the corollary (that `B(z) = 0` for a polynomial `B` at a primitive
`p^(n+1)`-th root of unity `z` holds exactly when `B`'s coefficients are periodic with period `m`):
that bidirectional criterion needs further index-reindexing lemmas not yet assembled cleanly here,
and is left for a later module rather than forced through with a placeholder step.

No `sorry`, no new axiom.
-/

open Polynomial Finset

namespace ThreePrimesPowerBlockM88

/-- `F(X) = ∑_{k<p} X^(k*m)` (with `m = p^n`) equals the `(p*m)`-th cyclotomic polynomial over
`ℚ`, when `p` is prime: the article's own `F` is literally `cyclotomic (p^(n+1))`, confirming (via
Mathlib's own general cyclotomic-polynomial theory, not a from-scratch Eisenstein argument) the
claim made in passing in the article's proof. -/
theorem geomF_eq_cyclotomic {p : ℕ} (hp : p.Prime) (n : ℕ) :
    (∑ k ∈ range p, (X : Polynomial ℚ) ^ (k * p ^ n)) = cyclotomic (p ^ (n + 1)) ℚ := by
  rw [cyclotomic_prime_pow_eq_geom_sum hp]
  congr 1
  funext k
  rw [← pow_mul, mul_comm k (p ^ n)]

end ThreePrimesPowerBlockM88
