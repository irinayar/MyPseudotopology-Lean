import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic

/-!
# ThreePrimesGridRigidityM87: prime-grid rational-weight rigidity (`ThreePrimesIV.tex`, §5.9,
Corollary "prime grid size with rational weights forces uniformity")

Claude, Wednesday 2026-12-23 (Phoenix). The core algebraic fact behind the article's corollary:
a nonzero polynomial over `ℚ` of degree less than a prime `d`, vanishing at a primitive `d`-th
root of unity, is a rational scalar multiple of `1 + X + ... + X^(d-1)`. In the article this is
applied to the polynomial `∑ j, p j • X ^ j` built from a rational weight vector `p` on a grid of
prime size `d`, whose vanishing at a primitive `d`-th root of unity is exactly the condition
`P_r = 0` of Lemma "an exact spectral criterion" (`lem:spectral`); combined with `∑ j, p j = 1`,
this forces every weight to equal `1/d`.

The proof goes through the `d`-th cyclotomic polynomial `Φ_d = cyclotomic d ℚ`, which Mathlib
already knows is irreducible over `ℚ` (`Polynomial.cyclotomic.irreducible_rat`) and is the minimal
polynomial of any primitive `d`-th root of unity (`Polynomial.cyclotomic_eq_minpoly_rat`); a
polynomial vanishing at that root is then divisible by `Φ_d` (`minpoly.dvd`), and comparing degrees
(`Φ_d` has degree `d - 1 = φ(d)` since `d` is prime) forces the quotient to be a nonzero constant,
giving the stated scalar multiple -- the article's own Eisenstein-criterion argument for the
irreducibility of `Φ_d` is replaced here by Mathlib's own general cyclotomic-polynomial theory,
not reproved from scratch, since that is already a fully checked part of Mathlib.

Not formalised: the passage from this polynomial fact to the article's own weight-vector and
discrete-Fourier-transform language (Lemma `lem:spectral`'s own statement, and the final step
`∑ j, p j = 1 ⟹ c = 1/d`), and the converse direction (uniform weights give a translation-
independent `Y`), both of which are elementary once this core fact is granted.

No `sorry`, no new axiom.
-/

open Polynomial

namespace ThreePrimesGridRigidityM87

/-- A nonzero polynomial over `ℚ` of degree less than a prime `d`, vanishing at a primitive
`d`-th root of unity, is a rational scalar multiple of `1 + X + ... + X^(d-1)`. -/
theorem prime_grid_rigidity_core {d : ℕ} (hd : d.Prime) (p : Polynomial ℚ)
    (hdeg : p.natDegree < d) (hp : p ≠ 0) {ζ : ℂ} (hζ : IsPrimitiveRoot ζ d)
    (hroot : Polynomial.aeval ζ p = 0) :
    ∃ c : ℚ, p = c • (∑ i ∈ Finset.range d, (X : Polynomial ℚ) ^ i) := by
  have : Fact d.Prime := ⟨hd⟩
  -- The minimal polynomial of `ζ` over `ℚ` is the `d`-th cyclotomic polynomial.
  have hmin : cyclotomic d ℚ = minpoly ℚ ζ := cyclotomic_eq_minpoly_rat hζ hd.pos
  -- `p` vanishes at `ζ`, so the minimal polynomial divides it.
  have hdvd0 : minpoly ℚ ζ ∣ p := minpoly.dvd ℚ ζ hroot
  have hdvd : cyclotomic d ℚ ∣ p := hmin ▸ hdvd0
  obtain ⟨r, hr⟩ := hdvd
  have hr_ne : r ≠ 0 := by
    intro hr0
    exact hp (by rw [hr, hr0, mul_zero])
  have hdegP : p.natDegree = (cyclotomic d ℚ).natDegree + r.natDegree :=
    hr ▸ (cyclotomic.monic d ℚ).natDegree_mul' hr_ne
  have hdegcyc : (cyclotomic d ℚ).natDegree = d - 1 := by
    rw [natDegree_cyclotomic]
    exact Nat.totient_prime hd
  have hr0 : r.natDegree = 0 := by omega
  set c := r.coeff 0 with hc_def
  have hrC : r = C c := eq_C_coeff_zero_iff_natDegree_eq_zero.mpr hr0
  refine ⟨c, ?_⟩
  rw [hr, hrC, smul_eq_C_mul, cyclotomic_prime ℚ d, mul_comm]

end ThreePrimesGridRigidityM87
