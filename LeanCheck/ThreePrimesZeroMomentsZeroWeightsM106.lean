import LeanCheck.ThreePrimesVandermondeMomentsM94

/-!
# ThreePrimesZeroMomentsZeroWeightsM106: distinct nodes, vanishing moments, forces zero weights
(`ThreePrimesIV.tex`, §5.9, Lemma "the real-weight analogue of uniformity")

Claude, Thursday 2026-12-24 (Phoenix). A small, reusable building block for assembling Lemma
5.34's own full dimension count -- the next piece needed after
`ThreePrimesConjugatePairRedundancyM105` (conjugate-pair and self-paired real-constraint counts):
showing the real and imaginary parts of the moment functionals, together with the normalisation
functional, are *linearly independent* as real functionals on `ℝ^d`. That argument's own
algebraic core, once the real relation is converted to a complex one (pairing each conjugate
pair's real/imaginary coefficients into one complex coefficient), is exactly: distinct nodes with
*all* power sums vanishing forces *all* weights to vanish -- the homogeneous special case of
`ThreePrimesVandermondeMomentsM94.moments_determine_weights` (taking the second weight vector to
be identically `0`), isolated here under its own name so later modules can cite it directly.

No `sorry`, no new axiom.
-/

namespace ThreePrimesZeroMomentsZeroWeightsM106

variable {K : Type*} [Field K] {n : ℕ}

/-- Distinct nodes, vanishing power sums up to order `n-1`, forces every weight to vanish. -/
theorem zero_moments_zero_weights {v : Fin n → K} (hv : Function.Injective v) {c : Fin n → K}
    (hmatch : ∀ m : Fin n, ∑ i, c i * (v i) ^ (m : ℕ) = 0) : c = 0 :=
  ThreePrimesVandermondeMomentsM94.moments_determine_weights hv
    (c' := 0) (fun m => by simpa using hmatch m)

end ThreePrimesZeroMomentsZeroWeightsM106
