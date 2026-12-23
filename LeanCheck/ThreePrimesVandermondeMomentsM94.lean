import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# ThreePrimesVandermondeMomentsM94: distinct nodes, matching power sums, forces equal weights
(`ThreePrimesIV.tex`, §5.9, Lemma "a sparse law is identified by its own first few moments")

Claude, Wednesday 2026-12-23 (Phoenix). Formalises the closing algebraic step of the lemma's own
proof: "the Vandermonde matrix ... is invertible; matching `P_0,...,P_{k-1}` ... forces the two
weight vectors on `S` to coincide." In general form: given `n` *distinct* nodes `v : Fin n → K`
(`K` a field) and two weight vectors `c, c' : Fin n → K`, if the first `n` power sums
`∑_i c i * (v i)^m` and `∑_i c' i * (v i)^m` agree for every `m < n`, then `c = c'`.

The harder, earlier part of the lemma's proof (the quadratic-form argument `Σ q_x|f(ζ^x)|^2 = 0`
showing `q`'s support is contained in `S` in the first place) is a separate, more intricate
argument not attempted here, left for a later module.

No `sorry`, no new axiom.
-/

namespace ThreePrimesVandermondeMomentsM94

open Matrix Finset

variable {K : Type*} [Field K] {n : ℕ}

/-- The power-sum map `c ↦ (m ↦ ∑_i c i * (v i)^m)` is exactly `(vandermonde v)ᵀ.mulVec c`. -/
theorem powerSum_eq_mulVec_transpose (v : Fin n → K) (c : Fin n → K) (m : Fin n) :
    (∑ i, c i * (v i) ^ (m : ℕ)) = (vandermonde v)ᵀ.mulVec c m := by
  simp [Matrix.mulVec, dotProduct, vandermonde_apply, mul_comm]

/-- Distinct nodes, matching power sums up to order `n-1`, forces equal weight vectors. -/
theorem moments_determine_weights {v : Fin n → K} (hv : Function.Injective v)
    {c c' : Fin n → K} (hmatch : ∀ m : Fin n, ∑ i, c i * (v i) ^ (m : ℕ)
      = ∑ i, c' i * (v i) ^ (m : ℕ)) : c = c' := by
  have hdet : (vandermonde v).det ≠ 0 := (det_vandermonde_ne_zero_iff).mpr hv
  have hdetT : (vandermonde v)ᵀ.det ≠ 0 := by rwa [Matrix.det_transpose]
  have hmul : (vandermonde v)ᵀ.mulVec c = (vandermonde v)ᵀ.mulVec c' := by
    funext m
    rw [← powerSum_eq_mulVec_transpose, ← powerSum_eq_mulVec_transpose]
    exact hmatch m
  have hinj : Function.Injective ((vandermonde v)ᵀ).mulVec :=
    Matrix.mulVec_injective_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det _ |>.mpr
      (Ne.isUnit hdetT))
  exact hinj hmul

end ThreePrimesVandermondeMomentsM94
