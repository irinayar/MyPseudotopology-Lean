import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-!
# ThreePrimesVandermondeRowsM96: distinct roots of unity give independent character rows
(`ThreePrimesIV.tex`, §5.9, Lemma "the real-weight analogue of uniformity: how much freedom
survives")

Claude, Wednesday 2026-12-23 (Phoenix). Formalises the linear-algebra backbone of the lemma's own
proof: "the corresponding complex exponentials ... for the distinct frequencies ... are linearly
independent functions of j (distinct characters of Z/dZ)." In general form, for a field `K`, a
number of rows `s+1` no larger than a number of columns `d`, and `s+1` *distinct* nodes
`v : Fin (s+1) → K`: the `s+1` functions `i ↦ (j ↦ (v i)^(j:ℕ))`, each regarded as a vector in
`Fin d → K`, are linearly independent over `K`.

The proof restricts any vanishing linear combination to its first `s+1` coordinates, where it
becomes exactly a `vecMul` equation against a genuine square Vandermonde matrix; since the nodes
are distinct, that matrix is invertible, forcing every coefficient to vanish.

No `sorry`, no new axiom.
-/

namespace ThreePrimesVandermondeRowsM96

open Finset Matrix

variable {K : Type*} [Field K]

/-- Distinct nodes give linearly independent "row" vectors of a (possibly wide) Vandermonde
matrix: the functions `i ↦ (j ↦ v_i ^ j)`, as vectors in `Fin d → K`, are linearly independent
whenever `s + 1 ≤ d` and `v` is injective. -/
theorem linearIndependent_vandermonde_rows {s d : ℕ} (hsd : s + 1 ≤ d) {v : Fin (s + 1) → K}
    (hv : Function.Injective v) :
    LinearIndependent K (fun i : Fin (s + 1) => (fun j : Fin d => (v i) ^ (j : ℕ))) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  have hdetT : (vandermonde v).det ≠ 0 := det_vandermonde_ne_zero_iff.mpr hv
  have hrestrict : Matrix.vecMul c (vandermonde v) = 0 := by
    funext j
    have hj : (j : ℕ) < d := by omega
    have heq := congrFun hc ⟨j, hj⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heq
    simpa [Matrix.vecMul, dotProduct, vandermonde_apply, mul_comm] using heq
  have hinj : Function.Injective (fun x : Fin (s + 1) → K => Matrix.vecMul x (vandermonde v)) :=
    Matrix.vecMul_injective_iff_isUnit.mpr
      (Matrix.isUnit_iff_isUnit_det _ |>.mpr (Ne.isUnit hdetT))
  have hc0 : c = 0 := hinj (by simpa using hrestrict)
  intro i
  exact congrFun hc0 i

end ThreePrimesVandermondeRowsM96
