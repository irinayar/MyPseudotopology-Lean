import LeanCheck.ThreePrimesVanishOnSupportM101
import Mathlib.RingTheory.RootsOfUnity.PrimitiveRoots

/-!
# ThreePrimesVanishIffSupportM102: the constructed polynomial vanishes exactly on its support
(`ThreePrimesIV.tex`, §5.9, Lemma "a sparse law is identified by its own first few moments")

Claude, Wednesday 2026-12-23 (Phoenix). Strengthens `ThreePrimesVanishOnSupportM101` from a
one-way vanishing fact to the full "exactly": for `z` a primitive `d`-th root of unity and
`S ⊆ range d`, the polynomial `f(X) = ∏_{j∈S} (X - z^j)` vanishes at `z^x` (`x ∈ range d`) if and
only if `x ∈ S` -- not merely if, which is all `M101` gave. The new, harder direction uses
`IsPrimitiveRoot.pow_inj` (distinct exponents below `d` give distinct powers of a primitive `d`-th
root) together with `Finset.prod_eq_zero_iff` (a product vanishes only if one of its own factors
does). This is exactly the fact the identifiability lemma's own proof uses to conclude, from
`Σ = ∑_x q_x|f(z^x)|^2 = 0`, that every `x` with `q_x > 0` lies in `S`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesVanishIffSupportM102

open Finset Polynomial ThreePrimesVanishOnSupportM101

/-- The constructed polynomial vanishes at `z^x` (for `x` in the ambient range `d`) if and only if
`x` lies in the chosen support `S`. -/
theorem eval_prod_linear_eq_zero_iff {d : ℕ} {z : ℂ} (hz : IsPrimitiveRoot z d)
    {S : Finset ℕ} (hS : S ⊆ range d) {x : ℕ} (hx : x ∈ range d) :
    (∏ j ∈ S, (X - C (z ^ j))).eval (z ^ x) = 0 ↔ x ∈ S := by
  constructor
  · intro h
    rw [Polynomial.eval_prod] at h
    obtain ⟨j, hjS, hj0⟩ := Finset.prod_eq_zero_iff.mp h
    simp only [eval_sub, eval_X, eval_C, sub_eq_zero] at hj0
    have hj_range : j ∈ range d := hS hjS
    have hxj : x = j := hz.pow_inj (Finset.mem_range.mp hx) (Finset.mem_range.mp hj_range) hj0
    rwa [hxj]
  · intro hxS
    exact eval_prod_linear_eq_zero S (fun j => z ^ j) hxS

end ThreePrimesVanishIffSupportM102
