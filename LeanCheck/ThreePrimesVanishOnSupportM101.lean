import Mathlib.Algebra.Polynomial.Eval.Degree
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Basic.Complex.Basic

/-!
# ThreePrimesVanishOnSupportM101: the constructed polynomial vanishes on its own support
(`ThreePrimesIV.tex`, §5.9, Lemma "a sparse law is identified by its own first few moments")

Claude, Wednesday 2026-12-23 (Phoenix). Formalises the one remaining genuinely new fact needed to
finish the lemma's proof, beyond the bridging argument already assembled in
`ThreePrimesCrossTermEqM100`: "$f(X)=\prod_{j=1}^k(X-\mathbf e(-z_j/d))$... vanishing exactly at
the $k$ points $\mathbf e(-z_j/d)$ among the $d$-th roots of unity." In general form, for any
finite set `S` of indices and any function `z : ℕ → ℂ`: the polynomial
`f(X) = ∏_{j∈S} (X - z_j)` evaluates to `0` at every `z_x` with `x ∈ S` -- immediate from the
product having `(X - z_x)` as one of its own factors, but still worth stating and proving directly
rather than left implicit, since it is exactly what the proof's own sentence "every $x$ with
$p_x>0$ lies in $S$, where $f$ vanishes by construction" relies on.

The remaining elementary step of the proof -- that a sum of non-negative terms equal to `0` forces
each term to vanish -- needs no new module: it is already `Finset.sum_eq_zero_iff_of_nonneg` in
Mathlib, applied directly to `Σ = ∑_x q_x·|f(z^x)|^2 = 0` to conclude `q_x·|f(z^x)|^2 = 0` for
every `x`, hence (since `q_x ≥ 0`, `|f(z^x)|^2 ≥ 0`, and a product of non-negatives is `0` only if a
factor is) `q_x > 0 ⟹ f(z^x) = 0`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesVanishOnSupportM101

open Finset Polynomial

/-- The polynomial built as a product of linear factors `(X - z_j)` over a finite index set `S`
vanishes at `z_x` for every `x ∈ S` -- immediate from `(X - z_x)` being one of its own factors. -/
theorem eval_prod_linear_eq_zero {ι : Type*} (S : Finset ι) (z : ι → ℂ) {x : ι} (hx : x ∈ S) :
    (∏ j ∈ S, (X - C (z j))).eval (z x) = 0 := by
  rw [Polynomial.eval_prod]
  apply Finset.prod_eq_zero hx
  simp

end ThreePrimesVanishOnSupportM101
