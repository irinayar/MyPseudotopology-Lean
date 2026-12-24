import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Basic.Complex.Basic

/-!
# ThreePrimesQuadFormExpandM97: the quadratic-form expansion behind the identifiability lemma
(`ThreePrimesIV.tex`, §5.9, Lemma "a sparse law is identified by its own first few moments")

Claude, Wednesday 2026-12-23 (Phoenix). Formalises the core algebraic identity underlying the
lemma's own proof step "$\Sigma = \sum_x q_x|f(\zeta^x)|^2 \ge 0$... Expanding
$|f(\zeta^x)|^2 = f(\zeta^x)\overline{f(\zeta^x)}
= \sum_{i,i'} c_i\overline{c_{i'}}\,\zeta^{(i-i')x}$
and summing against $q_x$ gives $\Sigma = \sum_{i,i'} c_i\overline{c_{i'}}\,Q_{i-i'}$": for any
finite weight function `w`, any polynomial coefficients `c`, and any complex number `z`, expanding
`∑_x w_x · (f(z^x) * conj(f(z^x)))` (the weighted sum of `f`'s squared modulus, written without
norms as a product with its own conjugate) by swapping the order of summation gives exactly
`∑_i ∑_i' c_i · conj(c_i') · (∑_x w_x · z^(i*x) · (conj z)^(i'*x))` -- a purely algebraic
rearrangement, needing no assumption on `z` (such as `|z| = 1`) at all. The further simplification
of the inner sum to a quantity depending only on `i - i'` (using `z * conj z = 1` for `z` on the
unit circle), and the reality/moment-matching argument that follows it in the article's own proof,
are separate, not attempted here.

No `sorry`, no new axiom.
-/

namespace ThreePrimesQuadFormExpandM97

open Finset

/-- The quadratic-form expansion: summing `f`'s squared modulus (written as `f * conj f`),
weighted by `w`, equals a double sum over `f`'s own coefficients. -/
theorem quadform_expand (N D : ℕ) (w : ℕ → ℂ) (c : ℕ → ℂ) (z : ℂ) :
    (∑ x ∈ range D, w x *
        ((∑ i ∈ range N, c i * z ^ (i * x)) * (starRingEnd ℂ) (∑ i ∈ range N, c i * z ^ (i * x))))
      = ∑ i ∈ range N, ∑ i' ∈ range N,
          c i * (starRingEnd ℂ) (c i') *
            ∑ x ∈ range D, w x * z ^ (i * x) * (starRingEnd ℂ z) ^ (i' * x) := by
  have hterm : ∀ x ∈ range D,
      w x * ((∑ i ∈ range N, c i * z ^ (i * x)) *
        (starRingEnd ℂ) (∑ i ∈ range N, c i * z ^ (i * x)))
      = ∑ i ∈ range N, ∑ i' ∈ range N,
          w x * (c i * z ^ (i * x)) * (starRingEnd ℂ) (c i' * z ^ (i' * x)) := by
    intro x _
    rw [map_sum, Finset.sum_mul_sum]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i' _
    ring
  calc (∑ x ∈ range D, w x *
          ((∑ i ∈ range N, c i * z ^ (i * x)) *
            (starRingEnd ℂ) (∑ i ∈ range N, c i * z ^ (i * x))))
      = ∑ x ∈ range D, ∑ i ∈ range N, ∑ i' ∈ range N,
          w x * (c i * z ^ (i * x)) * (starRingEnd ℂ) (c i' * z ^ (i' * x)) :=
        Finset.sum_congr rfl hterm
    _ = ∑ i ∈ range N, ∑ i' ∈ range N, ∑ x ∈ range D,
          w x * (c i * z ^ (i * x)) * (starRingEnd ℂ) (c i' * z ^ (i' * x)) := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl
        intro i _
        rw [Finset.sum_comm]
    _ = ∑ i ∈ range N, ∑ i' ∈ range N,
          c i * (starRingEnd ℂ) (c i') *
            ∑ x ∈ range D, w x * z ^ (i * x) * (starRingEnd ℂ z) ^ (i' * x) := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro i' _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        rw [map_mul, map_pow]
        ring

end ThreePrimesQuadFormExpandM97
