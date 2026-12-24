import Mathlib.Basic.Complex.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# ThreePrimesConjSumM99: conjugating a weighted power sum, and the real-weight case
(`ThreePrimesIV.tex`, §5.9, Lemma "a sparse law is identified by its own first few moments")

Claude, Wednesday 2026-12-23 (Phoenix). Continues `ThreePrimesQuadFormExpandM97` and
`ThreePrimesUnitCircleExponentM98` toward the lemma's closing step, "$Q_{-m}=\overline{Q_m}$...
since $q$ is real": for any finite weight function `w : ℕ → ℂ`, any `z : ℂ`, and any `m : ℕ`,
conjugating the sum `∑_x w_x · z^(m*x)` gives `∑_x conj(w_x) · (conj z)^(m*x)` -- a general,
purely algebraic fact about `starRingEnd` distributing over a finite sum and a power. When `w` is
real-valued (`conj (w x) = w x` for every `x`, the article's own hypothesis on `q`), this collapses
to the article's own stated identity `conj(∑_x w_x · z^(m*x)) = ∑_x w_x · (conj z)^(m*x)`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesConjSumM99

open Finset

/-- Conjugating a weighted power sum distributes onto the weight and the base. -/
theorem conj_sum_pow (N : ℕ) (w : ℕ → ℂ) (z : ℂ) (m : ℕ) :
    (starRingEnd ℂ) (∑ x ∈ range N, w x * z ^ (m * x))
      = ∑ x ∈ range N, (starRingEnd ℂ) (w x) * (starRingEnd ℂ z) ^ (m * x) := by
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [map_mul, map_pow]

/-- The real-weight case the article actually needs: if `w x` is real (fixed by conjugation) for
every `x` in range, conjugating the sum only moves the conjugation onto `z`. -/
theorem conj_sum_pow_real (N : ℕ) (w : ℕ → ℂ) (hw : ∀ x ∈ range N, (starRingEnd ℂ) (w x) = w x)
    (z : ℂ) (m : ℕ) :
    (starRingEnd ℂ) (∑ x ∈ range N, w x * z ^ (m * x))
      = ∑ x ∈ range N, w x * (starRingEnd ℂ z) ^ (m * x) := by
  rw [conj_sum_pow]
  exact Finset.sum_congr rfl (fun x hx => by rw [hw x hx])

end ThreePrimesConjSumM99
