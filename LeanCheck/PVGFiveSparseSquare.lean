import Mathlib
import LeanCheck.PVGFiveSparse

/-!
# The numbers `2^(n²)`, `n ≥ 1`, satisfy the hypotheses of `PVGFiveSparse` (Lean check)

So the theorems of `PVGFiveSparse`, `PVGFiveSparseGroup` and `PVGFiveSparseCof` apply to the set
`{0} ∪ {± 2^(n²) : n ≥ 1}`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

open Filter Topology

namespace PVGFive
namespace Sparse

theorem fast_square : Fast (fun n => (2 : ℝ) ^ ((n + 1) ^ 2)) where
  pos n := by positivity
  mono := by
    intro a b h
    exact pow_lt_pow_right₀ one_lt_two (Nat.pow_lt_pow_left (by omega) two_ne_zero)
  ratio := by
    have h : (fun k : ℕ => (2 : ℝ) ^ ((k + 1 + 1) ^ 2) / 2 ^ ((k + 1) ^ 2))
        = fun k => (2 : ℝ) ^ (2 * k + 3) := by
      funext k
      rw [div_eq_iff (by positivity), ← pow_add]
      congr 1
      ring
    rw [h]
    exact (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).comp
      (tendsto_atTop_mono (fun k => by simp only [id]; omega) tendsto_id)

end Sparse
end PVGFive

#print axioms PVGFive.Sparse.fast_square
