import Mathlib

/-!
# PGnine, Remark `rem:anydepths`(3): signed sums land in the last block

If `x_i ≥ 0` and `ε_i ∈ {-1, 0, 1}`, then `|∑_{i<n} ε_i x_i| ≤ ∑_{i<n} x_i = s_n`.
So a signed sum whose largest index `n` has sign `+1` lies within `s_n` of `x_n`
(`in_block`), hence in the interval `[x_n - r_n, x_n + r_n]` with `r_n = s_n + n`.
-/

namespace PG
namespace NineSignedSums

theorem abs_signed_le (x ε : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (hε : ∀ i, |ε i| ≤ 1) (n : ℕ) :
    |∑ i ∈ Finset.range n, ε i * x i| ≤ ∑ i ∈ Finset.range n, x i := by
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul, abs_of_nonneg (hx i)]
  exact mul_le_of_le_one_left (hx i) (hε i)

theorem in_block (x ε : ℕ → ℝ) (hx : ∀ i, 0 ≤ x i) (hε : ∀ i, |ε i| ≤ 1) (n : ℕ) :
    |(x n + ∑ i ∈ Finset.range n, ε i * x i) - x n| ≤ ∑ i ∈ Finset.range n, x i := by
  rw [add_sub_cancel_left]
  exact abs_signed_le x ε hx hε n

end NineSignedSums
end PG
