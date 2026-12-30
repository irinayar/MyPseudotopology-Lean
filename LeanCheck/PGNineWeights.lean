import Mathlib

/-!
# PGnine, Remark `rem:depthsets` (6): monotone weights

For nonincreasing nonnegative weights, `n · w_{n-1}^2 ≤ ∑_{k<n} w_k^2`.
-/

namespace PG
namespace NineWeights

theorem mul_sq_le_sum (w : ℕ → ℝ) (hw : Antitone w) (h0 : ∀ n, 0 ≤ w n) (n : ℕ) :
    (n + 1 : ℝ) * w n ^ 2 ≤ ∑ k ∈ Finset.range (n + 1), w k ^ 2 := by
  have : ∀ k ∈ Finset.range (n + 1), w n ^ 2 ≤ w k ^ 2 := by
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact pow_le_pow_left₀ (h0 n) (hw hkn) 2
  calc (n + 1 : ℝ) * w n ^ 2 = ∑ _k ∈ Finset.range (n + 1), w n ^ 2 := by
        simp [Finset.sum_const, Finset.card_range]
    _ ≤ ∑ k ∈ Finset.range (n + 1), w k ^ 2 := Finset.sum_le_sum this

end NineWeights
end PG
