import Mathlib

/-!
# PGnine, Remark `rem:anydepths`(3): good depth sets are not closed under sums

For `N = {2^n}` and `J = {2^k ± k : k ≥ 5}`: `k < 2^(k-2)`, so `2^k` is the nearest power of two
to `2^k ± k`, while `(2^k + k) + (2^k - k) = 2^(k+1)`.
-/

namespace PG
namespace NineDepthSums

theorem lt_two_pow_sub_two (k : ℕ) (hk : 5 ≤ k) : k < 2 ^ (k - 2) := by
  induction k, hk using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have h : n + 1 - 2 = (n - 2) + 1 := by omega
    rw [h, pow_succ]
    have : 1 ≤ 2 ^ (n - 2) := Nat.one_le_two_pow
    omega

theorem sum_pair (k : ℕ) (hk : k ≤ 2 ^ k) : (2 ^ k + k) + (2 ^ k - k) = 2 ^ (k + 1) := by
  rw [pow_succ]
  omega

/-- `2^k + k` lies strictly between `2^k` and `2^(k+1) - k`, so its distance to the powers of two
is `k`. -/
theorem plus_far (k : ℕ) (hk : 5 ≤ k) : 2 ^ k + k + k < 2 ^ (k + 1) := by
  have h := lt_two_pow_sub_two k hk
  have h2 : 2 ^ k = 4 * 2 ^ (k - 2) := by
    rw [show k = (k - 2) + 2 by omega, pow_add]
    simp only [Nat.add_sub_cancel]
    ring
  rw [pow_succ]
  omega

theorem minus_far (k : ℕ) (hk : 5 ≤ k) : 2 ^ (k - 1) + k < 2 ^ k - k := by
  have h := lt_two_pow_sub_two k hk
  have h2 : 2 ^ k = 4 * 2 ^ (k - 2) := by
    rw [show k = (k - 2) + 2 by omega, pow_add]
    simp only [Nat.add_sub_cancel]
    ring
  have h3 : 2 ^ (k - 1) = 2 * 2 ^ (k - 2) := by
    rw [show k - 1 = (k - 2) + 1 by omega, pow_succ]
    ring
  omega

end NineDepthSums
end PG
