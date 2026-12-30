import Mathlib

/-!
# PGnine, Remark `rem:anydepths`(3), dilations of geometric shells

For `q ≥ 2` and `N = ⋃_k [q^(2k), q^(2k+1))`:
* `mul_shell`: multiplication by `q` moves the shell `[q^a, q^(a+1))` onto `[q^(a+1), q^(a+2))`,
  so it exchanges `N` and its complement on large numbers;
* `left_dist`: the distance from `q^a - 1` grows under multiplication by `q^2`:
  `q^2 j - (q^(a+2) - 1) = q^2 (j - (q^a - 1) - 1) + 1`.
-/

namespace PG
namespace NineDilateShell

theorem mul_shell (q a j : ℕ) (h1 : q ^ a ≤ j) (h2 : j < q ^ (a + 1)) (hq : 0 < q) :
    q ^ (a + 1) ≤ q * j ∧ q * j < q ^ (a + 2) := by
  constructor
  · rw [pow_succ, mul_comm]; exact Nat.mul_le_mul_left q h1
  · rw [show a + 2 = (a + 1) + 1 by ring, pow_succ, mul_comm (q ^ (a + 1)) q]
    exact Nat.mul_lt_mul_of_pos_left h2 hq

theorem left_dist (q j : ℤ) (n : ℕ) :
    q ^ 2 * j - (q ^ (n + 2) - 1) = q ^ 2 * (j - (q ^ n - 1) - 1) + 1 := by
  ring

end NineDilateShell
end PG
