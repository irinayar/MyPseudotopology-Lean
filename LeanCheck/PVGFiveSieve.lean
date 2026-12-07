import Mathlib

/-!
# PVG IV: the integer `-1` is not a Bohr cluster point of `2^n - 3^m`

The number-theoretic step of the remark after Proposition `prop:onelimit` of PVG IV (PVGfive):
for `n ≥ 4` and every `m`, the difference `2^n - 3^m` is never congruent to `-1` modulo `80`.
So the character `x ↦ x/80` keeps all these differences at distance at least `1/80` from `-1`
modulo `1`.  (The translation into the Bohr topology is in the article and is not formalized.)
-/

namespace PVGFive
namespace Sieve

/-- Powers of `2` beyond the fourth have residues `16, 32, 64, 48` modulo `80`. -/
lemma two_pow_mod (n : ℕ) (hn : 4 ≤ n) :
    2 ^ n % 80 = 16 ∨ 2 ^ n % 80 = 32 ∨ 2 ^ n % 80 = 64 ∨ 2 ^ n % 80 = 48 := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ k _ ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h | h <;> rw [h] <;> norm_num

/-- Powers of `3` have residues `1, 3, 9, 27` modulo `80`. -/
lemma three_pow_mod (m : ℕ) :
    3 ^ m % 80 = 1 ∨ 3 ^ m % 80 = 3 ∨ 3 ^ m % 80 = 9 ∨ 3 ^ m % 80 = 27 := by
  induction m with
  | zero => norm_num
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    rcases ih with h | h | h | h <;> rw [h] <;> norm_num

/-- **`-1` is excluded by the modulus `80`:** `2^n + 1 ≢ 3^m (mod 80)` for `n ≥ 4`. -/
theorem minus_one_excluded (n m : ℕ) (hn : 4 ≤ n) : (2 ^ n + 1) % 80 ≠ 3 ^ m % 80 := by
  rw [Nat.add_mod]
  rcases two_pow_mod n hn with h | h | h | h <;> rcases three_pow_mod m with h' | h' | h' | h' <;>
    rw [h, h'] <;> norm_num

/-- The same statement over the integers: `2^n - 3^m - (-1)` is not divisible by `80`. -/
theorem minus_one_excluded_int (n m : ℕ) (hn : 4 ≤ n) :
    ¬ ((80 : ℤ) ∣ (2 : ℤ) ^ n - 3 ^ m - (-1)) := by
  intro h
  apply minus_one_excluded n m hn
  have ha : (2 : ℤ) ^ n = ((2 ^ n : ℕ) : ℤ) := by push_cast; ring
  have hb : (3 : ℤ) ^ m = ((3 ^ m : ℕ) : ℤ) := by push_cast; ring
  rw [ha, hb] at h
  generalize 2 ^ n = a at h ⊢
  generalize 3 ^ m = b at h ⊢
  omega

end Sieve
end PVGFive
