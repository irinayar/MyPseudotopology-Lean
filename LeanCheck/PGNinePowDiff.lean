import Mathlib

/-!
# PGnine, Remark `rem:anydepths`(3): differences of powers of two

A positive integer is a difference `2^a - 2^b` (`b < a`) in at most one way: the smaller
exponent is the `2`-adic valuation.  Used for the continuum of pairwise incomparable
families of good depth sets.
-/

namespace PG
namespace NinePowDiff

theorem val_eq (b d : ℕ) (hd : 1 ≤ d) : padicValNat 2 (2 ^ b * (2 ^ d - 1)) = b := by
  have h1 : 2 ∣ 2 ^ d := dvd_pow_self 2 (by omega)
  have h2 : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) hd
  have hodd : ¬ 2 ∣ 2 ^ d - 1 := by
    obtain ⟨k, hk⟩ := h1
    omega
  rw [padicValNat.mul (by positivity) (by omega), padicValNat.prime_pow,
    padicValNat.eq_zero_of_not_dvd hodd, add_zero]

theorem pow_sub_unique {a b a' b' : ℕ} (h : b < a) (h' : b' < a')
    (he : 2 ^ a - 2 ^ b = 2 ^ a' - 2 ^ b') : a = a' ∧ b = b' := by
  have e1 : 2 ^ a - 2 ^ b = 2 ^ b * (2 ^ (a - b) - 1) := by
    rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' h.le]
  have e2 : 2 ^ a' - 2 ^ b' = 2 ^ b' * (2 ^ (a' - b') - 1) := by
    rw [Nat.mul_sub_one, ← pow_add, Nat.add_sub_cancel' h'.le]
  have hb : b = b' := by
    have := congrArg (padicValNat 2) he
    rw [e1, e2, val_eq b (a - b) (by omega), val_eq b' (a' - b') (by omega)] at this
    exact this
  subst hb
  have h1 : 2 ^ b < 2 ^ a := Nat.pow_lt_pow_right (by norm_num) h
  have h2 : 2 ^ b < 2 ^ a' := Nat.pow_lt_pow_right (by norm_num) h'
  have : 2 ^ a = 2 ^ a' := by omega
  exact ⟨Nat.pow_right_injective le_rfl this, rfl⟩

end NinePowDiff
end PG
