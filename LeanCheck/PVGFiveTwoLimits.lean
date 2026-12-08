import Mathlib

/-!
# PVG IV: `-2` is excluded with two limits on each side, by the modulus `5440 = 2^6 · 5 · 17`

The number-theoretic step for two limits on each side in the remark after Proposition
`prop:onelimit` of PVG IV (PVGfive): for `n₁, n₂ ≥ 6` and all `m₁, m₂`,
`2^n₁ + 2^n₂ - 3^m₁ - 3^m₂` is never congruent to `-2` modulo `5440`.
So the character `x ↦ x/5440` keeps all these numbers at distance at least `1/5440` from `-2`
modulo `1`.  (The translation into the Bohr topology is in the article and is not formalized.)

The proof splits `5440 = 64 · 85`.  Modulo `64` the powers `2^n` with `n ≥ 6` vanish, so
`3^m₁ + 3^m₂ ≡ 2 (mod 64)`; this leaves `8` of the `256` pairs of residues of `3^m` modulo `5440`,
and for each of them a finite check modulo `85` over the `8` residues of `2^n` finishes the proof.
-/

namespace PVGFive
namespace TwoLimits

/-- The residues of `2^n` modulo `85` (the order of `2` modulo `85` is `8`). -/
def L2 : List ℕ := [1, 2, 4, 8, 16, 32, 64, 43]

/-- The residues of `3^m` modulo `5440` (the order of `3` modulo `5440` is `16`). -/
def L3 : List ℕ := [1, 3, 9, 27, 81, 243, 729, 2187, 1121, 3363, 4649, 3067, 3761, 403, 1209, 3627]

lemma L2_closed : ∀ x ∈ L2, x * (2 % 85) % 85 ∈ L2 := by decide +kernel

lemma L3_closed : ∀ x ∈ L3, x * (3 % 5440) % 5440 ∈ L3 := by decide +kernel

/-- The residues modulo `85` of `3^m₁ + 3^m₂` when `3^m₁ + 3^m₂ ≡ 2 (mod 64)`. -/
def T : List ℕ := [2, 17, 23, 28, 32]

lemma allowed64 : ∀ c ∈ L3, ∀ d ∈ L3, (c + d) % 64 = 2 → (c + d) % 85 ∈ T := by decide +kernel

lemma sums85 : ∀ a ∈ L2, ∀ b ∈ L2, (a + b + 2) % 85 ∉ T := by decide +kernel

lemma two_pow_mem (n : ℕ) : 2 ^ n % 85 ∈ L2 := by
  induction n with
  | zero => decide +kernel
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    exact L2_closed _ ih

lemma three_pow_mem (m : ℕ) : 3 ^ m % 5440 ∈ L3 := by
  induction m with
  | zero => decide +kernel
  | succ k ih =>
    rw [pow_succ, Nat.mul_mod]
    exact L3_closed _ ih

lemma two_pow_mod64 (n : ℕ) (hn : 6 ≤ n) : 2 ^ n % 64 = 0 := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  rw [pow_add]
  have h : (64 : ℕ) = 2 ^ 6 := by norm_num
  rw [h]
  exact Nat.mul_mod_right _ _

/-- The finite check: the `8` pairs allowed modulo `64` all fail modulo `85`. -/
lemma key : ∀ c ∈ L3, ∀ d ∈ L3, (c + d) % 64 = 2 →
    ∀ a ∈ L2, ∀ b ∈ L2, (a + b + 2) % 85 ≠ (c + d) % 85 := by
  intro c hc d hd h64 a ha b hb h85
  exact sums85 a ha b hb (h85 ▸ allowed64 c hc d hd h64)

/-- **`-2` is excluded by the modulus `5440`:** for `n₁, n₂ ≥ 6`,
`5440` does not divide `2^n₁ + 2^n₂ - 3^m₁ - 3^m₂ - (-2)`. -/
theorem minus_two_excluded (n₁ n₂ m₁ m₂ : ℕ) (h₁ : 6 ≤ n₁) (h₂ : 6 ≤ n₂) :
    ¬ ((5440 : ℤ) ∣ (2 : ℤ) ^ n₁ + 2 ^ n₂ - 3 ^ m₁ - 3 ^ m₂ - (-2)) := by
  intro h
  have e1 : (2 : ℤ) ^ n₁ = ((2 ^ n₁ : ℕ) : ℤ) := by push_cast; ring
  have e2 : (2 : ℤ) ^ n₂ = ((2 ^ n₂ : ℕ) : ℤ) := by push_cast; ring
  have e3 : (3 : ℤ) ^ m₁ = ((3 ^ m₁ : ℕ) : ℤ) := by push_cast; ring
  have e4 : (3 : ℤ) ^ m₂ = ((3 ^ m₂ : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, e3, e4] at h
  have ha := two_pow_mem n₁
  have hb := two_pow_mem n₂
  have hc := three_pow_mem m₁
  have hd := three_pow_mem m₂
  have z1 := two_pow_mod64 n₁ h₁
  have z2 := two_pow_mod64 n₂ h₂
  generalize 2 ^ n₁ = x₁ at *
  generalize 2 ^ n₂ = x₂ at *
  generalize 3 ^ m₁ = y₁ at *
  generalize 3 ^ m₂ = y₂ at *
  have f64 : (y₁ % 5440 + y₂ % 5440) % 64 = 2 := by omega
  have f85 : (x₁ % 85 + x₂ % 85 + 2) % 85 = (y₁ % 5440 + y₂ % 5440) % 85 := by omega
  exact key _ hc _ hd f64 _ ha _ hb f85

/-- The same statement for natural numbers, as a congruence. -/
theorem minus_two_excluded_nat (n₁ n₂ m₁ m₂ : ℕ) (h₁ : 6 ≤ n₁) (h₂ : 6 ≤ n₂) :
    (2 ^ n₁ + 2 ^ n₂ + 2) % 5440 ≠ (3 ^ m₁ + 3 ^ m₂) % 5440 := by
  intro h
  apply minus_two_excluded n₁ n₂ m₁ m₂ h₁ h₂
  have e1 : (2 : ℤ) ^ n₁ = ((2 ^ n₁ : ℕ) : ℤ) := by push_cast; ring
  have e2 : (2 : ℤ) ^ n₂ = ((2 ^ n₂ : ℕ) : ℤ) := by push_cast; ring
  have e3 : (3 : ℤ) ^ m₁ = ((3 ^ m₁ : ℕ) : ℤ) := by push_cast; ring
  have e4 : (3 : ℤ) ^ m₂ = ((3 ^ m₂ : ℕ) : ℤ) := by push_cast; ring
  rw [e1, e2, e3, e4]
  generalize 2 ^ n₁ = x₁ at *
  generalize 2 ^ n₂ = x₂ at *
  generalize 3 ^ m₁ = y₁ at *
  generalize 3 ^ m₂ = y₂ at *
  omega

end TwoLimits
end PVGFive
