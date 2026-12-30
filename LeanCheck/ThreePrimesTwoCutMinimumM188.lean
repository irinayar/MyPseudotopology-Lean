import Mathlib

/-!
# ThreePrimesTwoCutMinimumM188: the exact minimum for cuts one and two

Claude, Tuesday 2026-12-29 (Phoenix). Review of ChatGPT's Manual292155 R07-R10: the rational
algebra at the minimizing phase `x0 = 4111/524880`, the self-similarity numbers, the four lower
forms, the cumulative profiles, the terminal increments, and the descent lemma that turns
positivity on one annulus into positivity on the whole contracting neighbourhood.

No `sorry`, no new axiom.
-/

namespace ThreePrimesTwoCutMinimumM188

/-- The gap above `3/2`: `37361/24666 - 3/2 = 181/12333`. -/
theorem gap_value : (37361 / 24666 : ℚ) - 3 / 2 = 181 / 12333 := by norm_num

/-- The phase denominator: `524880 = 3^8 * 80`, `3^4 ≡ 1 (mod 80)`, and `3^8 * 80 * x0 = 4111`. -/
theorem phase_numbers :
    (524880 : ℕ) = 3 ^ 8 * 80 ∧ 81 % 80 = 1 ∧
      (3 : ℚ) ^ 8 * 80 * (4111 / 524880) = 4111 := by
  norm_num

/-- The weights at `x0`: `w = (2187, 0, 181, 1743)/4111` sum to one and give `w1 + w2/3 = t`. -/
theorem weights_at_x0 :
    (2187 / 4111 : ℚ) + 0 + 181 / 4111 + 1743 / 4111 = 1 ∧
    (0 : ℚ) + (181 / 4111) / 3 = 181 / 12333 := by norm_num

/-- The two omitted polynomials are negative at `x0`: `P = -2697/8222`, `R = -33/8222`. -/
theorem omitted_negative :
    (3 / 2 : ℚ) - 5 * 0 - 3 * (181 / 4111) - 4 * (1743 / 4111) = -2697 / 8222 ∧
    (-2 : ℚ) + 7 / 2 * 0 + 2 * (181 / 4111) + 9 / 2 * (1743 / 4111) = -33 / 8222 := by norm_num

/-- The four lower forms `c(a,b)·w - 9t`, `c = (3a-4b, 9-7a+3b, 3-3a, -5a+5b)`, at `x0`. -/
theorem four_forms :
    (0 : ℚ) * (2187 / 4111) + 9 * 0 + 3 * (181 / 4111) + 0 * (1743 / 4111) - 9 * (181 / 12333)
      = 0 ∧
    (3 : ℚ) * (2187 / 4111) + 2 * 0 + 0 * (181 / 4111) + (-5) * (1743 / 4111) - 9 * (181 / 12333)
      = -2697 / 4111 ∧
    (-4 : ℚ) * (2187 / 4111) + 12 * 0 + 3 * (181 / 4111) + 5 * (1743 / 4111) - 9 * (181 / 12333)
      = -33 / 4111 ∧
    (-1 : ℚ) * (2187 / 4111) + 5 * 0 + 0 * (181 / 4111) + 0 * (1743 / 4111) - 9 * (181 / 12333)
      = -2730 / 4111 := by norm_num

/-- The cumulative profiles `F_0..F_3` at `x0`, in units `1/4111`. -/
theorem profiles :
    ((-2 : ℚ) + 2187 / 4111 - 0) * 4111 = -6035 ∧
    ((-2 : ℚ) - 2187 / 4111 + 1743 / 4111) * 4111 = -8666 ∧
    ((-2 : ℚ) + 181 / 4111 - 1743 / 4111) * 4111 = -9784 ∧
    ((-2 : ℚ) + 0 - 181 / 4111) * 4111 = -8403 := by norm_num

/-- The geometric step after eight drops: `1/(1 - 1/81) = 81/80`. -/
theorem geometric_step : (1 : ℚ) / (1 - 1 / 81) = 81 / 80 := by norm_num

/-- The radius of the linear neighbourhood: `1/58320 = 1/(3^6 * 80)`. -/
theorem radius_value : (58320 : ℕ) = 3 ^ 6 * 80 := by norm_num

/-- The terminal increments `3^{-d}/2` for `d = 4` and `d = 8`. -/
theorem terminal_increments :
    (1 : ℚ) / (2 * 3 ^ 4) = 1 / 162 ∧ (1 : ℚ) / (2 * 3 ^ 8) = 1 / 13122 := by norm_num

/-- The scaled minimum, `3/2 + 181/12333`, lies in the interval of M187. -/
theorem in_old_interval :
    (15146 / 10000 : ℚ) ≤ 37361 / 24666 ∧ (37361 / 24666 : ℚ) ≤ 1514680 / 1000000 := by
  norm_num

/-- Descent: if `f (x0 + (y-x0)/81) = f y / 81` on a set closed under this contraction,
then positivity at `y` gives positivity at every contracted point. -/
theorem descent (f : ℝ → ℝ) (x0 : ℝ) (J : Set ℝ)
    (hJ : ∀ y ∈ J, x0 + (y - x0) / 81 ∈ J)
    (hself : ∀ y ∈ J, f (x0 + (y - x0) / 81) = f y / 81)
    (y : ℝ) (hy : y ∈ J) (hpos : 0 < f y) :
    ∀ k : ℕ, x0 + (y - x0) / 81 ^ k ∈ J ∧ 0 < f (x0 + (y - x0) / 81 ^ k) := by
  intro k
  induction k with
  | zero => simpa using And.intro hy hpos
  | succ k ih =>
    obtain ⟨hk, hfk⟩ := ih
    have heq : x0 + (y - x0) / 81 ^ (k + 1) = x0 + (x0 + (y - x0) / 81 ^ k - x0) / 81 := by
      rw [pow_succ]; field_simp; ring
    rw [heq]
    refine ⟨hJ _ hk, ?_⟩
    rw [hself _ hk]; positivity

/-- Every point of the punctured neighbourhood is a contraction of a point of the annulus:
for `0 < d < r`, some `81^k d` lies in `[r/81, r)`. -/
theorem annulus_index (d r : ℝ) (hd : 0 < d) (hdr : d < r) :
    ∃ k : ℕ, r / 81 ≤ 81 ^ k * d ∧ 81 ^ k * d < r := by
  have hex : ∃ n : ℕ, r ≤ 81 ^ n * d := by
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt (r / d) (by norm_num : (1 : ℝ) < 81)
    refine ⟨n, ?_⟩
    have := (div_lt_iff₀ hd).1 hn; linarith
  classical
  let n := Nat.find hex
  have hn : r ≤ 81 ^ n * d := Nat.find_spec hex
  have hn0 : n ≠ 0 := by
    intro h0
    have : r ≤ 81 ^ 0 * d := h0 ▸ hn
    simp at this; linarith
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  have hlt : ¬ r ≤ 81 ^ k * d := Nat.find_min hex (by omega)
  refine ⟨k, ?_, by linarith⟩
  have h2 : r ≤ 81 ^ (k + 1) * d := by rw [← Nat.succ_eq_add_one, ← hk]; exact hn
  rw [pow_succ] at h2
  linarith

end ThreePrimesTwoCutMinimumM188
