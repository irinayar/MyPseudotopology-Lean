import Mathlib

/-!
# ThreePrimesProductConstantsM165: explicit product constants of the rate at p = 3, r = 1/3

Claude, Monday 2026-12-28 (Phoenix). In the rate `O(b^a/N)` of Codex's Poisson bounds two products are bounded by
constants. At `p = 3`, `r = 1/3`, for every `s ∈ [1/3, 1/2)`: `∏ (B_i+1)/L_i ≤ C = 3·1368/1207` and
`∏ L_i/(2 r T_i) ≥ c = (1/2)(68/73)`. The infinite products are bounded by induction invariants exact at `n = 1`:

* `upper_step`, `prod_upper` (`∏_{i≤n} (2·9^i+1)/(2·9^i-1) ≤ (1368/1207)(1 - 1/(8·9^n))`);
* `lower_step`, `prod_lower` (`∏_{i≤n} (1 - 1/(2·9^i)) ≥ (68/73)(1 + 1/(8·9^n))`);
* `ratio_antitone`, `first_factor`, `L_lower`, `L_first` (worst case `s = r`; the first level);
* `main_constant` (`C (4W+4)/c = 865488/20519` at `W = 4/9`).

No `sorry`, no new axiom.
-/

namespace ThreePrimesProductConstantsM165

open Finset

/-- Upper step: `(1 - 1/(8y)) (18y+1) ≤ (1 - 1/(72y)) (18y-1)` for `y > 0`. -/
theorem upper_step (y : ℝ) (hy : 0 < y) :
    (1 - 1 / (8 * y)) * (18 * y + 1) ≤ (1 - 1 / (72 * y)) * (18 * y - 1) := by
  have h1 : (1 - 1 / (8 * y)) * (18 * y + 1) = 18 * y - 5 / 4 - 1 / (8 * y) := by
    field_simp; ring
  have h2 : (1 - 1 / (72 * y)) * (18 * y - 1) = 18 * y - 5 / 4 + 1 / (72 * y) := by
    field_simp; ring
  rw [h1, h2]
  have : 0 < 1 / (8 * y) := by positivity
  have : 0 < 1 / (72 * y) := by positivity
  linarith

/-- The factors `(B_i+1)/L_i` at `s = r = 1/3`, `p = 3`, `i ≥ 2`, reindexed:
`∏_{i=1}^n (2·9^i+1)/(2·9^i-1) ≤ (1368/1207)(1 - 1/(8·9^n))`, equality at `n = 1`. -/
theorem prod_upper (n : ℕ) (hn : 1 ≤ n) :
    ∏ i ∈ Icc 1 n, ((2 * 9 ^ i + 1) / (2 * 9 ^ i - 1) : ℝ) ≤ 1368 / 1207 * (1 - 1 / (8 * 9 ^ n)) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega)]
    set y : ℝ := 9 ^ n with hy
    have hy0 : 0 < y := by positivity
    have hpow : (9 : ℝ) ^ (n + 1) = 9 * y := by rw [pow_succ]; ring
    rw [hpow]
    have hden : 0 < 2 * (9 * y) - 1 := by
      have : (1 : ℝ) ≤ y := one_le_pow₀ (by norm_num)
      linarith
    have hfac : 0 ≤ (2 * (9 * y) + 1) / (2 * (9 * y) - 1) := by positivity
    calc (∏ i ∈ Icc 1 n, ((2 * 9 ^ i + 1) / (2 * 9 ^ i - 1) : ℝ)) * ((2 * (9 * y) + 1) / (2 * (9 * y) - 1))
        ≤ 1368 / 1207 * (1 - 1 / (8 * y)) * ((2 * (9 * y) + 1) / (2 * (9 * y) - 1)) :=
          mul_le_mul_of_nonneg_right ih hfac
      _ ≤ 1368 / 1207 * (1 - 1 / (8 * (9 * y))) := by
          rw [mul_assoc]
          apply mul_le_mul_of_nonneg_left _ (by norm_num)
          rw [mul_div_assoc', div_le_iff₀ hden]
          have := upper_step y hy0
          have e1 : 8 * (9 * y) = 72 * y := by ring
          rw [e1]
          nlinarith

/-- Lower step: `(1 + 1/(8y)) (1 - 1/(18y)) ≥ 1 + 1/(72y)` for `y ≥ 1/8`. -/
theorem lower_step (y : ℝ) (hy : 1 / 8 ≤ y) :
    1 + 1 / (72 * y) ≤ (1 + 1 / (8 * y)) * (1 - 1 / (18 * y)) := by
  have hy0 : 0 < y := by linarith
  have h : (1 + 1 / (8 * y)) * (1 - 1 / (18 * y)) - (1 + 1 / (72 * y)) = (8 * y - 1) / (144 * y ^ 2) := by
    field_simp; ring
  have : 0 ≤ (8 * y - 1) / (144 * y ^ 2) := by
    apply div_nonneg (by linarith) (by positivity)
  linarith

/-- The factors `L_i/(2 r T_i)` at `p = 3`, `r = 1/3`, `i ≥ 2`, reindexed:
`∏_{i=1}^n (1 - 1/(2·9^i)) ≥ (68/73)(1 + 1/(8·9^n))`, equality at `n = 1`. -/
theorem prod_lower (n : ℕ) (hn : 1 ≤ n) :
    68 / 73 * (1 + 1 / (8 * 9 ^ n)) ≤ ∏ i ∈ Icc 1 n, (1 - 1 / (2 * 9 ^ i) : ℝ) := by
  induction n, hn using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    rw [prod_Icc_succ_top (by omega)]
    set y : ℝ := 9 ^ n with hy
    have hy1 : (1 : ℝ) ≤ y := one_le_pow₀ (by norm_num)
    have hpow : (9 : ℝ) ^ (n + 1) = 9 * y := by rw [pow_succ]; ring
    rw [hpow]
    have hfac : 0 ≤ 1 - 1 / (2 * (9 * y)) := by
      have : 1 / (2 * (9 * y)) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      linarith
    have e1 : 8 * (9 * y) = 72 * y := by ring
    have e2 : 2 * (9 * y) = 18 * y := by ring
    calc 68 / 73 * (1 + 1 / (8 * (9 * y))) = 68 / 73 * (1 + 1 / (72 * y)) := by rw [e1]
      _ ≤ 68 / 73 * ((1 + 1 / (8 * y)) * (1 - 1 / (18 * y))) :=
          mul_le_mul_of_nonneg_left (lower_step y (by linarith)) (by norm_num)
      _ = 68 / 73 * (1 + 1 / (8 * y)) * (1 - 1 / (2 * (9 * y))) := by rw [e2]; ring
      _ ≤ (∏ i ∈ Icc 1 n, (1 - 1 / (2 * 9 ^ i) : ℝ)) * (1 - 1 / (2 * (9 * y))) :=
          mul_le_mul_of_nonneg_right ih hfac

/-- `(B+1)/(B-1)` decreases in `B > 1`: the worst case of the factors is `s = r`. -/
theorem ratio_antitone (B0 B : ℝ) (h0 : 1 < B0) (h : B0 ≤ B) :
    (B + 1) / (B - 1) ≤ (B0 + 1) / (B0 - 1) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- First level at `p = 3`, `s ∈ [1/3, 1/2)`: `B_1 = 6s ∈ [2, 3)`, and `(B_1+1)/max(1, B_1-1) ≤ 3`. -/
theorem first_factor (B : ℝ) (h2 : 2 ≤ B) : (B + 1) / max 1 (B - 1) ≤ 3 := by
  have hm : 0 < max 1 (B - 1) := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [div_le_iff₀ hm]
  have := le_max_right (1 : ℝ) (B - 1)
  nlinarith

/-- `L = max(1, B-1) ≥ B0 - 1` for `B ≥ B0`, and `L ≥ B0/2` when `B0 = 2` (the first level). -/
theorem L_lower (B0 B : ℝ) (h : B0 ≤ B) : B0 - 1 ≤ max 1 (B - 1) :=
  le_trans (by linarith) (le_max_right _ _)

theorem L_first (B : ℝ) : (2 : ℝ) / 2 ≤ max 1 (B - 1) := by
  norm_num

/-- The product constants combine to the main-term constant `C (4W+4)/c` with `C = 3·1368/1207`,
`c = (1/2)(68/73)`, `W = 4/9`. -/
theorem main_constant : (3 * (1368 / 1207) : ℚ) * (4 * (4 / 9) + 4) / ((1 / 2) * (68 / 73)) = 865488 / 20519 := by
  norm_num

end ThreePrimesProductConstantsM165
