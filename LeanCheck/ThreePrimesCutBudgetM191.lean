import Mathlib

/-!
# ThreePrimesCutBudgetM191: consequences of the exact refined minimum

Claude, Wednesday 2026-12-30 (Phoenix). Review of ChatGPT's Hourly292325 findings R05-R07
(29 December 2026, 23:34) against the exact formula of M190. The excess above `V₀` is
`Σ_{m ∈ C, 4 ∣ m} 3^{-m} r(n - m)` with `r(k) = 1/2 + 3^{-k} (d_{k mod 4} - 1/2)` and
`r(∞) = 1/2`. This module checks the reward values, the facts that `r(1)` is the largest
reward and that a gap of a multiple of four gives less than `1/2`, the exchange inequality
behind the budget optimum, the budget values, the limit `r(1)/80`, the identification band,
the range of the elementary band values, the telescoping tail and the coupling constant.

No `sorry`, no new axiom.
-/

namespace ThreePrimesCutBudgetM191

/-- The reward of gap one: `r(1) = (1 + d_1)/3 = 6742/12333`, and `r(1) - 1/2 = 1151/24666`. -/
theorem reward_one :
    (1 : ℚ) / 2 + (1 / 3) * (2631 / 4111 - 1 / 2) = 6742 / 12333 ∧
    (1 + 2631 / 4111 : ℚ) / 3 = 6742 / 12333 ∧
    (6742 / 12333 : ℚ) - 1 / 2 = 1151 / 24666 := by norm_num

/-- The rewards of gaps two, three and four. -/
theorem reward_values :
    (1 : ℚ) / 2 + (1 / 9) * (3749 / 4111 - 1 / 2) = 6731 / 12333 ∧
    (1 : ℚ) / 2 + (1 / 27) * (2368 / 4111 - 1 / 2) = 55811 / 110997 ∧
    (1 : ℚ) / 2 + (1 / 81) * (0 - 1 / 2) = 40 / 81 := by norm_num

/-- `r(1)` is the largest reward: for every gap `k ≥ 2` and every drop `d ≤ 3749/4111`
(the largest of `0, 2631/4111, 3749/4111, 2368/4111`), `3^{-k} (d - 1/2) < r(1) - 1/2`. -/
theorem reward_lt_one (k : ℕ) (hk : 2 ≤ k) (d : ℚ) (hd : d ≤ 3749 / 4111) :
    (1 / 3 : ℚ) ^ k * (d - 1 / 2) < 1151 / 24666 := by
  have hx : (1 / 3 : ℚ) ^ k ≤ 1 / 9 := by
    calc (1 / 3 : ℚ) ^ k ≤ (1 / 3) ^ 2 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 9 := by norm_num
  have hx0 : 0 ≤ (1 / 3 : ℚ) ^ k := by positivity
  rcases le_or_gt (d - 1 / 2) 0 with h | h
  · have := mul_nonpos_of_nonneg_of_nonpos hx0 h
    linarith
  · have := mul_le_mul hx (show d - 1 / 2 ≤ 3387 / 8222 by linarith) h.le (by norm_num)
    linarith

/-- A gap that is a positive multiple of four (`d_0 = 0`) gives a reward below `1/2`. -/
theorem reward_four_lt_half (k : ℕ) : (1 : ℚ) / 2 + (1 / 3) ^ k * (0 - 1 / 2) < 1 / 2 := by
  have : 0 < (1 / 3 : ℚ) ^ k := by positivity
  nlinarith

/-- The exchange inequality: if `p < q`, then `81^{-q}/2 < 81^{-p} (r(1) - 1/2)`. Turning an
owned cut into a new multiple of four loses at least what it gains. -/
theorem exchange (p q : ℕ) (hpq : p < q) :
    (1 / 81 : ℚ) ^ q / 2 < (1 / 81) ^ p * (1151 / 24666) := by
  have h1 : (1 / 81 : ℚ) ^ q ≤ (1 / 81) ^ (p + 1) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hpq
  have h2 : (1 / 81 : ℚ) ^ (p + 1) = (1 / 81) ^ p * (1 / 81) := pow_succ _ _
  have h3 : 0 < (1 / 81 : ℚ) ^ p := by positivity
  nlinarith

/-- The optimal excesses for budgets `1, ..., 5`: cuts `4`, `4,5`, `4,5,8`, `4,5,8,9`,
`4,5,8,9,12`. -/
theorem budget_values :
    (1 / 81 : ℚ) / 2 = 1 / 162 ∧
    (6742 / 12333 : ℚ) / 81 = 6742 / 998973 ∧
    (6742 / 12333 : ℚ) / 81 + 1 / (2 * 81 ^ 2) = 368179 / 53944542 ∧
    (6742 / 12333 : ℚ) * (1 / 81 + 1 / 81 ^ 2) = 552844 / 80916813 ∧
    (6742 / 12333 : ℚ) * (1 / 81 + 1 / 81 ^ 2) + 1 / (2 * 81 ^ 3) =
      29857687 / 4369507902 := by norm_num

/-- The supremum of the excess: `r(1)/80 = 6742/(4111·240) = 3371/493320`, and
`V₀ + r(1)/80 = 250197/164440`. -/
theorem limit_value :
    (6742 / 12333 : ℚ) / 80 = 6742 / (4111 * 240) ∧
    (6742 / 12333 : ℚ) / 80 = 3371 / 493320 ∧
    (37361 / 24666 : ℚ) + 3371 / 493320 = 250197 / 164440 := by norm_num

/-- Finite partial sums `Σ_{j=1}^{K} 81^{-j}` stay strictly below `1/80`, so no finite cut set
reaches the supremum. -/
theorem partial_lt (K : ℕ) :
    ∑ j ∈ Finset.range K, (1 / 81 : ℝ) ^ (j + 1) < 1 / 80 := by
  have h := geom_sum_eq (show (1 / 81 : ℝ) ≠ 1 by norm_num) K
  have e : ∑ j ∈ Finset.range K, (1 / 81 : ℝ) ^ (j + 1) =
      (1 / 81) * ∑ j ∈ Finset.range K, (1 / 81 : ℝ) ^ j := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun j _ => ?_); ring
  rw [e, h]
  have hp : 0 < ((1 : ℝ) / 81) ^ K := by positivity
  have : ((1 / 81 : ℝ) ^ K - 1) / (1 / 81 - 1) = (1 - (1 / 81 : ℝ) ^ K) * (81 / 80) := by
    field_simp; ring
  rw [this]; nlinarith

/-- The identification band: with first multiple of four `d`, the excess lies in
`[3^{-d}/2, (81/80) r(1) 3^{-d})`; `(81/80) r(1) = 91017/164440 ≤ 27/40` (ChatGPT's constant)
and the band of `d + 4` lies strictly below that of `d`. -/
theorem band_constants :
    (81 / 80 : ℚ) * (6742 / 12333) = 91017 / 164440 ∧
    (91017 / 164440 : ℚ) ≤ 27 / 40 ∧
    (91017 / 164440 : ℚ) / 81 < 1 / 2 ∧
    (27 / 40 : ℚ) / 81 = 1 / 120 := by norm_num

/-- The elementary band `(3^{-1}, 1]` has value `(3 F_0 - F_1)/2` with
`F_0 = -2 + w_0 - w_1`, `F_1 = -2 - w_0 + w_3`; it lies in `[-7/2, 0]`. The other bands are
cyclic relabelings. -/
theorem elementary_band (w0 w1 w2 w3 : ℝ) (h0 : 0 ≤ w0) (h1 : 0 ≤ w1) (h2 : 0 ≤ w2)
    (h3 : 0 ≤ w3) (hs : w0 + w1 + w2 + w3 = 1) :
    (3 * (-2 + w0 - w1) - (-2 - w0 + w3)) / 2 = (-4 + 4 * w0 - 3 * w1 - w3) / 2 ∧
    -7 / 2 ≤ (-4 + 4 * w0 - 3 * w1 - w3) / 2 ∧ (-4 + 4 * w0 - 3 * w1 - w3) / 2 ≤ 0 := by
  refine ⟨by ring, by linarith, by linarith⟩

/-- The tail bin is the average of the elementary bands below it (telescoping). -/
theorem tail_telescope (f : ℕ → ℝ) (D N : ℕ) :
    ∑ k ∈ Finset.range N, (f (D + k) - f (D + (k + 1))) = f D - f (D + N) := by
  have := Finset.sum_range_sub' (fun k => f (D + k)) N
  simpa using this

/-- The coupling constant `(7/2) Σ_{n=1}^{4} n/n! = 28/3`; totals of five or more draws vanish
(`3 - Q(5) < 0`), totals of four may not (`3 - Q(4) > 0`), with `Q(n) = ((n-1)^2 - n)/2`. -/
theorem coupling_constant :
    (7 / 2 : ℚ) * (1 + 2 / 2 + 3 / 6 + 4 / 24) = 28 / 3 ∧
    (3 : ℚ) - ((5 - 1) ^ 2 - 5) / 2 < 0 ∧ 0 < (3 : ℚ) - ((4 - 1) ^ 2 - 4) / 2 := by norm_num

/-- An infimum moves by at most the uniform distance. -/
theorem inf_close (f g : ℕ → ℝ) (ε a : ℝ) (hfg : ∀ n, |f n - g n| ≤ ε)
    (ha : ∀ n, a ≤ f n) : ∀ n, a - ε ≤ g n := by
  intro n
  have := (abs_le.mp (hfg n)).2
  have := ha n
  linarith

end ThreePrimesCutBudgetM191
