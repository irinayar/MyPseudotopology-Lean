import Mathlib

/-!
# ThreePrimesNonGridReviewM176: review of Codex's NonGridRadii report (rational radii, first possible boundary hit)

Claude, Tuesday 2026-12-29 (Phoenix), reviewing Codex's report of 28 December 18:50. Odd powers of three are at distance at least 3 from
`100ℤ` (so the one-step separation at `r = 1/100` is `2/100`); the depths of the table; the Lipschitz and reflected exclusions; the Poisson
excess at zero only; `e^{-1}(e^x-1) ≤ 0.368(1/(1-x)-1)`; the four certified table entries; the leading coefficient `e^{-1}/2` at `μ = 1`.

* `three_pow_twenty_mod`, `odd_pow_three_mod100`, `table_depths`, `lipschitz_exclusion`, `reflected_exclusion`, `excess_only_at_zero`,
  `scalar_bound`, `table_entries`, `leading_coeff_mu_one`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesNonGridReviewM176

/-- `3^20 ≡ 1 (mod 100)`. -/
theorem three_pow_twenty_mod : 3 ^ 20 % 100 = 1 := by norm_num

/-- Odd powers of three are at distance at least `3` from `100ℤ`, so `‖3^(2j-1)/100‖ ≥ 3/100`
and the one-step separation at `r = 1/100` is `δ = 2/100`. -/
theorem odd_pow_three_mod100 (n : ℕ) : 3 ≤ 3 ^ (2 * n + 1) % 100 ∧ 3 ^ (2 * n + 1) % 100 ≤ 97 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.lt_or_ge n 10 with h | h
    · interval_cases n <;> norm_num
    · obtain ⟨k, rfl⟩ : ∃ k, n = k + 10 := ⟨n - 10, by omega⟩
      have e : 3 ^ (2 * (k + 10) + 1) % 100 = 3 ^ (2 * k + 1) % 100 := by
        rw [show 2 * (k + 10) + 1 = (2 * k + 1) + 20 by ring, pow_add, Nat.mul_mod, three_pow_twenty_mod]
        simp
      rw [e]; exact ih k (by omega)

/-- The depths `m` of the table: the largest `m` with `3^(2m-1) ≤ 2N`. -/
theorem table_depths :
    (3 ^ 5 ≤ 2 * 10 ^ 3 ∧ 2 * 10 ^ 3 < 3 ^ 7) ∧ (3 ^ 9 ≤ 2 * 10 ^ 4 ∧ 2 * 10 ^ 4 < 3 ^ 11) ∧
    (3 ^ 13 ≤ 2 * 10 ^ 6 ∧ 2 * 10 ^ 6 < 3 ^ 15) ∧ (3 ^ 19 ≤ 2 * 10 ^ 9 ∧ 2 * 10 ^ 9 < 3 ^ 21) := by
  norm_num

/-- The Lipschitz exclusion: if `|D - r| ≤ w`, `‖M r‖ - r ≥ M w + τ` and `‖M D‖ ≥ ‖M r‖ - M w`,
then `‖M D‖ ≥ r + τ`. -/
theorem lipschitz_exclusion (nMD nMr r M w τ : ℝ) (h1 : nMD ≥ nMr - M * w) (h2 : nMr - r ≥ M * w + τ) :
    nMD ≥ r + τ := by linarith

/-- The reflected exclusion at `t = 0`: with `0 < d` and `M d ≤ 1 - 2r`, `r + M d ∈ [r, 1 - r]`. -/
theorem reflected_exclusion (r M d : ℝ) (hM : 0 ≤ M) (hd : 0 < d) (h : M * d ≤ 1 - 2 * r) :
    r ≤ r + M * d ∧ r + M * d ≤ 1 - r := by
  constructor <;> nlinarith

/-- For every real `x`: `(1-x) e^x ≤ 1`, so `Pois(1-x)` exceeds `Pois(1)` only at `0`. -/
theorem excess_only_at_zero (x : ℝ) : (1 - x) * Real.exp x ≤ 1 := by
  have h := Real.add_one_le_exp (-x)
  have hp : 0 < Real.exp x := Real.exp_pos x
  have : Real.exp (-x) * Real.exp x = 1 := by rw [← Real.exp_add]; simp
  nlinarith

/-- `e^{-1}(e^x - 1) ≤ 0.368 (1/(1-x) - 1)` for `0 ≤ x < 1`. -/
theorem scalar_bound (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.exp (-1) * (Real.exp x - 1) ≤ 0.368 * (1 / (1 - x) - 1) := by
  have h1 := excess_only_at_zero x
  have hpos : 0 < 1 - x := by linarith
  have hex : Real.exp x ≤ 1 / (1 - x) := by rw [le_div_iff₀ hpos]; linarith
  have hge : 1 ≤ Real.exp x := Real.one_le_exp hx0
  have he : Real.exp (-1) < 0.368 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  calc Real.exp (-1) * (Real.exp x - 1) ≤ 0.368 * (Real.exp x - 1) :=
        mul_le_mul_of_nonneg_right he.le (by linarith)
    _ ≤ 0.368 * (1 / (1 - x) - 1) := by nlinarith

/-- The four certified entries: `0.368(1/(1-m/N)-1) + 3 G_m/(2/100) + (N-m)/N²` with
`G_m = 3^{-2m-1}/(1-1/9)`, against Codex's upward-rounded values (units `10⁻¹²`). -/
theorem table_entries :
    (368/1000 : ℚ) * (1 / (1 - 3/1000) - 1) + 3 * ((1 / 3 ^ 7) / (1 - 1/9)) / (2/100) + 997 / 1000 ^ 2
      ≤ 79264815794 / 10 ^ 12 ∧
    (368/1000 : ℚ) * (1 / (1 - 5/10^4) - 1) + 3 * ((1 / 3 ^ 11) / (1 - 1/9)) / (2/100) + 9995 / (10^4) ^ 2
      ≤ 1236640736 / 10 ^ 12 ∧
    (368/1000 : ℚ) * (1 / (1 - 7/10^6) - 1) + 3 * ((1 / 3 ^ 15) / (1 - 1/9)) / (2/100) + 999993 / (10^6) ^ 2
      ≤ 15336489 / 10 ^ 12 ∧
    (368/1000 : ℚ) * (1 / (1 - 10/10^9) - 1) + 3 * ((1 / 3 ^ 21) / (1 - 1/9)) / (2/100) + 999999990 / (10^9) ^ 2
      ≤ 20813 / 10 ^ 12 := by
  norm_num

/-- The leading coefficient at `μ = 1`: `μ Pr{Pois(μ)=⌊μ⌋}/2 = e^{-1}/2`. -/
theorem leading_coeff_mu_one : (1:ℝ) * (Real.exp (-1) * 1 ^ 1 / 1) / 2 = Real.exp (-1) / 2 := by ring

end ThreePrimesNonGridReviewM176
