import Mathlib

/-!
# ThreePrimesBlockingAncestorsM178: review of ChatGPT's audit Hourly291116 (R01-R03)

Claude, Tuesday 2026-12-29 (Phoenix), reviewing ChatGPT's audit of 11:30. The corrected lattice step of M176 (a)
(`|D - r| <= W/N` and `Q D` integral give `|rQ - k| <= WQ/N`); the grid coefficient `675/4`; the witness offset
(rounding up a non-multiple gives an offset in `[1, f-1]`); the blocking inequality of two opposite ancestors; the lag
phases at `p = 2`, `r = 1/3`; the grid radii `(6,1/4)`, `(6,1/9)` withdrawn from the M177 examples; the enumeration windows.

* `lattice_step`, `grid_coefficient`, `ceil_offset`, `blocking`, `lag_phases`, `grid_radii_withdrawn`, `window_values`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesBlockingAncestorsM178

/-- The corrected lattice step of M176 (a): if `Q D` is an integer `k` and `|D - r| ≤ W/N`,
then `rQ` is within `WQ/N` of the integer `k`, so `‖rQ‖ ≤ WQ/N`. -/
theorem lattice_step (r Q D W N : ℝ) (k : ℤ) (hQ : 0 < Q) (hk : Q * D = k)
    (h : |D - r| ≤ W / N) : |r * Q - k| ≤ W * Q / N := by
  rw [← hk, show r * Q - Q * D = Q * (r - D) by ring, abs_mul, abs_of_pos hQ, abs_sub_comm]
  calc Q * |D - r| ≤ Q * (W / N) := mul_le_mul_of_nonneg_left h hQ.le
    _ = W * Q / N := by ring

/-- The grid coefficient at `p = 3`, `r = 1/100`: `3/(1-1/9)/(2/100) = 675/4`. -/
theorem grid_coefficient : (3 : ℚ) * (1 / (1 - 1 / 9)) / (2 / 100) = 675 / 4 := by norm_num

/-- Rounding up a non-multiple: if `f ∤ a` then `f⌈a/f⌉ - a ∈ [1, f-1]`, so the witness offset
satisfies `Q_u/f ≤ Δ < Q_u`. -/
theorem ceil_offset (a f : ℤ) (hf : 0 < f) (hnd : ¬ f ∣ a) :
    1 ≤ f * (a / f + 1) - a ∧ f * (a / f + 1) - a ≤ f - 1 := by
  have h1 : a % f + f * (a / f) = a := Int.emod_add_mul_ediv a f
  have h2 : 0 ≤ a % f := Int.emod_nonneg a hf.ne'
  have h3 : a % f < f := Int.emod_lt_of_pos a hf
  have h4 : a % f ≠ 0 := fun h => hnd (Int.dvd_of_emod_eq_zero h)
  have h5 : 0 < a % f := lt_of_le_of_ne h2 (Ne.symm h4)
  constructor <;> nlinarith

/-- Two blocking ancestors (ChatGPT R03): a phase moved outward by `M e / N` with `t ≤ M e` and
`M e / N ≤ 1 - 2r - t/N` lands in `[s, 1 - s]`, `s = r + t/N`, so the ancestor is not admitted. -/
theorem blocking (r t M e N : ℝ) (hN : 0 < N) (he : t ≤ M * e)
    (hw : M * e / N ≤ 1 - 2 * r - t / N) :
    r + t / N ≤ r + M * e / N ∧ r + M * e / N ≤ 1 - (r + t / N) := by
  have : t / N ≤ M * e / N := div_le_div_of_nonneg_right he hN.le
  constructor <;> linarith

/-- The lags at `p = 2`, `r = 1/3`: lag one has an odd exponent (`2^{2j-1} ≡ 2`, phase `-r`),
lag two an even one (`2^{4j-4} ≡ 1`, phase `+r`). -/
theorem lag_phases (k : ℕ) : 2 ^ (2 * k + 1) % 3 = 2 ∧ 2 ^ (4 * k) % 3 = 1 := by
  constructor
  · rw [pow_succ, pow_mul, Nat.mul_mod, Nat.pow_mod]; norm_num
  · rw [pow_mul, Nat.pow_mod]; norm_num

/-- `(6, 1/4)` and `(6, 1/9)` are grid radii (`4 ∣ 6²`, `9 ∣ 6²`), outside the hypothesis
`f ∤ pⁿ`; they are withdrawn from the M177 examples. -/
theorem grid_radii_withdrawn : (4 : ℕ) ∣ 6 ^ 2 ∧ (9 : ℕ) ∣ 6 ^ 2 := by norm_num

/-- The windows of the enumeration at `p = 2`, `r = 1/3`, `t = 1`, `η = 1/2`, `max|t-y| = 1`:
`N ≥ 3(2^{4j-4} + 1)` at `j = 4, 5, 6`, and both lags satisfy `M η ≥ t`. -/
theorem window_values :
    (3 * (2 ^ 12 + 1) ≤ 12291 ∧ 3 * (2 ^ 16 + 1) ≤ 196611 ∧ 3 * (2 ^ 20 + 1) ≤ 3145731) ∧
    ((2 : ℚ) ^ 7 * (1 / 2) ≥ 1 ∧ (2 : ℚ) ^ 12 * (1 / 2) ≥ 1) := by norm_num

end ThreePrimesBlockingAncestorsM178
