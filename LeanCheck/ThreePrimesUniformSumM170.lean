import Mathlib

/-!
# ThreePrimesUniformSumM170: a uniform constant for the active level sum of the rate

Claude, Monday 2026-12-28 (Phoenix). For `b = 3/2`, `a = √n` and the active levels `a < j ≤ n` (at `W = 4/9`),
`S'(n) = ∑ b^{j - ⌊√(j² - n)⌋} ≤ (71/12) b^a` for every `n ≥ 1` (paper proof: the Abel form, the level count, the
bound `S' ≤ bn + b·b^a + 22.5 b^a/a + (b/2) n b^{a/2}` for `n ≥ 576`, and an interval-certified check for `n ≤ 575`).
With the joint constant `7488/1207` (M169) the early-level part is at most `(44304/1207) b^a/N`, `44304/1207 < 36.71`.

* `abel_pow` (`b^d = 1 + (b-1)∑_{i<d} b^i`), `count_iff` (`j - ⌊√(j²-n)⌋ ≥ e+1` iff `e < j` and `2je < n + e²`),
  `nonzero_range` (`e² + 2e < n`), `active_iff` (`4·3^{j²} ≥ 9·3^n` iff `n < j²`);
* `partial_sum`, `partial_le` (`∑ (i+1)² (2/3)^i ≤ 45`), `R_at_24` (`R(24) < 71/12`), `uniform_constant`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesUniformSumM170

open Finset

/-- Abel form of a power: `b^d = 1 + (b-1) * ∑_{i<d} b^i`. -/
theorem abel_pow (b : ℝ) (d : ℕ) : b ^ d = 1 + (b - 1) * ∑ i ∈ range d, b ^ i := by
  have h := geom_sum_mul b d
  linarith [mul_comm (∑ i ∈ range d, b ^ i) (b - 1)]

/-- The level count: with `k = ⌊√(j² - n)⌋` (`n ≤ j²`), `j - k ≥ e + 1` iff `e < j` and `2je < n + e²`. -/
theorem count_iff (n j e : ℕ) (hn : n ≤ j * j) :
    e + 1 + Nat.sqrt (j * j - n) ≤ j ↔ e < j ∧ 2 * j * e < n + e * e := by
  constructor
  · intro h
    have he : e < j := by omega
    have hs : Nat.sqrt (j * j - n) < j - e := by omega
    have hlt : j * j - n < (j - e) * (j - e) := Nat.sqrt_lt.mp hs
    refine ⟨he, ?_⟩
    obtain ⟨c, rfl⟩ : ∃ c, j = e + c := ⟨j - e, by omega⟩
    have h2 : e + c - e = c := by omega
    rw [h2] at hlt
    have : (e + c) * (e + c) - n < c * c := hlt
    nlinarith [Nat.sub_add_cancel hn]
  · rintro ⟨he, h2⟩
    obtain ⟨c, rfl⟩ : ∃ c, j = e + c := ⟨j - e, by omega⟩
    have hc : e + c - e = c := by omega
    have hlt : (e + c) * (e + c) - n < c * c := by
      have : (e + c) * (e + c) < n + c * c := by nlinarith
      omega
    have hs : Nat.sqrt ((e + c) * (e + c) - n) < c := Nat.sqrt_lt.mpr hlt
    omega

/-- A nonzero count `N_{e+1}` needs `e² + 2e < n`, so `e < √n`. -/
theorem nonzero_range (n j e : ℕ) (he : e < j) (h2 : 2 * j * e < n + e * e) : e * e + 2 * e < n := by
  nlinarith

/-- Closed form of the partial sums of `∑ (i+1)² (2/3)^i`. -/
theorem partial_sum (N : ℕ) :
    ∑ i ∈ range N, ((i : ℝ) + 1) ^ 2 * (2 / 3) ^ i
      = 45 - (2 / 3 : ℝ) ^ N * (3 * ((N : ℝ) + 1) ^ 2 + 12 * ((N : ℝ) + 1) + 30) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [sum_range_succ, ih, pow_succ]
    push_cast
    ring

theorem partial_le (N : ℕ) : ∑ i ∈ range N, ((i : ℝ) + 1) ^ 2 * (2 / 3) ^ i ≤ 45 := by
  rw [partial_sum]
  have : 0 ≤ (2 / 3 : ℝ) ^ N * (3 * ((N : ℝ) + 1) ^ 2 + 12 * ((N : ℝ) + 1) + 30) := by positivity
  linarith

/-- `R(24) < 71/12`, with `R(a) = 3/2 + 45/(2a) + (3/2) a²/b^a + (3/4) a²/b^{a/2}`, `b = 3/2`. -/
theorem R_at_24 : (3 / 2 : ℚ) + 45 / 48 + 3 / 2 * 576 / (3 / 2) ^ 24 + 3 / 4 * 576 / (3 / 2) ^ 12
    = 973799987525 / 167365651248 ∧ (973799987525 / 167365651248 : ℚ) < 71 / 12 := by
  norm_num

/-- The uniform early-level constant: `(7488/1207)(71/12) = 44304/1207 < 36.71`. -/
theorem uniform_constant : (7488 / 1207 : ℚ) * (71 / 12) = 44304 / 1207 ∧ (44304 / 1207 : ℚ) < 3671 / 100 := by
  norm_num

/-- Active levels at `W = 4/9`: `4·3^{j²} ≥ 9·3^n` iff `n < j²`. -/
theorem active_iff (n j : ℕ) : 9 * 3 ^ n ≤ 4 * 3 ^ (j * j) ↔ n < j * j := by
  constructor
  · intro h
    by_contra hc
    push Not at hc
    have : 3 ^ (j * j) ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hc
    have : 0 < 3 ^ n := by positivity
    omega
  · intro h
    have : 3 ^ (n + 1) ≤ 3 ^ (j * j) := Nat.pow_le_pow_right (by norm_num) h
    rw [pow_succ] at this
    omega

end ThreePrimesUniformSumM170
