import Mathlib

/-!
# ThreePrimesRateStepM164: the inequalities of the rate for rational radii, with an explicit sum bound

Claude, Monday 2026-12-28 (Phoenix). In the rate `TV = O(b^a/N)` (`a = √(log_p N)`, `b = 1/(2r)`) of Codex's Poisson
bounds, the early-level errors are summed with the depth `k = ⌊√(j² - a²)⌋`. Claude's line-by-line check replaces the
derivative estimate by `j - √(j² - a²) ≤ a²/j`, which gives explicit constants:

* `sqrt_gap`, `inv_shift` (`a²/(a+y) ≤ a - y/2` on `[0, a]`), `inv_far` (`a²/j < a/2` for `j > 2a`);
* `exponent_bound` (`j - ⌊√(j² - a²)⌋ ≤ a²/j + 1`), `depth_choice` (`p^{k²} p^n ≤ p^{j²}`, so `Q_j/Q_k ≥ N`);
* `geom_le`, `near_sum`, `near_term` (near levels sum to at most `b^{a+1}/(1 - b^{-1/2})`).

Not formalised: the bounds on the products of `L_i` and of `(B_i+1)/L_i`. No `sorry`, no new axiom.
-/

namespace ThreePrimesRateStepM164

open Finset

/-- `x - √(x² - a²) ≤ a²/x` for `0 < a ≤ x`: the exponent `j - √(j² - a²)` of the early-level sum. -/
theorem sqrt_gap (a x : ℝ) (ha : 0 < a) (hax : a ≤ x) : x - Real.sqrt (x ^ 2 - a ^ 2) ≤ a ^ 2 / x := by
  have hx : 0 < x := lt_of_lt_of_le ha hax
  have hnn : 0 ≤ x ^ 2 - a ^ 2 := by nlinarith
  set s := Real.sqrt (x ^ 2 - a ^ 2) with hs
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hs2 : s ^ 2 = x ^ 2 - a ^ 2 := Real.sq_sqrt hnn
  rw [le_div_iff₀ hx]
  nlinarith

/-- `a²/(a+y) ≤ a - y/2` for `0 ≤ y ≤ a`: on `[a, 2a]` the exponent falls at least at rate `1/2`. -/
theorem inv_shift (a y : ℝ) (ha : 0 < a) (hy : 0 ≤ y) (hya : y ≤ a) : a ^ 2 / (a + y) ≤ a - y / 2 := by
  rw [div_le_iff₀ (by linarith)]
  nlinarith

/-- For `j > 2a`, `a²/j < a/2`. -/
theorem inv_far (a j : ℝ) (ha : 0 < a) (hj : 2 * a < j) : a ^ 2 / j < a / 2 := by
  have hj0 : 0 < j := by linarith
  rw [div_lt_iff₀ hj0]
  nlinarith

/-- The floor costs at most one: with `k = ⌊√(j² - a²)⌋₊`, `j - k ≤ a²/j + 1`. -/
theorem exponent_bound (a j : ℝ) (ha : 0 < a) (haj : a ≤ j) :
    j - (Nat.floor (Real.sqrt (j ^ 2 - a ^ 2)) : ℝ) ≤ a ^ 2 / j + 1 := by
  have h1 := Nat.lt_floor_add_one (Real.sqrt (j ^ 2 - a ^ 2))
  have h2 := sqrt_gap a j ha haj
  linarith

/-- Choice of the depth: with `k = Nat.sqrt (j² - n)` and `n ≤ j²`, `k² + n ≤ j²`, hence
`p^{k²} · p^n ≤ p^{j²}`, i.e. `Q_j / Q_k ≥ N` when `N ≤ p^n`. -/
theorem depth_choice (p j n : ℕ) (hp : 1 ≤ p) (hn : n ≤ j ^ 2) :
    p ^ ((Nat.sqrt (j ^ 2 - n)) ^ 2) * p ^ n ≤ p ^ (j ^ 2) := by
  have hk : Nat.sqrt (j ^ 2 - n) * Nat.sqrt (j ^ 2 - n) ≤ j ^ 2 - n := Nat.sqrt_le _
  rw [← pow_add]
  apply Nat.pow_le_pow_right hp
  rw [sq]
  omega

/-- Geometric tail: for `0 ≤ c < 1`, `∑_{i<M} c^i ≤ 1/(1-c)`. -/
theorem geom_le (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c < 1) (M : ℕ) :
    ∑ i ∈ range M, c ^ i ≤ 1 / (1 - c) := by
  have hpos : 0 < 1 - c := by linarith
  rw [le_div_iff₀ hpos]
  have h := geom_sum_mul_neg c M
  have hcM : 0 ≤ c ^ M := pow_nonneg hc0 M
  nlinarith

/-- The sum over the near levels: if each of `M` terms satisfies `t_i ≤ B · c^i` with `0 ≤ c < 1`, then
their sum is at most `B/(1-c)`.  With `B = b^{a+1}` and `c = b^{-1/2}` this is `b^{a+1}/(1 - b^{-1/2})`. -/
theorem near_sum (t : ℕ → ℝ) (B c : ℝ) (hB : 0 ≤ B) (hc0 : 0 ≤ c) (hc1 : c < 1) (M : ℕ)
    (ht : ∀ i ∈ range M, t i ≤ B * c ^ i) : ∑ i ∈ range M, t i ≤ B / (1 - c) := by
  calc ∑ i ∈ range M, t i ≤ ∑ i ∈ range M, B * c ^ i := sum_le_sum ht
    _ = B * ∑ i ∈ range M, c ^ i := by rw [mul_sum]
    _ ≤ B * (1 / (1 - c)) := mul_le_mul_of_nonneg_left (geom_le c hc0 hc1 M) hB
    _ = B / (1 - c) := by ring

/-- Near levels in exponent form: for `b > 1`, `a > 0` and `0 ≤ y ≤ a`,
`b^{a²/(a+y) + 1} ≤ b^{a+1} · (b^{-1/2})^y`. -/
theorem near_term (a b y : ℝ) (ha : 0 < a) (hb : 1 < b) (hy : 0 ≤ y) (hya : y ≤ a) :
    b ^ (a ^ 2 / (a + y) + 1) ≤ b ^ (a + 1) * (b ^ (-(1:ℝ) / 2)) ^ y := by
  have hb0 : 0 < b := by linarith
  rw [← Real.rpow_mul hb0.le, ← Real.rpow_add hb0]
  apply Real.rpow_le_rpow_of_exponent_le hb.le
  have := inv_shift a y ha hy hya
  linarith

end ThreePrimesRateStepM164
