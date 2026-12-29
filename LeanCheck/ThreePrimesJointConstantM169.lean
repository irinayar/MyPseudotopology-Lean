import Mathlib

/-!
# ThreePrimesJointConstantM169: the joint-product constant 7488/1207 (ChatGPT, Hourly282203R01)

Claude, Monday 2026-12-28 (Phoenix), verifying ChatGPT's audit Hourly282203R01 of M168. The normalised reciprocal factors
`x_i/L_i` (`k < i ≤ j`) and the propagation factors `(B_i+1)/L_i` (`j < i ≤ m`) cover disjoint ranges; each is at most
`u_i = (x_i+1)/(x_i-1)`, and at level 2 the ratio is at most `18/19`. So the early-level constant is
`(52/9)(18/19)(1368/1207) = 7488/1207`.

* `joint_prod_le` (the joint product over `k < i ≤ j` and `j < i ≤ m` is at most the product of `u` over `k < i ≤ m`);
* `ratio_le` (`x/(x-1) ≤ (x+1)/(x-1)`), `level_two` (`18/19`, `17/19`);
* `joint_constant` (`= 7488/1207`), `joint_lt` (`< 6.21`), `joint_improves` (ratio to M168's constant `1224/1387`), `factor_split`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesJointConstantM169

open Finset

/-- The two ranges `k < i ≤ j` and `j < i ≤ m` are disjoint and together form `k < i ≤ m`; if `g ≤ u` pointwise
(both nonnegative), then the joint product is at most the product of `u` over the whole range. -/
theorem joint_prod_le (g u : ℕ → ℝ) (k j m : ℕ) (hkj : k ≤ j) (hjm : j ≤ m)
    (hg : ∀ i, 0 ≤ g i) (hgu : ∀ i, g i ≤ u i) :
    (∏ i ∈ Ioc k j, g i) * ∏ i ∈ Ioc j m, u i ≤ ∏ i ∈ Ioc k m, u i := by
  have hu : ∀ i, 0 ≤ u i := fun i => (hg i).trans (hgu i)
  have split : ∏ i ∈ Ioc k m, u i = (∏ i ∈ Ioc k j, u i) * ∏ i ∈ Ioc j m, u i := by
    rw [← prod_union (disjoint_left.mpr fun a ha hb => by simp at ha hb; omega)]
    congr 1; ext a; simp; omega
  rw [split]
  apply mul_le_mul_of_nonneg_right _ (prod_nonneg fun i _ => hu i)
  exact prod_le_prod₀ (fun i _ => hg i) (fun i _ => hgu i)

/-- For `x > 1`: `x/(x-1) ≤ (x+1)/(x-1)`; the normalised reciprocal factor is at most the propagation factor. -/
theorem ratio_le (x : ℝ) (hx : 1 < x) : x / (x - 1) ≤ (x + 1) / (x - 1) := by
  apply div_le_div_of_nonneg_right (by linarith) (by linarith)

/-- At level `2` (`x_2 = 18`): `(18/17)/(19/17) = 18/19` and `1/(19/17) = 17/19 < 18/19`. -/
theorem level_two : (18 / 17 : ℚ) / (19 / 17) = 18 / 19 ∧ (1 : ℚ) / (19 / 17) = 17 / 19 ∧ (17 / 19 : ℚ) < 18 / 19 := by
  norm_num

/-- The joint constant: `(52/9)(18/19)(1368/1207) = 7488/1207`. -/
theorem joint_constant : (52 / 9 : ℚ) * (18 / 19) * (1368 / 1207) = 7488 / 1207 := by norm_num

theorem joint_lt : (7488 / 1207 : ℚ) < 621 / 100 := by norm_num

/-- `7488/1207` is smaller than the M168 constant `144248/20519`; their ratio is `68·18/(73·19) = 1224/1387`. -/
theorem joint_improves : (7488 / 1207 : ℚ) < 144248 / 20519 ∧
    (7488 / 1207 : ℚ) / (144248 / 20519) = 1224 / 1387 := by norm_num

/-- The level-2 factor of the M165 product: `1368/1207 = (19/17) · (1368·17)/(1207·19)`, and `1368 = 72·19`. -/
theorem factor_split : (1368 / 1207 : ℚ) = 19 / 17 * (1224 / 1207) ∧ (1368 : ℕ) = 72 * 19 := by norm_num

end ThreePrimesJointConstantM169
