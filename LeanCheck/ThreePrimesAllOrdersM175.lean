import Mathlib

/-!
# ThreePrimesAllOrdersM175: the third-order remainder and the all-orders recurrence of the block expansion

Claude, Tuesday 2026-12-29 (Phoenix), checking ChatGPT's audits Hourly290202 R01 and R03. For `u = k - √(k²-d)`,
`u - d/(2k) - d²/(8k³) = u²(2ku+d)/(8k³) ∈ [0, 3d³/(8k⁵)]`; the truncated series of `u` in `z = 1/k` solves `2u = z(d+u²)`
with an explicit defect of order `z⁹`; the numerator and values of `G₃ = ∑ d³ x^⌊√d⌋`; the third-order coefficient at `p = 1`.

* `third_identity`, `third_remainder`, `series_defect`, `series_defect_neg`, `G3_numerator`, `G3_values`, `third_coeff_p1`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesAllOrdersM175

/-- With `u = k - √(k²-d)`: `8k⁵u - 4k⁴d - k²d² = k²u²(2ku + d)`, i.e.
`u - d/(2k) - d²/(8k³) = u²(2ku+d)/(8k³)`. -/
theorem third_identity (k d : ℝ) (hd : d ≤ k ^ 2) :
    8 * k ^ 5 * (k - √(k ^ 2 - d)) - 4 * k ^ 4 * d - k ^ 2 * d ^ 2
      = k ^ 2 * (k - √(k ^ 2 - d)) ^ 2 * (2 * k * (k - √(k ^ 2 - d)) + d) := by
  set u := k - √(k ^ 2 - d) with hu
  have h : 2 * k * u - u ^ 2 = d := by
    have h2 := Real.sq_sqrt (by linarith : (0:ℝ) ≤ k ^ 2 - d)
    rw [hu]; linear_combination (-1:ℝ) * h2
  linear_combination (k ^ 2 * (d + 4 * k ^ 2 + 2 * k * u)) * h

/-- R01: `0 ≤ u - d/(2k) - d²/(8k³) ≤ 3d³/(8k⁵)` (multiplied by `8k⁵`). -/
theorem third_remainder (k d : ℝ) (hk : 0 < k) (hd0 : 0 ≤ d) (hd : d ≤ k ^ 2) :
    0 ≤ 8 * k ^ 5 * (k - √(k ^ 2 - d)) - 4 * k ^ 4 * d - k ^ 2 * d ^ 2 ∧
    8 * k ^ 5 * (k - √(k ^ 2 - d)) - 4 * k ^ 4 * d - k ^ 2 * d ^ 2 ≤ 3 * d ^ 3 := by
  rw [third_identity k d hd]
  set r := √(k ^ 2 - d) with hr
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hrk : r ≤ k := by
    have := Real.sqrt_le_sqrt (by linarith : k ^ 2 - d ≤ k ^ 2)
    rwa [Real.sqrt_sq hk.le] at this
  have hsq : r ^ 2 = k ^ 2 - d := Real.sq_sqrt (by linarith)
  have hu0 : 0 ≤ k - r := by linarith
  have hku : k * (k - r) ≤ d := by nlinarith [mul_nonneg hu0 hr0]
  have hku0 : 0 ≤ k * (k - r) := mul_nonneg hk.le hu0
  constructor
  · positivity
  · have h1 : (k * (k - r)) ^ 2 ≤ d ^ 2 := by nlinarith
    have h2 : 2 * k * (k - r) + d ≤ 3 * d := by nlinarith
    have h3 : 0 ≤ 2 * k * (k - r) + d := by nlinarith
    calc k ^ 2 * (k - r) ^ 2 * (2 * k * (k - r) + d) = (k * (k - r)) ^ 2 * (2 * k * (k - r) + d) := by ring
      _ ≤ d ^ 2 * (3 * d) := mul_le_mul h1 h2 h3 (sq_nonneg d)
      _ = 3 * d ^ 3 := by ring

/-- R03: the truncated series `U = dz/2 + d²z³/8 + d³z⁵/16 + 5d⁴z⁷/128` of `u` in `z = 1/k`
solves `2u = z(d + u²)` up to order `z⁹`, with the exact defect. -/
theorem series_defect (d z : ℝ) :
    let U := d * z / 2 + d ^ 2 * z ^ 3 / 8 + d ^ 3 * z ^ 5 / 16 + 5 * d ^ 4 * z ^ 7 / 128
    2 * U - z * (d + U ^ 2)
      = -(d ^ 5 * z ^ 9 * (25 * d ^ 3 * z ^ 6 + 80 * d ^ 2 * z ^ 4 + 224 * d * z ^ 2 + 896)) / 16384 := by
  intro U; simp only [U]; ring

/-- The defect is negative for `d, z > 0`: the truncation lies below the root. -/
theorem series_defect_neg (d z : ℝ) (hd : 0 < d) (hz : 0 < z) :
    -(d ^ 5 * z ^ 9 * (25 * d ^ 3 * z ^ 6 + 80 * d ^ 2 * z ^ 4 + 224 * d * z ^ 2 + 896)) / 16384 < 0 := by
  have : 0 < d ^ 5 * z ^ 9 * (25 * d ^ 3 * z ^ 6 + 80 * d ^ 2 * z ^ 4 + 224 * d * z ^ 2 + 896) := by positivity
  linarith

/-- R01: the numerator of `G₃` expands to `36x + 972x² + 4032x³ + 4032x⁴ + 972x⁵ + 36x⁶`. -/
theorem G3_numerator (x : ℝ) :
    36 * x * (1 + x) * (x ^ 4 + 26 * x ^ 3 + 86 * x ^ 2 + 26 * x + 1)
      = 36 * x + 972 * x ^ 2 + 4032 * x ^ 3 + 4032 * x ^ 4 + 972 * x ^ 5 + 36 * x ^ 6 := by ring

/-- Values of `G₃` at `x = 2/3` and `x = 4/9`. -/
theorem G3_values :
    36 * (2/3:ℚ) * (1 + 2/3) * ((2/3) ^ 4 + 26 * (2/3) ^ 3 + 86 * (2/3) ^ 2 + 26 * (2/3) + 1) / (1 - 2/3) ^ 8
      = 16916040 ∧
    36 * (4/9:ℚ) * (1 + 4/9) * ((4/9) ^ 4 + 26 * (4/9) ^ 3 + 86 * (4/9) ^ 2 + 26 * (4/9) + 1) / (1 - 4/9) ^ 8
      = 6340188816 / 78125 := by
  norm_num

/-- The third-order coefficient at `p = 1`: `(s³/48)G₃ + (s/8)G₂` with `G₂ = 66060`, `G₃ = 16916040`. -/
theorem third_coeff_p1 (s : ℝ) :
    s ^ 3 / 48 * 16916040 + s / 8 * 66060 = 704835 / 2 * s ^ 3 + 16515 / 2 * s := by ring

end ThreePrimesAllOrdersM175
