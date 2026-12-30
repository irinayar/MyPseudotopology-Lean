import Mathlib

/-!
# ThreePrimesPhaseAuditM182: review of ChatGPT's Manual291603 R01-R10 (audit of M181)

Claude, Tuesday 2026-12-29 (Phoenix). The exact value 9/20 at x = 1/2; the endpoint-family tail
27/80 < 1/2; the window coefficients 1, -1, 0, 0 and the phase mean -2 (midpoint 2/e); the aligned
truncation bound 81 * 3^(-20) = 3^(-16); the termwise ratio estimate behind the near-Lipschitz
modulus; the second Poisson branch (3/4 + F/2)/e for -1/2 <= F <= 1/4; the drop values at x = 1/27,
1/3 and the arc argument for the minimal period four.

* `half_phase`, `family_tail`, `window_start`, `window_full`, `phase_mean`, `truncation_bound`,
  `ratio_lipschitz`, `second_branch`, `branches_meet`, `drop_values`, `arc_excludes`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesPhaseAuditM182

/-- The geometric tail of R02 at `x = 1/2`: `(1 - 2/3 + 1/9)/(1 - 1/81) = 9/20`, so `-F = 31/20`. -/
theorem half_phase :
    (1 - 2 / 3 + 1 / 9 : ℚ) / (1 - 1 / 81) = 9 / 20 ∧ (-2 : ℚ) + 9 / 20 = -31 / 20 := by
  norm_num

/-- The tail bound of the endpoint families (R03): `(1/3)/(1 - 1/81) = 27/80 < 1/2`. -/
theorem family_tail : (1 / 3 : ℚ) / (1 - 1 / 81) = 27 / 80 ∧ (27 / 80 : ℚ) < 1 / 2 := by
  norm_num

/-- The coefficients `(1, -2, 1, 0)` repeated with period four. -/
def a (n : ℕ) : ℤ := if n % 4 = 0 then 1 else if n % 4 = 1 then -2 else if n % 4 = 2 then 1 else 0

/-- The window coefficients of R04: `c_0 = 1`, `c_1 = -1`, `c_2 = 0`. -/
theorem window_start :
    a 0 = 1 ∧ a 0 + a 1 = -1 ∧ a 0 + a 1 + a 2 = 0 := by
  simp [a]

/-- Every full window of four consecutive coefficients sums to zero (R04, `c_j = 0` for `j ≥ 3`). -/
theorem window_full (n : ℕ) : a n + a (n + 1) + a (n + 2) + a (n + 3) = 0 := by
  have h : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  have h1 : (n + 1) % 4 = (n % 4 + 1) % 4 := by omega
  have h2 : (n + 2) % 4 = (n % 4 + 2) % 4 := by omega
  have h3 : (n + 3) % 4 = (n % 4 + 3) % 4 := by omega
  unfold a; rw [h1, h2, h3]
  interval_cases (n % 4) <;> norm_num

/-- The phase mean of R04: the two surviving unit intervals carry `f = 1`, so the mean of
`F` is `-2 + (1 - 1)/4 = -2`, and the mean of `-F/e` is `2/e`, the midpoint of `[1/e, 3/e]`. -/
theorem phase_mean (e : ℝ) : (-2 : ℝ) + (1 * 1 + (-1) * 1) / 4 = -2 ∧
    2 * e = (e + 3 * e) / 2 := by
  constructor <;> ring

/-- The aligned truncation bound of R07: `81 · 3^(-20) = 3^(-16)` and `81 · 3^(-12) = 3^(-8)`. -/
theorem truncation_bound :
    (81 : ℚ) * (3⁻¹) ^ 20 = (3⁻¹) ^ 16 ∧ (81 : ℚ) * (3⁻¹) ^ 12 = (3⁻¹) ^ 8 := by
  norm_num

/-- The termwise estimate of R08: if `|d v - d w| ≤ |v - w|` and `0 ≤ d w ≤ w`, then
`|d v / v - d w / w| ≤ 2 |v - w| / v` for `v, w > 0`. -/
theorem ratio_lipschitz (v w dv dw : ℝ) (hv : 0 < v) (hw : 0 < w)
    (hd : |dv - dw| ≤ |v - w|) (h0 : 0 ≤ dw) (h1 : dw ≤ w) :
    |dv / v - dw / w| ≤ 2 * |v - w| / v := by
  have e : dv / v - dw / w = (dv - dw) / v + (dw / w) * ((w - v) / v) := by
    field_simp; ring
  have hT : |dw / w| ≤ 1 := by
    rw [abs_of_nonneg (div_nonneg h0 hw.le)]; exact (div_le_one hw).mpr h1
  rw [e]
  calc |(dv - dw) / v + dw / w * ((w - v) / v)|
      ≤ |(dv - dw) / v| + |dw / w * ((w - v) / v)| := abs_add_le _ _
    _ = |dv - dw| / v + |dw / w| * (|w - v| / v) := by
        rw [abs_div (dv - dw), abs_mul, abs_div (w - v), abs_of_pos hv]
    _ ≤ |v - w| / v + 1 * (|v - w| / v) := by
        rw [abs_sub_comm w v]
        gcongr
    _ = 2 * |v - w| / v := by ring

/-- The cancelling polynomial with Poisson mean one. -/
noncomputable def q (F n : ℝ) : ℝ := F * (n - 1) - ((n - 1) ^ 2 - n) / 2

/-- The second branch of R09 for `-1/2 ≤ F ≤ 1/4`: `q(0) ≤ 0`, `q(1) = 1/2`, `q(2) ≥ 0`,
`q(3) = 2F - 1/2 ≤ 0`, decreasing after; positive part `q(1) + q(2)/2 = 3/4 + F/2`. -/
theorem second_branch (F : ℝ) (h1 : -1 / 2 ≤ F) (h2 : F ≤ 1 / 4) :
    q F 0 ≤ 0 ∧ q F 1 = 1 / 2 ∧ 0 ≤ q F 2 ∧ q F 3 = 2 * F - 1 / 2 ∧ q F 3 ≤ 0 ∧
    (∀ n : ℝ, 3 ≤ n → q F (n + 1) < q F n) ∧ q F 1 + q F 2 / 2 = 3 / 4 + F / 2 := by
  unfold q
  refine ⟨by nlinarith, by norm_num, by nlinarith, by ring, by nlinarith,
    fun n hn => by nlinarith, by ring⟩

/-- The two branches agree at `F = -1/2` and have different slopes (`-1` and `1/2`). -/
theorem branches_meet : -(-1 / 2 : ℚ) = 3 / 4 + (-1 / 2) / 2 ∧ (-1 : ℚ) ≠ 1 / 2 := by norm_num

/-- R10: at `x = 1/27` the only drop is at index two, where the partial sum is `0`, so `F = -2`;
at `x = 1/3` it is at index zero (`F = -1`). -/
theorem drop_values : (-2 : ℤ) + (a 0 + a 1 + a 2) = -2 ∧ (-2 : ℤ) + a 0 = -1 := by
  simp [a]

/-- R10: `m ≥ 2` equally spaced points on a circle of length `4` cannot lie in an arc of
length `1`, since any arc containing them has length at least `4 - 4/m ≥ 2`. -/
theorem arc_excludes (m : ℝ) (hm : 2 ≤ m) : 1 < 4 - 4 / m := by
  have : 4 / m ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
  linarith

end ThreePrimesPhaseAuditM182
