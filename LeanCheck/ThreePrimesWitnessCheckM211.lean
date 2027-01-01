import Mathlib

/-!
# ThreePrimesWitnessCheckM211

Review (Claude, 31 December 2026) of the manuscript "Multiplicative Gaps Between Witnesses
for Square-Power Metrics". The rational comparisons of the three rows and of Proposition 4.3,
the algebra of the convergent and intermediate main terms, the scaling overlap, and the
choice of the multiplier in the Markoff bound. The constant `C = 2 sqrt(log 2 log 3)` enters
only through the hypotheses `1.74527 < C < 1.74528`.
-/

namespace ThreePrimesWitnessCheckM211

/-- Intermediate main term: `(h+x)(d+y-h)/z = z/4 - (h+x-z/2)^2/z` with `z = d+x+y`. -/
theorem inter_identity (d x y h : ℝ) (hz : d + x + y ≠ 0) :
    (h + x) * (d + y - h) / (d + x + y)
      = (d + x + y) / 4 - (h + x - (d + x + y) / 2) ^ 2 / (d + x + y) := by
  field_simp
  ring

/-- Scaling: consecutive intervals `[L/k^2, U/k^2]` overlap once `U/L ≥ (1+1/k)^2`. -/
theorem scale_overlap (L U : ℝ) (k : ℕ) (hk : 0 < k) (hL : 0 < L)
    (h : (1 + 1 / (k : ℝ)) ^ 2 ≤ U / L) : L / (k : ℝ) ^ 2 ≤ U / ((k : ℝ) + 1) ^ 2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have e : (1 + 1 / (k : ℝ)) ^ 2 = ((k : ℝ) + 1) ^ 2 / (k : ℝ) ^ 2 := by field_simp
  rw [e, le_div_iff₀ hL] at h
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)] at h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  linarith

/-- The ratios `U/L` of the three rows and of Proposition 4.3 exceed `(1+1/k₀)^2`. -/
theorem ratios :
    (1.28645 : ℚ) / 0.46 > (1 + 1 / 2) ^ 2 ∧ (1.9825 : ℚ) / 0.881 > (1 + 1 / 2) ^ 2 ∧
    (2.870 : ℚ) / 1.676 > (1 + 1 / 4) ^ 2 ∧ (1.36 : ℚ) / 1.02 > (1 + 1 / 7) ^ 2 := by
  norm_num

/-- First row, the digit comparisons (with `C` between the two decimals). -/
theorem row_one (C : ℝ) (h1 : 1.74527 < C) (h2 : C < 1.74528) :
    C / 6 < 1.28645 / 4 ∧
    (0.46 < 7 * C / 26 ∧ 3 * C / 7 < 1.28645) ∧
    (0.46 < 7 * C / 19 ∧ 30 * C / 41 < 1.28645) ∧
    C / (5 + 7 / 13 + 1 / 6) < 1.28645 / 4 ∧
    (0.46 < 3 * C / 11 ∧ C / 3 < 1.28645) ∧
    C / (5 + 25 / 106 + 25 / 131) < 0.321611 := by
  refine ⟨by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ?_,
    ⟨by linarith, by linarith⟩, ?_⟩
  · rw [div_lt_div_iff₀ (by norm_num) (by norm_num)]; linarith
  · rw [div_lt_iff₀ (by norm_num)]; linarith

/-- Second row: the extremes of `ab/(a+b)` and the comparisons. -/
theorem row_two (C : ℝ) (h1 : 1.74527 < C) (h2 : C < 1.74528) :
    C / 4 < 1.9825 / 4 ∧
    (5 / 4 : ℝ) * (5 / 4) / (5 / 4 + 5 / 4) = 5 / 8 ∧
    (9 / 5 : ℝ) * (14 / 5) / (9 / 5 + 14 / 5) = 126 / 115 ∧
    0.881 < 5 * C / 8 ∧ 126 * C / 115 < 1.9825 := by
  refine ⟨by linarith, by norm_num, by norm_num, by linarith, by linarith⟩

/-- `ab/(a+b)` is increasing in `a` for positive arguments. -/
theorem harmonic_mono (a a' b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : a ≤ a') :
    a * b / (a + b) ≤ a' * b / (a' + b) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (sq_nonneg b)]

/-- Third row: tripling, the factor `a(1-a/z)`, the two ranges of `z`, doubling. -/
theorem row_three (C : ℝ) (h1 : 1.74527 < C) (h2 : C < 1.74528) :
    C / 10 < 2.870 / 16 ∧
    (1.676 < 9 * C / 9.3 ∧ 9 * C / 6 < 2.870) ∧
    (1.676 < 1.15 * (1 - 1.15 / 9.3) * C ∧ 18 / 11 * C < 2.870) ∧
    (1.676 < (4.15 - 1 / 4.15) / 4 * C ∧ 5 / 4 * C < 2.870) ∧
    (1.676 < (5 / 4 - 1 / 5) * C ∧ (47 / 28 - 7 / 188) * C < 2.870) ∧
    (1.676 < 4 * C / 4.15 ∧ 4 * C / 2.5 < 2.870) := by
  norm_num
  refine ⟨by linarith, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩

/-- Proposition 4.3: the large-digit step and the digit-six step. -/
theorem prop_fourteen (C : ℝ) (h1 : 1.74527 < C) (h2 : C < 1.74528) :
    (2.66 : ℝ) / 100 < 1.36 / 49 ∧ 1.02 < 3 * C / 5 ∧ 2 * C / 3 < 1.36 := by
  refine ⟨by norm_num, by linarith, by linarith⟩

/-- The examples of Theorem 1.1: `B_m(r) = (m+1-r)/r`. -/
theorem examples :
    ((2 : ℚ) - 1 / 5) / (1 / 5) = 9 ∧ ((3 : ℚ) - 1 / 10) / (1 / 10) = 29 ∧
    ((6 : ℚ) - 1 / 20) / (1 / 20) = 119 ∧ ((6 : ℚ) - 1 / 19) / (1 / 19) = 113 ∧
    (1 : ℚ) - 20 / 29 = 9 / 29 := by
  norm_num

/-- Markoff step: `m+1 ≥ sqrt(A/U)` gives `sqrt A * m/(m+1) ≥ sqrt A - sqrt U`. -/
theorem multiplier (sA sU : ℝ) (m : ℕ) (hU : 0 < sU) (hm : sA / sU ≤ (m : ℝ) + 1) :
    sA - sU ≤ sA * ((m : ℝ) / ((m : ℝ) + 1)) := by
  have hm1 : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  rw [div_le_iff₀ hU] at hm
  rw [mul_div_assoc', le_div_iff₀ hm1]
  nlinarith [hm]

/-- The ceiling choice keeps `m < sqrt(A/U)` strictly, also at perfect squares. -/
theorem ceil_strict (t : ℝ) : ((⌈t⌉ - 1 : ℤ) : ℝ) < t := by
  have := Int.ceil_lt_add_one t
  push_cast
  linarith

/-- Counting failed starts: the proportion `1 - K u/v` is at least `1 - K/B` when `v ≥ B u`. -/
theorem count_prop (K u v B : ℝ) (hK : 0 < K) (hu : 0 < u) (hB : 0 < B) (h : B * u ≤ v) :
    1 - K / B ≤ 1 - K * u / v := by
  have hv : 0 < v := by nlinarith
  have : K * u / v ≤ K / B := by
    rw [div_le_div_iff₀ hv hB]; nlinarith
  linarith

end ThreePrimesWitnessCheckM211
