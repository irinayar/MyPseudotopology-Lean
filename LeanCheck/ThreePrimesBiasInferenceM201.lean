import Mathlib

/-!
# ThreePrimesBiasInferenceM201: inference and fluctuations for the biased cut model

Claude, Wednesday 2026-12-30 (Phoenix). Review of ChatGPT's Hourly301248 findings R03, R04, R07,
R10 on the biased cut model of M196: edges from the inactive state with probabilities
`q, p², p²q, p²q², pq³` (the last one to the active state), from the active state
`q³, p, pq, pq²` (the last three back to the inactive state), with `q = 1 - p`. The module checks
the algebra: stochastic rows, the stationary activity, the inspected-trial counts, the retained
fraction `7/15`, the Fisher information per trial, the limiting variance of the bias estimator,
the Perron eigenvector, the row sums of the tilted chain and the Legendre identities.

No `sorry`, no new axiom.
-/

namespace ThreePrimesBiasInferenceM201

/-- The two rows of the edge matrix at `t = 1` are stochastic. -/
theorem rows_stochastic (p : ℝ) :
    (1 - p) + p ^ 2 * (1 + (1 - p) + (1 - p) ^ 2) + p * (1 - p) ^ 3 = 1 ∧
    (1 - p) ^ 3 + p * (1 + (1 - p) + (1 - p) ^ 2) = 1 := by
  constructor <;> ring

/-- The stationary probability of the active state: with leaving rates `pq³` and
`1 - q³ = p(1 + q + q²)`, it is `pq³/(1 - q⁴)`. -/
theorem stationary_activity (p : ℝ) :
    p * (1 - p) ^ 3 / (p * (1 - p) ^ 3 + p * (1 + (1 - p) + (1 - p) ^ 2)) =
      p * (1 - p) ^ 3 / (1 - (1 - p) ^ 4) := by
  congr 1
  ring

/-- Expected inspected trials: `u = 1 + p(1 + q + q²)` from the inactive state and
`v = 1 + q + q²` from the active state. -/
theorem inspected_counts (p : ℝ) :
    let q := 1 - p
    (q * 1 + p ^ 2 * 2 + p ^ 2 * q * 3 + p ^ 2 * q ^ 2 * 4 + p * q ^ 3 * 4 =
        1 + p * (1 + q + q ^ 2)) ∧
    (q ^ 3 * 3 + p * 1 + p * q * 2 + p * q ^ 2 * 3 = 1 + q + q ^ 2) := by
  intro q
  constructor <;> simp only [q] <;> ring

/-- Inspected counts stay below four (for `0 < p < 1`). -/
theorem below_four (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    1 + p * (1 + (1 - p) + (1 - p) ^ 2) < 4 ∧ 1 + (1 - p) + (1 - p) ^ 2 < 4 := by
  constructor <;> nlinarith [mul_pos h0 h0, mul_pos h0 (sub_pos.mpr h1)]

/-- The fair bias: `z = 1/15`, `u = 15/8`, `v = 7/4`, mean `28/15` per block, fraction `7/15`. -/
theorem fair_fraction :
    let z : ℚ := (1 / 2) * (1 / 2) ^ 3 / (1 - (1 / 2) ^ 4)
    z = 1 / 15 ∧ ((1 - z) * (15 / 8) + z * (7 / 4)) = 28 / 15 ∧
      ((1 - z) * (15 / 8) + z * (7 / 4)) / 4 = 7 / 15 := by
  intro z
  norm_num [z]

/-- Fisher information per inspected trial: `p/p² + q/q² = 1/(pq)`. -/
theorem fisher_per_trial (p : ℝ) (h0 : 0 < p) (h1 : p < 1) :
    p / p ^ 2 + (1 - p) / (1 - p) ^ 2 = 1 / (p * (1 - p)) := by
  have : (1 - p) ≠ 0 := by linarith
  field_simp
  ring

/-- The second derivative of `d(s) = p log(p/s) + q log(q/(1-s))` is `p/s² + q/(1-s)²`. -/
theorem kl_second_derivative (p s : ℝ) (hs0 : 0 < s) (hs1 : s < 1) :
    deriv (fun x => -p / x + (1 - p) / (1 - x)) s = p / s ^ 2 + (1 - p) / (1 - s) ^ 2 := by
  have h1 : (1 - s) ≠ 0 := by linarith
  have hs : s ≠ 0 := hs0.ne'
  have d1 : HasDerivAt (fun x => -p / x) (p / s ^ 2) s := by
    have := (hasDerivAt_inv hs).const_mul (-p)
    convert this using 1
    · ext x; simp [div_eq_mul_inv]
    · field_simp
  have d2 : HasDerivAt (fun x => (1 - p) / (1 - x)) ((1 - p) / (1 - s) ^ 2) s := by
    have hl : HasDerivAt (fun x : ℝ => 1 - x) (-1) s := by
      simpa using (hasDerivAt_id s).const_sub 1
    have := (hl.inv h1).const_mul (1 - p)
    convert this using 1
    · ext x; simp [div_eq_mul_inv]
    · field_simp
  exact (d1.add d2).deriv

/-- The limiting variance of `√k (1 - S_k/N_k - p)`: martingale variance `pq(1-z)` divided by
`(1-z)²` gives `pq/(1-z)`. -/
theorem estimator_variance (p z : ℝ) (hz : z < 1) :
    p * (1 - p) * (1 - z) / (1 - z) ^ 2 = p * (1 - p) / (1 - z) := by
  have : (1 - z) ≠ 0 := by linarith
  field_simp

/-- Martingale differences: the silence indicator minus `q` times the inactive indicator has
conditional mean `0` and conditional variance `pq` at an inactive step. -/
theorem martingale_step (p : ℝ) :
    (1 - p) * (1 - (1 - p)) + p * (0 - (1 - p)) = 0 ∧
    (1 - p) * (1 - (1 - p)) ^ 2 + p * (0 - (1 - p)) ^ 2 = p * (1 - p) := by
  constructor <;> ring

/-- The Perron eigenvector `h = (m₁₂, λ - m₁₁)` of a 2×2 matrix whose eigenvalue `λ` satisfies
the characteristic equation. -/
theorem perron_vector (m11 m12 m21 m22 l : ℝ)
    (hc : l ^ 2 - (m11 + m22) * l + (m11 * m22 - m12 * m21) = 0) :
    m11 * m12 + m12 * (l - m11) = l * m12 ∧
    m21 * m12 + m22 * (l - m11) = l * (l - m11) := by
  constructor
  · ring
  · linear_combination -hc

/-- The tilted transitions `w^t h_j / (λ h_i)` sum to one when `Σ_j M_t(i,j) h_j = λ h_i`. -/
theorem tilted_rows (a b h0 h1 hi l : ℝ) (hl : l ≠ 0) (hh : hi ≠ 0)
    (he : a * h0 + b * h1 = l * hi) : a * h0 / (l * hi) + b * h1 / (l * hi) = 1 := by
  rw [← add_div, he, div_self (mul_ne_zero hl hh)]

/-- Legendre identities: with `α = -P'/log 81` and `f = (P - tP')/log 81`,
`f = tα + P/log 81`; at `t = 1` with `P(1) = 0`, `f = α`; at `t = 0`, `f = P(0)/log 81`. -/
theorem legendre (P P' L t : ℝ) (hL : L ≠ 0) :
    (P - t * P') / L = t * (-P' / L) + P / L ∧
    (P = 0 → (0 - 1 * P') / L = -P' / L) ∧ (P - 0 * P') / L = P / L := by
  refine ⟨by field_simp; ring, fun _ => by ring, by ring⟩

/-- The tilted matrix at `t = 0` counts edges: `[[4, 1], [3, 1]]`, with characteristic
polynomial `λ² - 5λ + 1`, root `(5 + √21)/2`. -/
theorem counting_root :
    ((5 + Real.sqrt 21) / 2) ^ 2 - 5 * ((5 + Real.sqrt 21) / 2) + 1 = 0 ∧
    (4 : ℝ) * 1 - 1 * 3 = 1 := by
  have h : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  constructor
  · nlinarith [h]
  · norm_num

end ThreePrimesBiasInferenceM201
