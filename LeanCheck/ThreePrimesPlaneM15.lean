import Mathlib.Data.Real.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic

/-!
# ThreePrimesPlaneM15: three points of one family in an exact plane force `K² ∈ ℚ`

If the integer points `(nᵢ, mᵢ)` satisfy `nᵢ (mᵢ − α nᵢ) → K`, the determinants
`nᵢ mⱼ − mᵢ nⱼ` are integers close to `K (nᵢ/nⱼ − nⱼ/nᵢ)`.  For three points this gives, in the
limit, nonzero integers `d = K (ρ − ρ⁻¹)`, `d' = K (σ − σ⁻¹)`, `e = K (ρσ − (ρσ)⁻¹)`
(up to a common sign).  These force `K²` to be rational.
-/

namespace ThreePrimesPlaneM15

/-- The polynomial relation between the three determinants. -/
theorem relation_M15 {K ρ σ d d' e : ℝ} (hρ : ρ ≠ 0) (hσ : σ ≠ 0)
    (hd : d = K * (ρ - ρ⁻¹)) (hd' : d' = K * (σ - σ⁻¹)) (he : e = K * (ρ * σ - (ρ * σ)⁻¹)) :
    K ^ 2 * ((e ^ 2 - d ^ 2 - d' ^ 2) ^ 2 - 4 * d ^ 2 * d' ^ 2) = d ^ 2 * d' ^ 2 * e ^ 2 := by
  subst hd hd' he
  field_simp
  ring

/-- **Three points force a rational square.** -/
theorem rational_sq_M15 {K ρ σ : ℝ} (hρ : ρ ≠ 0) (hσ : σ ≠ 0) {d d' e : ℤ}
    (hd0 : d ≠ 0) (hd'0 : d' ≠ 0) (he0 : e ≠ 0)
    (hd : (d : ℝ) = K * (ρ - ρ⁻¹)) (hd' : (d' : ℝ) = K * (σ - σ⁻¹))
    (he : (e : ℝ) = K * (ρ * σ - (ρ * σ)⁻¹)) :
    ∃ q : ℚ, K ^ 2 = q := by
  have h := relation_M15 hρ hσ hd hd' he
  set W : ℤ := (e ^ 2 - d ^ 2 - d' ^ 2) ^ 2 - 4 * d ^ 2 * d' ^ 2 with hW
  set N : ℤ := d ^ 2 * d' ^ 2 * e ^ 2 with hN
  have h' : K ^ 2 * (W : ℝ) = (N : ℝ) := by
    rw [hW, hN]; push_cast; exact h
  have hN0 : (N : ℝ) ≠ 0 := by
    have : N ≠ 0 := by
      rw [hN]
      exact mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hd0) (pow_ne_zero 2 hd'0)) (pow_ne_zero 2 he0)
    exact_mod_cast this
  have hW0 : (W : ℝ) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at h'
    exact hN0 h'.symm
  refine ⟨(N : ℚ) / (W : ℚ), ?_⟩
  push_cast
  rw [eq_div_iff hW0]
  exact h'

end ThreePrimesPlaneM15
