import Mathlib

/-!
# ThreePrimesBarrierM48: the limit of the weight method

Let `ψ ≥ 0` be integrable on `ℝ` with total integral `1`, with `ψ x ≥ 1 / (c r)` for
`|x| ≤ r`, and suppose that its cosine transform is non-negative at one frequency `ξ ≠ 0`.
Then `c ≥ 2 - 2 * sin (2 π ξ r) / (2 π ξ r)`.

* `barrier_M48`: the statement above.
* `barrier_atom_M48`: taking the frequency with `2 π ξ r = x₀` for any `x₀ > 0` gives
  `c ≥ 2 - 2 * sin x₀ / x₀`; the minimiser of `sin x / x` gives the constant
  `c₀ = 2.4344…` of the article.

A function supported in `[-1/2, 1/2]` and an integer `ξ` give the statement on the circle.
-/

namespace ThreePrimesBarrierM48

open MeasureTheory Real Set intervalIntegral

theorem barrier_M48 (ψ : ℝ → ℝ) (hint : Integrable ψ) (hpos : ∀ x, 0 ≤ ψ x)
    (hmass : ∫ x, ψ x = 1) (c r ξ : ℝ) (hc : 0 < c) (hr : 0 < r) (hξ : ξ ≠ 0)
    (hfloor : ∀ x, |x| ≤ r → 1 / (c * r) ≤ ψ x)
    (hF : 0 ≤ ∫ x, ψ x * cos (2 * π * ξ * x)) :
    2 - 2 * sin (2 * π * ξ * r) / (2 * π * ξ * r) ≤ c := by
  set a : ℝ := 2 * π * ξ with ha
  have ha0 : a ≠ 0 := by
    rw [ha]
    exact mul_ne_zero (mul_ne_zero two_ne_zero pi_ne_zero) hξ
  set I : Set ℝ := Icc (-r) r with hI
  set f : ℝ → ℝ := I.indicator (fun _ => 1 / (c * r)) with hf
  have hIm : MeasurableSet I := measurableSet_Icc
  have hfint : Integrable f := by
    rw [hf, integrable_indicator_iff hIm]
    exact (continuous_const.integrableOn_Icc)
  set g : ℝ → ℝ := fun x => ψ x - f x with hg
  have hg0 : ∀ x, 0 ≤ g x := by
    intro x
    simp only [hg, hf]
    by_cases hx : x ∈ I
    · rw [indicator_of_mem hx]
      have : |x| ≤ r := abs_le.2 ⟨hx.1, hx.2⟩
      linarith [hfloor x this]
    · rw [indicator_of_notMem hx]
      simpa using hpos x
  have hgint : Integrable g := hint.sub hfint
  -- the mass of the floor
  have hfmass : ∫ x, f x = 2 / c := by
    rw [hf, MeasureTheory.integral_indicator_const _ hIm]
    have : volume.real I = r - -r := by
      rw [hI, Real.volume_real_Icc_of_le (by linarith)]
    rw [this, smul_eq_mul]
    field_simp
    ring
  have hgmass : ∫ x, g x = 1 - 2 / c := by
    simp only [hg]
    rw [MeasureTheory.integral_sub hint hfint, hmass, hfmass]
  have hcos : Continuous (fun x : ℝ => cos (a * x)) :=
    continuous_cos.comp (continuous_const.mul continuous_id)
  have hbound : ∀ x : ℝ, ‖cos (a * x)‖ ≤ 1 := fun x => by
    rw [Real.norm_eq_abs]; exact abs_cos_le_one _
  have hψc : Integrable (fun x => ψ x * cos (a * x)) :=
    hint.mul_bdd (c := 1) hcos.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hfc : Integrable (fun x => f x * cos (a * x)) :=
    hfint.mul_bdd (c := 1) hcos.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  have hgc : Integrable (fun x => g x * cos (a * x)) :=
    hgint.mul_bdd (c := 1) hcos.aestronglyMeasurable (Filter.Eventually.of_forall hbound)
  -- the transform of the floor
  have hftrans : ∫ x, f x * cos (a * x) = 2 / c * (sin (a * r) / (a * r)) := by
    have h1 : (fun x => f x * cos (a * x))
        = I.indicator (fun x => 1 / (c * r) * cos (a * x)) := by
      funext x
      simp only [hf]
      by_cases hx : x ∈ I
      · rw [indicator_of_mem hx, indicator_of_mem hx]
      · rw [indicator_of_notMem hx, indicator_of_notMem hx, zero_mul]
    rw [h1, MeasureTheory.integral_indicator hIm, hI, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by linarith : -r ≤ r),
      intervalIntegral.integral_const_mul]
    have h2 : ∫ x in (-r)..r, cos (a * x) = 2 * sin (a * r) / a := by
      rw [intervalIntegral.integral_comp_mul_left (fun x => cos x) ha0, integral_cos,
        smul_eq_mul]
      have : a * -r = -(a * r) := by ring
      rw [this, sin_neg]
      field_simp
      ring
    rw [h2]
    field_simp
  have hgtrans : ∫ x, g x * cos (a * x) ≤ 1 - 2 / c := by
    rw [← hgmass]
    refine MeasureTheory.integral_mono hgc hgint (fun x => ?_)
    calc g x * cos (a * x) ≤ g x * 1 := mul_le_mul_of_nonneg_left (cos_le_one _) (hg0 x)
      _ = g x := mul_one _
  have hsplit : ∫ x, ψ x * cos (a * x)
      = (∫ x, f x * cos (a * x)) + ∫ x, g x * cos (a * x) := by
    rw [← MeasureTheory.integral_add hfc hgc]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall (fun x => ?_))
    simp only [hg]; ring
  have key : 0 ≤ 2 / c * (sin (a * r) / (a * r)) + (1 - 2 / c) := by
    have := hF
    rw [hsplit, hftrans] at this
    linarith
  set s : ℝ := sin (a * r) / (a * r) with hs
  have h3 : 0 ≤ 2 * s + (c - 2) := by
    have := mul_nonneg hc.le key
    have e : c * (2 / c * s + (1 - 2 / c)) = 2 * s + (c - 2) := by
      field_simp
    rwa [e] at this
  have e2 : 2 * sin (a * r) / (a * r) = 2 * s := by rw [hs]; ring
  rw [e2]
  linarith

theorem barrier_atom_M48 (ψ : ℝ → ℝ) (hint : Integrable ψ) (hpos : ∀ x, 0 ≤ ψ x)
    (hmass : ∫ x, ψ x = 1) (c r x₀ : ℝ) (hc : 0 < c) (hr : 0 < r) (hx : 0 < x₀)
    (hfloor : ∀ x, |x| ≤ r → 1 / (c * r) ≤ ψ x)
    (hF : ∀ ξ : ℝ, 0 ≤ ∫ x, ψ x * cos (2 * π * ξ * x)) :
    2 - 2 * sin x₀ / x₀ ≤ c := by
  have hpi := pi_pos
  have hξ : x₀ / (2 * π * r) ≠ 0 := ne_of_gt (div_pos hx (by positivity))
  have h := barrier_M48 ψ hint hpos hmass c r _ hc hr hξ hfloor (hF _)
  have e : 2 * π * (x₀ / (2 * π * r)) * r = x₀ := by
    field_simp
  rwa [e] at h

end ThreePrimesBarrierM48
