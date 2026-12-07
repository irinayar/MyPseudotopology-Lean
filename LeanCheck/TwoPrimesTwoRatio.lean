import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# TwoPrimes: the exact test for two bases with two ratios

The elementary steps of Lemma `lem:tworatio` of TwoPrimesVI.

* `overlap_length`: the intervals `[c₁ - r₁, c₁ + r₁]` and `[c₂ - r₂, c₂ + r₂]` have
  `min (c₁ + r₁) (c₂ + r₂) - max (c₁ - r₁) (c₂ - r₂) = min (min (2 r₁) (2 r₂)) (r₁ + r₂ - |c₁ - c₂|)`
  (for all reals; the intersection is this long when the number is positive).
* `centre_distance`: if `a P₁ = M` and `b P₂ = M` with `P₁, P₂, M ≠ 0`, then
  `(θ₂ + m₂) / P₂ - (θ₁ + m₁) / P₁ = (b (θ₂ + m₂) - a (θ₁ + m₁)) / M`.
* `radius_eq`: `ε / P₁ = a ε / M` under `a P₁ = M ≠ 0`.
* `shift_eq`: `b / P₁ = 1 / g` when `P₁ = b g`.

No cited theorem is used.
-/

namespace TwoPrimesFlag

theorem overlap_length (c₁ c₂ r₁ r₂ : ℝ) :
    min (c₁ + r₁) (c₂ + r₂) - max (c₁ - r₁) (c₂ - r₂) =
      min (min (2 * r₁) (2 * r₂)) (r₁ + r₂ - |c₁ - c₂|) := by
  have hd1 : c₁ - c₂ ≤ |c₁ - c₂| := le_abs_self _
  have hd2 : c₂ - c₁ ≤ |c₁ - c₂| := by rw [abs_sub_comm]; exact le_abs_self _
  have hA1 := min_le_left (c₁ + r₁) (c₂ + r₂)
  have hA2 := min_le_right (c₁ + r₁) (c₂ + r₂)
  have hB1 := le_max_left (c₁ - r₁) (c₂ - r₂)
  have hB2 := le_max_right (c₁ - r₁) (c₂ - r₂)
  have hm1 : min (min (2 * r₁) (2 * r₂)) (r₁ + r₂ - |c₁ - c₂|) ≤ 2 * r₁ :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hm2 : min (min (2 * r₁) (2 * r₂)) (r₁ + r₂ - |c₁ - c₂|) ≤ 2 * r₂ :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hm3 := min_le_right (min (2 * r₁) (2 * r₂)) (r₁ + r₂ - |c₁ - c₂|)
  apply le_antisymm
  · apply le_min (le_min (by linarith) (by linarith))
    rcases le_total 0 (c₁ - c₂) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_nonpos h]; linarith
  · have key : min (min (2 * r₁) (2 * r₂)) (r₁ + r₂ - |c₁ - c₂|) + max (c₁ - r₁) (c₂ - r₂)
        ≤ min (c₁ + r₁) (c₂ + r₂) := by
      rcases le_total (c₁ - r₁) (c₂ - r₂) with hb | hb
      · rw [max_eq_right hb]; apply le_min <;> linarith
      · rw [max_eq_left hb]; apply le_min <;> linarith
    linarith

theorem centre_distance (a b P₁ P₂ M θ₁ θ₂ m₁ m₂ : ℝ) (hP₁ : P₁ ≠ 0) (hP₂ : P₂ ≠ 0) (hM : M ≠ 0)
    (ha : a * P₁ = M) (hb : b * P₂ = M) :
    (θ₂ + m₂) / P₂ - (θ₁ + m₁) / P₁ = (b * (θ₂ + m₂) - a * (θ₁ + m₁)) / M := by
  rw [div_sub_div _ _ hP₂ hP₁, eq_div_iff hM, div_mul_eq_mul_div, div_eq_iff (mul_ne_zero hP₂ hP₁)]
  rw [← ha] at hb ⊢
  linear_combination (-(θ₂ + m₂) * P₁) * hb

theorem radius_eq (a P₁ M ε : ℝ) (hP₁ : P₁ ≠ 0) (hM : M ≠ 0) (ha : a * P₁ = M) :
    ε / P₁ = a * ε / M := by
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hM (by rw [← ha]; ring)
  rw [← ha]
  field_simp

theorem shift_eq (b g P₁ : ℝ) (hb : b ≠ 0) (hg : g ≠ 0) (h : P₁ = b * g) : b / P₁ = 1 / g := by
  rw [h]; field_simp

end TwoPrimesFlag
