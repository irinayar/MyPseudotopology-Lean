import Mathlib

/-!
# ThreePrimesGapM14: two close integer points are proportional under a lower bound for `h · v`

Let `v = (1, α, β)` with `|α|, |β| ≤ 1`.  An integer point `(n, m, l)` with `n ≥ 1` is `δ`-close to the
ray of `v` when `|m − α n| ≤ δ` and `|l − β n| ≤ δ`.  For two such points the cross product
`h` is a small integer vector orthogonal to the first, so `h · v` is very small.  Hence, if
`|h · v| ≥ φ(‖h‖)` for all nonzero integer `h`, with `φ` antitone, and `φ` is large enough at the
relevant size, then `h = 0`: the two points are proportional.
-/

namespace ThreePrimesGapM14

/-- The inequalities for the cross product of two close points. -/
theorem cross_bounds_M14 {α β δ δ' : ℝ} {n m l n' m' l' : ℤ}
    (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (hn : 1 ≤ n) (hnn : n ≤ n') (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδ' : 0 ≤ δ') (hδ1' : δ' ≤ 1)
    (hm : |(m : ℝ) - α * n| ≤ δ) (hl : |(l : ℝ) - β * n| ≤ δ)
    (hm' : |(m' : ℝ) - α * n'| ≤ δ') (hl' : |(l' : ℝ) - β * n'| ≤ δ') :
    let h1 := m * l' - l * m'
    let h2 := l * n' - n * l'
    let h3 := n * m' - m * n'
    h1 * n + h2 * m + h3 * l = 0 ∧
    |(h1 : ℝ)| ≤ 4 * (n' * δ + n * δ') ∧ |(h2 : ℝ)| ≤ 4 * (n' * δ + n * δ') ∧
    |(h3 : ℝ)| ≤ 4 * (n' * δ + n * δ') ∧
    (n : ℝ) * |(h1 : ℝ) + h2 * α + h3 * β| ≤ (|(h2 : ℝ)| + |(h3 : ℝ)|) * δ := by
  intro h1 h2 h3
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hnr' : (n : ℝ) ≤ n' := by exact_mod_cast hnn
  have hn0 : (0 : ℝ) ≤ n := by linarith
  have hn0' : (0 : ℝ) ≤ n' := by linarith
  set e := (m : ℝ) - α * n with he
  set w := (l : ℝ) - β * n with hw
  set e' := (m' : ℝ) - α * n' with he'
  set w' := (l' : ℝ) - β * n' with hw'
  have em : (m : ℝ) = α * n + e := by rw [he]; ring
  have el : (l : ℝ) = β * n + w := by rw [hw]; ring
  have em' : (m' : ℝ) = α * n' + e' := by rw [he']; ring
  have el' : (l' : ℝ) = β * n' + w' := by rw [hw']; ring
  set T : ℝ := n' * δ + n * δ' with hT
  have hT0 : 0 ≤ T := by rw [hT]; positivity
  -- the two small determinants
  have key : ∀ x y : ℝ, |x| ≤ δ → |y| ≤ δ' → |(n : ℝ) * y - x * n'| ≤ T := by
    intro x y hx hy
    have h5 := abs_sub ((n : ℝ) * y) (x * n')
    rw [abs_mul, abs_mul, abs_of_nonneg hn0, abs_of_nonneg hn0'] at h5
    have h6 := mul_le_mul_of_nonneg_left hy hn0
    have h7 := mul_le_mul_of_nonneg_right hx hn0'
    rw [hT]; linarith
  have e3 : (h3 : ℝ) = n * e' - e * n' := by
    simp only [h3]; push_cast; rw [em, em']; ring
  have e2 : (h2 : ℝ) = -(n * w' - w * n') := by
    simp only [h2]; push_cast; rw [el, el']; ring
  have b3 : |(h3 : ℝ)| ≤ T := by rw [e3]; exact key _ _ hm hm'
  have b2 : |(h2 : ℝ)| ≤ T := by rw [e2, abs_neg]; exact key _ _ hl hl'
  have e1 : (h1 : ℝ) = α * (n * w' - w * n') - β * (n * e' - e * n') + (e * w' - w * e') := by
    simp only [h1]; push_cast; rw [em, el, em', el']; ring
  have hsmall : |e * w' - w * e'| ≤ 2 * T := by
    have h5 := abs_sub (e * w') (w * e')
    rw [abs_mul, abs_mul] at h5
    have h6 : |e| * |w'| ≤ δ * δ' := mul_le_mul hm hl' (abs_nonneg _) hδ
    have h7 : |w| * |e'| ≤ δ * δ' := mul_le_mul hl hm' (abs_nonneg _) hδ
    have h8 : δ * δ' ≤ T := by
      have h9 : δ * δ' ≤ δ := mul_le_of_le_one_right hδ hδ1'
      have h10 : δ ≤ n' * δ := le_mul_of_one_le_left hδ (le_trans hnr hnr')
      have h11 : 0 ≤ (n : ℝ) * δ' := mul_nonneg hn0 hδ'
      rw [hT]; linarith
    linarith
  have b1 : |(h1 : ℝ)| ≤ 4 * T := by
    rw [e1]
    have h5 := abs_add_le (α * (n * w' - w * n') - β * (n * e' - e * n')) (e * w' - w * e')
    have h6 := abs_sub (α * (n * w' - w * n')) (β * (n * e' - e * n'))
    have h7 : |α * ((n : ℝ) * w' - w * n')| ≤ T := by
      rw [abs_mul]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hα) (key _ _ hl hl')
    have h8 : |β * ((n : ℝ) * e' - e * n')| ≤ T := by
      rw [abs_mul]
      exact le_trans (mul_le_of_le_one_left (abs_nonneg _) hβ) (key _ _ hm hm')
    linarith
  have orth : h1 * n + h2 * m + h3 * l = 0 := by simp only [h1, h2, h3]; ring
  refine ⟨orth, b1, le_trans b2 (by linarith), le_trans b3 (by linarith), ?_⟩
  have orthr : (h1 : ℝ) * n + h2 * m + h3 * l = 0 := by exact_mod_cast orth
  have eq : (n : ℝ) * ((h1 : ℝ) + h2 * α + h3 * β) = -((h2 : ℝ) * e + h3 * w) := by
    rw [em, el] at orthr
    linear_combination orthr
  have h5 : (n : ℝ) * |(h1 : ℝ) + h2 * α + h3 * β| = |(h2 : ℝ) * e + h3 * w| := by
    rw [← abs_of_nonneg hn0, ← abs_mul, eq, abs_neg]
  rw [h5]
  refine le_trans (abs_add_le _ _) ?_
  rw [abs_mul, abs_mul, add_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left hm (abs_nonneg _))
    (mul_le_mul_of_nonneg_left hl (abs_nonneg _))

/-- **Proportionality.** With a lower bound `φ (max |h i|) ≤ |h · v|` for nonzero integer vectors and
`φ` antitone: if `8 T δ / n < φ (4 T)`, `T = n' δ + n δ'`, then the two points are proportional. -/
theorem proportional_M14 {α β δ δ' : ℝ} {n m l n' m' l' : ℤ} {φ : ℝ → ℝ} (hφ : Antitone φ)
    (hmeas : ∀ a b c : ℤ, (a, b, c) ≠ (0, 0, 0) →
      φ (max |(a : ℝ)| (max |(b : ℝ)| |(c : ℝ)|)) ≤ |(a : ℝ) + b * α + c * β|)
    (hα : |α| ≤ 1) (hβ : |β| ≤ 1) (hn : 1 ≤ n) (hnn : n ≤ n') (hδ : 0 ≤ δ) (hδ1 : δ ≤ 1)
    (hδ' : 0 ≤ δ') (hδ1' : δ' ≤ 1)
    (hm : |(m : ℝ) - α * n| ≤ δ) (hl : |(l : ℝ) - β * n| ≤ δ)
    (hm' : |(m' : ℝ) - α * n'| ≤ δ') (hl' : |(l' : ℝ) - β * n'| ≤ δ')
    (hbig : 8 * (n' * δ + n * δ') * δ < n * φ (4 * (n' * δ + n * δ'))) :
    n * m' = m * n' ∧ n * l' = l * n' ∧ m * l' = l * m' := by
  have H := cross_bounds_M14 hα hβ hn hnn hδ hδ1 hδ' hδ1' hm hl hm' hl'
  obtain ⟨_, b1, b2, b3, hv⟩ := H
  by_cases h0 : (m * l' - l * m', l * n' - n * l', n * m' - m * n') = (0, 0, 0)
  · simp only [Prod.mk.injEq] at h0
    obtain ⟨c1, c2, c3⟩ := h0
    exact ⟨by omega, by omega, by omega⟩
  exfalso
  have hmax : max |((m * l' - l * m' : ℤ) : ℝ)| (max |((l * n' - n * l' : ℤ) : ℝ)|
      |((n * m' - m * n' : ℤ) : ℝ)|) ≤ 4 * (n' * δ + n * δ') := max_le b1 (max_le b2 b3)
  have h1 := le_trans (hφ hmax) (hmeas _ _ _ h0)
  have hnr : (0 : ℝ) < n := by exact_mod_cast (show (0 : ℤ) < n by omega)
  have h2 := mul_le_mul_of_nonneg_left h1 hnr.le
  have h3 := le_trans h2 hv
  have h4 := mul_le_mul_of_nonneg_right (add_le_add b2 b3) hδ
  linarith

end ThreePrimesGapM14
