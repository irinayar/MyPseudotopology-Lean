import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# ThreePrimesLatticeM80: the lattice step of the complete list of pairs of levels (Lemma 5.6)

Claude, Saturday 2026-12-12 (Phoenix).  The reduction step of Lemma 5.6 of the working article.

Let `θ` be real, and let `(p0, q0)`, `(p1, q1)` be two consecutive convergent vectors of `θ`: the
determinant `p0 q1 - p1 q0` is `±1`, `q0, q1 > 0`, and `|q0 θ - p0| q1 < 1` (the usual bound for the error of
a convergent).  Let `(a, b)` be an integer pair with `q0 ≤ b < q1`, `δ = b θ - a > 0` and `b δ ≤ 5/2`.

* `lattice_y`: `(a, b) = x (p0, q0) + y (p1, q1)` with integers `x, y` and `|y| ≤ 3`.

The numerical hypotheses of Lemma 5.6 (`b δ < 2.07` for the pairs of levels `q'/q ≤ 19`, `b ≥ 5`) come from
inequalities for the logarithms of `2, 3, 5` and are not formalised; the computer enumeration is not
formalised.  No `sorry`, no new axiom.
-/

namespace ThreePrimesLatticeM80

theorem lattice_y (θ : ℝ) (p0 q0 p1 q1 a b ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hdet : p0 * q1 - p1 * q0 = ε) (hq0 : 0 < q0) (hq1 : 0 < q1)
    (hδ0 : |(q0 : ℝ) * θ - p0| * q1 < 1)
    (hb0 : q0 ≤ b) (hb1 : b < q1)
    (hδ : 0 < (b : ℝ) * θ - a) (hbd : (b : ℝ) * ((b : ℝ) * θ - a) ≤ 5 / 2) :
    ∃ x y : ℤ, a = x * p0 + y * p1 ∧ b = x * q0 + y * q1 ∧ |y| ≤ 3 := by
  have h2 : ε * ε = 1 := by
    rcases hε with h | h <;> simp [h]
  refine ⟨ε * (a * q1 - b * p1), ε * (b * p0 - a * q0), ?_, ?_, ?_⟩
  · linear_combination (-(ε * a)) * hdet + (-a) * h2
  · linear_combination (-(ε * b)) * hdet + (-b) * h2
  · have habs : |ε * (b * p0 - a * q0)| = |b * p0 - a * q0| := by
      rcases hε with h | h
      · simp [h]
      · simp [h, abs_sub_comm]
    rw [habs]
    -- the real estimate
    have hq0r : (0 : ℝ) < q0 := by exact_mod_cast hq0
    have hq1r : (0 : ℝ) < q1 := by exact_mod_cast hq1
    have hb0r : (q0 : ℝ) ≤ b := by exact_mod_cast hb0
    have hb1r : (b : ℝ) ≤ q1 := by exact_mod_cast hb1.le
    have hbpos : (0 : ℝ) < b := lt_of_lt_of_le hq0r hb0r
    have key : ((b * p0 - a * q0 : ℤ) : ℝ)
        = (q0 : ℝ) * ((b : ℝ) * θ - a) - (b : ℝ) * ((q0 : ℝ) * θ - p0) := by
      push_cast; ring
    have hA : (q0 : ℝ) * ((b : ℝ) * θ - a) ≤ 5 / 2 := by
      have : (q0 : ℝ) * ((b : ℝ) * θ - a) ≤ (b : ℝ) * ((b : ℝ) * θ - a) :=
        mul_le_mul_of_nonneg_right hb0r hδ.le
      linarith
    have hB : (b : ℝ) * |(q0 : ℝ) * θ - p0| < 1 := by
      have h0 : 0 ≤ |(q0 : ℝ) * θ - p0| := abs_nonneg _
      have : (b : ℝ) * |(q0 : ℝ) * θ - p0| ≤ (q1 : ℝ) * |(q0 : ℝ) * θ - p0| :=
        mul_le_mul_of_nonneg_right hb1r h0
      nlinarith
    have hlt : |((b * p0 - a * q0 : ℤ) : ℝ)| < 7 / 2 := by
      rw [key]
      have h1 : (q0 : ℝ) * ((b : ℝ) * θ - a) ≥ 0 := by positivity
      have h3 : |(b : ℝ) * ((q0 : ℝ) * θ - p0)| = (b : ℝ) * |(q0 : ℝ) * θ - p0| := by
        rw [abs_mul, abs_of_pos hbpos]
      have h4 : |(q0 : ℝ) * ((b : ℝ) * θ - a) - (b : ℝ) * ((q0 : ℝ) * θ - p0)|
          ≤ |(q0 : ℝ) * ((b : ℝ) * θ - a)| + |(b : ℝ) * ((q0 : ℝ) * θ - p0)| := abs_sub _ _
      rw [abs_of_nonneg h1] at h4
      linarith
    have hlt' : ((|b * p0 - a * q0| : ℤ) : ℝ) < 7 / 2 := by
      have h5 := hlt
      push_cast at h5 ⊢
      exact h5
    by_contra hc
    have : (4 : ℤ) ≤ |b * p0 - a * q0| := by omega
    have : (4 : ℝ) ≤ ((|b * p0 - a * q0| : ℤ) : ℝ) := by exact_mod_cast this
    linarith

end ThreePrimesLatticeM80
