import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# TwoPrimes: the room at the left end of a stretch

Corollary on windows in TwoPrimesVI.  At a height `Y` in a stretch with left end `a` the powers and the
targets are those of `a`, so the least value `m` of the largest error is the same at `a` and at `Y`.
If `m ≤ C e^{-(R-1) Y}` (there is a solution at `Y`), then the room at `a`, which is
`C - e^{(R-1) a} m`, is at least `C (1 - e^{-(R-1)(Y-a)})`; this is positive and not small when
`Y - a` is not small.  No hypothesis is used.
-/

namespace TwoPrimesFlag

theorem room_left_end (R C a Y m : ℝ)
    (hm : m ≤ C * Real.exp (-(R - 1) * Y)) :
    C * (1 - Real.exp (-(R - 1) * (Y - a))) ≤ C - Real.exp ((R - 1) * a) * m := by
  have h1 : Real.exp ((R - 1) * a) * m ≤ Real.exp ((R - 1) * a) * (C * Real.exp (-(R - 1) * Y)) :=
    mul_le_mul_of_nonneg_left hm (Real.exp_pos _).le
  have h2 : Real.exp ((R - 1) * a) * (C * Real.exp (-(R - 1) * Y)) =
      C * Real.exp (-(R - 1) * (Y - a)) := by
    rw [show -(R - 1) * (Y - a) = (R - 1) * a + (-(R - 1) * Y) by ring, Real.exp_add]
    ring
  have h3 : C * (1 - Real.exp (-(R - 1) * (Y - a))) = C - C * Real.exp (-(R - 1) * (Y - a)) := by
    ring
  linarith

/-- The room at the left end is at least a fixed positive number when `Y - a ≥ η > 0`. -/
theorem room_left_end_pos (R C a Y m η : ℝ) (hR : 1 < R) (hC : 0 < C) (hη : 0 < η)
    (hηa : a + η ≤ Y) (hm : m ≤ C * Real.exp (-(R - 1) * Y)) :
    C * (1 - Real.exp (-(R - 1) * η)) ≤ C - Real.exp ((R - 1) * a) * m ∧
      0 < C * (1 - Real.exp (-(R - 1) * η)) := by
  have hR' : 0 < R - 1 := by linarith
  have h1 := room_left_end R C a Y m hm
  have h2 : Real.exp (-(R - 1) * (Y - a)) ≤ Real.exp (-(R - 1) * η) := by
    apply Real.exp_le_exp.mpr
    nlinarith
  have h3 : Real.exp (-(R - 1) * η) < 1 := by
    have := Real.exp_lt_exp.mpr (show -(R - 1) * η < 0 by nlinarith)
    simpa using this
  constructor
  · have : C * (1 - Real.exp (-(R - 1) * η)) ≤ C * (1 - Real.exp (-(R - 1) * (Y - a))) := by
      apply mul_le_mul_of_nonneg_left _ hC.le
      linarith
    linarith
  · apply mul_pos hC
    linarith

end TwoPrimesFlag
