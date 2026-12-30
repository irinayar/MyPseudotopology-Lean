import Mathlib

/-!
# ThreePrimesResidueClassificationM189: which refinements keep the two-cut minimum

Claude, Tuesday 2026-12-29 (Phoenix). Proof of ChatGPT's Manual292155 findings 9 and 10:
the four terms shared by every cut set containing `{1,2}`, the constant terminal singleton
for a last cut divisible by four, the residue test at the minimizing phase, the monotonicity
of bin values in the bin length, and the resulting lower bound `37361/24666 + c`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesResidueClassificationM189

/-- `Q(n) = ((n-1)^2 - n)/2` at `n = 0,1,2,3,4`. -/
theorem q_values :
    (((0 : ℚ) - 1) ^ 2 - 0) / 2 = 1 / 2 ∧ (((1 : ℚ) - 1) ^ 2 - 1) / 2 = -1 / 2 ∧
    (((2 : ℚ) - 1) ^ 2 - 2) / 2 = -1 / 2 ∧ (((3 : ℚ) - 1) ^ 2 - 3) / 2 = 1 / 2 ∧
    (((4 : ℚ) - 1) ^ 2 - 4) / 2 = 5 / 2 := by norm_num

/-- The zero term and the outer singleton (taken linearly) give `3/2 + w1 + w2/3`. -/
theorem zero_and_outer (w0 w1 w2 w3 : ℝ) (h : w0 + w1 + w2 + w3 = 1) :
    let F0 := -2 + w0 - w1
    let F1 := -2 - w0 + w3
    (-F0 - 1 / 2) + 2 / 3 * ((F0 - F1 / 3) / (2 / 3) - F0 + 1 / 2) = 3 / 2 + w1 + w2 / 3 := by
  intro F0 F1
  simp only [F0, F1]
  have : w0 = 1 - w1 - w2 - w3 := by linarith
  subst this; ring

/-- The outer pair has polynomial `P = 3/2 - 5 w1 - 3 w2 - 4 w3`. -/
theorem outer_pair (w0 w1 w2 w3 : ℝ) (h : w0 + w1 + w2 + w3 = 1) :
    let F0 := -2 + w0 - w1
    let F1 := -2 - w0 + w3
    2 * ((F0 - F1 / 3) / (2 / 3)) - F0 + 1 / 2 = 3 / 2 - 5 * w1 - 3 * w2 - 4 * w3 := by
  intro F0 F1
  simp only [F0, F1]
  have : w0 = 1 - w1 - w2 - w3 := by linarith
  subst this; ring

/-- The middle singleton has polynomial `R = -2 + 7/2 w1 + 2 w2 + 9/2 w3`. -/
theorem middle_single (w0 w1 w2 w3 : ℝ) (h : w0 + w1 + w2 + w3 = 1) :
    let F0 := -2 + w0 - w1
    let F1 := -2 - w0 + w3
    let F2 := -2 + w2 - w3
    (F1 / 3 - F2 / 9) / (2 / 9) - F0 + 1 / 2 = -2 + 7 / 2 * w1 + 2 * w2 + 9 / 2 * w3 := by
  intro F0 F1 F2
  simp only [F0, F1, F2]
  have : w0 = 1 - w1 - w2 - w3 := by linarith
  subst this; ring

/-- The pattern `s` has period four, so `F_d = F_0` when `4 ∣ d`. -/
theorem period_four (j d : ℕ) (hd : d % 4 = 0) : (j + d) % 4 = j % 4 := by omega

/-- The terminal singleton for a last cut `d ≡ 0 (mod 4)`: polynomial `F_d - F_0 - Q(1) = 1/2`,
for every phase. -/
theorem terminal_poly (F : ℝ) : F - F - (-1 / 2) = 1 / 2 := by ring

/-- The band values `(3 F_m - F_{m+1})/2` at `x0`, in units `1/4111`. -/
theorem bands_x0 :
    (3 * (-6035 : ℚ) - (-8666)) / 2 = -9439 / 2 ∧ (3 * (-8666 : ℚ) - (-9784)) / 2 = -8107 ∧
    (3 * (-9784 : ℚ) - (-8403)) / 2 = -20949 / 2 ∧
    (3 * (-8403 : ℚ) - (-6035)) / 2 = -9587 := by
  norm_num

/-- The singleton threshold `F - 1/2 = -16181/2` (units `1/4111`) and the bins of length one to
four starting at residues `1,2,3`: all are below it. -/
theorem residue_test :
    (-6035 : ℚ) - 4111 / 2 = -16181 / 2 ∧
    (-8107 : ℚ) < -16181 / 2 ∧ (-69591 / 8 : ℚ) < -16181 / 2 ∧
    (-227947 / 26 : ℚ) < -16181 / 2 ∧ (-8666 : ℚ) < -16181 / 2 ∧
    (-20949 / 2 : ℚ) < -16181 / 2 ∧ (-82021 / 8 : ℚ) < -16181 / 2 ∧
    (-9827 : ℚ) < -16181 / 2 ∧ (-9784 : ℚ) < -16181 / 2 ∧
    (-9587 : ℚ) < -16181 / 2 ∧ (-66961 / 8 : ℚ) < -16181 / 2 ∧
    (-217097 / 26 : ℚ) < -16181 / 2 ∧ (-8403 : ℚ) < -16181 / 2 := by norm_num

/-- Two of the bin values: residue one, length two, and residue three, length three. -/
theorem bin_value_examples :
    ((-8666 : ℚ) - 1 / 9 * (-8403)) / (1 - 1 / 9) = -69591 / 8 ∧
    ((-8403 : ℚ) - 1 / 27 * (-9784)) / (1 - 1 / 27) = -217097 / 26 := by norm_num

/-- A bin starting at residue `0` has the positive singleton `-9439/2 + 16181/2 > 0`. -/
theorem residue_zero_positive : (0 : ℚ) < -9439 / 2 + 16181 / 2 := by norm_num

/-- Totals two and three are negative at `x0`: every bin value is at most `b0 = -9439/2`. -/
theorem higher_totals :
    2 * (-9439 / 2 : ℚ) + 6035 + 4111 / 2 = -2697 / 2 ∧
    3 * (-9439 / 2 : ℚ) + 6035 - 4111 / 2 = -10179 := by norm_num

/-- Bin values are monotone in the length: `v(s) = (a - s b)/(1 - s)` lies between `a = v(0)`
and `v(t)` for `0 ≤ s ≤ t < 1`. -/
theorem bin_value_between (a b s t : ℝ) (hs : 0 ≤ s) (hst : s ≤ t) (ht : t < 1) :
    min a ((a - t * b) / (1 - t)) ≤ (a - s * b) / (1 - s) ∧
    (a - s * b) / (1 - s) ≤ max a ((a - t * b) / (1 - t)) := by
  have h1s : 0 < 1 - s := by linarith
  have h1t : 0 < 1 - t := by linarith
  have es : (a - s * b) / (1 - s) = a + (a - b) * (s / (1 - s)) := by field_simp; ring
  have et : (a - t * b) / (1 - t) = a + (a - b) * (t / (1 - t)) := by field_simp; ring
  have hp : 0 ≤ s / (1 - s) := div_nonneg hs h1s.le
  have hpq : s / (1 - s) ≤ t / (1 - t) := by
    rw [div_le_div_iff₀ h1s h1t]; nlinarith
  rw [es, et]
  rcases le_total 0 (a - b) with hc | hc
  · constructor
    · exact min_le_left _ _ |>.trans (by nlinarith)
    · exact (by nlinarith : a + (a - b) * (s / (1 - s)) ≤ a + (a - b) * (t / (1 - t))).trans
        (le_max_right _ _)
  · constructor
    · exact min_le_right _ _ |>.trans (by nlinarith)
    · exact (by nlinarith : a + (a - b) * (s / (1 - s)) ≤ a).trans (le_max_left _ _)

/-- The lower bound: the shared terms give `3/2 + G`, the terminal singleton adds `c`,
and `G ≥ 181/12333` gives `37361/24666 + c`. -/
theorem lower_from_terms (z y P R c W w1 w2 : ℝ)
    (hW : z + 2 / 3 * max y 0 + 2 / 9 * max P 0 + 2 / 9 * max R 0 + c ≤ W)
    (hz : z + 2 / 3 * y = 3 / 2 + w1 + w2 / 3)
    (hG : 181 / 12333 ≤ w1 + w2 / 3 + 2 / 9 * (max P 0 + max R 0)) :
    37361 / 24666 + c ≤ W := by
  have := le_max_left y 0
  linarith

/-- The two scanned minima with an intermediate multiple of four exceed the new lower bounds. -/
theorem scans_above :
    37361 / 24666 + 1 / 162 < (15214250 / 10000000 : ℚ) ∧
    37361 / 24666 + 1 / 13122 < (15147593 / 10000000 : ℚ) := by norm_num

end ThreePrimesResidueClassificationM189
