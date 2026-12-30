import Mathlib

/-!
# ThreePrimesTiedModeM185: review of ChatGPT's audit Hourly291425 R01-R03 (of M179)

Claude, Tuesday 2026-12-29 (Phoenix). The elementary facts behind the three findings: the ratio of
Poisson masses for a downward drift, the second-order expansion from the lower tied mode, the exact
distance at mean one, the expansion of a quadratic-residue indicator, the overlap count of two
translated square sets at the period 7 (all ordered pairs), and the fact that a failing shift 0
makes every index fail.

* `mass_ratio`, `lower_mode_slope`, `second_order`, `other_mode_flat`, `mean_one_distance`,
  `indicator_expansion`, `overlap_seven`, `example_seven`, `zero_bad_all_fail`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesTiedModeM185

open Real

/-- Poisson mass. -/
noncomputable def pm (v : ℝ) (k : ℕ) : ℝ := Real.exp (-v) * v ^ k / (k.factorial : ℝ)

/-- R02: the mass ratio of mean `μ - d` to mean `μ` at `k` is `e^d (1 - d/μ)^k`. -/
theorem mass_ratio (μ d : ℝ) (hμ : 0 < μ) (k : ℕ) :
    pm (μ - d) k = Real.exp d * (1 - d / μ) ^ k * pm μ k := by
  unfold pm
  have h1 : μ - d = μ * (1 - d / μ) := by field_simp
  have h2 : -(μ - d) = d + -μ := by ring
  rw [h2, Real.exp_add, h1, mul_pow]
  ring

/-- R02: `P_μ(k-1) - P_μ(k) = -P_μ(k)/μ` at `k = μ` written as `P_μ(m) - P_μ(m+1)` with
`μ = m + 1`: the derivative of the lower tied mass at the integer mean is `-P_μ(m)/μ`. -/
theorem lower_mode_slope (m : ℕ) :
    pm ((m : ℝ) + 1) m * ((m : ℝ) / ((m : ℝ) + 1)) - pm ((m : ℝ) + 1) m
      = - pm ((m : ℝ) + 1) m / ((m : ℝ) + 1) := by
  have h : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  field_simp
  ring

/-- R02: integrating `P + P'(v - μ)` with `P' = -P/μ` over `[μ - d, μ]` gives
`P (d + d^2/(2μ))`. -/
theorem second_order (P μ d : ℝ) (hμ : μ ≠ 0) :
    P * d - (-P / μ) * d ^ 2 / 2 = P * (d + d ^ 2 / (2 * μ)) := by
  field_simp
  ring

/-- R02: the other tied mode `k = μ` has derivative `P_μ(μ-1) - P_μ(μ) = 0`, so it would lose the
quadratic term. -/
theorem other_mode_flat (m : ℕ) :
    pm ((m : ℝ) + 1) m - pm ((m : ℝ) + 1) (m + 1) = 0 := by
  unfold pm
  rw [Nat.factorial_succ, pow_succ]
  have h : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hf : (0 : ℝ) < (m.factorial : ℝ) := by exact_mod_cast Nat.factorial_pos m
  push_cast
  field_simp
  ring

/-- R02 at mean one: the distance `e^{-(1-d)} - e^{-1}` equals `e^{-1}(e^d - 1)`. -/
theorem mean_one_distance (d : ℝ) :
    Real.exp (-(1 - d)) - Real.exp (-1) = Real.exp (-1) * (Real.exp d - 1) := by
  have : -(1 - d) = -1 + d := by ring
  rw [this, Real.exp_add]
  ring

/-- R03: the indicator of being a square (including 0) is `(1 + χ + [x = 0])/2` when
`χ ∈ {1, -1}` off zero and `χ = 0` at zero. -/
theorem indicator_expansion (c z : ℤ) (h : (z = 1 ∧ c = 1) ∨ (z = 0 ∧ c = 1) ∨ (z = 0 ∧ c = -1)) :
    (if c = 1 then (1 : ℤ) else 0) * 2 = 1 + (if z = 1 then 0 else c) + z := by
  rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide

/-- Squares modulo 7. -/
def sq7 : Finset (ZMod 7) := Finset.univ.image (fun y => y * y)

/-- Quadratic character modulo 7, extended by zero. -/
def chi7 (x : ZMod 7) : ℤ := if x = 0 then 0 else if x ∈ sq7 then 1 else -1

/-- R03 at `P = 7`: for every ordered pair `a ≠ b`,
`4 |(a + R) ∩ (b + R)| = P + 1 + χ(a-b) + χ(b-a)`. -/
theorem overlap_seven : ∀ a b : ZMod 7, a ≠ b →
    4 * (((sq7.image (a + ·)) ∩ (sq7.image (b + ·))).card : ℤ) = 8 + chi7 (a - b) + chi7 (b - a) := by
  decide

/-- R03 example: `P = 7`, `a = 0`, `b = 1`: intersection 2, union 6, and no index passes. -/
theorem example_seven :
    ((sq7.image ((0 : ZMod 7) + ·)) ∩ (sq7.image ((1 : ZMod 7) + ·))).card = 2 ∧
    ((sq7.image ((0 : ZMod 7) + ·)) ∪ (sq7.image ((1 : ZMod 7) + ·))).card = 6 ∧
    ∀ c : ZMod 7, c * c ∈ (sq7.image ((0 : ZMod 7) + ·)) ∪ (sq7.image ((1 : ZMod 7) + ·)) := by
  decide

/-- R03: if the residue `0` fails, every index `c` fails, since `c^2 ∈ 0 + R`. -/
theorem zero_bad_all_fail {n : ℕ} [NeZero n] (c : ZMod n) :
    c * c ∈ (Finset.univ.image (fun y : ZMod n => y * y)).image ((0 : ZMod n) + ·) := by
  refine Finset.mem_image.mpr ⟨c * c, Finset.mem_image.mpr ⟨c, Finset.mem_univ _, rfl⟩, ?_⟩
  simp

end ThreePrimesTiedModeM185
