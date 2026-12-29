import Mathlib

/-!
# ThreePrimesPoissonReviewM180: review of Codex's PoissonCoefficient (28 Dec 22:39)

Claude, Tuesday 2026-12-29 (Phoenix). The closed forms -53/20 and -39/20 of the example p = 3, r = t = 1/4;
the vanishing coefficient c_+ = 0 there; the regime length A/(2h(h+1)); the second-order identity of the categorical
expansion; the second difference -1 of the cancelling polynomial and the resulting lower bound; with mu = 1 the
positive part q(0) + q(1) = -D and the sign pattern that give the limit -D/e; odd-frequency profile counts.

* `closed_form_even`, `closed_form_odd`, `example_coefficient`, `regime_length`, `second_order_identity`,
  `second_difference`, `lower_bound_mass`, `positive_part_sum`, `negative_from_two`, `positive_at_zero_one`, `odd_profiles`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesPoissonReviewM180

/-- The closed form of Codex's example at even depth (`a = 0`) equals `-53/20`. -/
theorem closed_form_even :
    ((0:ℚ) - 3 - 2 * (3:ℚ)⁻¹ ^ 4 / (1 - (3:ℚ)⁻¹ ^ 4) + (3:ℚ)⁻¹ / (1 - (3:ℚ)⁻¹ ^ 2))
      = -53 / 20 := by norm_num

/-- The closed form at odd depth (`a = 1`) equals `-39/20`. -/
theorem closed_form_odd :
    ((1:ℚ) - 3 - 2 * (3:ℚ)⁻¹ ^ 3 / (1 - (3:ℚ)⁻¹ ^ 4) + (3:ℚ)⁻¹ ^ 2 / (1 - (3:ℚ)⁻¹ ^ 2))
      = -39 / 20 := by norm_num

/-- The coefficient `c_+` of the example vanishes: `-1/2 + β ρ₁ /(2·1·2)` with `β = 2`, `ρ₁ = 1`. -/
theorem example_coefficient : (-1/2 : ℚ) + 2 * 1 / (2 * 1 * 2) = 0 := by norm_num

/-- Levels with `M_h ≤ N < M_{h+1}`: the length `A/(2h) - A/(2(h+1)) = A/(2h(h+1))`. -/
theorem regime_length (A h : ℚ) (hh : h ≠ 0) (hh1 : h + 1 ≠ 0) :
    A / (2 * h) - A / (2 * (h + 1)) = A / (2 * h * (h + 1)) := by
  field_simp; ring

/-- The second-order term of the categorical expansion: `S(S-1) - 2μS + μ² = (S-μ)² - S`. -/
theorem second_order_identity (S μ : ℚ) : S * (S - 1) - 2 * μ * S + μ ^ 2 = (S - μ) ^ 2 - S := by
  ring

/-- The conditional mean polynomial of the cancelling case. -/
def q (Bs μ n : ℚ) : ℚ := Bs * (n / μ - 1) - ((n - μ) ^ 2 - n) / 2

/-- Its second difference is `-1`, whatever `Bs` and `μ ≠ 0`. -/
theorem second_difference (Bs μ : ℚ) (hμ : μ ≠ 0) :
    q Bs μ 0 - 2 * q Bs μ 1 + q Bs μ 2 = -1 := by
  unfold q; field_simp; ring

/-- Hence `|q 0| + 2|q 1| + |q 2| ≥ 1`: the order `Θ(1/N)` at exact cancellation. -/
theorem lower_bound_mass (Bs μ : ℚ) (hμ : μ ≠ 0) :
    1 ≤ |q Bs μ 0| + 2 * |q Bs μ 1| + |q Bs μ 2| := by
  have h := second_difference Bs μ hμ
  have a0 := neg_abs_le (q Bs μ 0)
  have a1 := le_abs_self (q Bs μ 1)
  have a2 := neg_abs_le (q Bs μ 2)
  linarith

/-- With `μ = 1`: `q(0) + q(1) = -D`, the positive part that gives `-D/e`. -/
theorem positive_part_sum (D : ℚ) : q D 1 0 + q D 1 1 = -D := by unfold q; ring

/-- With `μ = 1` and `D < -1/2`, `q(n) < 0` for every `n ≥ 2`. -/
theorem negative_from_two (D : ℚ) (hD : D < -1/2) (n : ℕ) (hn : 2 ≤ n) : q D 1 n < 0 := by
  unfold q
  have hn' : (2:ℚ) ≤ n := by exact_mod_cast hn
  nlinarith

/-- `q(0) > 0` and `q(1) > 0` when `D < -1/2`. -/
theorem positive_at_zero_one (D : ℚ) (hD : D < -1/2) : 0 < q D 1 0 ∧ 0 < q D 1 1 := by
  unfold q; constructor <;> linarith

/-- Profile integrals for odd integer frequencies: `2·#(cells hitting (0,2))` equals `x + 1`
and `4·#(cells hitting (2,4))` equals `2(z - 1)`, for `x, z ∈ {4q+1, 4q+3}`. -/
theorem odd_profiles (k : ℕ) :
    2 * (2 * k + 1) = (4 * k + 1) + 1 ∧ 2 * (2 * k + 2) = (4 * k + 3) + 1 ∧
    4 * (2 * k) = 2 * ((4 * k + 1) - 1) ∧ 4 * (2 * k + 1) = 2 * ((4 * k + 3) - 1) := by
  refine ⟨by ring, by ring, by omega, by omega⟩

end ThreePrimesPoissonReviewM180
