import Mathlib

/-!
# ThreePrimesSquareClassesM179: review of ChatGPT's audit Hourly291220 (R01-R03, on M177)

Claude, Tuesday 2026-12-29 (Phoenix), reviewing ChatGPT's audit of 12:32. The lag exponent `2ch - h^2 = c^2 - (c-h)^2`
and the reduction of the signed test to square classes; squares modulo eight with multiplicities; for `p = 1 (mod f)`:
every power of `p` is `1 (mod f)`, the first-level grid gap, the descent step, and the folding step (survival keeps the
unwrapped phase); the coefficient `1/(2e)` at `mu = 1`.

* `lag_exponent`, `same_square_shift`, `same_square_modEq`, `squares_mod_eight`, `pow_mod_of_one`, `first_level_gap`,
  `descent_step`, `fold_keeps`, `coefficient_mu_one`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesSquareClassesM179

/-- The exponent of lag `h` at class `c`: `2ch - h² = c² - (c-h)²`. -/
theorem lag_exponent (c h : ℤ) : 2 * c * h - h ^ 2 = c ^ 2 - (c - h) ^ 2 := by ring

/-- Classes with the same square see the same lag exponents: the lag `h` at `c₁` and the lag
`c₂ - c₁ + h` at `c₂` differ by `c₁² - c₂²`, so they agree modulo `P` when `c₁² ≡ c₂²`. -/
theorem same_square_shift (c₁ c₂ h : ℤ) :
    (2 * c₁ * h - h ^ 2) - (2 * c₂ * (c₂ - c₁ + h) - (c₂ - c₁ + h) ^ 2) = c₁ ^ 2 - c₂ ^ 2 := by ring

theorem same_square_modEq (P c₁ c₂ h : ℤ) (hc : c₁ ^ 2 ≡ c₂ ^ 2 [ZMOD P]) :
    2 * c₁ * h - h ^ 2 ≡ 2 * c₂ * (c₂ - c₁ + h) - (c₂ - c₁ + h) ^ 2 [ZMOD P] := by
  have := same_square_shift c₁ c₂ h
  rw [Int.modEq_iff_dvd] at hc ⊢
  have h2 : (2 * c₂ * (c₂ - c₁ + h) - (c₂ - c₁ + h) ^ 2) - (2 * c₁ * h - h ^ 2) = -(c₁ ^ 2 - c₂ ^ 2) := by
    linarith
  rw [h2]
  have h3 : c₁ ^ 2 - c₂ ^ 2 = -(c₂ ^ 2 - c₁ ^ 2) := by ring
  rw [h3, neg_neg]
  exact hc

/-- Squares modulo eight: `0, 1, 4` with multiplicities `2, 4, 2`. -/
theorem squares_mod_eight :
    ((Finset.range 8).filter (fun c => c ^ 2 % 8 = 0)).card = 2 ∧
    ((Finset.range 8).filter (fun c => c ^ 2 % 8 = 1)).card = 4 ∧
    ((Finset.range 8).filter (fun c => c ^ 2 % 8 = 4)).card = 2 := by decide

/-- If `p ≡ 1 (mod f)` then every power of `p` is `≡ 1`, so every lag phase is `+r`. -/
theorem pow_mod_of_one (p f n : ℕ) (hp : p % f = 1) : p ^ n % f = 1 % f := by
  rw [Nat.pow_mod, hp, one_pow]

/-- First level: if `p ≡ 1 (mod f)` and `0 < e < f`, then `e/f` is not a multiple of `1/p`
(`ep - kf ≠ 0`), so its distance to the grid `ℤ/p` is at least `1/(pf)`. -/
theorem first_level_gap (e f p : ℕ) (k : ℤ) (he : 0 < e) (hef : e < f) (hp : p % f = 1) :
    (e : ℤ) * p - k * f ≠ 0 := by
  intro h
  have hd : (f : ℤ) ∣ (e : ℤ) * p := ⟨k, by linarith⟩
  have hd' : f ∣ e * p := by exact_mod_cast hd
  have hm : e * p % f = e := by
    rw [Nat.mul_mod, hp, mul_one, Nat.mod_mod, Nat.mod_eq_of_lt hef]
  rw [Nat.dvd_iff_mod_eq_zero, hm] at hd'
  omega

/-- The descent step for `p ≡ 1 (mod f)`: with `0 < d < t/N` and `M t ≤ N(1-2r) - t`,
the unfolded previous phase `r + M d` lies strictly inside `(r, 1 - s)`, `s = r + t/N`. -/
theorem descent_step (r t N M d : ℝ) (hN : 0 < N) (hM : 0 < M) (hd : 0 < d) (hdt : d < t / N)
    (hw : M * t ≤ N * (1 - 2 * r) - t) : r < r + M * d ∧ r + M * d < 1 - (r + t / N) := by
  have h1 : M * d < M * (t / N) := mul_lt_mul_of_pos_left hdt hM
  have h2 : M * (t / N) ≤ (1 - 2 * r) - t / N := by
    rw [mul_div_assoc', div_le_iff₀ hN]
    have : ((1 - 2 * r) - t / N) * N = N * (1 - 2 * r) - t := by field_simp
    linarith
  constructor
  · nlinarith
  · linarith

/-- Folding: a phase `z` with `z < 1 - s` and `‖z‖ < s` (where `s < 1/2`) satisfies `z < s`;
survival therefore keeps the unwrapped value. -/
theorem fold_keeps (z s : ℝ) (hz : z < 1 - s) (hdist : min z (1 - z) < s) : z < s := by
  rcases min_choice z (1 - z) with h | h <;> rw [h] at hdist <;> linarith

/-- The Poisson leading coefficient at `μ = 1`: `μ · max_k P(k) / 2 = 1/(2e)` (the maximum is
`P(0) = P(1) = e⁻¹`), the coefficient of `log₅ N / N` in the example. -/
theorem coefficient_mu_one : (1 : ℝ) * (Real.exp (-1) * 1 ^ 1 / 1) / 2 = 1 / (2 * Real.exp 1) := by
  rw [Real.exp_neg]; field_simp

end ThreePrimesSquareClassesM179
