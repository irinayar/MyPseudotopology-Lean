import Mathlib

/-!
# ThreePrimesRationalRangesM183: review of Codex's RationalRanges (mixed bins at cancellation)

Claude, Tuesday 2026-12-29 (Phoenix). r = 1/f, t = 4/f^2, p = -1 mod f, one bin [0, r): the
multipliers beta t/r = 2 and beta^2 t/r = f, the averaged lengths, the vanishing logarithmic
coefficient, the constant -1 from the negative exponents, the grid conditions for f = 8, 6, 12,
the constant stop 2/(1 - 1/p) < 3, the recursion step and the termination argument of the exact
certificate, the two Poisson branches, the table values and the interior minimum for f = 12.

* `minus_one_mod`, `multipliers`, `averages`, `cancellation`, `negative_terms`, `grid`,
  `constant_stop`, `recursion_step`, `no_positive_violation`, `branch_values`, `table`,
  `interior_minimum`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesRationalRangesM183

/-- The three cases have `p ≡ -1 (mod f)`. -/
theorem minus_one_mod : 7 % 8 = 8 - 1 ∧ 11 % 6 = 6 - 1 ∧ 11 % 12 = 12 - 1 := by decide

/-- The multipliers `β t / r = 2` and `β² t / r = f` for `r = 1/f`, `t = 4/f²`, `β = f/2`,
and the plateau `H₁ = β t / r = 2`. -/
theorem multipliers (f : ℚ) (hf : f ≠ 0) :
    (f / 2) * (4 / f ^ 2) / (1 / f) = 2 ∧ (f / 2) ^ 2 * (4 / f ^ 2) / (1 / f) = f := by
  constructor <;> field_simp <;> ring

/-- The averaged length at lag one cancels the plateau `H₀ = 1`: `(2/f)(1 + a) · 2 = 1` with
`a = (f-4)/4`; at lag two `(2/f) · f = 2 = H₁`. -/
theorem averages (f : ℚ) (hf : f ≠ 0) :
    (2 / f) * (1 + (f - 4) / 4) * 2 = 1 ∧ (2 / f) * f = 2 := by
  constructor
  · field_simp; ring
  · field_simp

/-- The logarithmic coefficient vanishes: `(H₁ - H₀)/2 + (H₂ - H₁)/4 = 0` for `H = (1, 2, 0)`. -/
theorem cancellation : ((2 : ℚ) - 1) / 2 + (0 - 2) / 4 = 0 := by norm_num

/-- The negative-exponent terms give `(2k - 1) · 1 + k · (-2) = -1`. -/
theorem negative_terms (k : ℤ) : (2 * k - 1) * 1 + k * (-2) = -1 := by ring

/-- The grid conditions: `4f/(f-4)` and `4(f-2)/(f-4)` are integers for `f = 8, 6, 12`. -/
theorem grid :
    (4 * 8 : ℚ) / (8 - 4) = 8 ∧ (4 * (8 - 2) : ℚ) / (8 - 4) = 6 ∧
    (4 * 6 : ℚ) / (6 - 4) = 12 ∧ (4 * (6 - 2) : ℚ) / (6 - 4) = 8 ∧
    (4 * 12 : ℚ) / (12 - 4) = 6 ∧ (4 * (12 - 2) : ℚ) / (12 - 4) = 5 := by norm_num

/-- The constant stop: `|h| ≤ 2` gives `|G| ≤ 2/(1 - 1/p) < 3` for `p ≥ 7`. -/
theorem constant_stop (p : ℚ) (hp : 7 ≤ p) : 2 / (1 - 1 / p) < 3 := by
  have hp0 : 0 < p := by linarith
  have h1 : 0 < 1 - 1 / p := by
    have : 1 / p < 1 := by rw [div_lt_one hp0]; linarith
    linarith
  rw [div_lt_iff₀ h1]
  have : 1 / p ≤ 1 / 7 := one_div_le_one_div_of_le (by norm_num) hp
  linarith

/-- The recursion step: if `G(y) = h(y) + G'(p y)/p` and `σ G' ≤ p (ℓ - σ h)` at `p y`, then
`σ G ≤ ℓ`; conversely a parent violation `V` gives a child violation `p V`. -/
theorem recursion_step (σ h G' ℓ p : ℝ) (hp : 0 < p) :
    σ * (h + G' / p) - ℓ = (σ * G' - p * (ℓ - σ * h)) / p := by
  field_simp; ring

/-- The termination argument: in a finite nonempty family of violations, if every positive
violation is followed by one at least `p` times as large (`p > 1`), all violations are `≤ 0`. -/
theorem no_positive_violation {ι : Type*} (s : Finset ι) (hs : s.Nonempty) (v : ι → ℝ) (p : ℝ)
    (hp : 1 < p) (hstep : ∀ i ∈ s, 0 < v i → ∃ j ∈ s, p * v i ≤ v j) : ∀ i ∈ s, v i ≤ 0 := by
  obtain ⟨m, hm, hmax⟩ := s.exists_max_image v hs
  by_contra hcon
  push Not at hcon
  obtain ⟨i, hi, hpos⟩ := hcon
  have hmpos : 0 < v m := lt_of_lt_of_le hpos (hmax i hi)
  obtain ⟨j, hj, hle⟩ := hstep m hm hmpos
  have : v m < p * v m := by nlinarith
  linarith [hmax j hj]

/-- The two branches of `V(F) = e · lim N TV`: for `F ≤ -1/2` the positive part of
`q(n) = F(n-1) - ((n-1)² - n)/2` sits at `n = 0, 1`; for `-1/2 ≤ F ≤ -1/3` at `n = 1, 2`. -/
noncomputable def q (F n : ℝ) : ℝ := F * (n - 1) - ((n - 1) ^ 2 - n) / 2

theorem branch_values (F : ℝ) :
    q F 0 = -F - 1 / 2 ∧ q F 1 = 1 / 2 ∧ q F 2 = F + 1 / 2 ∧ q F 3 = 2 * F - 1 / 2 ∧
    q F 0 + q F 1 = -F ∧ q F 1 + q F 2 / 2 = 3 / 4 + F / 2 := by
  unfold q; refine ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

/-- The table: `F = -1 - 4/f + R`, and `V` at the extreme values. -/
theorem table :
    -(-1 - 4 / 8 + (-413657 / 308100 : ℚ)) = 875807 / 308100 ∧
    -(-1 - 4 / 6 + (-19529761 / 14610720 : ℚ)) = 14626987 / 4870240 ∧
    -(-1 - 4 / 12 + (-11393469 / 8929180 : ℚ)) = 69897127 / 26787540 ∧
    (-1 - 4 / 8 + 1 : ℚ) = -1 / 2 ∧ (-1 - 4 / 6 + 1 : ℚ) = -2 / 3 ∧
    (-1 - 4 / 12 + 1 : ℚ) = -1 / 3 := by norm_num

/-- For `f = 12` the signed range `[F_min, -1/3]` contains `-1/2`, where `V = 1/2` is below both
endpoint values `V(-1/3) = 7/12` and `V(F_min) = -F_min`. -/
theorem interior_minimum :
    (-69897127 / 26787540 : ℚ) < -1 / 2 ∧ (-1 / 2 : ℚ) < -1 / 3 ∧
    (1 / 2 : ℚ) < 3 / 4 + (-1 / 3) / 2 ∧ (1 / 2 : ℚ) < 69897127 / 26787540 := by norm_num

end ThreePrimesRationalRangesM183
