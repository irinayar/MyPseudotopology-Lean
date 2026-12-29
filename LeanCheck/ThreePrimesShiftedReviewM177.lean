import Mathlib

/-!
# ThreePrimesShiftedReviewM177: review of Codex's ShiftedRadii report (shifted rational radii, signed residue test)

Claude, Tuesday 2026-12-29 (Phoenix), reviewing Codex's report of 28 December 18:56. The residues behind the examples (powers of five
modulo four; powers of two modulo three; `5·2^n` modulo twelve); `f | p^n ∓ 1` with `n ≥ 1` forces `gcd(p,f) = 1`; the descent step and
the first-level gap of the example `p = 5`, `r = t = 1/4`; the depths of the table; `e^{-1}(e^x-1) ≤ 0.368 x/(1-x)`; the four certified
table entries; the exact void-probability difference `e^{-1}(e^x-1)`.

* `five_pow_mod_four`, `two_pow_mod_three`, `five_two_pow_mod_twelve`, `gcd_one_of_dvd_pow_sub`, `descent_step`, `level_one_gap`,
  `table_depths`, `scalar_bound_ratio`, `table_entries`, `poisson_void_difference`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesShiftedReviewM177

/-- All powers of five are `1` modulo four: at `p = 5`, `r = 1/4` every phase is `+r`,
and the witness offset is `Δ = 1/4`. -/
theorem five_pow_mod_four (n : ℕ) : 5 ^ n % 4 = 1 := by
  rw [Nat.pow_mod]; norm_num

/-- At `p = 2`, `r = 1/3`: even powers preserve (`2^{2n} ≡ 1`), odd powers reflect (`2^{2n+1} ≡ 2`). -/
theorem two_pow_mod_three (n : ℕ) : 2 ^ (2 * n) % 3 = 1 ∧ 2 ^ (2 * n + 1) % 3 = 2 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add]; omega
    · rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, pow_add]; omega

/-- At `p = 2`, `r = 5/12` the cycle of `5·2^n mod 12` from `n = 2` on is `8, 4`. -/
theorem five_two_pow_mod_twelve (n : ℕ) :
    5 * 2 ^ (2 * n + 2) % 12 = 8 ∧ 5 * 2 ^ (2 * n + 3) % 12 = 4 := by
  induction n with
  | zero => norm_num
  | succ k ih =>
    obtain ⟨h1, h2⟩ := ih
    constructor
    · rw [show 2 * (k + 1) + 2 = 2 * k + 2 + 2 by ring, pow_add]; omega
    · rw [show 2 * (k + 1) + 3 = 2 * k + 3 + 2 by ring, pow_add]; omega

/-- If `f ∣ p^n ∓ 1` with `n ≥ 1` then `gcd(p,f) = 1`: with `gcd(p,f) > 1` no phase in the cycle
equals `±r`, and the two signs give the same test. -/
theorem gcd_one_of_dvd_pow_sub (p f ε : ℤ) (n : ℕ) (hn : 0 < n) (hε : ε = 1 ∨ ε = -1)
    (h : f ∣ p ^ n - ε) : Int.gcd p f = 1 := by
  have hgp : ((Int.gcd p f : ℕ) : ℤ) ∣ p := Int.gcd_dvd_left p f
  have hgf : ((Int.gcd p f : ℕ) : ℤ) ∣ f := Int.gcd_dvd_right p f
  have hpn : ((Int.gcd p f : ℕ) : ℤ) ∣ p ^ n := dvd_pow hgp (Nat.pos_iff_ne_zero.mp hn)
  have hd : ((Int.gcd p f : ℕ) : ℤ) ∣ p ^ n - (p ^ n - ε) := dvd_sub hpn (dvd_trans hgf h)
  have hε' : ((Int.gcd p f : ℕ) : ℤ) ∣ 1 := by
    rw [show p ^ n - (p ^ n - ε) = ε by ring] at hd
    rcases hε with rfl | rfl
    · exact hd
    · exact (dvd_neg).mp hd
  have : ((Int.gcd p f : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) := by exact_mod_cast hε'
  exact Nat.dvd_one.mp (Int.natCast_dvd_natCast.mp this)

/-- The descent step of the example `p = 5`, `r = t = 1/4`: an outward level `D_j = 1/4 + d`,
`0 < d < t/N`, with `T_j ≤ 2N-1`, has `1/4 < 1/4 + T_j d < 1 - s`, so `D_{j-1} = 1/4 + T_j d` is
outward again. -/
theorem descent_step (N T d : ℝ) (hN : 1 ≤ N) (hT0 : 0 < T) (hT : T ≤ 2 * N - 1) (hd0 : 0 < d)
    (hd : d < (1 / 4) / N) :
    1 / 4 < 1 / 4 + T * d ∧ 1 / 4 + T * d < 1 - (1 / 4 + (1 / 4) / N) := by
  have hNpos : 0 < N := by linarith
  have a : T * d < T * ((1 / 4) / N) := mul_lt_mul_of_pos_left hd hT0
  have b : T * ((1 / 4) / N) ≤ (2 * N - 1) * ((1 / 4) / N) :=
    mul_le_mul_of_nonneg_right hT (by positivity)
  have c : (2 * N - 1) * ((1 / 4) / N) = 1 / 2 - (1 / 4) / N := by field_simp; ring
  have e : 0 < T * d := mul_pos hT0 hd0
  constructor <;> linarith

/-- The first level cannot be outward: the grid distance above `1/4` at `Q_1 = 5` is `2/5 ≥ s`. -/
theorem level_one_gap (N : ℝ) (hN : 2 ≤ N) : 1 / 4 + (1 / 4) / N ≤ 2 / 5 := by
  have hNpos : 0 < N := by linarith
  have : (1 / 4) / N ≤ 3 / 20 := by rw [div_le_iff₀ hNpos]; linarith
  linarith

/-- The depths `m` of the table: the largest `m` with `5^(2m-1) ≤ 2N - 1`. -/
theorem table_depths :
    (5 ^ 3 ≤ 2 * 10 ^ 3 - 1 ∧ 2 * 10 ^ 3 - 1 < 5 ^ 5) ∧ (5 ^ 5 ≤ 2 * 10 ^ 4 - 1 ∧ 2 * 10 ^ 4 - 1 < 5 ^ 7) ∧
    (5 ^ 9 ≤ 2 * 10 ^ 6 - 1 ∧ 2 * 10 ^ 6 - 1 < 5 ^ 11) ∧
    (5 ^ 13 ≤ 2 * 10 ^ 9 - 1 ∧ 2 * 10 ^ 9 - 1 < 5 ^ 15) := by
  norm_num

/-- `e^{-1}(e^x - 1) ≤ 0.368 · x/(1-x)` for `0 ≤ x < 1`. -/
theorem scalar_bound_ratio (x : ℝ) (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Real.exp (-1) * (Real.exp x - 1) ≤ 0.368 * (x / (1 - x)) := by
  have hpos : 0 < 1 - x := by linarith
  have h1 : (1 - x) * Real.exp x ≤ 1 := by
    have := Real.add_one_le_exp (-x)
    have h2 : Real.exp x * Real.exp (-x) = 1 := by rw [← Real.exp_add]; simp
    have h3 : 0 < Real.exp x := Real.exp_pos x
    nlinarith
  have hex : Real.exp x - 1 ≤ x / (1 - x) := by
    rw [le_div_iff₀ hpos]; nlinarith
  have hge : 0 ≤ Real.exp x - 1 := by linarith [Real.one_le_exp hx0]
  have he : Real.exp (-1) < 0.368 := lt_trans Real.exp_neg_one_lt_d9 (by norm_num)
  have he0 : 0 < Real.exp (-1) := Real.exp_pos _
  calc Real.exp (-1) * (Real.exp x - 1) ≤ 0.368 * (Real.exp x - 1) :=
        mul_le_mul_of_nonneg_right he.le hge
    _ ≤ 0.368 * (x / (1 - x)) := by nlinarith

/-- The four certified entries `0.368 x/(1-x) + 6 G_m + (N-m)/(N+1)^2`, `x = (m+1)/(N+1)`,
`G_m = 5^{-2m-1}/(1-1/25)`, against Codex's upward-rounded values (units `10⁻¹²`). -/
theorem table_entries :
    (368/1000 : ℚ) * ((3/1001) / (1 - 3/1001)) + 6 * ((1 / 5 ^ 5) / (1 - 1/25)) + 998 / 1001 ^ 2
      ≤ 4102219415 / 10 ^ 12 ∧
    (368/1000 : ℚ) * ((4/10001) / (1 - 4/10001)) + 6 * ((1 / 5 ^ 7) / (1 - 1/25)) + 9997 / 10001 ^ 2
      ≤ 327194183 / 10 ^ 12 ∧
    (368/1000 : ℚ) * ((6/1000001) / (1 - 6/1000001)) + 6 * ((1 / 5 ^ 11) / (1 - 1/25))
      + 999995 / 1000001 ^ 2 ≤ 3336005 / 10 ^ 12 ∧
    (368/1000 : ℚ) * ((8/1000000001) / (1 - 8/1000000001)) + 6 * ((1 / 5 ^ 15) / (1 - 1/25))
      + 999999993 / 1000000001 ^ 2 ≤ 4149 / 10 ^ 12 := by
  norm_num

/-- The void probabilities of `Pois(1-x)` and `Pois(1)` differ by `e^{-1}(e^x-1)`, the whole
scalar distance (the smaller law exceeds the larger only at zero). -/
theorem poisson_void_difference (x : ℝ) :
    Real.exp (-(1 - x)) - Real.exp (-1) = Real.exp (-1) * (Real.exp x - 1) := by
  rw [show -(1 - x) = -1 + x by ring, Real.exp_add]; ring

end ThreePrimesShiftedReviewM177
