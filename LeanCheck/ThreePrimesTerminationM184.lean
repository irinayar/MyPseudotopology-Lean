import Mathlib

/-!
# ThreePrimesTerminationM184: review of Codex's Termination (finite rational phase certificates)

Claude, Tuesday 2026-12-29 (Phoenix). The facts behind termination and rationality: Dickson's
lemma for integer pairs bounded below, integrality of the endpoint recursion, the slope update,
the gap scaling, the zero gap at the fixed point of a repeated digit word, the digit bound for
large slopes, the eventual sign of the slopes, the Poisson cut-off, and the data and values of
the automatic search for p = 5, f = 6.

* `dickson_pair`, `endpoint_integral`, `slope_update`, `gap_scaling`, `repeated_word_gap`,
  `word_fixed_point`, `large_slope_left`, `large_slope_right`, `eventual_sign`,
  `poisson_cutoff`, `search_data`, `search_values`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesTerminationM184

/-- Dickson's lemma for pairs of integers bounded below: every sequence has an earlier term that
is componentwise no larger than a later one. This closes every infinite branch of the tree. -/
theorem dickson_pair (c : ℤ) (g : ℕ → ℤ × ℤ) (h1 : ∀ n, c ≤ (g n).1) (h2 : ∀ n, c ≤ (g n).2) :
    ∃ i j, i < j ∧ g i ≤ g j := by
  obtain ⟨i, j, hij, hle⟩ := (wellQuasiOrdered_le (α := ℕ × ℕ))
    (fun n => (((g n).1 - c).toNat, ((g n).2 - c).toNat))
  refine ⟨i, j, hij, ?_⟩
  obtain ⟨ha, hb⟩ := hle
  simp only at ha hb
  have a1 := Int.toNat_of_nonneg (sub_nonneg.mpr (h1 i))
  have a2 := Int.toNat_of_nonneg (sub_nonneg.mpr (h1 j))
  have b1 := Int.toNat_of_nonneg (sub_nonneg.mpr (h2 i))
  have b2 := Int.toNat_of_nonneg (sub_nonneg.mpr (h2 j))
  have ha' : (((g i).1 - c).toNat : ℤ) ≤ (((g j).1 - c).toNat : ℤ) := by exact_mod_cast ha
  have hb' : (((g i).2 - c).toNat : ℤ) ≤ (((g j).2 - c).toNat : ℤ) := by exact_mod_cast hb
  exact ⟨by omega, by omega⟩

/-- The endpoint recursion keeps a common denominator: if `Q l, Q r, Q hl, Q hr` are integers,
so are `Q` times both child endpoints `p(l-hl) + j((r-hr)-(l-hl))` and the next one. -/
theorem endpoint_integral (Q : ℚ) (l r hl hr : ℚ) (p j : ℤ) (a b c d : ℤ)
    (ha : Q * l = a) (hb : Q * r = b) (hc : Q * hl = c) (hd : Q * hr = d) :
    Q * (p * (l - hl) + j * ((r - hr) - (l - hl))) = (p * (a - c) + j * ((b - d) - (a - c)) : ℤ) ∧
    Q * (p * (l - hl) + (j + 1) * ((r - hr) - (l - hl))) =
      (p * (a - c) + (j + 1) * ((b - d) - (a - c)) : ℤ) := by
  constructor
  · push_cast; linear_combination (↑p - ↑j) * ha + ↑j * hb - (↑p - ↑j) * hc - ↑j * hd
  · push_cast
    linear_combination (↑p - ↑j - 1) * ha + (↑j + 1) * hb - (↑p - ↑j - 1) * hc - (↑j + 1) * hd

/-- The slope update `d' = d - H'`: the child line has slope `(r - hr) - (l - hl)`. -/
theorem slope_update (l r hl hr p j : ℝ) :
    (p * (l - hl) + (j + 1) * ((r - hr) - (l - hl))) - (p * (l - hl) + j * ((r - hr) - (l - hl)))
      = (r - l) - (hr - hl) := by ring

/-- The gap scaling: if `g = H + g'/p` at a point, the child gap `p (L - H) - g'` is `p` times
the parent gap `L - g`. -/
theorem gap_scaling (p L H g g' : ℝ) (hp : p ≠ 0) (hg : g = H + g' / p) :
    p * (L - H) - g' = p * (L - g) := by
  rw [hg]; field_simp; ring

/-- At the fixed point of a repeated digit word of length `k ≥ 1` the gap equals `p^(-k)` times
itself, hence vanishes. -/
theorem repeated_word_gap (p : ℝ) (k : ℕ) (hp : 2 ≤ p) (hk : 1 ≤ k) (x : ℝ)
    (hx : x = x / p ^ k) : x = 0 := by
  have h1 : 1 < p ^ k := one_lt_pow₀ (by linarith) (by omega)
  have h0 : p ^ k ≠ 0 := by positivity
  rw [eq_div_iff h0] at hx
  nlinarith

/-- The fixed point of the word map `u ↦ (J + u)/p^k` is the rational `J/(p^k - 1)`. -/
theorem word_fixed_point (p : ℚ) (k : ℕ) (J u : ℚ) (hp : 2 ≤ p) (hk : 1 ≤ k) :
    u = (J + u) / p ^ k ↔ u = J / (p ^ k - 1) := by
  have h1 : 1 < p ^ k := one_lt_pow₀ (by linarith) (by omega)
  have h0 : p ^ k ≠ 0 := by positivity
  have h2 : p ^ k - 1 ≠ 0 := by linarith
  constructor
  · intro h; field_simp at h ⊢; linarith
  · intro h; rw [h]; field_simp; ring

/-- A large positive slope forces the contact point into the first digit: `d u ≤ 2M` and
`d > 2pM` give `u < 1/p`. -/
theorem large_slope_left (d u M p : ℝ) (hM : 0 < M) (hp : 0 < p) (hd : 2 * p * M < d)
    (hu : d * u ≤ 2 * M) : u < 1 / p := by
  have hd0 : 0 < d := by nlinarith
  rw [lt_div_iff₀ hp]
  by_contra hc
  push Not at hc
  nlinarith

/-- A large negative slope forces the last digit: `|d|(1-u) ≤ 2M` and `|d| > 2pM` give
`u > 1 - 1/p`. -/
theorem large_slope_right (d u M p : ℝ) (hM : 0 < M) (hp : 0 < p) (hd : 2 * p * M < d)
    (hu : d * (1 - u) ≤ 2 * M) : 1 - 1 / p < u := by
  have := large_slope_left d (1 - u) M p hM hp hd hu
  linarith

/-- Bounded increments fix the sign: if `|d| > c` and the next slope differs by at most `c`,
the next slope has the same sign. -/
theorem eventual_sign (d d' c : ℝ) (hd : c < |d|) (hinc : |d' - d| ≤ c) : 0 < d * d' := by
  have hc : 0 ≤ c := le_trans (abs_nonneg _) hinc
  rcases lt_or_ge d 0 with h | h
  · rw [abs_of_neg h] at hd
    have := (abs_le.mp hinc).2
    have h' : d' < 0 := by linarith
    exact mul_pos_of_neg_of_neg h h'
  · rw [abs_of_nonneg h] at hd
    have := (abs_le.mp hinc).1
    have h' : 0 < d' := by linarith
    exact mul_pos (by linarith) h'

/-- The Poisson cut-off: for `μ > 0`, `|B| ≤ K`, `n ≥ 0` and `n²/2 > (K/μ + μ + 1/2) n + K`,
the polynomial `B(n/μ - 1) - ((n-μ)² - n)/2` is negative. -/
theorem poisson_cutoff (μ K B n : ℝ) (hμ : 0 < μ) (hB : |B| ≤ K) (hn : 0 ≤ n)
    (hcut : (K / μ + μ + 1 / 2) * n + K < n ^ 2 / 2) :
    B * (n / μ - 1) - ((n - μ) ^ 2 - n) / 2 < 0 := by
  have hK : 0 ≤ K := le_trans (abs_nonneg B) hB
  have hnm : 0 ≤ n / μ := div_nonneg hn hμ.le
  have h1 : B * (n / μ - 1) ≤ K * (n / μ + 1) := by
    have : |B * (n / μ - 1)| ≤ K * (n / μ + 1) := by
      rw [abs_mul]
      apply mul_le_mul hB _ (abs_nonneg _) hK
      rw [abs_le]; constructor <;> linarith
    exact le_trans (le_abs_self _) this
  have h2 : K / μ * n = K * (n / μ) := by ring
  nlinarith [sq_nonneg μ]

/-- The data of the automatic search: `5 ≡ -1 (mod 6)`, `t = 4/6² = 1/9`, the phase interval
starts at `1/(6·5³) = 1/750`, the grid conditions `4·6/(6-4) = 12`, `4·4/(6-4) = 8`, and
`|G| ≤ (4/3)·5/4 = 5/3 < 3`. -/
theorem search_data :
    5 % 6 = 6 - 1 ∧ (4 : ℚ) / 6 ^ 2 = 1 / 9 ∧ (1 : ℚ) / (6 * 5 ^ 3) = 1 / 750 ∧
    (4 * 6 : ℚ) / (6 - 4) = 12 ∧ (4 * (6 - 2) : ℚ) / (6 - 4) = 8 ∧
    (4 / 3 : ℚ) * (5 / (5 - 1)) = 5 / 3 ∧ (5 / 3 : ℚ) < 3 := by
  refine ⟨by decide, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The values: `B = -1 - 4/6 + R` at the certified extrema, both below `-1/2`, so the limits of
`e N TV = -B` fill `[691/939, 176177/58344]`. -/
theorem search_values :
    (-1 - 4 / 6 : ℚ) + (-78937 / 58344) = -176177 / 58344 ∧
    (-1 - 4 / 6 : ℚ) + 874 / 939 = -691 / 939 ∧
    (-691 / 939 : ℚ) < -1 / 2 ∧ (-176177 / 58344 : ℚ) < -691 / 939 ∧
    (691 / 939 : ℚ) < 176177 / 58344 := by
  norm_num

end ThreePrimesTerminationM184
