import LeanCheck.ThreePrimesCoveringM81
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# ThreePrimesTightGapM82: the sharpened constructions of Propositions 5.8 and 5.9

Claude, Thursday 2026-12-17 (Phoenix).

Sharpens `ThreePrimesCoveringM81.gap` and `.covering` to the tighter bounds now used in the
article (17 December 2026), reusing the same witnesses.

* `gap2`: for `0 < L < t`, with `g` the witness of `ThreePrimesCoveringM81.gap`
  (`g ≥ 1`, `g² L < t ≤ (g+1)² L`): `0 < t - g² L ≤ 2 √(t L) - L` (replaces the looser
  `(2 g + 1) L`). The certificate is `4 t L - (d + L)² = w ((2 g + 1) L - d) ≥ 0`,
  `d = t - g² L`, `w = (2 g - 1) L + d`, both factors nonnegative since `g ≥ 1`.
* `covering2`: for `0 < t₁`, `0 < L`, `36 L < t₁`, `64 t₁ ≤ 49 t₂` and `49 L ≤ t₂`, there is
  `g ≥ 7` with `t₁ ≤ g² L ≤ t₂`: sharpens `ThreePrimesCoveringM81.covering`'s hypothesis on
  `t₂` from `(49/36) t₁ ≤ t₂` to the two smaller ones above, by splitting `g = 7` (direct,
  using `49 L ≤ t₂`) from `g ≥ 8` (ratio `(8/7)²` instead of `(7/6)²`, using `64 t₁ ≤ 49 t₂`).

Independently cross-checked against ChatGPT's draft `M82Grid` (naturals only, private,
17 December): the same two certificates, confirmed by hand algebra and 7000 exact-rational
Python test cases before this module was written. This module works directly over `ℝ`,
matching the article and module M81, so it needs no separate rational/real transfer.

No `sorry`, no new axiom (pending a successful build in this environment).
-/

namespace ThreePrimesTightGapM82

open ThreePrimesCoveringM81

theorem gap2 (t L : ℝ) (hL : 0 < L) (hLt : L < t) :
    ∃ g : ℕ, 1 ≤ g ∧ (g : ℝ) ^ 2 * L < t ∧ t ≤ ((g : ℝ) + 1) ^ 2 * L ∧
      0 < t - (g : ℝ) ^ 2 * L ∧ t - (g : ℝ) ^ 2 * L ≤ 2 * Real.sqrt (t * L) - L := by
  obtain ⟨g, hg1, hgt, hgt1⟩ := gap t L hL hLt
  refine ⟨g, hg1, hgt, hgt1, by linarith, ?_⟩
  set d : ℝ := t - (g : ℝ) ^ 2 * L with hd
  have hgr : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
  have hdpos : 0 < d := by simp [hd]; linarith
  have hdle : d ≤ (2 * (g : ℝ) + 1) * L := by
    have : t ≤ (g : ℝ) ^ 2 * L + (2 * (g : ℝ) + 1) * L := by nlinarith
    simp [hd]; linarith
  have hw : 0 ≤ (2 * (g : ℝ) - 1) * L + d := by nlinarith
  have hfact : 0 ≤ ((2 * (g : ℝ) - 1) * L + d) * ((2 * (g : ℝ) + 1) * L - d) := by
    apply mul_nonneg hw
    linarith
  have ht : 0 < t := by linarith
  have hkey : 4 * t * L - (d + L) ^ 2 ≥ 0 := by
    have htd : t = (g : ℝ) ^ 2 * L + d := by simp [hd]
    nlinarith [hfact, htd]
  have hsq : (d + L) ^ 2 ≤ (2 * Real.sqrt (t * L)) ^ 2 := by
    have h4 : (2 * Real.sqrt (t * L)) ^ 2 = 4 * (t * L) := by
      rw [mul_pow, Real.sq_sqrt (le_of_lt (mul_pos ht hL))]
      ring
    rw [h4]; linarith
  have hnn1 : 0 ≤ d + L := by linarith
  have hnn2 : 0 ≤ 2 * Real.sqrt (t * L) := by positivity
  have hle : d + L ≤ 2 * Real.sqrt (t * L) := by
    nlinarith [sq_nonneg (d + L - 2 * Real.sqrt (t * L)), hsq]
  linarith

theorem covering2 (t₁ t₂ L : ℝ) (h1 : 0 < t₁) (hL : 0 < L) (hlow : 36 * L < t₁)
    (hratio : 64 * t₁ ≤ 49 * t₂) (hbase : 49 * L ≤ t₂) :
    ∃ g : ℕ, 7 ≤ g ∧ t₁ ≤ (g : ℝ) ^ 2 * L ∧ (g : ℝ) ^ 2 * L ≤ t₂ := by
  classical
  have hex : ∃ n : ℕ, t₁ ≤ (n : ℝ) ^ 2 * L := by
    obtain ⟨n, hn⟩ := exists_nat_ge (t₁ / L)
    refine ⟨n + 1, ?_⟩
    have h1' : t₁ ≤ (n : ℝ) * L := by
      have := (div_le_iff₀ hL).mp hn
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    nlinarith [mul_pos hL hL, mul_nonneg hn0 hL.le]
  let g := Nat.find hex
  have hg : t₁ ≤ (g : ℝ) ^ 2 * L := Nat.find_spec hex
  have hmin : ∀ m : ℕ, m < g → (m : ℝ) ^ 2 * L < t₁ := by
    intro m hm
    exact lt_of_not_ge (Nat.find_min hex hm)
  have hg7 : 7 ≤ g := by
    by_contra h
    have hg6 : g ≤ 6 := by omega
    have hgr : (g : ℝ) ≤ 6 := by exact_mod_cast hg6
    have hg0 : (0 : ℝ) ≤ g := Nat.cast_nonneg g
    have hsq : (g : ℝ) ^ 2 ≤ 36 := by nlinarith
    have : (g : ℝ) ^ 2 * L ≤ 36 * L := mul_le_mul_of_nonneg_right hsq hL.le
    linarith
  refine ⟨g, hg7, hg, ?_⟩
  rcases eq_or_lt_of_le hg7 with heq | hgt
  · have hgeq : (g : ℝ) = 7 := by exact_mod_cast heq.symm
    rw [hgeq]
    nlinarith [hbase]
  · have hg8 : 8 ≤ g := hgt
    have hm : ((g - 1 : ℕ) : ℝ) ^ 2 * L < t₁ := hmin (g - 1) (by omega)
    have hc : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [hc] at hm
    have hg8r : (8 : ℝ) ≤ g := by exact_mod_cast hg8
    have hle : (g : ℝ) ≤ (8 / 7) * ((g : ℝ) - 1) := by linarith
    have hg0 : (0 : ℝ) ≤ g := by linarith
    have hsq : (g : ℝ) ^ 2 ≤ (64 / 49) * ((g : ℝ) - 1) ^ 2 := by
      have : (g : ℝ) ^ 2 ≤ ((8 / 7) * ((g : ℝ) - 1)) ^ 2 := by
        apply pow_le_pow_left₀ hg0 hle
      nlinarith
    have h2 : (g : ℝ) ^ 2 * L ≤ (64 / 49) * (((g : ℝ) - 1) ^ 2 * L) := by
      have := mul_le_mul_of_nonneg_right hsq hL.le
      linarith
    nlinarith [hratio]

end ThreePrimesTightGapM82
