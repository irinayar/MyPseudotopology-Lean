import Mathlib.Data.Nat.Find
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
# ThreePrimesCoveringM81: the covering step of Propositions 5.8 and 5.9 of the working article

Claude, Monday 2026-12-14 (Phoenix).

Let `L > 0` be the number `L₀` of a convergent `(p_n, q_n)` (so that the pair `g (p_n, q_n)` has
`ln (q'/q) = g² L₀`).  The multiples `g² L` form a sequence with gaps `(2 g + 1) L`.

* `gap`: for `0 < L < t` there is `g ≥ 1` with `g² L < t ≤ (g+1)² L`; hence `0 < t - g² L ≤ (2 g + 1) L`
  (Proposition 5.8: the multiple `g` of a convergent with a large next partial quotient has `ln u` below
  `ln ρ` by at most `(2 g + 1) L₀ → 0`).
* `covering`: if `0 < t₁`, `0 < L`, `36 L < t₁` and `(7/6)² t₁ ≤ t₂`, there is `g ≥ 7` with
  `t₁ ≤ g² L ≤ t₂` (Proposition 5.9, with `t₁ = ln 2.75`, `t₂ = ln 4`, `(7/6)² t₁ = 1.3768 < ln 4`).

The analytic inputs (the size of `L₀` from the partial quotient, the identity `q_n δ_n = 1 / M_n`, the bound of
Matveev for the overlap) are not formalised.  No `sorry`, no new axiom.
-/

namespace ThreePrimesCoveringM81

theorem gap (t L : ℝ) (hL : 0 < L) (hLt : L < t) :
    ∃ g : ℕ, 1 ≤ g ∧ (g : ℝ) ^ 2 * L < t ∧ t ≤ ((g : ℝ) + 1) ^ 2 * L := by
  classical
  have hex : ∃ n : ℕ, t ≤ (n : ℝ) ^ 2 * L := by
    obtain ⟨n, hn⟩ := exists_nat_ge (t / L)
    refine ⟨n + 1, ?_⟩
    have h1 : t ≤ (n : ℝ) * L := by
      have := (div_le_iff₀ hL).mp hn
      linarith
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    push_cast
    nlinarith [mul_pos hL hL, mul_nonneg hn0 hL.le]
  let n := Nat.find hex
  have hn : t ≤ (n : ℝ) ^ 2 * L := Nat.find_spec hex
  have hmin : ∀ m : ℕ, m < n → (m : ℝ) ^ 2 * L < t := by
    intro m hm
    exact lt_of_not_ge (Nat.find_min hex hm)
  have hn2 : 2 ≤ n := by
    by_contra h
    have hn1 : n ≤ 1 := by omega
    have hnr : (n : ℝ) ≤ 1 := by exact_mod_cast hn1
    have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have : (n : ℝ) ^ 2 * L ≤ 1 * L := by
      apply mul_le_mul_of_nonneg_right _ hL.le
      nlinarith
    linarith
  refine ⟨n - 1, by omega, ?_, ?_⟩
  · exact hmin (n - 1) (by omega)
  · have : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega)]; simp
    rw [this]
    simpa using hn

theorem covering (t₁ t₂ L : ℝ) (_h1 : 0 < t₁) (hL : 0 < L) (hlow : 36 * L < t₁)
    (hratio : (49 / 36) * t₁ ≤ t₂) :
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
  have hm : ((g - 1 : ℕ) : ℝ) ^ 2 * L < t₁ := hmin (g - 1) (by omega)
  have hc : ((g - 1 : ℕ) : ℝ) = (g : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega)]; simp
  rw [hc] at hm
  have hg7r : (7 : ℝ) ≤ g := by exact_mod_cast hg7
  have hle : (g : ℝ) ≤ (7 / 6) * ((g : ℝ) - 1) := by linarith
  have hg0 : (0 : ℝ) ≤ g := by linarith
  have hsq : (g : ℝ) ^ 2 ≤ (49 / 36) * ((g : ℝ) - 1) ^ 2 := by
    have : (g : ℝ) ^ 2 ≤ ((7 / 6) * ((g : ℝ) - 1)) ^ 2 := by
      apply pow_le_pow_left₀ hg0 hle
    nlinarith
  have h2 : (g : ℝ) ^ 2 * L ≤ (49 / 36) * (((g : ℝ) - 1) ^ 2 * L) := by
    have := mul_le_mul_of_nonneg_right hsq hL.le
    linarith
  nlinarith

end ThreePrimesCoveringM81
