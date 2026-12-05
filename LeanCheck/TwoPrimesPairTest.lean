import Mathlib.Data.Real.Basic
import Mathlib.Data.Int.GCD
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity

/-!
# TwoPrimes: the exact test for two bases

Let `P₁ = g b` and `P₂ = g a` with coprime `a`, `b`.  Some `ξ` has both `P₁ ξ` within `ε` of
`θ₁` and `P₂ ξ` within `ε` of `θ₂`, modulo one, exactly when `a θ₁ - b θ₂` is within
`(a + b) ε` of an integer.  So the least such `ε` is `‖a θ₁ - b θ₂‖ / (a + b)`.
No hypothesis is used.
-/

namespace TwoPrimesFlag

theorem pair_test (a b g : ℕ) (ha : 0 < a) (hb : 0 < b) (hg : 0 < g) (hab : Nat.Coprime a b)
    (θ1 θ2 ε : ℝ) :
    (∃ ξ : ℝ, ∃ z1 z2 : ℤ, |((g * b : ℕ) : ℝ) * ξ - θ1 - z1| ≤ ε ∧
      |((g * a : ℕ) : ℝ) * ξ - θ2 - z2| ≤ ε)
    ↔ ∃ w : ℤ, |(a : ℝ) * θ1 - (b : ℝ) * θ2 - w| ≤ ((a : ℝ) + b) * ε := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hgR : (0 : ℝ) < g := by exact_mod_cast hg
  have hsum : (0 : ℝ) < (a : ℝ) + b := add_pos haR hbR
  constructor
  · rintro ⟨ξ, z1, z2, h1, h2⟩
    refine ⟨(b : ℤ) * z2 - (a : ℤ) * z1, ?_⟩
    set d1 := ((g * b : ℕ) : ℝ) * ξ - θ1 - z1 with hd1
    set d2 := ((g * a : ℕ) : ℝ) * ξ - θ2 - z2 with hd2
    have e : (a : ℝ) * θ1 - (b : ℝ) * θ2 - (((b : ℤ) * z2 - (a : ℤ) * z1 : ℤ) : ℝ)
        = (b : ℝ) * d2 - (a : ℝ) * d1 := by
      rw [hd1, hd2]; push_cast; ring
    rw [e]
    have h3 := abs_le.1 h1
    have h4 := abs_le.1 h2
    have p1 := mul_le_mul_of_nonneg_left h3.1 haR.le
    have p2 := mul_le_mul_of_nonneg_left h3.2 haR.le
    have p3 := mul_le_mul_of_nonneg_left h4.1 hbR.le
    have p4 := mul_le_mul_of_nonneg_left h4.2 hbR.le
    rw [abs_le]
    constructor <;> nlinarith
  · rintro ⟨w, hw⟩
    set v := (a : ℝ) * θ1 - (b : ℝ) * θ2 - w with hv
    set t := v / ((a : ℝ) + b) with ht
    have htε : |t| ≤ ε := by
      rw [ht, abs_div, abs_of_pos hsum, div_le_iff₀ hsum, mul_comm]
      exact hw
    have hvt : v = ((a : ℝ) + b) * t := by
      rw [ht]; field_simp
    obtain ⟨x, y, hxy⟩ := Nat.isCoprime_iff_coprime.2 hab
    have hxyR : (x : ℝ) * a + (y : ℝ) * b = 1 := by exact_mod_cast hxy
    set z1 : ℤ := -(x * w) with hz1
    set z2 : ℤ := y * w with hz2
    have hz : (b : ℝ) * z2 - (a : ℝ) * z1 = w := by
      rw [hz1, hz2]; push_cast
      linear_combination (w : ℝ) * hxyR
    set φ1 := θ1 - t with hφ1
    set φ2 := θ2 + t with hφ2
    have hφ : (a : ℝ) * (φ1 + z1) = (b : ℝ) * (φ2 + z2) := by
      have h1 : (a : ℝ) * θ1 - (b : ℝ) * θ2 - w = ((a : ℝ) + b) * t := by
        rw [← hv]; exact hvt
      rw [hφ1, hφ2]
      linear_combination h1 - hz
    set ξ := (φ1 + z1) / ((g : ℝ) * b) with hξ
    have e1 : ((g * b : ℕ) : ℝ) * ξ = φ1 + z1 := by
      rw [hξ]; push_cast; field_simp
    have e2 : ((g * a : ℕ) : ℝ) * ξ = φ2 + z2 := by
      have h1 : ((g * a : ℕ) : ℝ) * ξ = (a : ℝ) * (φ1 + z1) / b := by
        rw [hξ]; push_cast; field_simp
      rw [h1, hφ]; field_simp
    refine ⟨ξ, z1, z2, ?_, ?_⟩
    · have e : ((g * b : ℕ) : ℝ) * ξ - θ1 - z1 = -t := by rw [e1, hφ1]; ring
      rw [e, abs_neg]; exact htε
    · have e : ((g * a : ℕ) : ℝ) * ξ - θ2 - z2 = t := by rw [e2, hφ2]; ring
      rw [e]; exact htε

end TwoPrimesFlag
