import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Int.GCD
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# TwoPrimesVII, note on Question 2 (three bases): the shift lemma of Theorem 4

Let `g'` be the gcd of two of the powers and `P` the third power, `h = gcd(P, g')`, `v = g'/h`.  The multiples
`k * P / g'` run modulo `1` through all multiples of `1/v`; hence for every real `x` there are integers `k`, `n` with
`|x + k P / g' - n| <= 1 / (2 v) = h / (2 g')`.

* `shift_coprime`: for coprime integers `u`, `v > 0` and real `x` there are integers `k`, `n` with `|x + k u / v - n| ≤ 1/(2 v)`.
* `shift_gcd`: for naturals `P`, `g > 0`: `|x + k P / g - n| ≤ gcd(P, g) / (2 g)`.

No cited theorem is used.
-/

namespace TwoPrimesShiftQ

/-- Coprime form. -/
theorem shift_coprime (u v : ℤ) (hv : 0 < v) (hc : IsCoprime u v) (x : ℝ) :
    ∃ k n : ℤ, |x + (k * u : ℝ) / v - n| ≤ 1 / (2 * v) := by
  obtain ⟨a, b, hab⟩ := hc
  have hvR : (0 : ℝ) < v := by exact_mod_cast hv
  set j : ℤ := ⌊-x * v + 1 / 2⌋ with hj
  have h1 : (j : ℝ) ≤ -x * v + 1 / 2 := Int.floor_le _
  have h2 : -x * v + 1 / 2 < (j : ℝ) + 1 := Int.lt_floor_add_one _
  refine ⟨a * j, -(b * j), ?_⟩
  have habR : (a : ℝ) * u + b * v = 1 := by exact_mod_cast hab
  have key : x + ((a * j : ℤ) * u : ℝ) / v - ((-(b * j) : ℤ) : ℝ) = x + (j : ℝ) / v := by
    push_cast
    field_simp
    have : (a : ℝ) * u * j = j - b * v * j := by
      have : (a : ℝ) * u = 1 - b * v := by linarith
      rw [this]; ring
    nlinarith [this]
  rw [key, abs_le]
  constructor
  · have : -(1 / (2 * (v : ℝ))) ≤ x + (j : ℝ) / v := by
      rw [show x + (j : ℝ) / v = (x * v + j) / v by field_simp]
      rw [le_div_iff₀ hvR]
      have : -(1 / (2 * (v : ℝ))) * v = -(1 / 2) := by field_simp
      linarith
    exact this
  · have : x + (j : ℝ) / v ≤ 1 / (2 * (v : ℝ)) := by
      rw [show x + (j : ℝ) / v = (x * v + j) / v by field_simp]
      rw [div_le_iff₀ hvR]
      have : 1 / (2 * (v : ℝ)) * v = 1 / 2 := by field_simp
      linarith
    exact this

/-- With the gcd: the form used for the third base. -/
theorem shift_gcd (P g : ℕ) (hg : 0 < g) (x : ℝ) :
    ∃ k n : ℤ, |x + (k * P : ℝ) / g - n| ≤ (Nat.gcd P g : ℝ) / (2 * g) := by
  have hh : 0 < Nat.gcd P g := Nat.gcd_pos_of_pos_right _ hg
  obtain ⟨u, hu⟩ := Nat.gcd_dvd_left P g
  obtain ⟨v, hv⟩ := Nat.gcd_dvd_right P g
  set h := Nat.gcd P g with hhdef
  have hvpos : 0 < v := by
    rcases Nat.eq_zero_or_pos v with h0 | h0
    · rw [h0] at hv; omega
    · exact h0
  have hcop : Nat.Coprime u v := by
    have := Nat.coprime_div_gcd_div_gcd (m := P) (n := g) hh
    have e1 : P / h = u := by rw [hu]; exact Nat.mul_div_cancel_left u hh
    have e2 : g / h = v := by rw [hv]; exact Nat.mul_div_cancel_left v hh
    rw [e1, e2] at this
    exact this
  obtain ⟨k, n, hkn⟩ := shift_coprime (u : ℤ) (v : ℤ) (by exact_mod_cast hvpos)
    (by exact_mod_cast (Nat.isCoprime_iff_coprime.mpr hcop)) x
  refine ⟨k, n, ?_⟩
  have hR : (0 : ℝ) < h := by exact_mod_cast hh
  have hvR : (0 : ℝ) < v := by exact_mod_cast hvpos
  have hP : (P : ℝ) = h * u := by exact_mod_cast hu
  have hg' : (g : ℝ) = h * v := by exact_mod_cast hv
  have e3 : (k * P : ℝ) / g = (k * u : ℝ) / v := by
    rw [hP, hg']; field_simp
  have e4 : (h : ℝ) / (2 * g) = 1 / (2 * (v : ℝ)) := by
    rw [hg']; field_simp
  rw [e3, e4]
  simpa using hkn

end TwoPrimesShiftQ
