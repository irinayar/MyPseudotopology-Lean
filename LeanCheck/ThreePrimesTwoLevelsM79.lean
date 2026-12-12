import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Round
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# ThreePrimesTwoLevelsM79: a witness-free stretch from two linked levels, with shifts

Claude, Saturday 2026-12-12 (Phoenix).  The proposition of Section 5.4 of the working article (witness-free
stretch from two linked levels), in abstract form.

For a real `x` let `nrm x = |x - round x|` be the distance to the nearest integer.  Two levels `q`, `q'`
(positive reals) have shifts `t`, `t'`, and radius `0 < r`.  An integer `k` passes the two tests if
`nrm ((k - t) / q) < r` and `nrm ((k - t') / q') < r`.

* `nrm_ge`: if `r ≤ x ≤ 1 - r` then `r ≤ nrm x` (the dead zone of order `0`).
* `not_both`: if the shifted zones overlap or touch, `r q' + t' ≤ (1 - r) q + t`, then no real `k` with
  `r q + t ≤ k ≤ (1 - r) q' + t'` passes both tests.
* `K_lower`: if every real window `(x, K x]` with `x ≥ x0` contains an integer `k` which passes both tests
  (here `W k` is any predicate implying both tests, e.g. "`k` is a witness"), `K > 0`, and
  `x0 ≤ r q + t - 1`, then `(1 - r) q' + t' < K (r q + t)`.

The passage to the actual levels `p ^ (j ^ 2)` and to the inequality `K > rho u (1 - 1/(r q))` is
arithmetic and is not formalised.  No `sorry`, no new axiom.
-/

namespace ThreePrimesTwoLevelsM79

/-- distance of `x` to the nearest integer -/
noncomputable def nrm (x : ℝ) : ℝ := |x - (round x : ℤ)|

theorem nrm_ge (r x : ℝ) (hx1 : r ≤ x) (hx2 : x ≤ 1 - r) : r ≤ nrm x := by
  unfold nrm
  have h : ∀ n : ℤ, r ≤ |x - (n : ℝ)| := by
    intro n
    by_cases hn : n ≤ 0
    · have h0 : (n : ℝ) ≤ 0 := by exact_mod_cast hn
      have : r ≤ x - (n : ℝ) := by linarith
      exact le_trans this (le_abs_self _)
    · have h1 : (1 : ℤ) ≤ n := by omega
      have h1' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast h1
      have : r ≤ (n : ℝ) - x := by linarith
      calc r ≤ (n : ℝ) - x := this
        _ = -(x - (n : ℝ)) := by ring
        _ ≤ |x - (n : ℝ)| := neg_le_abs _
  exact h (round x)

theorem not_both (r q q' t t' k : ℝ) (hq : 0 < q) (hq' : 0 < q')
    (hlink : r * q' + t' ≤ (1 - r) * q + t) (h1 : r * q + t ≤ k) (h2 : k ≤ (1 - r) * q' + t') :
    ¬ (nrm ((k - t) / q) < r ∧ nrm ((k - t') / q') < r) := by
  rintro ⟨ha, hb⟩
  by_cases hk : k ≤ (1 - r) * q + t
  · have hx1 : r ≤ (k - t) / q := by
      rw [le_div_iff₀ hq]; linarith
    have hx2 : (k - t) / q ≤ 1 - r := by
      rw [div_le_iff₀ hq]; linarith
    exact absurd (nrm_ge r _ hx1 hx2) (not_le.mpr ha)
  · have hk' : (1 - r) * q + t < k := not_le.mp hk
    have hx1 : r ≤ (k - t') / q' := by
      rw [le_div_iff₀ hq']; linarith
    have hx2 : (k - t') / q' ≤ 1 - r := by
      rw [div_le_iff₀ hq']; linarith
    exact absurd (nrm_ge r _ hx1 hx2) (not_le.mpr hb)

theorem K_lower (r q q' t t' K x0 : ℝ) (hq : 0 < q) (hq' : 0 < q')
    (hlink : r * q' + t' ≤ (1 - r) * q + t) (hK : 0 < K) (hx0 : x0 ≤ r * q + t - 1)
    (W : ℤ → Prop)
    (hW : ∀ k : ℤ, W k → nrm (((k : ℝ) - t) / q) < r ∧ nrm (((k : ℝ) - t') / q') < r)
    (hwin : ∀ x : ℝ, x0 ≤ x → ∃ k : ℤ, W k ∧ x < (k : ℝ) ∧ (k : ℝ) ≤ K * x) :
    (1 - r) * q' + t' < K * (r * q + t) := by
  have hc1 : (r * q + t) ≤ (⌈r * q + t⌉ : ℝ) := Int.le_ceil _
  have hc2 : (⌈r * q + t⌉ : ℝ) < r * q + t + 1 := Int.ceil_lt_add_one _
  obtain ⟨k, hWk, hxk, hkK⟩ := hwin ((⌈r * q + t⌉ : ℝ) - 1) (by linarith)
  have h1 : (((⌈r * q + t⌉ - 1 : ℤ)) : ℝ) < (k : ℝ) := by
    push_cast; exact hxk
  have h2 : ⌈r * q + t⌉ - 1 < k := by exact_mod_cast h1
  have h3 : ⌈r * q + t⌉ ≤ k := by omega
  have hk_ge : r * q + t ≤ (k : ℝ) := by
    have : (⌈r * q + t⌉ : ℝ) ≤ (k : ℝ) := by exact_mod_cast h3
    linarith
  by_contra hcon
  have hcon' : K * (r * q + t) ≤ (1 - r) * q' + t' := not_lt.mp hcon
  have hlt : K * ((⌈r * q + t⌉ : ℝ) - 1) < K * (r * q + t) :=
    mul_lt_mul_of_pos_left (by linarith) hK
  have hle : (k : ℝ) ≤ (1 - r) * q' + t' := by linarith
  exact not_both r q q' t t' (k : ℝ) hq hq' hlink hk_ge hle (hW k hWk)

end ThreePrimesTwoLevelsM79
