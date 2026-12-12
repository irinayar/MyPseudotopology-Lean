import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Data.Int.Basic

/-!
# TwoPrimesCollatz: the Farey facts behind the lower bounds for `A_min`

Integer statements used in the proofs of Propositions 3.16 and 3.17 (and in the proof of Theorem 3.14) of the draft:

* `farey_between`: if `a/b < c/d` with `b c - a d = 1` (`b, d > 0`) and `h/e` (`e > 0`) lies strictly between them, then
  `b + d ≤ e`, and `e = b + d` implies `h = a + c` (the mediant).
* `mediant_det_left`, `mediant_det_right`: the mediant is a Farey neighbour of both fractions.
* `neighbour_exists`: if `s ∣ σ + p j` then `p' = (σ + p j)/s` satisfies `p' s - p j = σ`, i.e. `p'/j = p/s + σ/(s j)`.

Proof of `farey_between`: with `x = b h - a e ≥ 1` and `y = c e - d h ≥ 1`, one has `e = d x + b y ≥ b + d`.
No cited theorem is used.
-/

namespace TwoPrimesFareyQ

theorem farey_between (a b c d h e : ℤ) (hb : 0 < b) (hd : 0 < d) (he : 0 < e)
    (hdet : b * c - a * d = 1) (h1 : a * e < h * b) (h2 : h * d < c * e) :
    b + d ≤ e ∧ (e = b + d → h = a + c) := by
  have hx : 1 ≤ b * h - a * e := by nlinarith
  have hy : 1 ≤ c * e - d * h := by nlinarith
  have key : e = d * (b * h - a * e) + b * (c * e - d * h) := by
    have : e * (b * c - a * d) = e := by rw [hdet]; ring
    nlinarith [this]
  refine ⟨by nlinarith, ?_⟩
  intro heq
  have hx1 : b * h - a * e = 1 := by nlinarith
  have hy1 : c * e - d * h = 1 := by nlinarith
  have hbh : b * h = b * (a + c) := by
    have : b * (a + c) = 1 + a * (b + d) := by nlinarith
    rw [this]; rw [heq] at hx1; linarith
  exact mul_left_cancel₀ (ne_of_gt hb) hbh

theorem mediant_det_left (a b c d : ℤ) (hdet : b * c - a * d = 1) :
    b * (a + c) - a * (b + d) = 1 := by nlinarith

theorem mediant_det_right (a b c d : ℤ) (hdet : b * c - a * d = 1) :
    (b + d) * c - (a + c) * d = 1 := by nlinarith

theorem neighbour_exists (p s j σ : ℤ) (hs : s ≠ 0) (hdvd : s ∣ σ + p * j) :
    ∃ p' : ℤ, p' * s - p * j = σ := by
  obtain ⟨t, ht⟩ := hdvd
  exact ⟨t, by linarith⟩

end TwoPrimesFareyQ
