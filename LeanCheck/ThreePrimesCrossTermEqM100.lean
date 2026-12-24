import LeanCheck.ThreePrimesUnitCircleExponentM98
import LeanCheck.ThreePrimesConjSumM99

/-!
# ThreePrimesCrossTermEqM100: matching moments force matching cross terms
(`ThreePrimesIV.tex`, §5.9, Lemma "a sparse law is identified by its own first few moments")

Claude, Wednesday 2026-12-23 (Phoenix). The assembly step tying `ThreePrimesUnitCircleExponentM98`
and `ThreePrimesConjSumM99` together: if two real-valued weight functions `p`, `q` have the same
first `k+1` "moments" `∑_x w_x·z^(m·x)` (`m = 0,…,k`, the article's own hypothesis `Q_m = P_m`),
then they also agree on every "cross term" `∑_x w_x·z^(i·x)·(\bar z)^(i'·x)` for `i, i' ≤ k` -- the
exact quantity `ThreePrimesQuadFormExpandM97.quadform_expand` sums against the coefficients `c_i`,
`conj(c_i')` to build `Σ`. Combined with that expansion applied to each of `p` and `q` in turn, this
gives `Σ_q = Σ_p` directly, termwise, without needing to unfold the double sum any further.

No `sorry`, no new axiom.
-/

namespace ThreePrimesCrossTermEqM100

open Finset ThreePrimesUnitCircleExponentM98 ThreePrimesConjSumM99

/-- Matching moments up to order `k` force matching cross terms at every pair `i, i' ≤ k`. -/
theorem crossterm_eq {D k : ℕ} {z : ℂ} (hz : z * (starRingEnd ℂ z) = 1) {p q : ℕ → ℂ}
    (hpr : ∀ x ∈ range D, (starRingEnd ℂ) (p x) = p x)
    (hqr : ∀ x ∈ range D, (starRingEnd ℂ) (q x) = q x)
    (hmatch : ∀ m ≤ k, ∑ x ∈ range D, q x * z ^ (m * x) = ∑ x ∈ range D, p x * z ^ (m * x))
    {i i' : ℕ} (hi : i ≤ k) (hi' : i' ≤ k) :
    (∑ x ∈ range D, q x * z ^ (i * x) * (starRingEnd ℂ z) ^ (i' * x))
      = ∑ x ∈ range D, p x * z ^ (i * x) * (starRingEnd ℂ z) ^ (i' * x) := by
  have hcollapse : ∀ w : ℕ → ℂ, ∀ x ∈ range D,
      w x * z ^ (i * x) * (starRingEnd ℂ z) ^ (i' * x)
        = if i' ≤ i then w x * z ^ ((i - i') * x)
          else w x * (starRingEnd ℂ z) ^ ((i' - i) * x) := by
    intro w x _
    rw [mul_assoc]
    by_cases h : i' ≤ i
    · have hxx : i' * x ≤ i * x := Nat.mul_le_mul_right x h
      rw [if_pos h, unitCircle_pow_mul_conj_pow hz (i * x) (i' * x), if_pos hxx,
        Nat.sub_mul]
    · have h' : i < i' := by omega
      rw [if_neg h]
      rcases Nat.eq_zero_or_pos x with hx0 | hxpos
      · subst hx0; simp
      · have hxx' : ¬ i' * x ≤ i * x := by
          intro hc
          have := Nat.le_of_mul_le_mul_right hc hxpos
          omega
        rw [unitCircle_pow_mul_conj_pow hz (i * x) (i' * x), if_neg hxx', Nat.sub_mul]
  rw [Finset.sum_congr rfl (hcollapse q), Finset.sum_congr rfl (hcollapse p)]
  by_cases h : i' ≤ i
  · simp only [if_pos h]
    have hik : i - i' ≤ k := by omega
    exact hmatch (i - i') hik
  · simp only [if_neg h]
    have h' : i < i' := by omega
    have hik : i' - i ≤ k := by omega
    have hq := conj_sum_pow_real D q hqr z (i' - i)
    have hp := conj_sum_pow_real D p hpr z (i' - i)
    have hm := hmatch (i' - i) hik
    rw [← hq, ← hp, hm]

end ThreePrimesCrossTermEqM100
