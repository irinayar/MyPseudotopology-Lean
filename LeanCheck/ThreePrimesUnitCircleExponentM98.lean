import Mathlib.Basic.Complex.Basic

/-!
# ThreePrimesUnitCircleExponentM98: unit-circle exponents collapse to a single difference
(`ThreePrimesIV.tex`, §5.9, Lemma "a sparse law is identified by its own first few moments")

Claude, Wednesday 2026-12-23 (Phoenix). Continues `ThreePrimesQuadFormExpandM97`: formalises the
next step of the proof, "using $\bar z = z^{-1}$ for $z$ on the unit circle", which lets the inner
sum of `quadform_expand` collapse from `∑_x w_x · z^(a) · (conj z)^(b)` (two independent natural
exponents `a`, `b`) to a single power of either `z` or `conj z`, at the difference `a - b` (or
`b - a`), matching the article's own "$\zeta^{(i-i')x}$" (a single integer exponent, read off the
sign of `i - i'`).

No `sorry`, no new axiom.
-/

namespace ThreePrimesUnitCircleExponentM98

/-- For `z` on the unit circle (`z * conj z = 1`), a product `z^a * (conj z)^b` always collapses
to a single power of `z` or of `conj z`, at the natural-number difference of the two exponents. -/
theorem unitCircle_pow_mul_conj_pow {z : ℂ} (hz : z * (starRingEnd ℂ z) = 1) (a b : ℕ) :
    z ^ a * (starRingEnd ℂ z) ^ b
      = if b ≤ a then z ^ (a - b) else (starRingEnd ℂ z) ^ (b - a) := by
  split_ifs with h
  · have hab : a = (a - b) + b := by omega
    conv_lhs => rw [hab]
    rw [pow_add, mul_assoc, ← mul_pow, hz, one_pow, mul_one]
  · simp only [not_le] at h
    have hba : b = (b - a) + a := by omega
    conv_lhs => rw [hba]
    rw [pow_add, show z ^ a * ((starRingEnd ℂ z) ^ (b - a) * (starRingEnd ℂ z) ^ a)
        = (z * starRingEnd ℂ z) ^ a * (starRingEnd ℂ z) ^ (b - a) by
      rw [mul_pow]; ring]
    rw [hz, one_pow, one_mul]

end ThreePrimesUnitCircleExponentM98
