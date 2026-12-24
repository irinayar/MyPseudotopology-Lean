import LeanCheck.ThreePrimesConjSumM99

/-!
# ThreePrimesConjugatePairRedundancyM105: a conjugate frequency pair is one complex constraint,
not two (`ThreePrimesIV.tex`, §5.9, Lemma "the real-weight analogue of uniformity")

Claude, Thursday 2026-12-24 (Phoenix). A building block for assembling Lemma 5.34's own full
dimension count (flagged, when `ThreePrimesVandermondeRowsM96` landed, as "real and imaginary
parts of conjugate-paired frequencies, the self-paired case, the separate normalisation
constraint ... not done in a single module here"). This module covers the first of those pieces
in isolation: for a real-valued weight function `w` and `z` on the unit circle with `z^d = 1`
(the article's own primitive-root setting), the moment `P_{d-r} := ∑_x w_x · z^{(d-r)x}` is
*automatically* the complex conjugate of `P_r := ∑_x w_x · z^{rx}`. So demanding `P_r = 0` and
`P_{d-r} = 0` together is no stronger than demanding `P_r = 0` alone: a conjugate pair of
frequencies `{r, d-r}` (with `r ≠ d-r`) imposes exactly one complex constraint on `w` -- equal to
two real constraints (the real and imaginary parts of `P_r = 0`), never four. The degenerate
case `r = d-r` (the article's own self-paired frequency `d/2`) is the same fact read at a fixed
point: `P_r` is then automatically real, so `P_r = 0` is already a single real constraint, not
two -- covered at the end of this module as a direct corollary.

No `sorry`, no new axiom.
-/

namespace ThreePrimesConjugatePairRedundancyM105

open Finset ThreePrimesConjSumM99

/-- On the unit circle (`z·conj z = 1`) with `z^d = 1` and `r ≤ d`: the power at the
"reflected" exponent `d - r` equals the conjugated power at `r`. -/
theorem pow_sub_eq_conj_pow {z : ℂ} (hz : z * (starRingEnd ℂ z) = 1) {d : ℕ} (hzd : z ^ d = 1)
    {r : ℕ} (hr : r ≤ d) (x : ℕ) :
    z ^ ((d - r) * x) = (starRingEnd ℂ z) ^ (r * x) := by
  have hzne : z ≠ 0 := by
    intro h; rw [h] at hz; simp at hz
  have h1 : z ^ ((d - r) * x) * z ^ (r * x) = 1 := by
    rw [← pow_add]
    have hexp : (d - r) * x + r * x = d * x := by
      rw [← Nat.add_mul]; congr 1; omega
    rw [hexp, pow_mul, hzd, one_pow]
  have h2 : (starRingEnd ℂ z) ^ (r * x) * z ^ (r * x) = 1 := by
    rw [← mul_pow, mul_comm (starRingEnd ℂ z) z, hz, one_pow]
  have hzxne : z ^ (r * x) ≠ 0 := pow_ne_zero _ hzne
  exact mul_right_cancel₀ hzxne (h1.trans h2.symm)

/-- The moment at the reflected frequency `d - r` is automatically the conjugate of the moment
at `r`, for any real-valued weight function `w`. -/
theorem reflected_moment_eq_conj {w : ℕ → ℂ} {N d r : ℕ} (hr : r ≤ d)
    (hw : ∀ x ∈ range N, (starRingEnd ℂ) (w x) = w x) {z : ℂ}
    (hz : z * (starRingEnd ℂ z) = 1) (hzd : z ^ d = 1) :
    (∑ x ∈ range N, w x * z ^ ((d - r) * x))
      = (starRingEnd ℂ) (∑ x ∈ range N, w x * z ^ (r * x)) := by
  rw [conj_sum_pow_real N w hw z r]
  exact Finset.sum_congr rfl (fun x _ => by rw [pow_sub_eq_conj_pow hz hzd hr])

/-- Consequently: `P_r = 0` and `P_{d-r} = 0` are equivalent for a real-valued weight function --
a conjugate pair of frequencies is one complex constraint, not two. -/
theorem vanish_at_r_iff_vanish_at_reflected {w : ℕ → ℂ} {N d r : ℕ} (hr : r ≤ d)
    (hw : ∀ x ∈ range N, (starRingEnd ℂ) (w x) = w x) {z : ℂ}
    (hz : z * (starRingEnd ℂ z) = 1) (hzd : z ^ d = 1) :
    (∑ x ∈ range N, w x * z ^ (r * x)) = 0
      ↔ (∑ x ∈ range N, w x * z ^ ((d - r) * x)) = 0 := by
  rw [reflected_moment_eq_conj hr hw hz hzd, map_eq_zero]

/-- The self-paired case `r = d - r`: the moment is automatically real, so the constraint
`P_r = 0` is a single real equation, not two. -/
theorem self_paired_moment_real {w : ℕ → ℂ} {N d r : ℕ} (hr : r ≤ d) (hself : d - r = r)
    (hw : ∀ x ∈ range N, (starRingEnd ℂ) (w x) = w x) {z : ℂ}
    (hz : z * (starRingEnd ℂ z) = 1) (hzd : z ^ d = 1) :
    (starRingEnd ℂ) (∑ x ∈ range N, w x * z ^ (r * x)) = ∑ x ∈ range N, w x * z ^ (r * x) := by
  have h := reflected_moment_eq_conj (w := w) (N := N) (d := d) (r := r) hr hw hz hzd
  rw [hself] at h
  exact h.symm

end ThreePrimesConjugatePairRedundancyM105
