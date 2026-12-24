import LeanCheck.ThreePrimesQuadFormExpandM97
import LeanCheck.ThreePrimesCrossTermEqM100
import LeanCheck.ThreePrimesVanishIffSupportM102
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# ThreePrimesIdentifiabilityM103: the full support-containment argument, assembled
(`ThreePrimesIV.tex`, §5.9, Lemma "a sparse law is identified by its own first few moments")

Claude, Wednesday 2026-12-23 (Phoenix). The end-to-end assembly of the identifiability lemma's own
hardest step, combining every piece built today: `ThreePrimesQuadFormExpandM97.quadform_expand`,
`ThreePrimesCrossTermEqM100.crossterm_eq`,
`ThreePrimesVanishIffSupportM102.eval_prod_linear_eq_zero_iff`, and the Mathlib facts
`Polynomial.eval_eq_sum_range'`, `Polynomial.natDegree_prod`, `Polynomial.natDegree_X_sub_C`,
`Finset.sum_eq_zero_iff_of_nonneg`, `IsPrimitiveRoot.norm'_eq_one`. Given a sparse real law `p`
supported on `S` (`|S| = k`) and a candidate real law `q` matching `p`'s first `k+1` moments, this
derives `q`'s support is contained in `S` -- the one fact the article's own closing Vandermonde
step (`ThreePrimesVandermondeMomentsM94`) needs as input to conclude `q = p` on `S` (and, since both
are supported there, `q = p` everywhere).

No `sorry`, no new axiom.
-/

namespace ThreePrimesIdentifiabilityM103

open Finset Polynomial ThreePrimesQuadFormExpandM97 ThreePrimesCrossTermEqM100
  ThreePrimesVanishIffSupportM102

/-- The support-containment half of the identifiability lemma, fully assembled: a real-valued
candidate law `q` matching a sparse real law `p`'s first `k+1` moments must itself be supported
within `p`'s own support `S`. -/
theorem support_subset {d k : ℕ} (hk : k < d) {z : ℂ} (hz : IsPrimitiveRoot z d) {S : Finset ℕ}
    (hS : S ⊆ range d) (hSk : S.card = k) {p q : ℕ → ℂ}
    (hpr : ∀ x ∈ range d, (starRingEnd ℂ) (p x) = p x)
    (hqr : ∀ x ∈ range d, (starRingEnd ℂ) (q x) = q x)
    (_hpnn : ∀ x ∈ range d, 0 ≤ (p x).re) (hqnn : ∀ x ∈ range d, 0 ≤ (q x).re)
    (hpS : ∀ x ∈ range d, p x ≠ 0 → x ∈ S)
    (hmatch : ∀ m ≤ k, ∑ x ∈ range d, q x * z ^ (m * x) = ∑ x ∈ range d, p x * z ^ (m * x)) :
    ∀ x ∈ range d, q x ≠ 0 → x ∈ S := by
  -- `z` lies on the unit circle, so `z * conj z = 1`.
  have hzconj : z * (starRingEnd ℂ z) = 1 := by
    have hnorm : ‖z‖ = 1 := hz.norm'_eq_one (by omega)
    have hnsq : Complex.normSq z = 1 := by
      rw [← Complex.norm_mul_self_eq_normSq, hnorm, mul_one]
    rw [Complex.mul_conj, hnsq]; norm_num
  -- The constructed polynomial `f`, its degree, and its evaluation as a coefficient sum.
  set f : Polynomial ℂ := ∏ j ∈ S, (X - C (z ^ j)) with hf
  have hfactor_ne : ∀ j ∈ S, (X - C (z ^ j) : Polynomial ℂ) ≠ 0 := fun j _ => X_sub_C_ne_zero _
  have hfdeg : f.natDegree = k := by
    rw [hf, Polynomial.natDegree_prod _ _ hfactor_ne]
    simp only [Polynomial.natDegree_X_sub_C]
    rw [Finset.sum_const, smul_eq_mul, mul_one, hSk]
  have hfdeg_lt : f.natDegree < k + 1 := by omega
  have heval : ∀ x, f.eval (z ^ x) = ∑ i ∈ range (k + 1), f.coeff i * z ^ (i * x) := by
    intro x
    rw [Polynomial.eval_eq_sum_range' hfdeg_lt]
    exact Finset.sum_congr rfl (fun i _ => by rw [← pow_mul, mul_comm i x])
  -- The quadratic form computed from `q` equals the one computed from `p`.
  have hqp : (∑ x ∈ range d, q x * (f.eval (z ^ x) * (starRingEnd ℂ) (f.eval (z ^ x))))
      = ∑ x ∈ range d, p x * (f.eval (z ^ x) * (starRingEnd ℂ) (f.eval (z ^ x))) := by
    have hqsum := quadform_expand (k + 1) d q f.coeff z
    have hpsum := quadform_expand (k + 1) d p f.coeff z
    simp only [← heval] at hqsum hpsum
    rw [hqsum, hpsum]
    refine Finset.sum_congr rfl (fun i hi => Finset.sum_congr rfl (fun i' hi' => ?_))
    have hik : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hik' : i' ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi')
    rw [crossterm_eq hzconj hpr hqr hmatch hik hik']
  -- The `p`-side quadratic form is `0`: every term vanishes, either because `p x = 0` (outside
  -- `S`) or because `f` vanishes there (inside `S`, by construction).
  have hpzero : (∑ x ∈ range d, p x * (f.eval (z ^ x) * (starRingEnd ℂ) (f.eval (z ^ x)))) = 0 := by
    apply Finset.sum_eq_zero
    intro x hx
    by_cases hxS : x ∈ S
    · have : f.eval (z ^ x) = 0 := (eval_prod_linear_eq_zero_iff hz hS hx).mpr hxS
      rw [this]; ring
    · have hpx0 : p x = 0 := by
        by_contra hpx
        exact hxS (hpS x hx hpx)
      rw [hpx0]; ring
  -- Hence the `q`-side quadratic form is `0` too, and it equals the cast of a real sum of
  -- non-negative terms, so every one of those terms vanishes.
  have hqzero : (∑ x ∈ range d, q x * (f.eval (z ^ x) * (starRingEnd ℂ) (f.eval (z ^ x)))) = 0 := by
    rw [hqp, hpzero]
  have hterm_eq : ∀ y ∈ range d,
      q y * (f.eval (z ^ y) * (starRingEnd ℂ) (f.eval (z ^ y)))
        = (((q y).re * Complex.normSq (f.eval (z ^ y)) : ℝ) : ℂ) := by
    intro y hy
    have hqy_eq : q y = ((q y).re : ℂ) := ((Complex.conj_eq_iff_re).mp (hqr y hy)).symm
    conv_lhs => rw [hqy_eq]
    rw [Complex.mul_conj, Complex.ofReal_mul]
  have hRzero : (∑ y ∈ range d, (q y).re * Complex.normSq (f.eval (z ^ y))) = (0 : ℝ) := by
    have hcast : ((∑ y ∈ range d, (q y).re * Complex.normSq (f.eval (z ^ y)) : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_sum]
      calc (∑ y ∈ range d, (((q y).re * Complex.normSq (f.eval (z ^ y)) : ℝ) : ℂ))
          = ∑ y ∈ range d, q y * (f.eval (z ^ y) * (starRingEnd ℂ) (f.eval (z ^ y))) :=
            Finset.sum_congr rfl (fun y hy => (hterm_eq y hy).symm)
        _ = 0 := hqzero
    exact_mod_cast hcast
  have hRnn : ∀ y ∈ range d, 0 ≤ (q y).re * Complex.normSq (f.eval (z ^ y)) :=
    fun y hy => mul_nonneg (hqnn y hy) (Complex.normSq_nonneg _)
  have hReach := (Finset.sum_eq_zero_iff_of_nonneg hRnn).mp hRzero
  intro x hx hqx0
  by_contra hxS
  have hq_re_pos : 0 < (q x).re := lt_of_le_of_ne (hqnn x hx) (by
    intro hcon
    apply hqx0
    have him0 : (q x).im = 0 := by
      have heq := hqr x hx
      rw [Complex.ext_iff] at heq
      have h2 := heq.2
      simp only [Complex.conj_im] at h2
      linarith
    exact Complex.ext hcon.symm him0)
  have hfxx0 : f.eval (z ^ x) ≠ 0 :=
    fun hcon => hxS ((eval_prod_linear_eq_zero_iff hz hS hx).mp hcon)
  have hnsq_pos : 0 < Complex.normSq (f.eval (z ^ x)) := Complex.normSq_pos.mpr hfxx0
  exact absurd (hReach x hx) (ne_of_gt (mul_pos hq_re_pos hnsq_pos))

end ThreePrimesIdentifiabilityM103
