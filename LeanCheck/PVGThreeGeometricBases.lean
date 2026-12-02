import LeanCheck.PVGThreeGeometricIdeal

/-!
# PVGthree, Section 6.4: rational ratio of the logarithms of the bases

For `p, q > 1` with `log p / log q = u / v`, `u, v` positive integers (written `v * log p = u * log q`),
the ideals `𝒢_p` and `𝒢_q` of `PVGThreeGeometricIdeal` coincide. This is the implication
"(c) ⇒ (b)" of Theorem 6.7 of the article, in the form of the equality of the two families, from which
the equality `ϱ_p = ϱ_q` of the PVGs follows (the PVG is defined by the pair `(τ_B, 𝒢_q)`).

Not formalized: the converse (irrational ratio, no inclusion), and the statements about the PVGs.
-/

namespace PVG
namespace Three

/-- If `q > 1` and `v ≥ 1`, then `r = exp (log q / v)` satisfies `r ^ v = q`, and `r ^ u = exp (u log q / v)`. -/
lemma root_pow {q : ℝ} (hq : 0 < q) {v : ℕ} (hv : 1 ≤ v) :
    (Real.exp (Real.log q / v)) ^ v = q := by
  rw [← Real.exp_nat_mul]
  have : (v : ℝ) * (Real.log q / v) = Real.log q := by
    have hv' : (v : ℝ) ≠ 0 := by positivity
    field_simp
  rw [this, Real.exp_log hq]

theorem ideal_eq_of_rational_ratio {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {u v : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (h : (v : ℝ) * Real.log p = u * Real.log q) (A : Set ℝ) :
    InIdeal p A ↔ InIdeal q A := by
  set r : ℝ := Real.exp (Real.log q / v) with hr
  have hqr : r ^ v = q := root_pow hq hv
  have hpr : r ^ u = p := by
    rw [hr, ← Real.exp_nat_mul]
    have hv' : (v : ℝ) ≠ 0 := by positivity
    have : (u : ℝ) * (Real.log q / v) = Real.log p := by
      field_simp
      linarith
    rw [this, Real.exp_log hp]
  rw [← hpr, ← hqr, ← ideal_pow_iff hu A, ← ideal_pow_iff hv A]

/-- The statement of Theorem 6.7 "(c) ⇒ (b)" with the hypotheses `p, q > 1` of the article, as an equality
of families. -/
theorem ideal_family_eq_of_rational_ratio {p q : ℝ} (hp : 1 < p) (hq : 1 < q) {u v : ℕ}
    (hu : 1 ≤ u) (hv : 1 ≤ v) (h : (v : ℝ) * Real.log p = u * Real.log q) :
    {A : Set ℝ | InIdeal p A} = {A : Set ℝ | InIdeal q A} := by
  ext A
  exact ideal_eq_of_rational_ratio (by linarith) (by linarith) hu hv h A

end Three
end PVG
