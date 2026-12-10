import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Analysis.Convex.Function
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# TwoPrimesVIII: three elementary steps of Theorem C (the corner of type C with zero targets of the pair)

* `rigidity` (Lemma `lem:Cexact`): integers `n₁, n₂`, coprime `b, b'`, `|b' n₁ - b n₂| < 1` give `b' n₁ = b n₂` and `b ∣ n₁`.
* `balanced_lower`, `balanced_attained` (Lemma `lem:Cexact`): for `α, β > 0`, `x ≥ 0` the least value over `u` of
  `max (α |u|) (|x + β u|)` is `x α / (α + β)`.
* `convex_max_const` (proof of Theorem C): a convex function which is at most `f p` on a convex set and `p ± d` lie in the set
  has `f (p ± d) = f p` (the maximum principle used for `1/G`).

Not formalized: the structure of the critical constant (the exponents of the primes in `g'` and `h`), the equidistribution
(Weyl's theorem), and the assembly of Theorem C. No cited theorem is used.
-/

namespace TwoPrimesTypeCQ

/-- Rigidity of the near-solutions of the pair. -/
theorem rigidity (b b' n₁ n₂ : ℤ) (hc : IsCoprime b b') (h : |b' * n₁ - b * n₂| < 1) :
    b' * n₁ = b * n₂ ∧ b ∣ n₁ := by
  have h0 : b' * n₁ - b * n₂ = 0 := by
    have := Int.abs_lt_one_iff.mp h
    exact this
  have h1 : b' * n₁ = b * n₂ := by linarith
  refine ⟨h1, ?_⟩
  have hd : b ∣ b' * n₁ := ⟨n₂, h1⟩
  exact hc.dvd_of_dvd_mul_left hd

/-- Lower bound: both terms at most `s` force `s ≥ x α/(α+β)`. -/
theorem balanced_lower (x α β u s : ℝ) (hα : 0 < α) (hβ : 0 < β)
    (h1 : α * |u| ≤ s) (h2 : |x + β * u| ≤ s) : x * α / (α + β) ≤ s := by
  have h3 : x ≤ |x + β * u| + β * |u| := by
    have := abs_sub (x + β * u) (β * u)
    have e : x + β * u - β * u = x := by ring
    rw [e, abs_mul, abs_of_pos hβ] at this
    have : x ≤ |x| := le_abs_self x
    linarith
  have h4 : β * |u| * α ≤ β * s := by nlinarith [abs_nonneg u]
  rw [div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg u]

/-- The value `x α/(α+β)` is attained. -/
theorem balanced_attained (x α β : ℝ) (hα : 0 < α) (hβ : 0 < β) (hx : 0 ≤ x) :
    ∃ u : ℝ, α * |u| = x * α / (α + β) ∧ |x + β * u| = x * α / (α + β) := by
  refine ⟨-x / (α + β), ?_, ?_⟩
  · have : |-x / (α + β)| = x / (α + β) := by
      rw [abs_div, abs_neg, abs_of_nonneg hx, abs_of_pos (by positivity)]
    rw [this]; field_simp
  · have e : x + β * (-x / (α + β)) = x * α / (α + β) := by field_simp; ring
    rw [e, abs_of_nonneg (by positivity)]

/-- Maximum principle: a convex function which attains its maximum on a convex set at `p`, with `p ± d` in the set,
is constant on `{p + d, p - d}`. -/
theorem convex_max_const {E : Type*} [AddCommGroup E] [Module ℝ E] {s : Set E} {f : E → ℝ}
    (hf : ConvexOn ℝ s f) {p d : E} (h₁ : p + d ∈ s) (h₂ : p - d ∈ s)
    (hmax : ∀ x ∈ s, f x ≤ f p) : f (p + d) = f p ∧ f (p - d) = f p := by
  have hp : p = (1 / 2 : ℝ) • (p + d) + (1 / 2 : ℝ) • (p - d) := by module
  have hc := hf.2 h₁ h₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  rw [← hp] at hc
  have a1 := hmax _ h₁
  have a2 := hmax _ h₂
  simp only [smul_eq_mul] at hc
  constructor <;> linarith

end TwoPrimesTypeCQ
