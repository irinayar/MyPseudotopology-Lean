import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# ThreePrimesDigitSumInjM95: a sparse base-p digit sum determines its own digits
(`ThreePrimesIV.tex`, §5.9, Remark "a second, more explicit construction via a product of
geometric factors", after Corollary "the minimum support needed to cancel only some orders")

Claude, Wednesday 2026-12-23 (Phoenix). Formalises the combinatorial fact underlying the remark's
own claim that expanding the product `G(X) = ∏_{s∈S}(∑_{j<p} X^{j p^{s-1}})` by unique base-`p`
digit representation gives every coefficient of `G` equal to `0` or `1` ("no two choices of digits
collide"): for a prime-power base `p ≥ 2` and ANY finite set `S` of digit positions (not required to
be an interval or sorted), two digit-assignments `c, c' : ℕ → Fin p` that produce the same weighted
sum `∑_{s∈S} c(s)·p^s` must agree at every position in `S`. This is exactly injectivity of the
"evaluate the chosen digits at their own positions" map, the fact that makes the product's `p^{|S|}`
terms land at `p^{|S|}` genuinely distinct exponents with no collision.

Proved by induction removing the largest element of `S` at each step (`Finset.induction_on_max`),
bounding the combined contribution of all smaller positions by a classical geometric-sum identity
(`geom_sum_mul`) and showing it can never reach a whole extra unit at the top position.

No `sorry`, no new axiom.
-/

namespace ThreePrimesDigitSumInjM95

open Finset

/-- The weighted sum of all positions below `a` is less than `p^a` itself, provided every digit
is bounded by `p - 1` -- a standard geometric-series bound (`geom_sum_mul`), applied to digits
drawn from an arbitrary subset `s ⊆ range a` rather than the whole interval. -/
theorem sum_lt_pow {p : ℕ} (hp : 2 ≤ p) (a : ℕ) (s : Finset ℕ) (hs : s ⊆ range a) :
    ((p : ℤ) - 1) * ∑ x ∈ s, (p : ℤ) ^ x < (p : ℤ) ^ a := by
  have hnn : ∀ x ∈ range a, (0:ℤ) ≤ (p:ℤ)^x := fun x _ => by positivity
  have hmono : ∑ x ∈ s, (p:ℤ)^x ≤ ∑ x ∈ range a, (p:ℤ)^x :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (fun x hx _ => hnn x hx)
  have hgeom : (∑ x ∈ range a, (p:ℤ)^x) * ((p:ℤ) - 1) = (p:ℤ)^a - 1 := geom_sum_mul (p:ℤ) a
  have hstep : ((p:ℤ) - 1) * ∑ x ∈ s, (p:ℤ)^x ≤ (p:ℤ)^a - 1 := by
    have h1 : ((p:ℤ) - 1) * ∑ x ∈ s, (p:ℤ)^x ≤ ((p:ℤ) - 1) * ∑ x ∈ range a, (p:ℤ)^x := by
      apply mul_le_mul_of_nonneg_left hmono
      have : (2:ℤ) ≤ (p:ℤ) := by exact_mod_cast hp
      linarith
    rw [mul_comm ((p:ℤ)-1)] at h1
    linarith [hgeom]
  linarith

/-- Two digit-assignments agreeing on a weighted sum over any finite set of positions must agree
at every position in that set. -/
theorem digitSum_inj {p : ℕ} (hp : 2 ≤ p) (c c' : ℕ → Fin p) :
    ∀ S : Finset ℕ, (∑ s ∈ S, (c s : ℤ) * (p : ℤ) ^ s = ∑ s ∈ S, (c' s : ℤ) * (p : ℤ) ^ s) →
      ∀ t ∈ S, c t = c' t := by
  intro S
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert a s0 hlt ih =>
    intro heq t ht
    have hanot : a ∉ s0 := fun h => absurd (hlt a h) (lt_irrefl a)
    rw [Finset.sum_insert hanot, Finset.sum_insert hanot] at heq
    have hca : c a = c' a := by
      by_contra hne
      have hdne : (c a : ℤ) - (c' a : ℤ) ≠ 0 := by
        intro h0
        apply hne
        have : (c a : ℤ) = (c' a : ℤ) := by linarith
        exact Fin.ext (by exact_mod_cast this)
      have hrest : (c a : ℤ) * (p:ℤ)^a - (c' a : ℤ) * (p:ℤ)^a
          = ∑ s ∈ s0, (c' s : ℤ) * (p:ℤ)^s - ∑ s ∈ s0, (c s : ℤ) * (p:ℤ)^s := by linarith
      have hbound : ((c a : ℤ) - (c' a : ℤ)) * (p:ℤ)^a
          = ∑ s ∈ s0, ((c' s : ℤ) - (c s : ℤ)) * (p:ℤ)^s := by
        have hexpand : ∑ s ∈ s0, ((c' s : ℤ) - (c s : ℤ)) * (p:ℤ)^s
            = ∑ s ∈ s0, (c' s : ℤ) * (p:ℤ)^s - ∑ s ∈ s0, (c s : ℤ) * (p:ℤ)^s := by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun s _ => by ring)
        rw [hexpand]; linarith [hrest]
      have hdigit : ∀ s ∈ s0, |((c' s : ℤ) - (c s : ℤ)) * (p:ℤ)^s| ≤ ((p:ℤ)-1) * (p:ℤ)^s := by
        intro s _
        have h1 : |(c' s : ℤ) - (c s : ℤ)| ≤ (p:ℤ) - 1 := by
          have hcs : (0:ℤ) ≤ (c s : ℤ) ∧ (c s : ℤ) ≤ (p:ℤ) - 1 :=
            ⟨by positivity, by have := (c s).isLt; omega⟩
          have hcs' : (0:ℤ) ≤ (c' s : ℤ) ∧ (c' s : ℤ) ≤ (p:ℤ) - 1 :=
            ⟨by positivity, by have := (c' s).isLt; omega⟩
          rw [abs_le]; constructor <;> linarith [hcs.1, hcs.2, hcs'.1, hcs'.2]
        calc |((c' s : ℤ) - (c s : ℤ)) * (p:ℤ)^s|
            = |(c' s : ℤ) - (c s : ℤ)| * (p:ℤ)^s := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ (p:ℤ)^s)]
          _ ≤ ((p:ℤ)-1) * (p:ℤ)^s := by
              apply mul_le_mul_of_nonneg_right h1; positivity
      have hsumbound : |∑ s ∈ s0, ((c' s : ℤ) - (c s : ℤ)) * (p:ℤ)^s|
          ≤ ∑ s ∈ s0, ((p:ℤ)-1) * (p:ℤ)^s := by
        calc |∑ s ∈ s0, ((c' s : ℤ) - (c s : ℤ)) * (p:ℤ)^s|
            ≤ ∑ s ∈ s0, |((c' s : ℤ) - (c s : ℤ)) * (p:ℤ)^s| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ s ∈ s0, ((p:ℤ)-1) * (p:ℤ)^s := Finset.sum_le_sum hdigit
      have hs0sub : s0 ⊆ range a := fun x hx => Finset.mem_range.mpr (hlt x hx)
      have hfinal : ∑ s ∈ s0, ((p:ℤ)-1) * (p:ℤ)^s = ((p:ℤ)-1) * ∑ s ∈ s0, (p:ℤ)^s := by
        rw [Finset.mul_sum]
      have hlt2 : ((p:ℤ)-1) * ∑ s ∈ s0, (p:ℤ)^s < (p:ℤ)^a := sum_lt_pow hp a s0 hs0sub
      have : |((c a : ℤ) - (c' a : ℤ))| * (p:ℤ)^a < (p:ℤ)^a := by
        calc |((c a : ℤ) - (c' a : ℤ))| * (p:ℤ)^a
            = |((c a : ℤ) - (c' a : ℤ)) * (p:ℤ)^a| := by
              rw [abs_mul, abs_of_nonneg (by positivity : (0:ℤ) ≤ (p:ℤ)^a)]
          _ = |∑ s ∈ s0, ((c' s : ℤ) - (c s : ℤ)) * (p:ℤ)^s| := by rw [hbound]
          _ ≤ ∑ s ∈ s0, ((p:ℤ)-1) * (p:ℤ)^s := hsumbound
          _ = ((p:ℤ)-1) * ∑ s ∈ s0, (p:ℤ)^s := hfinal
          _ < (p:ℤ)^a := hlt2
      have hppos : (0:ℤ) < (p:ℤ)^a := by positivity
      have hlt1 : |(c a : ℤ) - (c' a : ℤ)| < 1 := by
        have h2 : |(c a:ℤ)-(c' a:ℤ)| * (p:ℤ)^a < 1 * (p:ℤ)^a := by linarith [this]
        exact lt_of_mul_lt_mul_right h2 (le_of_lt hppos)
      have habs0 : |(c a : ℤ) - (c' a : ℤ)| = 0 := by
        have hnn := abs_nonneg ((c a:ℤ) - (c' a:ℤ))
        omega
      exact hdne (abs_eq_zero.mp habs0)
    rcases Finset.mem_insert.mp ht with h | h
    · rw [h]; exact hca
    · have heq2 : ∑ s ∈ s0, (c s : ℤ) * (p:ℤ)^s = ∑ s ∈ s0, (c' s : ℤ) * (p:ℤ)^s := by
        have hcaeq : (c a : ℤ) = (c' a : ℤ) := by exact_mod_cast congrArg (Fin.val) hca
        have hprod : (c a : ℤ) * (p:ℤ)^a = (c' a : ℤ) * (p:ℤ)^a := by rw [hcaeq]
        linarith [heq, hprod]
      exact ih heq2 t h

end ThreePrimesDigitSumInjM95
