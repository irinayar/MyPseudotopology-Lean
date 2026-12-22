import Mathlib.Data.ZMod.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# ThreePrimesCyclicIdentityM86: the cyclic interleaving identity behind a sharper mass-lemma
constant (`ThreePrimesIV.tex`, §5.6, Proposition "a cyclic interleaving identity, and its halving
of the mass-lemma constant")

Claude, Monday 2026-12-21 (Phoenix).  For a finite cyclic index set and reals `a i`, `b i`,
`2 * |∑ (b i - a i)| ≤ ∑ (|b i - a i| + |a (i + 1) - b i|)`.  An elementary consequence of the
telescoping identity `∑ (a (i + 1) - a i) = 0` (summing over a finite cyclic group, via the
bijection `i ↦ i + 1`) and the triangle inequality; no hypothesis beyond finiteness of the index
type is needed, and the statement needs neither integers nor a computer search (ChatGPT's own
submitted certificate, Hourly1747R01, proves an integer version via a Lean import not available
here; this module proves the real version directly, which is both more general and simpler).

This is the identity behind Proposition 5.14 of `ThreePrimesIV.tex` (ChatGPT's finding, batch
Hourly1747, "R01", 21 December 2026). The application to coset sums of a unimodal window, and the
sub-sampling-preserves-unimodality step that gets from there to the article's actual
`|L_i - L_j| ≤ s_*` bound, are not formalised here, exactly as the passage from an elementary core
to the article's own construction is left unformalised elsewhere in this project.

No `sorry`, no new axiom.
-/

namespace ThreePrimesCyclicIdentityM86

/-- The cyclic interleaving identity: for any `n > 0` and any `a b : ZMod n → ℝ`,
`2 * |∑ i, (b i - a i)| ≤ ∑ i, (|b i - a i| + |a (i + 1) - b i|)`. -/
theorem cyclic_interleave {n : ℕ} [NeZero n] (a b : ZMod n → ℝ) :
    2 * |∑ i, (b i - a i)| ≤ ∑ i, (|b i - a i| + |a (i + 1) - b i|) := by
  have hshift : ∑ i : ZMod n, a (i + 1) = ∑ i : ZMod n, a i :=
    Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) a
  have htele : ∑ i : ZMod n, (a (i + 1) - a i) = 0 := by
    rw [Finset.sum_sub_distrib, hshift, sub_self]
  have hsum : (∑ i : ZMod n, (b i - a i)) + ∑ i : ZMod n, (a (i + 1) - b i)
      = ∑ i : ZMod n, (a (i + 1) - a i) := by
    rw [← Finset.sum_add_distrib]
    congr 1; funext i; ring
  rw [htele] at hsum
  have hu : (∑ i : ZMod n, (b i - a i)) - ∑ i : ZMod n, (a (i + 1) - b i)
      = 2 * ∑ i : ZMod n, (b i - a i) := by linarith [hsum]
  have hdiff : (∑ i : ZMod n, (b i - a i)) - ∑ i : ZMod n, (a (i + 1) - b i)
      = ∑ i : ZMod n, ((b i - a i) - (a (i + 1) - b i)) := by
    simp only [Finset.sum_sub_distrib]
  rw [hdiff] at hu
  have habs : ∀ i : ZMod n, |(b i - a i) - (a (i + 1) - b i)|
      ≤ |b i - a i| + |a (i + 1) - b i| := by
    intro i
    set x := b i - a i
    set y := a (i + 1) - b i
    rw [abs_le]
    constructor <;> nlinarith [neg_abs_le x, le_abs_self x, neg_abs_le y, le_abs_self y]
  have hbound : |∑ i : ZMod n, ((b i - a i) - (a (i + 1) - b i))|
      ≤ ∑ i : ZMod n, (|b i - a i| + |a (i + 1) - b i|) :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum (fun i _ => habs i))
  rw [hu] at hbound
  have h2 : |(2:ℝ) * ∑ i : ZMod n, (b i - a i)| = 2 * |∑ i : ZMod n, (b i - a i)| := by
    rw [abs_mul]; norm_num
  rw [h2] at hbound
  linarith [hbound]

end ThreePrimesCyclicIdentityM86
