import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Algebra.BigOperators.Intervals

/-!
# ThreePrimesPowerBlockSuffM92: the sufficiency half of the block-equality criterion
(`ThreePrimesIV.tex`, §5.9, Corollary "the prime-power generalisation")

Claude, Wednesday 2026-12-23 (Phoenix). Continues `ThreePrimesPowerBlockM88` (which formalised only
that the article's own `F(X) = ∑_{k<p} X^(k*m)` equals the `p^(n+1)`-th cyclotomic polynomial)
towards the corollary's full criterion: `B(z) = 0` for a polynomial `B` at a primitive
`p^(n+1)`-th root of unity `z` iff `B`'s coefficients are periodic with period `m = p^n` (i.e.
`b (i + k*m) = b i` for every `i < m`, `k < p`). This module formalises the "if" (sufficiency)
direction: periodic coefficients force `B(z) = 0`, via a general-purpose sum-reindexing lemma
(splitting a sum over `range (p*m)` into nested sums over `range p` and `range m`) and the
observation that `B` then factors as `(a degree-`<m` polynomial) * F`, which vanishes at `z` since
`F` does.

The harder "only if" (necessity) direction -- that `B(z) = 0` forces the periodicity -- needs the
same minimal-polynomial/divisibility machinery as `ThreePrimesGridRigidityM87`, combined with
matching coefficients of a polynomial product via the same reindexing lemma; not attempted in this
module, left for a later one.

No `sorry`, no new axiom.
-/

namespace ThreePrimesPowerBlockSuffM92

open Finset Polynomial

/-- General-purpose sum-reindexing lemma: a sum over `range (p * m)` splits into a sum, over
`k < p`, of the sum over `i < m` of the term at `i + k * m`. Proved via the explicit bijection
`n ↦ (n / m, n % m)` between `range (p * m)` and `(range p) ×ˢ (range m)`. -/
theorem sum_range_mul {M : Type*} [AddCommMonoid M] (p m : ℕ) (f : ℕ → M) :
    (∑ n ∈ range (p * m), f n) = ∑ k ∈ range p, ∑ i ∈ range m, f (i + k * m) := by
  rcases Nat.eq_zero_or_pos m with hm0 | hm0
  · subst hm0; simp
  rw [← Finset.sum_product']
  have hkey : ∀ n : ℕ, n % m + n / m * m = n := fun n => Nat.mod_add_div' n m
  refine Finset.sum_nbij' (fun n => (n / m, n % m)) (fun x => x.2 + x.1 * m) ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_range] at hn
    simp only [Finset.mem_product, Finset.mem_range]
    refine ⟨?_, Nat.mod_lt n hm0⟩
    by_contra hcon
    push_neg at hcon
    have : n / m * m ≥ p * m := Nat.mul_le_mul_right m hcon
    have := hkey n
    omega
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    simp only [Finset.mem_range]
    calc x.2 + x.1 * m < m + x.1 * m := by omega
    _ = (x.1 + 1) * m := by ring
    _ ≤ p * m := Nat.mul_le_mul_right m hx.1
  · intro n _
    simp only
    exact hkey n
  · intro x hx
    simp only [Finset.mem_product, Finset.mem_range] at hx
    have h1 : (x.2 + x.1 * m) / m = x.1 := by
      rw [Nat.add_mul_div_right _ _ hm0, Nat.div_eq_of_lt hx.2, zero_add]
    have h2 : (x.2 + x.1 * m) % m = x.2 := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx.2]
    exact Prod.ext h1 h2
  · intro n _
    simp only
    exact congrArg f (hkey n).symm

/-- Sufficiency: if the coefficients `b` are periodic with period `m` (`b (i + k*m) = b i` for
every `i < m`, `k < p`), then the polynomial `∑_{n < p*m} b n • X^n` vanishes at any root `z` of
`F(X) = ∑_{k<p} X^(k*m)` -- in particular at a primitive `p^(n+1)`-th root of unity, since `F`
equals the `p^(n+1)`-th cyclotomic polynomial (`ThreePrimesPowerBlockM88.geomF_eq_cyclotomic`) and
every such root is a root of its own cyclotomic polynomial. -/
theorem sufficiency {p m : ℕ} (b : ℕ → ℚ) (hb : ∀ i < m, ∀ k < p, b (i + k * m) = b i)
    {z : ℂ} (hz : Polynomial.aeval z (∑ k ∈ range p, (X : Polynomial ℚ) ^ (k * m)) = 0) :
    Polynomial.aeval z (∑ n ∈ range (p * m), b n • (X : Polynomial ℚ) ^ n) = 0 := by
  have hsplit : (∑ n ∈ range (p * m), b n • (X : Polynomial ℚ) ^ n)
      = (∑ i ∈ range m, b i • (X : Polynomial ℚ) ^ i) *
          (∑ k ∈ range p, (X : Polynomial ℚ) ^ (k * m)) := by
    rw [sum_range_mul p m (fun n => b n • (X : Polynomial ℚ) ^ n),
        Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    simp only [Finset.mem_range] at hi
    refine Finset.sum_congr rfl (fun k hk => ?_)
    simp only [Finset.mem_range] at hk
    rw [hb i hi k hk, pow_add, smul_mul_assoc]
  rw [hsplit, map_mul, hz, mul_zero]

end ThreePrimesPowerBlockSuffM92
