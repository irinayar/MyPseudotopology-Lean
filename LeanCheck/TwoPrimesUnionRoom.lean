import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# TwoPrimes: the rule of joining in the example with the room of a union

Section 5.2 of TwoPrimesVI.  Three sets `A₁, A₂, A₃` of bases with exponents `λ₁, λ₂, λ₃`, the union `A₁ ∪ A₂` with
exponent `λ₁₂`, the unions of `A₃` with `A₁` or `A₂` and the union of all with exponent at most `0`.  The rates of the
rooms are `c, c, b` for the three sets and `e` for `A₁ ∪ A₂`, with `δ < c ≤ e ≤ b < ω`, where
`δ = λ₁ + λ₂ - λ₁₂ - R` and `ω = λ₁₂ + λ₃ - R`.

The value of a partition of the sets, with the numbers `r_B = R + c_B`, is
`∑ λ(∪G) - ∑ max_G r + max r`.  We check which partition the rule takes first, that the finest partition of the
two sets `A₁ ∪ A₂`, `A₃` is then strictly the best, and that the exponent is `ω - e`.
No hypothesis beyond the stated inequalities is used.
-/

namespace TwoPrimesFlag

/-- Value of the finest partition of three sets. -/
noncomputable def fin3 (l1 l2 l3 r1 r2 r3 : ℝ) : ℝ :=
  l1 + l2 + l3 - (r1 + r2 + r3) + max (max r1 r2) r3

/-- Value of the partition which joins two sets (union exponent `lJ`, numbers `ri`, `rj`) and leaves the
third (exponent `lK`, number `rk`). -/
noncomputable def join3 (lJ lK ri rj rk : ℝ) : ℝ :=
  lJ + lK - (max ri rj + rk) + max (max ri rj) rk

/-- Value of the finest partition of two sets. -/
noncomputable def fin2 (l1 l2 r1 r2 : ℝ) : ℝ := l1 + l2 - (r1 + r2) + max r1 r2

theorem union_room (l1 l2 l3 l12 lall R c e b : ℝ) (hR : 1 < R) (h1 : l1 ≤ 1) (h2 : l2 ≤ 1)
    (hc0 : 0 ≤ c) (hδ : l1 + l2 - l12 - R < c) (hce : c ≤ e) (heb : e ≤ b)
    (hω : b < l12 + l3 - R) (hall : lall ≤ 0) :
    -- the finest partition of the three sets
    fin3 l1 l2 l3 (R + c) (R + c) (R + b) = l1 + l2 + l3 - 2 * R - 2 * c ∧
    -- the partition which joins `A₁` and `A₂`
    join3 l12 l3 (R + c) (R + c) (R + b) = l12 + l3 - R - c ∧
    -- it beats the finest one by `c - δ > 0`
    join3 l12 l3 (R + c) (R + c) (R + b) - fin3 l1 l2 l3 (R + c) (R + c) (R + b) =
      c - (l1 + l2 - l12 - R) ∧
    0 < join3 l12 l3 (R + c) (R + c) (R + b) - fin3 l1 l2 l3 (R + c) (R + c) (R + b) ∧
    -- the partitions which join `A₃` with `A₁` or with `A₂` have a negative value
    (join3 0 l2 (R + c) (R + b) (R + c) < 0 ∧ join3 0 l1 (R + c) (R + b) (R + c) < 0) ∧
    -- and the partition into one set has a smaller value
    lall < join3 l12 l3 (R + c) (R + c) (R + b) ∧
    -- the second stage: the finest partition of `A₁ ∪ A₂` and `A₃` is strictly the best
    fin2 l12 l3 (R + e) (R + b) = l12 + l3 - R - e ∧ lall < fin2 l12 l3 (R + e) (R + b) := by
  have hmax1 : max (R + c) (R + c) = R + c := max_self _
  have hmax2 : max (R + c) (R + b) = R + b := max_eq_right (by linarith)
  have hmax3 : max (R + e) (R + b) = R + b := max_eq_right (by linarith)
  have hmax4 : max (R + c) (R + b) = R + b := hmax2
  have hmax5 : max (R + b) (R + c) = R + b := max_eq_left (by linarith)
  have hmax6 : max (R + c) (R + c) = R + c := hmax1
  have e1 : fin3 l1 l2 l3 (R + c) (R + c) (R + b) = l1 + l2 + l3 - 2 * R - 2 * c := by
    unfold fin3
    rw [hmax1, max_eq_right (show R + c ≤ R + b by linarith)]
    ring
  have e2 : join3 l12 l3 (R + c) (R + c) (R + b) = l12 + l3 - R - c := by
    unfold join3
    rw [hmax1, max_eq_right (show R + c ≤ R + b by linarith)]
    ring
  have e3 : join3 0 l2 (R + c) (R + b) (R + c) = l2 - R - c := by
    unfold join3
    rw [hmax2, max_eq_left (show R + b ≥ R + c by linarith)]
    ring
  have e4 : join3 0 l1 (R + c) (R + b) (R + c) = l1 - R - c := by
    unfold join3
    rw [hmax2, max_eq_left (show R + b ≥ R + c by linarith)]
    ring
  have e5 : fin2 l12 l3 (R + e) (R + b) = l12 + l3 - R - e := by
    unfold fin2
    rw [hmax3]
    ring
  refine ⟨e1, e2, ?_, ?_, ⟨?_, ?_⟩, ?_, e5, ?_⟩
  · rw [e1, e2]; ring
  · rw [e1, e2]; linarith
  · rw [e3]; linarith
  · rw [e4]; linarith
  · rw [e2]; linarith
  · rw [e5]; linarith

/-- The exponent: along the sequence of the rule, `V = ω - e`, and it is positive. -/
theorem union_room_exponent (l12 l3 R e b : ℝ) (heb : e ≤ b) (hω : b < l12 + l3 - R) :
    fin2 l12 l3 (R + e) (R + b) = (l12 + l3 - R) - e ∧ 0 < (l12 + l3 - R) - e := by
  unfold fin2
  rw [max_eq_right (show R + e ≤ R + b by linarith)]
  constructor <;> linarith

/-- `max` commutes with adding a constant. -/
theorem sup'_add_const {ι : Type*} [Fintype ι] [Nonempty ι] (c : ι → ℝ) (R : ℝ) :
    Finset.univ.sup' Finset.univ_nonempty (fun i => R + c i) =
      R + Finset.univ.sup' Finset.univ_nonempty c := by
  apply le_antisymm
  · apply Finset.sup'_le
    intro i _
    have := Finset.le_sup' c (Finset.mem_univ i)
    linarith
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty c
    rw [hi]
    exact Finset.le_sup' (fun j => R + c j) (Finset.mem_univ i)

/-- Corollary on the first step of the rule: when no joining happens, the value of the finest partition of `m`
sets with exponents `l i` and rates `c i` is `E - (∑ c - max c)`, with `E = ∑ l - (m - 1) R`. -/
theorem finest_value {ι : Type*} [Fintype ι] [Nonempty ι] (l c : ι → ℝ) (R : ℝ) :
    ∑ i, l i - ∑ i, (R + c i) + Finset.univ.sup' Finset.univ_nonempty (fun i => R + c i) =
      (∑ i, l i - ((Fintype.card ι : ℝ) - 1) * R) -
        (∑ i, c i - Finset.univ.sup' Finset.univ_nonempty c) := by
  rw [sup'_add_const, Finset.sum_add_distrib]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

end TwoPrimesFlag
