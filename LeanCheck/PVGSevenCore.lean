import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.IntervalCases

/-!
# Two combinatorial lemmas underlying `PVGseven.tex` Section 3

Formalizes the two elementary facts that drive, respectively, the odd-cycle
frequency thread (`Proposition~\ref{prop:oddcyclethreshold}`,
`Proposition~\ref{prop:unequalcyclerates}`) and the complete-graph/boundary-
schedule thread (`Proposition~\ref{prop:biasedcompletegraph}` onward,
including `Remark~\ref{rem:k5obstruction}` and
`Proposition~\ref{prop:supportlowerbound}`) of `PVGseven.tex`.

Only the two combinatorial cores are formalized here, not the surrounding
probabilistic/frequency-realization machinery (limiting frequencies,
Fréchet-polytope feasibility, Steiner-triple-system constructions, finite
fields and quadratic characters); those are not formalized in this module.
-/

open Finset

/-- **Cyclic change-vector parity** (the necessity half of
`Proposition~\ref{prop:oddcyclethreshold}`'s proof and
`Proposition~\ref{prop:unequalcyclerates}`'s "achievable change-vectors are
exactly the even-weight vectors" step): for any cyclic labeling `l` of
`ZMod m` by `Bool`, the number of indices where consecutive labels differ is
even. The achievability converse (every even-weight pattern arises from some
`l`) is not formalized here. -/
theorem pvgSeven_cycleChange_card_even (m : ℕ) [NeZero m] (l : ZMod m → Bool) :
    Even (Finset.univ.filter (fun i : ZMod m => l i ≠ l (i + 1))).card := by
  classical
  -- Work additively in `ZMod 2`: `f i = 1` if `l i = true`, else `0`.
  set f : ZMod m → ZMod 2 := fun i => if l i then 1 else 0 with hf
  -- The indicator of "`l i ≠ l (i+1)`" equals `f i + f (i+1)` in `ZMod 2`.
  have hind : ∀ i : ZMod m,
      (if l i ≠ l (i + 1) then (1 : ZMod 2) else 0) = f i + f (i + 1) := by
    intro i
    rcases hA : l i <;> rcases hB : l (i + 1) <;> simp [hf, hA, hB] <;> decide
  -- Sum the indicator over the whole cycle; it equals `2 * ∑ f i = 0` in `ZMod 2`,
  -- since `i ↦ i + 1` is a bijection of `ZMod m` onto itself.
  have hshift : ∑ i : ZMod m, f (i + 1) = ∑ i : ZMod m, f i := by
    apply Finset.sum_bijective (fun i => i + 1)
    · exact (Equiv.addRight (1 : ZMod m)).bijective
    · simp
    · intro i _; rfl
  have hsum0 : ∑ i : ZMod m, (if l i ≠ l (i + 1) then (1 : ZMod 2) else 0) = 0 := by
    simp_rw [hind]
    rw [Finset.sum_add_distrib, hshift]
    have h2 : (2 : ZMod 2) = 0 := by decide
    have : ∑ i : ZMod m, f i + ∑ i : ZMod m, f i = 2 * ∑ i : ZMod m, f i := by ring
    rw [this, h2, zero_mul]
  have hcard : ∑ i : ZMod m, (if l i ≠ l (i + 1) then (1 : ZMod 2) else 0)
      = ((Finset.univ.filter (fun i : ZMod m => l i ≠ l (i + 1))).card : ZMod 2) := by
    rw [Finset.sum_boole]
  rw [hcard] at hsum0
  have hdvd : (2 : ℕ) ∣ (Finset.univ.filter (fun i : ZMod m => l i ≠ l (i + 1))).card :=
    (ZMod.natCast_eq_zero_iff _ _).mp hsum0
  exact even_iff_two_dvd.mpr hdvd

/-- **Complete-graph cut bound**: for `j ≤ n`, the number of crossing pairs
`j(n-j)` in a bipartition of `n` labeled points into `j` and `n-j` satisfies
`4·j·(n-j) ≤ n²`, with equality iff `n = 2j`. This is the squeeze argument
behind `Proposition~\ref{prop:biasedcompletegraph}`,
`Remark~\ref{rem:k5obstruction}` (specialized to `n = 5`) and
`Proposition~\ref{prop:supportlowerbound}`. -/
theorem pvgSeven_max_cut_le (n j : ℕ) (hj : j ≤ n) :
    4 * j * (n - j) ≤ n ^ 2 := by
  have hcast : (j : ℤ) + ((n - j : ℕ) : ℤ) = (n : ℤ) := by omega
  have key : 4 * (j : ℤ) * ((n - j : ℕ) : ℤ) ≤ (n : ℤ) ^ 2 := by
    nlinarith [sq_nonneg ((n : ℤ) - 2 * j), hcast]
  exact_mod_cast key

/-- At `n = 5`, no bipartition cuts more than `6` of the `10` pairs (the
pointwise bound underlying `Remark~\ref{rem:k5obstruction}`'s own
`j(5-j) ≤ 6 < 20/3` contradiction). -/
theorem pvgSeven_k5_cut_le_six (j : ℕ) (hj : j ≤ 5) : j * (5 - j) ≤ 6 := by
  interval_cases j <;> decide
