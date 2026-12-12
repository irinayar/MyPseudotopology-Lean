import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import LeanCheck.ThreePrimesChainsM74
import LeanCheck.ThreePrimesWindowM75

/-!
# ThreePrimesLevelsWindowM77: from the chains of levels `p ^ (j ^ 2)` to the window outside the zones of order 0

Claude, Friday 2026-12-11 (Phoenix).  This module joins `ThreePrimesChainsM74` (chains of linked levels
`p ^ (j ^ 2)` of the three bases have at most three elements beyond a cutoff `Q0`) with
`ThreePrimesWindowM75` (the window argument for an abstract enumeration of the levels with the
broken-link property).

* `broken_link`: for a strictly increasing enumeration `lev p b j` of levels (the `i`-th level is
  `(p (b i)) ^ (j i ^ 2)`) with `Q0 < lev p b j i` from `N0` on, among the three links
  `i, i + 1, i + 2` at least one is broken, `ρ * lev j' < lev (j' + 1)`: otherwise the four levels
  `i, ..., i + 3` would form a chain of four elements, against `chain_le_three`.
* `window_levels`: if moreover the enumeration is unbounded and contains every level `p c ^ (a ^ 2)`,
  then for every `K > ρ ^ 3` there is `x0` such that every window `(x, K x]`, `x >= x0`, contains a
  number `y` which lies in no zone of order `0`, `[r q, (1 - r) q]`, of any level `q = p c ^ (a ^ 2)`.

This is part (b) of the proposition on chains of dead zones of order `0`, for the actual levels, from
the modules M74 and M75.  The evaluation of the cutoff `Q0 = q_0(r)` (the hypothesis `hQ0`) and part
(c) (the integer window, the gap bound by the theorem of Matveev) are not formalised here.
No `sorry`, no new axiom.
-/

namespace ThreePrimesLevelsWindowM77

open ThreePrimesChainsM74 ThreePrimesWindowM75

theorem broken_link {ρ Q0 : ℝ} (hρ : 1 ≤ ρ) (p : Fin 3 → ℕ) (hp : ∀ c, 2 ≤ p c)
    (hQ0 : ∀ (c : Fin 3) (a : ℕ), 1 ≤ a → ((p c : ℕ) : ℝ) ^ (2 * a + 1) ≤ ρ ^ 3 →
      ((p c : ℕ) : ℝ) ^ (a ^ 2) ≤ Q0)
    (b : ℕ → Fin 3) (j : ℕ → ℕ) (hj : ∀ i, 1 ≤ j i)
    (hinc : ∀ i, lev p b j i < lev p b j (i + 1))
    (N0 : ℕ) (hN0 : ∀ i, N0 ≤ i → Q0 < lev p b j i) :
    ∀ i, N0 ≤ i → ∃ j', i ≤ j' ∧ j' ≤ i + 2 ∧ ρ * lev p b j j' < lev p b j (j' + 1) := by
  intro i hi
  by_contra hcon
  have hcon' : ∀ j', i ≤ j' → j' ≤ i + 2 → lev p b j (j' + 1) ≤ ρ * lev p b j j' :=
    fun j' h1 h2 => not_lt.mp (fun h => hcon ⟨j', h1, h2, h⟩)
  have hlink : ∀ k, k + 1 < 4 →
      lev p (fun k => b (i + k)) (fun k => j (i + k)) (k + 1) ≤
        ρ * lev p (fun k => b (i + k)) (fun k => j (i + k)) k := by
    intro k hk
    exact hcon' (i + k) (by omega) (by omega)
  have hinc' : ∀ k, k + 1 < 4 →
      lev p (fun k => b (i + k)) (fun k => j (i + k)) k <
        lev p (fun k => b (i + k)) (fun k => j (i + k)) (k + 1) := by
    intro k _
    exact hinc (i + k)
  have h4 := chain_le_three hρ p hp hQ0 4 (fun k => b (i + k)) (fun k => j (i + k))
    (fun k => hj (i + k)) hinc' hlink (fun _ => hN0 i hi)
  exact absurd h4 (by norm_num)

theorem window_levels (r ρ K Q0 : ℝ) (p : Fin 3 → ℕ) (hp : ∀ c, 2 ≤ p c)
    (hQ0 : ∀ (c : Fin 3) (a : ℕ), 1 ≤ a → ((p c : ℕ) : ℝ) ^ (2 * a + 1) ≤ ρ ^ 3 →
      ((p c : ℕ) : ℝ) ^ (a ^ 2) ≤ Q0)
    (b : ℕ → Fin 3) (j : ℕ → ℕ) (hj : ∀ i, 1 ≤ j i)
    (hinc : ∀ i, lev p b j i < lev p b j (i + 1))
    (htop : ∀ M : ℝ, ∃ i, M < lev p b j i)
    (hall : ∀ (c : Fin 3) (a : ℕ), 1 ≤ a → ∃ i, lev p b j i = ((p c : ℕ) : ℝ) ^ (a ^ 2))
    (hr : 0 < r) (hρ : 1 < ρ) (hrρ : r * (1 + ρ) = 1) (hK : ρ ^ 3 < K) :
    ∃ x0 : ℝ, ∀ x, x0 ≤ x → ∃ y, x < y ∧ y ≤ K * x ∧
      ∀ (c : Fin 3) (a : ℕ), 1 ≤ a →
        ¬ (r * ((p c : ℕ) : ℝ) ^ (a ^ 2) ≤ y ∧ y ≤ (1 - r) * ((p c : ℕ) : ℝ) ^ (a ^ 2)) := by
  have hmono : StrictMono (lev p b j) := strictMono_nat_of_lt_succ hinc
  have hpos : ∀ i, 0 < lev p b j i := by
    intro i
    unfold lev
    have h2 : (2 : ℝ) ≤ ((p (b i) : ℕ) : ℝ) := by exact_mod_cast hp (b i)
    exact pow_pos (by linarith) _
  obtain ⟨i0, hi0⟩ := htop Q0
  have hN0 : ∀ i, i0 ≤ i → Q0 < lev p b j i := fun i hi =>
    lt_of_lt_of_le hi0 (hmono.monotone hi)
  have hbl := broken_link hρ.le p hp hQ0 b j hj hinc i0 hN0
  obtain ⟨x0, hx0⟩ := window r ρ K (lev p b j) hr hρ hrρ hpos hmono htop i0 hbl hK
  refine ⟨x0, fun x hx => ?_⟩
  obtain ⟨y, hy1, hy2, hfree⟩ := hx0 x hx
  refine ⟨y, hy1, hy2, fun c a ha h => ?_⟩
  obtain ⟨i, hi⟩ := hall c a ha
  exact hfree i (by rw [hi]; exact h)

end ThreePrimesLevelsWindowM77
