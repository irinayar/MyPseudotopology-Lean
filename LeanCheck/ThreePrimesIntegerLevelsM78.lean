import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import LeanCheck.ThreePrimesChainsM74
import LeanCheck.ThreePrimesIntegerWindowM76
import LeanCheck.ThreePrimesLevelsWindowM77

/-!
# ThreePrimesIntegerLevelsM78: the integer window of part (c) for the actual levels `p ^ (j ^ 2)`

Claude, Friday 2026-12-11 (Phoenix).  This module joins `ThreePrimesIntegerWindowM76` (the integer window
with shifted zones, for an abstract enumeration with the broken-link property and a gap hypothesis) with
`ThreePrimesLevelsWindowM77` (the broken-link property for the actual levels, from the chains of
`ThreePrimesChainsM74`).

* `integer_window_levels`: let `p : Fin 3 → ℕ` with `p c ≥ 2`, shifts `ts : Fin 3 → ℝ` with
  `0 ≤ ts c ≤ 1` (in the article `ts = (1, 0, 0)` for the bases `(2, 3, 5)`), an enumeration
  `lev p b j i = (p (b i)) ^ (j i ^ 2)` which is strictly increasing, unbounded and in which every pair
  (base `c`, index `a ≥ 1`) occurs (`b i = c`, `j i = a`),
  the cutoff hypothesis of `ThreePrimesChainsM74`, and the gap hypothesis: from some index `N1` on every
  broken link `ρ lev i < lev (i+1)` has `r lev (i+1) - (1 - r) lev i > 2`.  Then for every `K > ρ ^ 3`
  there is `k0` such that for every integer `k ≥ k0` there is an integer `k'` with `k < k' ≤ K k` which
  lies in no shifted zone `[r q + ts c, (1 - r) q + ts c]` of any level `q = p c ^ (a ^ 2)`.

Not in Lean: the evaluation of the cutoff `q_0(r)`, and the gap hypothesis itself (a lower bound for a
linear form in three logarithms, the theorem of Matveev).  No `sorry`, no new axiom.
-/

namespace ThreePrimesIntegerLevelsM78

open ThreePrimesChainsM74 ThreePrimesIntegerWindowM76 ThreePrimesLevelsWindowM77

theorem integer_window_levels (r ρ K Q0 : ℝ) (p : Fin 3 → ℕ) (hp : ∀ c, 2 ≤ p c)
    (ts : Fin 3 → ℝ) (hts0 : ∀ c, 0 ≤ ts c) (hts1 : ∀ c, ts c ≤ 1)
    (hQ0 : ∀ (c : Fin 3) (a : ℕ), 1 ≤ a → ((p c : ℕ) : ℝ) ^ (2 * a + 1) ≤ ρ ^ 3 →
      ((p c : ℕ) : ℝ) ^ (a ^ 2) ≤ Q0)
    (b : ℕ → Fin 3) (j : ℕ → ℕ) (hj : ∀ i, 1 ≤ j i)
    (hinc : ∀ i, lev p b j i < lev p b j (i + 1))
    (htop : ∀ M : ℝ, ∃ i, M < lev p b j i)
    (hall : ∀ (c : Fin 3) (a : ℕ), 1 ≤ a → ∃ i, b i = c ∧ j i = a)
    (N1 : ℕ) (hgap : ∀ i, N1 ≤ i → ρ * lev p b j i < lev p b j (i + 1) →
      2 < r * lev p b j (i + 1) - (1 - r) * lev p b j i)
    (hr : 0 < r) (hρ : 1 < ρ) (hrρ : r * (1 + ρ) = 1) (hK : ρ ^ 3 < K) :
    ∃ k0 : ℝ, ∀ k : ℤ, k0 ≤ (k : ℝ) →
      ∃ k' : ℤ, k < k' ∧ (k' : ℝ) ≤ K * k ∧
        ∀ (c : Fin 3) (a : ℕ), 1 ≤ a →
          ¬ (r * ((p c : ℕ) : ℝ) ^ (a ^ 2) + ts c ≤ (k' : ℝ) ∧
              (k' : ℝ) ≤ (1 - r) * ((p c : ℕ) : ℝ) ^ (a ^ 2) + ts c) := by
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
  obtain ⟨k0, hk0⟩ := integer_window r ρ K (lev p b j) (fun l => ts (b l)) hr hρ hrρ hpos hmono htop
    (fun l => hts0 (b l)) (fun l => hts1 (b l)) i0 N1 hbl hgap hK
  refine ⟨k0, fun k hk => ?_⟩
  obtain ⟨k', hk1, hk2, hfree⟩ := hk0 k hk
  refine ⟨k', hk1, hk2, fun c a ha h => ?_⟩
  obtain ⟨i, hbi, hji⟩ := hall c a ha
  have hl : lev p b j i = ((p c : ℕ) : ℝ) ^ (a ^ 2) := by
    unfold lev; rw [hbi, hji]
  have e : ts (b i) = ts c := by rw [hbi]
  exact hfree i (by simpa only [hl, e] using h)

end ThreePrimesIntegerLevelsM78
