import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# TwoPrimes: circuits of the 3x+1 map and `2^L - 3^A`

Item (c) of the question on `2^L - 3^A` in TwoPrimesVI.  A circuit (`k` odd steps `n ↦ (3n+1)/2` in a row, then `l` halvings
back to `n`) satisfies `n (2^(k+l) - 3^k) = 3^k - 2^k`.

* `circuit_equation`: the `k` odd steps send `n + 1` to `(3/2)^k (n + 1)`, i.e. `2^k (x_k + 1) = 3^k (n + 1)` for the
  iterates `x_{j+1} = (3 x_j + 1)/2` written without division, and `l` halvings back to `n` give the equation.
* `odd_steps_fin`: the same for a finite run (the recurrence only for `j < k`).
* `circuit_dvd`: if `n D = 3^k - 2^k` with `D = 2^(k+l) - 3^k` and `k + l ≥ 1`, then `D ∣ 2^l - 1`.
* `circuit_le`: if moreover `l ≥ 1`, then `D ≤ 2^l - 1`.

No cited theorem is used.
-/

namespace TwoPrimesFlag

/-- The iterates of `x ↦ (3x+1)/2`, written as `2 x_{j+1} = 3 x_j + 1`, satisfy `2^j (x_j + 1) = 3^j (x_0 + 1)`. -/
theorem odd_steps (x : ℕ → ℤ) (hx : ∀ j, 2 * x (j + 1) = 3 * x j + 1) (j : ℕ) :
    2 ^ j * (x j + 1) = 3 ^ j * (x 0 + 1) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h := hx j
    calc 2 ^ (j + 1) * (x (j + 1) + 1) = 2 ^ j * (2 * x (j + 1) + 2) := by ring
      _ = 2 ^ j * (3 * (x j + 1)) := by rw [h]; ring
      _ = 3 * (2 ^ j * (x j + 1)) := by ring
      _ = 3 ^ (j + 1) * (x 0 + 1) := by rw [ih]; ring

/-- Finite version: if the recurrence holds for `j < k` only, then `2^k (x_k + 1) = 3^k (x_0 + 1)`. -/
theorem odd_steps_fin (x : ℕ → ℤ) (k : ℕ) (hx : ∀ j, j < k → 2 * x (j + 1) = 3 * x j + 1) :
    2 ^ k * (x k + 1) = 3 ^ k * (x 0 + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hx k (Nat.lt_succ_self k)
    have ih' := ih (fun j hj => hx j (Nat.lt_succ_of_lt hj))
    calc 2 ^ (k + 1) * (x (k + 1) + 1) = 2 ^ k * (2 * x (k + 1) + 2) := by ring
      _ = 2 ^ k * (3 * (x k + 1)) := by rw [h]; ring
      _ = 3 * (2 ^ k * (x k + 1)) := by ring
      _ = 3 ^ (k + 1) * (x 0 + 1) := by rw [ih']; ring

/-- `k` odd steps from `n` to `m`, then `l` halvings from `m` back to `n` (`m = 2^l n`): the circuit equation. -/
theorem circuit_equation (n m : ℤ) (k l : ℕ) (hk : 2 ^ k * (m + 1) = 3 ^ k * (n + 1)) (hl : m = 2 ^ l * n) :
    n * (2 ^ (k + l) - 3 ^ k) = 3 ^ k - 2 ^ k := by
  subst hl
  rw [pow_add]
  linear_combination hk

/-- `D = 2^(k+l) - 3^k` is odd when `k + l ≥ 1`. -/
theorem circuit_odd (k l : ℕ) (h : 1 ≤ k + l) : Odd ((2 : ℤ) ^ (k + l) - 3 ^ k) := by
  have h2 : Even ((2 : ℤ) ^ (k + l)) := (even_two.pow_of_ne_zero (by omega))
  have h3 : Odd ((3 : ℤ) ^ k) := Odd.pow (by decide)
  exact h2.sub_odd h3

/-- The divisibility of the circuit: `D ∣ 2^l - 1`. -/
theorem circuit_dvd (n : ℤ) (k l : ℕ) (h1 : 1 ≤ k + l)
    (h : n * (2 ^ (k + l) - 3 ^ k) = 3 ^ k - 2 ^ k) :
    ((2 : ℤ) ^ (k + l) - 3 ^ k) ∣ 2 ^ l - 1 := by
  set D : ℤ := 2 ^ (k + l) - 3 ^ k with hD
  have hdvd : D ∣ 2 ^ k * (2 ^ l - 1) := by
    refine ⟨n + 1, ?_⟩
    have : (2 : ℤ) ^ k * (2 ^ l - 1) = D + (3 ^ k - 2 ^ k) := by rw [hD, pow_add]; ring
    rw [this, ← h]; ring
  have hodd : Odd D := circuit_odd k l h1
  have hcop : IsCoprime D (2 ^ k) := by
    apply IsCoprime.pow_right
    rcases hodd with ⟨t, ht⟩
    rw [ht]
    exact ⟨1, -t, by ring⟩
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- With `l ≥ 1`: `D ≤ 2^l - 1`. -/
theorem circuit_le (n : ℤ) (k l : ℕ) (hl : 1 ≤ l)
    (h : n * (2 ^ (k + l) - 3 ^ k) = 3 ^ k - 2 ^ k) :
    (2 : ℤ) ^ (k + l) - 3 ^ k ≤ 2 ^ l - 1 := by
  have hd := circuit_dvd n k l (by omega) h
  have hpos' : 0 < (2 : ℤ) ^ l - 1 := by
    have : (2 : ℤ) ≤ 2 ^ l := by
      calc (2 : ℤ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
    linarith
  exact Int.le_of_dvd hpos' hd

end TwoPrimesFlag
