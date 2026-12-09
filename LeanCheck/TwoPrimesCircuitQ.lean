import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# TwoPrimesVII: circuits of the maps `qx+1` and `qx-1` for every odd `q`

Proposition `prop:circuits` of TwoPrimesVII, the algebra of it, for an integer `q` (odd, `q ≥ 3` where needed).
A circuit is `k` odd steps `x ↦ (q x ± 1)/2` in a row, then `l` halvings back to the start `n`.

* `steps_plus`, `steps_minus`: written without division, `2 x_{j+1} = q x_j ± 1` gives
  `2^j ((q-2) x_j ± 1) = q^j ((q-2) x_0 ± 1)`.
* `circuit_eq_plus`, `circuit_eq_minus`: with `x_k = 2^l n`:
  `(q-2) n (2^(k+l) - q^k) = q^k - 2^k`, respectively `(q-2) n (q^k - 2^(k+l)) = q^k - 2^k`.
* `circuit_odd_plus/minus`: `D` is odd (`q` odd, `k + l ≥ 1`).
* `circuit_dvd_plus/minus`: `D ∣ 2^l - 1`.
* `circuit_le_plus/minus`: `D ≤ 2^l - 1` if `l ≥ 1`.
* `plus_lt_q_pow`: `D < q^k` for `T_q` when `n ≥ 1`, `q ≥ 3`, `D > 0`, from the equation `(q-2) n D = q^k - 2^k`.
* the concrete circuits of the table of TwoPrimesVII (`T_5`: `1 → 3 → 8`, `13 → 33 → 83 → 208`; `U_3`: `5 → 7 → 10`;
  fixed points), checked by `norm_num`.

Not formalized: the logarithmic bounds `0 < δ < 2^(1-k)`, and the computer searches. No cited theorem is used.
-/

namespace TwoPrimesQ

/-- `T_q` steps: `2 x_{j+1} = q x_j + 1` gives `2^j ((q-2) x_j + 1) = q^j ((q-2) x_0 + 1)`. -/
theorem steps_plus (q : ℤ) (x : ℕ → ℤ) (k : ℕ) (hx : ∀ j, j < k → 2 * x (j + 1) = q * x j + 1) :
    2 ^ k * ((q - 2) * x k + 1) = q ^ k * ((q - 2) * x 0 + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hx k (Nat.lt_succ_self k)
    have ih' := ih (fun j hj => hx j (Nat.lt_succ_of_lt hj))
    calc 2 ^ (k + 1) * ((q - 2) * x (k + 1) + 1)
        = 2 ^ k * ((q - 2) * (2 * x (k + 1)) + 2) := by ring
      _ = 2 ^ k * ((q - 2) * (q * x k + 1) + 2) := by rw [h]
      _ = q * (2 ^ k * ((q - 2) * x k + 1)) := by ring
      _ = q ^ (k + 1) * ((q - 2) * x 0 + 1) := by rw [ih']; ring

/-- `U_q` steps: `2 x_{j+1} = q x_j - 1` gives `2^j ((q-2) x_j - 1) = q^j ((q-2) x_0 - 1)`. -/
theorem steps_minus (q : ℤ) (x : ℕ → ℤ) (k : ℕ) (hx : ∀ j, j < k → 2 * x (j + 1) = q * x j - 1) :
    2 ^ k * ((q - 2) * x k - 1) = q ^ k * ((q - 2) * x 0 - 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := hx k (Nat.lt_succ_self k)
    have ih' := ih (fun j hj => hx j (Nat.lt_succ_of_lt hj))
    calc 2 ^ (k + 1) * ((q - 2) * x (k + 1) - 1)
        = 2 ^ k * ((q - 2) * (2 * x (k + 1)) - 2) := by ring
      _ = 2 ^ k * ((q - 2) * (q * x k - 1) - 2) := by rw [h]
      _ = q * (2 ^ k * ((q - 2) * x k - 1)) := by ring
      _ = q ^ (k + 1) * ((q - 2) * x 0 - 1) := by rw [ih']; ring

/-- The circuit equation of `T_q`: from `x_k = 2^l n`, `x_0 = n`. -/
theorem circuit_eq_plus (q n m : ℤ) (k l : ℕ)
    (hk : 2 ^ k * ((q - 2) * m + 1) = q ^ k * ((q - 2) * n + 1)) (hl : m = 2 ^ l * n) :
    (q - 2) * n * (2 ^ (k + l) - q ^ k) = q ^ k - 2 ^ k := by
  subst hl
  rw [pow_add]
  linear_combination hk

/-- The circuit equation of `U_q`. -/
theorem circuit_eq_minus (q n m : ℤ) (k l : ℕ)
    (hk : 2 ^ k * ((q - 2) * m - 1) = q ^ k * ((q - 2) * n - 1)) (hl : m = 2 ^ l * n) :
    (q - 2) * n * (q ^ k - 2 ^ (k + l)) = q ^ k - 2 ^ k := by
  subst hl
  rw [pow_add]
  linear_combination -hk

/-- `D = 2^(k+l) - q^k` is odd for odd `q` and `k + l ≥ 1`. -/
theorem circuit_odd_plus (q : ℤ) (hq : Odd q) (k l : ℕ) (h : 1 ≤ k + l) : Odd ((2 : ℤ) ^ (k + l) - q ^ k) := by
  have h2 : Even ((2 : ℤ) ^ (k + l)) := even_two.pow_of_ne_zero (by omega)
  exact h2.sub_odd (Odd.pow hq)

/-- `D = q^k - 2^(k+l)` is odd for odd `q` and `k + l ≥ 1`. -/
theorem circuit_odd_minus (q : ℤ) (hq : Odd q) (k l : ℕ) (h : 1 ≤ k + l) : Odd (q ^ k - (2 : ℤ) ^ (k + l)) := by
  have h2 : Even ((2 : ℤ) ^ (k + l)) := even_two.pow_of_ne_zero (by omega)
  exact (Odd.pow hq).sub_even h2

/-- `D ∣ 2^l - 1` for `T_q` (`D` odd, `D ∣ q^k - 2^k`, `q^k ≡ 2^(k+l)` mod `D`). -/
theorem circuit_dvd_plus (q n : ℤ) (hq : Odd q) (k l : ℕ) (h1 : 1 ≤ k + l)
    (h : (q - 2) * n * (2 ^ (k + l) - q ^ k) = q ^ k - 2 ^ k) :
    ((2 : ℤ) ^ (k + l) - q ^ k) ∣ 2 ^ l - 1 := by
  set D : ℤ := 2 ^ (k + l) - q ^ k with hD
  have hdvd : D ∣ 2 ^ k * (2 ^ l - 1) := by
    refine ⟨(q - 2) * n + 1, ?_⟩
    have : (2 : ℤ) ^ k * (2 ^ l - 1) = 2 ^ (k + l) - 2 ^ k := by rw [pow_add]; ring
    rw [this]
    have h' : q ^ k - 2 ^ k = (q - 2) * n * D := by rw [hD]; exact h.symm
    calc 2 ^ (k + l) - 2 ^ k = D + (q ^ k - 2 ^ k) := by rw [hD]; ring
      _ = D + (q - 2) * n * D := by rw [h']
      _ = D * ((q - 2) * n + 1) := by ring
  have hodd : Odd D := circuit_odd_plus q hq k l h1
  have hcop : IsCoprime D (2 ^ k) := by
    have : IsCoprime D 2 := by
      rcases hodd with ⟨t, ht⟩
      exact ⟨1, -t, by rw [ht]; ring⟩
    exact this.pow_right
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- `D ∣ 2^l - 1` for `U_q`. -/
theorem circuit_dvd_minus (q n : ℤ) (hq : Odd q) (k l : ℕ) (h1 : 1 ≤ k + l)
    (h : (q - 2) * n * (q ^ k - 2 ^ (k + l)) = q ^ k - 2 ^ k) :
    (q ^ k - (2 : ℤ) ^ (k + l)) ∣ 2 ^ l - 1 := by
  set D : ℤ := q ^ k - 2 ^ (k + l) with hD
  have hdvd : D ∣ 2 ^ k * (2 ^ l - 1) := by
    refine ⟨(q - 2) * n - 1, ?_⟩
    have : (2 : ℤ) ^ k * (2 ^ l - 1) = 2 ^ (k + l) - 2 ^ k := by rw [pow_add]; ring
    rw [this]
    have h' : q ^ k - 2 ^ k = (q - 2) * n * D := by rw [hD]; exact h.symm
    calc 2 ^ (k + l) - 2 ^ k = -D + (q ^ k - 2 ^ k) := by rw [hD]; ring
      _ = -D + (q - 2) * n * D := by rw [h']
      _ = D * ((q - 2) * n - 1) := by ring
  have hodd : Odd D := circuit_odd_minus q hq k l h1
  have hcop : IsCoprime D (2 ^ k) := by
    have : IsCoprime D 2 := by
      rcases hodd with ⟨t, ht⟩
      exact ⟨1, -t, by rw [ht]; ring⟩
    exact this.pow_right
  exact hcop.dvd_of_dvd_mul_left hdvd

/-- `D ≤ 2^l - 1` for `T_q` when `l ≥ 1`. -/
theorem circuit_le_plus (q n : ℤ) (hq : Odd q) (k l : ℕ) (h1 : 1 ≤ k + l) (hl : 1 ≤ l)
    (h : (q - 2) * n * (2 ^ (k + l) - q ^ k) = q ^ k - 2 ^ k) :
    (2 : ℤ) ^ (k + l) - q ^ k ≤ 2 ^ l - 1 := by
  have hd := circuit_dvd_plus q n hq k l h1 h
  have hp : (0 : ℤ) < 2 ^ l - 1 := by
    have : (2 : ℤ) ^ 1 ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
    linarith
  exact Int.le_of_dvd hp hd

/-- `D ≤ 2^l - 1` for `U_q` when `l ≥ 1`. -/
theorem circuit_le_minus (q n : ℤ) (hq : Odd q) (k l : ℕ) (h1 : 1 ≤ k + l) (hl : 1 ≤ l)
    (h : (q - 2) * n * (q ^ k - 2 ^ (k + l)) = q ^ k - 2 ^ k) :
    q ^ k - (2 : ℤ) ^ (k + l) ≤ 2 ^ l - 1 := by
  have hd := circuit_dvd_minus q n hq k l h1 h
  have hp : (0 : ℤ) < 2 ^ l - 1 := by
    have : (2 : ℤ) ^ 1 ≤ 2 ^ l := pow_le_pow_right₀ (by norm_num) hl
    linarith
  exact Int.le_of_dvd hp hd

/-- `T_q`: `D < q^k` when `n ≥ 1`, `q ≥ 3` and `D > 0`: from `(q-2) n D = q^k - 2^k`. -/
theorem plus_lt_q_pow (q n : ℤ) (hq : 3 ≤ q) (k : ℕ) (hn : 1 ≤ n)
    (D : ℤ) (hD : 0 < D) (h : (q - 2) * n * D = q ^ k - 2 ^ k) : D < q ^ k := by
  have h2 : (0 : ℤ) < 2 ^ k := by positivity
  have h1 : (1 : ℤ) ≤ (q - 2) * n := by nlinarith
  nlinarith

/-! Concrete circuits and fixed points. -/

/-- `T_5`: the circuit of `1`: `1 → 3 → 8`, then three halvings (`k = 2`, `l = 3`). -/
example : (5 * 1 + 1 : ℤ) = 2 * 3 ∧ (5 * 3 + 1 : ℤ) = 2 * 8 ∧ (8 : ℤ) = 2 ^ 3 * 1 := by norm_num

/-- `T_5`: the circuit of `13`: `13 → 33 → 83 → 208`, then four halvings (`k = 3`, `l = 4`). -/
example : (5 * 13 + 1 : ℤ) = 2 * 33 ∧ (5 * 33 + 1 : ℤ) = 2 * 83 ∧ (5 * 83 + 1 : ℤ) = 2 * 208 ∧
    (208 : ℤ) = 2 ^ 4 * 13 := by norm_num

/-- The circuit equation for these two, with `q = 5`. -/
example : ((5 : ℤ) - 2) * 1 * (2 ^ (2 + 3) - 5 ^ 2) = 5 ^ 2 - 2 ^ 2 := by norm_num
example : ((5 : ℤ) - 2) * 13 * (2 ^ (3 + 4) - 5 ^ 3) = 5 ^ 3 - 2 ^ 3 := by norm_num

/-- `U_3`: the circuit of `5`: two shortcuts `5 → 7 → 10` (each `x ↦ (3x - 1)/2`), then one halving `10 → 5` (`k = 2`, `l = 1`). -/
example : (3 * 5 - 1 : ℤ) = 2 * 7 ∧ (3 * 7 - 1 : ℤ) = 2 * 10 ∧ (10 : ℤ) = 2 ^ 1 * 5 := by norm_num
example : ((3 : ℤ) - 2) * 5 * (3 ^ 2 - 2 ^ (2 + 1)) = 3 ^ 2 - 2 ^ 2 := by norm_num

/-- Fixed points `1` of `T_q` and `U_q` for the `q` of the table: `q ± 1 = 2^(l+1)`, the shortcut `x ↦ (q x ± 1)/2` already halving once, so the circuit has `k = 1` and `l` further halvings. -/
example : (3 * 1 + 1 : ℤ) = 2 ^ 1 * 2 ∧ (7 * 1 + 1 : ℤ) = 2 ^ 3 ∧ (15 * 1 + 1 : ℤ) = 2 ^ 4 ∧ (31 * 1 + 1 : ℤ) = 2 ^ 5 := by
  norm_num
example : (5 * 1 - 1 : ℤ) = 2 ^ 2 ∧ (9 * 1 - 1 : ℤ) = 2 ^ 3 ∧ (17 * 1 - 1 : ℤ) = 2 ^ 4 := by norm_num

end TwoPrimesQ
