import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum

/-!
# TwoPrimesVII: the formula of Böhm and Sontacchi for the maps `qx ± 1`

For `n_{i+1} = (q n_i + s)/2^{v_i}` (written `2^{v_i} n_{i+1} = q n_i + s`, `s = 1` for `T_q`, `s = -1` for `U_q`),
with `V_i = v_0 + ... + v_{i-1}`:

* `bohm_sontacchi`: `n_A 2^{V_A} = q^A n_0 + s Σ_{i<A} q^{A-1-i} 2^{V_i}`.
* `bohm_cycle`: if `n_A = n_0`, then `n_0 (2^{V_A} - q^A) = s Σ_{i<A} q^{A-1-i} 2^{V_i}`.
* concrete cycles of the tables: the cycles of `13` and `17` of `T_5` and of `17` of `U_3`, checked by `norm_num`.

Here the sum is written with indices `i = 0, ..., A-1`; the article's `i = 1..A` is `i + 1`. No cited theorem is used.
-/

namespace TwoPrimesQ

/-- `V_i = v_0 + ... + v_{i-1}`. -/
def Vsum (v : ℕ → ℕ) (i : ℕ) : ℕ := ∑ j ∈ Finset.range i, v j

/-- The formula of Böhm and Sontacchi, by induction on `A`. -/
theorem bohm_sontacchi (q s : ℤ) (n : ℕ → ℤ) (v : ℕ → ℕ) (hn : ∀ i, 2 ^ (v i) * n (i + 1) = q * n i + s)
    (A : ℕ) :
    n A * 2 ^ (Vsum v A) = q ^ A * n 0 + s * ∑ i ∈ Finset.range A, q ^ (A - 1 - i) * 2 ^ (Vsum v i) := by
  induction A with
  | zero => simp [Vsum]
  | succ A ih =>
    have hV : Vsum v (A + 1) = Vsum v A + v A := by simp [Vsum, Finset.sum_range_succ]
    have hsum : ∑ i ∈ Finset.range (A + 1), q ^ (A + 1 - 1 - i) * 2 ^ (Vsum v i)
        = q * ∑ i ∈ Finset.range A, q ^ (A - 1 - i) * 2 ^ (Vsum v i) + 2 ^ (Vsum v A) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      have : ∀ i ∈ Finset.range A, q ^ (A + 1 - 1 - i) * 2 ^ (Vsum v i) = q * (q ^ (A - 1 - i) * 2 ^ (Vsum v i)) := by
        intro i hi
        have hi' : i < A := Finset.mem_range.mp hi
        have : A + 1 - 1 - i = (A - 1 - i) + 1 := by omega
        rw [this, pow_succ]; ring
      rw [Finset.sum_congr rfl this]
      simp
    rw [hsum, hV, pow_add]
    have h := hn A
    calc n (A + 1) * (2 ^ (Vsum v A) * 2 ^ (v A)) = 2 ^ (Vsum v A) * (2 ^ (v A) * n (A + 1)) := by ring
      _ = 2 ^ (Vsum v A) * (q * n A + s) := by rw [h]
      _ = q * (n A * 2 ^ (Vsum v A)) + s * 2 ^ (Vsum v A) := by ring
      _ = q * (q ^ A * n 0 + s * ∑ i ∈ Finset.range A, q ^ (A - 1 - i) * 2 ^ (Vsum v i)) + s * 2 ^ (Vsum v A) := by rw [ih]
      _ = q ^ (A + 1) * n 0 + s * (q * ∑ i ∈ Finset.range A, q ^ (A - 1 - i) * 2 ^ (Vsum v i) + 2 ^ (Vsum v A)) := by ring

/-- The cycle equation: if `n_A = n_0`. -/
theorem bohm_cycle (q s : ℤ) (n : ℕ → ℤ) (v : ℕ → ℕ) (hn : ∀ i, 2 ^ (v i) * n (i + 1) = q * n i + s)
    (A : ℕ) (hc : n A = n 0) :
    n 0 * (2 ^ (Vsum v A) - q ^ A) = s * ∑ i ∈ Finset.range A, q ^ (A - 1 - i) * 2 ^ (Vsum v i) := by
  have h := bohm_sontacchi q s n v hn A
  rw [hc] at h
  linear_combination h

/-! Concrete cycles of the tables, with the sums written out. -/

/-- `T_5`, the cycle of `13` (`A = 3`, exponents `1, 1, 5`, `L = 7`): `13 (2^7 - 5^3) = 5^2 + 5·2^1 + 2^2`. -/
example : (13 : ℤ) * (2 ^ 7 - 5 ^ 3) = 5 ^ 2 * 2 ^ 0 + 5 * 2 ^ 1 + 2 ^ 2 := by norm_num

/-- `T_5`, the cycle of `17` (exponents `1, 3, 3`, `L = 7`): `17 (2^7 - 5^3) = 5^2 + 5·2^1 + 2^4`. -/
example : (17 : ℤ) * (2 ^ 7 - 5 ^ 3) = 5 ^ 2 * 2 ^ 0 + 5 * 2 ^ 1 + 2 ^ 4 := by norm_num

/-- `U_3`, the cycle of `17` (`A = 7`, exponents `1, 1, 1, 2, 1, 1, 4`, `L = 11`, partial sums `0, 1, 2, 3, 5, 6, 7`):
`17 (3^7 - 2^11) = 3^6 + 3^5·2 + 3^4·4 + 3^3·8 + 3^2·32 + 3·64 + 128`. -/
example : (17 : ℤ) * (3 ^ 7 - 2 ^ 11) = 3 ^ 6 * 2 ^ 0 + 3 ^ 5 * 2 ^ 1 + 3 ^ 4 * 2 ^ 2 + 3 ^ 3 * 2 ^ 3 + 3 ^ 2 * 2 ^ 5
    + 3 * 2 ^ 6 + 2 ^ 7 := by norm_num

/-- The steps of that `U_3` cycle: `2^{v} n' = 3 n - 1` along `17, 25, 37, 55, 41, 61, 91, 17`. -/
example : (2 ^ 1 * 25 : ℤ) = 3 * 17 - 1 ∧ (2 ^ 1 * 37 : ℤ) = 3 * 25 - 1 ∧ (2 ^ 1 * 55 : ℤ) = 3 * 37 - 1 ∧
    (2 ^ 2 * 41 : ℤ) = 3 * 55 - 1 ∧ (2 ^ 1 * 61 : ℤ) = 3 * 41 - 1 ∧ (2 ^ 1 * 91 : ℤ) = 3 * 61 - 1 ∧
    (2 ^ 4 * 17 : ℤ) = 3 * 91 - 1 := by norm_num

end TwoPrimesQ
