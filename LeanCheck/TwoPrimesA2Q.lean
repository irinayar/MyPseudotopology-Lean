import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# TwoPrimesVII: the cycles with two odd elements of the maps `qx+1` and `qx-1`

Lemma `lem:a2` of TwoPrimesVII.  A cycle of two odd elements `n1, n2` of `T_q` has halvings `a, b`:
`2^a n2 = q n1 + 1`, `2^b n1 = q n2 + 1`; for `U_q` the same with `- 1`.

* `a2_plus_eq`, `a2_minus_eq`: `n1 (2^(a+b) - q^2) = q + 2^a`, respectively `n1 (q^2 - 2^(a+b)) = q + 2^a`
  (integers).
* `a2_plus_ne`, `a2_minus_ne`: `n1 != n2` forces `a != b` (for `T_q` and `U_q`).
* `a2_plus_window`: if `q^2 < 2^L <= q^2 + q + 2^a` with `2a+1 <= L`, then `2^L < (q+1)^2`.
* `a2_minus_window`: if `2^L < q^2 <= 2^L + q + 2^a` with `2a+1 <= L`, then `(q-1)^2 < 2^L`.
* `no_square_between`: a power `2^L` with `L` even is a square, so it cannot lie strictly between
  `q^2` and `(q+1)^2`, nor strictly between `(q-1)^2` and `q^2`; hence `L` is odd.

Not formalized: the computer search over `L <= L0`.  No cited theorem is used.
-/

namespace TwoPrimesA2Q

/-- `T_q`: `2^a n2 = q n1 + 1` and `2^b n1 = q n2 + 1` give `n1 (2^(a+b) - q^2) = q + 2^a`. -/
theorem a2_plus_eq (q n1 n2 : ℤ) (a b : ℕ)
    (h1 : 2 ^ a * n2 = q * n1 + 1) (h2 : 2 ^ b * n1 = q * n2 + 1) :
    n1 * (2 ^ (a + b) - q ^ 2) = q + 2 ^ a := by
  rw [pow_add]
  linear_combination (2 ^ a : ℤ) * h2 + q * h1

/-- `U_q`: `2^a n2 = q n1 - 1` and `2^b n1 = q n2 - 1` give `n1 (q^2 - 2^(a+b)) = q + 2^a`. -/
theorem a2_minus_eq (q n1 n2 : ℤ) (a b : ℕ)
    (h1 : 2 ^ a * n2 = q * n1 - 1) (h2 : 2 ^ b * n1 = q * n2 - 1) :
    n1 * (q ^ 2 - 2 ^ (a + b)) = q + 2 ^ a := by
  rw [pow_add]
  linear_combination (-(2 ^ a : ℤ)) * h2 - q * h1

/-- If both halvings are equal, the two elements are equal (map `T_q`, `q > 0`). -/
theorem a2_plus_ne (q n1 n2 : ℤ) (a : ℕ) (hq : 0 < q)
    (h1 : 2 ^ a * n2 = q * n1 + 1) (h2 : 2 ^ a * n1 = q * n2 + 1) : n1 = n2 := by
  have h : (n2 - n1) * (2 ^ a + q) = 0 := by linear_combination h1 - h2
  have hp : (0 : ℤ) < 2 ^ a + q := by positivity
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · linarith

/-- The same for `U_q`. -/
theorem a2_minus_ne (q n1 n2 : ℤ) (a : ℕ) (hq : 0 < q)
    (h1 : 2 ^ a * n2 = q * n1 - 1) (h2 : 2 ^ a * n1 = q * n2 - 1) : n1 = n2 := by
  have h : (n2 - n1) * (2 ^ a + q) = 0 := by linear_combination h1 - h2
  have hp : (0 : ℤ) < 2 ^ a + q := by positivity
  rcases mul_eq_zero.mp h with h | h
  · linarith
  · linarith

/-- Window for `T_q`: `2^L` lies strictly between `q^2` and `(q+1)^2`. -/
theorem a2_plus_window (q a L : ℕ) (hL : 2 * a + 1 ≤ L)
    (h0 : q ^ 2 < 2 ^ L) (h1 : 2 ^ L ≤ q ^ 2 + q + 2 ^ a) : 2 ^ L < (q + 1) ^ 2 := by
  have h2 : 2 ^ (2 * a + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have h3 : 2 ^ (2 * a + 1) = 2 * (2 ^ a) ^ 2 := by ring
  have hq : 2 ^ a ≤ q := by
    by_contra hc
    rw [not_le] at hc
    have h4 : q + 1 ≤ 2 ^ a := hc
    nlinarith [Nat.zero_le q, Nat.one_le_two_pow (n := a)]
  nlinarith

/-- Window for `U_q`: `2^L` lies strictly between `(q-1)^2` and `q^2`. -/
theorem a2_minus_window (q a L : ℕ) (hL : 2 * a + 1 ≤ L)
    (h0 : 2 ^ L < q ^ 2) (h1 : q ^ 2 ≤ 2 ^ L + q + 2 ^ a) : (q - 1) ^ 2 < 2 ^ L := by
  have h2 : 2 ^ (2 * a + 1) ≤ 2 ^ L := Nat.pow_le_pow_right (by norm_num) hL
  have h3 : 2 ^ (2 * a + 1) = 2 * (2 ^ a) ^ 2 := by ring
  have ha : 1 ≤ 2 ^ a := Nat.one_le_two_pow
  have hq : 2 ^ a + 1 ≤ q := by
    by_contra hc
    rw [not_le] at hc
    have h4 : q ≤ 2 ^ a := by omega
    nlinarith
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  subst hr
  simp only [Nat.add_sub_cancel]
  nlinarith

/-- A square cannot lie strictly between two consecutive squares. -/
theorem no_square_between (q Q : ℕ) (h1 : q ^ 2 < Q ^ 2) (h2 : Q ^ 2 < (q + 1) ^ 2) : False := by
  have a : q < Q := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h1
  have b : Q < q + 1 := lt_of_pow_lt_pow_left₀ 2 (Nat.zero_le _) h2
  omega

/-- Hence `L` is odd (`T_q`). -/
theorem a2_plus_L_odd (q a L : ℕ) (hL : 2 * a + 1 ≤ L)
    (h0 : q ^ 2 < 2 ^ L) (h1 : 2 ^ L ≤ q ^ 2 + q + 2 ^ a) : ¬ Even L := by
  rintro ⟨k, hk⟩
  have hw := a2_plus_window q a L hL h0 h1
  have e : 2 ^ L = (2 ^ k) ^ 2 := by rw [hk, ← two_mul, pow_mul']
  rw [e] at h0 hw
  exact no_square_between q (2 ^ k) h0 hw

/-- Hence `L` is odd (`U_q`). -/
theorem a2_minus_L_odd (q a L : ℕ) (hL : 2 * a + 1 ≤ L)
    (h0 : 2 ^ L < q ^ 2) (h1 : q ^ 2 ≤ 2 ^ L + q + 2 ^ a) : ¬ Even L := by
  rintro ⟨k, hk⟩
  have hw := a2_minus_window q a L hL h0 h1
  have e : 2 ^ L = (2 ^ k) ^ 2 := by rw [hk, ← two_mul, pow_mul']
  rw [e] at h0 hw
  have hq : 1 ≤ q := by
    rcases Nat.eq_zero_or_pos q with h | h
    · subst h; simp at h0
    · exact h
  obtain ⟨r, hr⟩ : ∃ r, q = r + 1 := ⟨q - 1, by omega⟩
  subst hr
  simp only [Nat.add_sub_cancel] at hw
  exact no_square_between r (2 ^ k) hw h0

/-- The concrete cycles of the table: `T_5`: `1 <-> 3` with `(a,b) = (1,4)`; `T_181`: `27 <-> 611` with
`(3,12)` and `35 <-> 99` with `(6,9)`; `U_3`: `5 <-> 7` with `(1,2)`. -/
theorem concrete_cycles :
    (2 ^ 1 * 3 = 5 * 1 + 1 ∧ 2 ^ 4 * 1 = 5 * 3 + 1) ∧
    (2 ^ 3 * 611 = 181 * 27 + 1 ∧ 2 ^ 12 * 27 = 181 * 611 + 1) ∧
    (2 ^ 6 * 99 = 181 * 35 + 1 ∧ 2 ^ 9 * 35 = 181 * 99 + 1) ∧
    (2 ^ 1 * 7 = 3 * 5 - 1 ∧ 2 ^ 2 * 5 = 3 * 7 - 1) ∧
    2 ^ 5 - 5 ^ 2 = 7 ∧ 2 ^ 15 - 181 ^ 2 = 7 ∧ 3 ^ 2 - 2 ^ 3 = 1 := by
  norm_num

end TwoPrimesA2Q
