import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# TwoPrimesCollatzIVSmallPeriods: the hand-proved parts of Corollary `cor:allperiods451to4096`

Claude, Monday 2026-12-28 (Phoenix). Third Lean module for TwoPrimesCollatzIV.

Formalizes the parts of Proposition `prop:periods2and3` and Corollary
`cor:allperiods451to4096` of TwoPrimesCollatzIV.tex that are proved by hand; the finite
searches themselves are not formalized. A cycle of `T_q` (`e = 1`) or `U_q` (`e = -1`)
is `2^(a_i) x_(i+1) = q x_i + e` with `L = ∑ a_i`.

* `fixed_point`: period one; `2^L x = q x + e` with `x ≥ 1`, `e = ±1` forces `x = 1`
  and `q = 2^L - e`.
* `period_two_identity`, `period_three_identity`: `x_0 (2^L - q^A) = e C_0` with
  `C_0 = q + 2^(a_0)` (`A = 2`) and `C_0 = q^2 + q 2^(a_0) + 2^(a_0 + a_1)` (`A = 3`);
  this is the necessity direction of the search in Proposition `prop:periods2and3`.
* `cycleConst`, `iterate_identity`, `cycle_identity`: the same identity for every period `A`,
  `x_0 (2^L - q^A) = e C_0`, with `C_0` given by the recursion of Lemma `lem:wordrun`.
* `prod_identity_plus`: `∏ (q x_i + 1) = 2^L ∏ x_i`; `prod_identity_minus`:
  `∏ 2^(a_i) x_(i+1) = 2^L ∏ x_i` (for `U_q` the factors are `q x_i - 1`).
* `endpoint_plus`, `endpoint_minus`: if `2^L = (q+1)^A` (`e = 1`), respectively
  `2^L = (q-1)^A` (`e = -1`), every state equals `1`.
* `window_plus`, `window_minus`: the windows themselves (Lemma 2.1 of SC), `q^A < 2^L ≤ (q+1)^A`
  and `(q-1)^A ≤ 2^L < q^A`, for a cycle with positive states.
* `window_unique`: the window determines `q`.
* `no_window_plus`, `no_window_minus`: if `L < A` and `q ≥ 3` then `q^A ≤ 2^L` and
  `(q-1)^A ≤ 2^L` both fail.

No `sorry`, no new axiom.
-/

open Finset

namespace TwoPrimesCollatzIVSmallPeriods

/-- Period one: the only fixed point is `1`, at `q = 2^L - e`. -/
theorem fixed_point (q x e : ℤ) (L : ℕ) (he : e = 1 ∨ e = -1) (hx : 1 ≤ x)
    (h : 2 ^ L * x = q * x + e) : x = 1 ∧ q = 2 ^ L - e := by
  have hd : x ∣ e := ⟨2 ^ L - q, by linarith [h]⟩
  have hx1 : x = 1 := by
    have hu : x ∣ 1 := by
      rcases he with rfl | rfl
      · exact hd
      · exact (dvd_neg.mp hd)
    have := Int.le_of_dvd one_pos hu
    omega
  subst hx1
  refine ⟨rfl, by linarith [h]⟩

/-- Period two: `x_0 (2^L - q^2) = e (q + 2^(a_0))`. -/
theorem period_two_identity (q e x0 x1 : ℤ) (a0 a1 : ℕ)
    (h0 : 2 ^ a0 * x1 = q * x0 + e) (h1 : 2 ^ a1 * x0 = q * x1 + e) :
    x0 * (2 ^ (a0 + a1) - q ^ 2) = e * (q + 2 ^ a0) := by
  rw [pow_add]
  linear_combination (2 : ℤ) ^ a0 * h1 + q * h0

/-- Period three: `x_0 (2^L - q^3) = e (q^2 + q 2^(a_0) + 2^(a_0 + a_1))`. -/
theorem period_three_identity (q e x0 x1 x2 : ℤ) (a0 a1 a2 : ℕ)
    (h0 : 2 ^ a0 * x1 = q * x0 + e) (h1 : 2 ^ a1 * x2 = q * x1 + e)
    (h2 : 2 ^ a2 * x0 = q * x2 + e) :
    x0 * (2 ^ (a0 + a1 + a2) - q ^ 3) = e * (q ^ 2 + q * 2 ^ a0 + 2 ^ (a0 + a1)) := by
  rw [pow_add, pow_add]
  linear_combination ((2 : ℤ) ^ a0 * 2 ^ a1) * h2 + (q * 2 ^ a0) * h1 + q ^ 2 * h0

/-- The constant of the cycle equation, by the recursion `C_0 = 0`,
`C_(j+1) = q C_j + 2^(a_0 + ... + a_(j-1))`; `cycleConst q a A` is the `C_0` of the article. -/
def cycleConst (q : ℤ) (a : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | j + 1 => q * cycleConst q a j + 2 ^ (∑ i ∈ range j, a i)

/-- Iterating the steps: `2^(a_0+...+a_(j-1)) x_j = q^j x_0 + e C_j` for `j ≤ A`. -/
theorem iterate_identity (q e : ℤ) (x : ℕ → ℤ) (a : ℕ → ℕ) (A : ℕ)
    (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) = q * x i + e) :
    ∀ j ≤ A, 2 ^ (∑ i ∈ range j, a i) * x j = q ^ j * x 0 + e * cycleConst q a j := by
  intro j
  induction j with
  | zero => intro _; simp [cycleConst]
  | succ j ih =>
    intro hj
    have h1 := ih (by omega)
    have h2 := hcyc j (by omega)
    rw [sum_range_succ, pow_add, cycleConst]
    linear_combination (2 : ℤ) ^ (∑ i ∈ range j, a i) * h2 + q * h1

/-- The cycle equation for every period: `x_0 (2^L - q^A) = e C_0`. -/
theorem cycle_identity (q e : ℤ) (x : ℕ → ℤ) (a : ℕ → ℕ) (A : ℕ) (hper : x A = x 0)
    (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) = q * x i + e) :
    x 0 * (2 ^ (∑ i ∈ range A, a i) - q ^ A) = e * cycleConst q a A := by
  have h := iterate_identity q e x a A hcyc A le_rfl
  rw [hper] at h
  linear_combination h

/-- For `A = 3` the recursion gives the constant of `period_three_identity`. -/
example (q : ℤ) (a : ℕ → ℕ) :
    cycleConst q a 3 = q ^ 2 + q * 2 ^ a 0 + 2 ^ (a 0 + a 1) := by
  simp [cycleConst, sum_range_succ]; ring

lemma prod_shift (A : ℕ) (f : ℕ → ℕ) (h : f A = f 0) :
    ∏ i ∈ range A, f (i + 1) = ∏ i ∈ range A, f i := by
  cases A with
  | zero => simp
  | succ n => rw [prod_range_succ, prod_range_succ', h]

variable {q A : ℕ} {x a : ℕ → ℕ}

/-- `∏ (q x_i + 1) = 2^L ∏ x_i` on a cycle of `T_q`. -/
lemma prod_identity_plus (hper : x A = x 0)
    (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) = q * x i + 1) :
    ∏ i ∈ range A, (q * x i + 1) = 2 ^ (∑ i ∈ range A, a i) * ∏ i ∈ range A, x i := by
  rw [← prod_pow_eq_pow_sum, ← prod_shift A x hper, ← prod_mul_distrib]
  exact prod_congr rfl fun i hi => (hcyc i (mem_range.mp hi)).symm

/-- `∏ (q x_i - 1) = 2^L ∏ x_i` on a cycle of `U_q`, written without subtraction. -/
lemma prod_identity_minus (hper : x A = x 0) :
    ∏ i ∈ range A, (2 ^ a i * x (i + 1)) = 2 ^ (∑ i ∈ range A, a i) * ∏ i ∈ range A, x i := by
  rw [← prod_pow_eq_pow_sum, ← prod_shift A x hper, ← prod_mul_distrib]

/-- Endpoint of the closed window for `T_q`: `2^L = (q+1)^A` forces every state to be `1`. -/
theorem endpoint_plus (hx : ∀ i < A, 1 ≤ x i) (hper : x A = x 0)
    (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) = q * x i + 1)
    (hend : 2 ^ (∑ i ∈ range A, a i) = (q + 1) ^ A) : ∀ i < A, x i = 1 := by
  intro j hj
  by_contra hne
  have hpos : ∀ i ∈ range A, 0 < q * x i + 1 := fun i _ => Nat.succ_pos _
  have hle : ∀ i ∈ range A, q * x i + 1 ≤ (q + 1) * x i := by
    intro i hi; have := hx i (mem_range.mp hi); nlinarith
  have hlt : ∃ i ∈ range A, q * x i + 1 < (q + 1) * x i := by
    refine ⟨j, mem_range.mpr hj, ?_⟩
    have h1 := hx j hj
    have h2 : 2 ≤ x j := by omega
    nlinarith
  have hstrict := prod_lt_prod_of_nonempty' hpos hle hlt
  rw [prod_identity_plus hper hcyc, hend, prod_mul_distrib, prod_const, card_range] at hstrict
  exact lt_irrefl _ hstrict
where
  prod_lt_prod_of_nonempty' (hpos : ∀ i ∈ range A, 0 < q * x i + 1)
      (hle : ∀ i ∈ range A, q * x i + 1 ≤ (q + 1) * x i)
      (hlt : ∃ i ∈ range A, q * x i + 1 < (q + 1) * x i) :
      ∏ i ∈ range A, (q * x i + 1) < ∏ i ∈ range A, ((q + 1) * x i) :=
    prod_lt_prod₀ hpos hle hlt

/-- Endpoint of the closed window for `U_q`: `2^L = (q-1)^A` forces every state to be `1`.
Here `q = p + 1`, so `q - 1 = p`, and the cycle is `2^(a_i) x_(i+1) + 1 = (p+1) x_i`. -/
theorem endpoint_minus {p : ℕ} (hx : ∀ i < A, 1 ≤ x i) (hper : x A = x 0)
    (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) + 1 = (p + 1) * x i) (hp : 1 ≤ p)
    (hend : 2 ^ (∑ i ∈ range A, a i) = p ^ A) : ∀ i < A, x i = 1 := by
  intro j hj
  by_contra hne
  have hpos : ∀ i ∈ range A, 0 < p * x i := fun i hi =>
    Nat.mul_pos (by omega) (by have := hx i (mem_range.mp hi); omega)
  have hle : ∀ i ∈ range A, p * x i ≤ 2 ^ a i * x (i + 1) := by
    intro i hi; have := hcyc i (mem_range.mp hi); have := hx i (mem_range.mp hi); nlinarith
  have hlt : ∃ i ∈ range A, p * x i < 2 ^ a i * x (i + 1) := by
    refine ⟨j, mem_range.mpr hj, ?_⟩
    have := hcyc j hj
    have h2 : 2 ≤ x j := by have := hx j hj; omega
    nlinarith
  have hstrict := prod_lt_prod₀ hpos hle hlt
  rw [prod_identity_minus hper, hend, prod_mul_distrib, prod_const,
    card_range] at hstrict
  exact lt_irrefl _ hstrict

/-- The window of Lemma 2.1 of SC for `T_q`: a cycle with positive states has
`q^A < 2^L ≤ (q+1)^A`. -/
theorem window_plus (hA : 0 < A) (hq : 1 ≤ q) (hx : ∀ i < A, 1 ≤ x i) (hper : x A = x 0)
    (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) = q * x i + 1) :
    q ^ A < 2 ^ (∑ i ∈ range A, a i) ∧ 2 ^ (∑ i ∈ range A, a i) ≤ (q + 1) ^ A := by
  have hP : 0 < ∏ i ∈ range A, x i :=
    prod_pos fun i hi => by have := hx i (mem_range.mp hi); omega
  have hid := prod_identity_plus hper hcyc
  constructor
  · have hlt : ∏ i ∈ range A, (q * x i) < ∏ i ∈ range A, (q * x i + 1) :=
      prod_lt_prod_of_nonempty₀
        (fun i hi => Nat.mul_pos (by omega) (by have := hx i (mem_range.mp hi); omega))
        (fun i _ => Nat.lt_succ_self _) (nonempty_range_iff.mpr (by omega))
    rw [hid, prod_mul_distrib, prod_const, card_range] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt
  · have hle : ∏ i ∈ range A, (q * x i + 1) ≤ ∏ i ∈ range A, ((q + 1) * x i) :=
      prod_le_prod
        (fun i hi => by have := hx i (mem_range.mp hi); nlinarith)
    rw [hid, prod_mul_distrib, prod_const, card_range] at hle
    exact Nat.le_of_mul_le_mul_right hle hP

/-- The window of Lemma 2.1 of SC for `U_q`, `q = p + 1`: a cycle with positive states has
`(q-1)^A ≤ 2^L < q^A`. -/
theorem window_minus {p : ℕ} (hA : 0 < A) (hp : 1 ≤ p) (hx : ∀ i < A, 1 ≤ x i)
    (hper : x A = x 0) (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) + 1 = (p + 1) * x i) :
    p ^ A ≤ 2 ^ (∑ i ∈ range A, a i) ∧ 2 ^ (∑ i ∈ range A, a i) < (p + 1) ^ A := by
  have hP : 0 < ∏ i ∈ range A, x i :=
    prod_pos fun i hi => by have := hx i (mem_range.mp hi); omega
  have hid := prod_identity_minus (a := a) hper
  constructor
  · have hle : ∏ i ∈ range A, (p * x i) ≤ ∏ i ∈ range A, (2 ^ a i * x (i + 1)) :=
      prod_le_prod
        (fun i hi => by
          have := hcyc i (mem_range.mp hi); have := hx i (mem_range.mp hi); nlinarith)
    rw [hid, prod_mul_distrib, prod_const, card_range] at hle
    exact Nat.le_of_mul_le_mul_right hle hP
  · have hlt : ∏ i ∈ range A, (2 ^ a i * x (i + 1)) < ∏ i ∈ range A, ((p + 1) * x i) :=
      prod_lt_prod_of_nonempty₀
        (fun i hi => by
          have := hcyc i (mem_range.mp hi); have := hx i (mem_range.mp hi); nlinarith)
        (fun i hi => by have := hcyc i (mem_range.mp hi); omega)
        (nonempty_range_iff.mpr (by omega))
    rw [hid, prod_mul_distrib, prod_const, card_range] at hlt
    exact Nat.lt_of_mul_lt_mul_right hlt

/-- The windows determine the multiplier: `p^A ≤ N < (p+1)^A` has at most one solution `p`
(for `U_q` take `p = q - 1`, `N = 2^L`; for `T_q` take `p = q`, `N = 2^L - 1`). -/
theorem window_unique {A N p p' : ℕ} (hA : A ≠ 0) (h1 : p ^ A ≤ N) (h2 : N < (p + 1) ^ A)
    (h1' : p' ^ A ≤ N) (h2' : N < (p' + 1) ^ A) : p = p' := by
  have a := (Nat.pow_lt_pow_iff_left hA).mp (lt_of_le_of_lt h1 h2')
  have b := (Nat.pow_lt_pow_iff_left hA).mp (lt_of_le_of_lt h1' h2)
  omega

/-- Periods above the length: `L < A`, `q ≥ 3` give `2^L < q^A`. -/
theorem no_window_plus {L : ℕ} (hq : 3 ≤ q) (hLA : L < A) : ¬ q ^ A ≤ 2 ^ L := by
  have h1 : 2 ^ L < 2 ^ A := Nat.pow_lt_pow_right (by norm_num) hLA
  have h2 : 2 ^ A ≤ q ^ A := Nat.pow_le_pow_left (by omega) A
  omega

/-- Periods above the length: `L < A`, `q ≥ 3` give `2^L < (q-1)^A`. -/
theorem no_window_minus {L : ℕ} (hq : 3 ≤ q) (hLA : L < A) : ¬ (q - 1) ^ A ≤ 2 ^ L := by
  have h1 : 2 ^ L < 2 ^ A := Nat.pow_lt_pow_right (by norm_num) hLA
  have h2 : 2 ^ A ≤ (q - 1) ^ A := Nat.pow_le_pow_left (by omega) A
  omega

end TwoPrimesCollatzIVSmallPeriods
