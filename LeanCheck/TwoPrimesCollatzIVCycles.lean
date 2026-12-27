import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Int.ModEq
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

/-!
# TwoPrimesCollatzIVCycles: algebraic identities on cycles of `T_q` and `U_q`

Claude, Sunday 2026-12-27 (Phoenix). First Lean module for TwoPrimesCollatzIV.

Formalizes the following statements of Section 3 of TwoPrimesCollatzIV.tex, for the maps
`T_q(n) = (qn+1)/2^v` (`e = 1`) and `U_q(n) = (qn-1)/2^v` (`e = -1`), odd `q`:

* Lemma `lem:secondmoment` (`second_moment`): on a cycle `2^(a_i) x_(i+1) = q x_i + e`,
  `∑ (4^(a_i) - q^2) x_(i+1)^2 = 2 q e ∑ x_i + A`.
* Corollaries `cor:exponenthistogram`, `cor:exponenthistogram32`,
  `cor:exponenthistogram64` (`histogram_mod16`, `histogram_mod32`, `histogram_mod64`):
  the congruences modulo `16`, `32`, `64` for the counts `u` (exponent `1`), `w`
  (exponent `2`), `v` (states `≡ 3, 5 mod 8`) and `b` (unit steps whose successor is
  `≡ 3, 5 mod 8`).
* Lemma `lem:wordrun` (`reaches_iff`, `copies_iff`, `copies_iff_le`): an odd `x` follows a
  word `(a_1, ..., a_k)` of positive exponents iff `2^(L+1) ∣ B`,
  `B = (q^k - 2^L) x + e C`; it follows `n` full consecutive copies iff
  `2^(nL+1) ∣ B`; for `B ≠ 0` this holds exactly for `n ≤ (v_2(B) - 1)/L`, so the
  number of full copies is `⌊(v_2(B) - 1)/L⌋`.
  The constant `C` is defined from the front of the word; `C_append` proves the
  recursion `C_j = q C_(j-1) + 2^(a_1+...+a_(j-1))` of the article.
* Lemmas `lem:fixedexponentrun` and `lem:unitsteprun` (`fixed_exponent_run`,
  `unit_step_run`): the special words `(r)` and `(1)`.
* Lemma `lem:prefixpacking` (`prefix_dvd`, `range_bound`): two odd states that start the
  same word of cost `L` (and are carried to odd states) differ by a multiple of
  `2^(L+1)`; `m` sorted states with pairwise differences divisible by `d > 0` span at
  least `(m-1) d`.

"Follows the word" is the relation `Reaches`: each step is `2^(a_j) z_j = q z_(j-1) + e`
with `z_j` odd, which says exactly that the step has halving exponent `a_j`.

Not formalized here: Lemma `lem:reciprocalmass` (logarithms and a rearrangement) and
Proposition `prop:periods451to480` (a computer census, checked by the scripts listed in the
article). No `sorry`, no new axiom.
-/

namespace TwoPrimesCollatzIVCycles

open Finset

/-! ## Small helpers -/

lemma isCoprime_two_pow {q : ℤ} (hq : Odd q) (k n : ℕ) : IsCoprime ((2 : ℤ) ^ k) (q ^ n) := by
  obtain ⟨t, ht⟩ := hq
  have h2 : IsCoprime (2 : ℤ) q := ⟨-t, 1, by rw [ht]; ring⟩
  exact h2.pow

lemma modEq_sum (s : Finset ℕ) (f g : ℕ → ℤ) (n : ℤ) (h : ∀ i ∈ s, f i ≡ g i [ZMOD n]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD n] := by
  rw [Int.modEq_iff_dvd, ← sum_sub_distrib]
  exact dvd_sum fun i hi => Int.modEq_iff_dvd.mp (h i hi)

lemma shift_sum (A : ℕ) (f : ℕ → ℤ) (h : f A = f 0) :
    ∑ i ∈ range A, f (i + 1) = ∑ i ∈ range A, f i := by
  have h1 := sum_range_succ f A
  have h2 := sum_range_succ' f A
  linarith

lemma two_pow_succ_dvd_of_even {L : ℕ} {d : ℤ} (hd : Even d) :
    (2 : ℤ) ^ (L + 1) ∣ 2 ^ L * d := by
  obtain ⟨k, rfl⟩ := hd
  exact ⟨k, by rw [pow_succ]; ring⟩

lemma not_two_pow_succ_dvd_of_odd {L : ℕ} {d : ℤ} (hd : Odd d) :
    ¬ (2 : ℤ) ^ (L + 1) ∣ 2 ^ L * d := by
  intro h
  rw [pow_succ, mul_dvd_mul_iff_left (pow_ne_zero L two_ne_zero)] at h
  exact (Int.not_even_iff_odd.mpr hd) (even_iff_two_dvd.mpr h)

lemma odd_of_sq_eq_one {e : ℤ} (he : e ^ 2 = 1) : Odd e := by
  have : (e - 1) * (e + 1) = 0 := by linear_combination he
  rcases mul_eq_zero.mp this with h | h
  · obtain rfl : e = 1 := by linarith
    exact odd_one
  · obtain rfl : e = -1 := by linarith
    exact ⟨-1, by norm_num⟩

/-! ## Lemma `lem:secondmoment` -/

theorem second_moment (q e : ℤ) (he : e ^ 2 = 1) (A : ℕ) (x : ℕ → ℤ) (a : ℕ → ℕ)
    (hper : x A = x 0) (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) = q * x i + e) :
    ∑ i ∈ range A, ((4 : ℤ) ^ a i - q ^ 2) * x (i + 1) ^ 2
      = 2 * q * e * ∑ i ∈ range A, x i + A := by
  have hterm : ∀ i ∈ range A, ((4 : ℤ) ^ a i - q ^ 2) * x (i + 1) ^ 2
      = q ^ 2 * (x i ^ 2 - x (i + 1) ^ 2) + 2 * q * e * x i + 1 := by
    intro i hi
    have h := hcyc i (mem_range.mp hi)
    have h4 : (4 : ℤ) ^ a i = 2 ^ a i * 2 ^ a i := by rw [← mul_pow]; norm_num
    rw [h4]
    linear_combination (2 ^ a i * x (i + 1) + q * x i + e) * h + he
  have htel : ∑ i ∈ range A, (x i ^ 2 - x (i + 1) ^ 2) = 0 := by
    rw [sum_range_sub' (fun i => x i ^ 2) A, hper, sub_self]
  rw [sum_congr rfl hterm, sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, htel]
  simp

/-- On a cycle of odd states every halving exponent is at least `1`. -/
lemma exponent_pos {q e : ℤ} (hq : Odd q) (he : Odd e) {x y : ℤ} {n : ℕ} (hx : Odd x)
    (hy : Odd y) (h : 2 ^ n * y = q * x + e) : 1 ≤ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have hev : Even (q * x + e) := (hq.mul hx).add_odd he
    rw [pow_zero, one_mul] at h
    rw [← h] at hev
    exact (Int.not_even_iff_odd.mpr hy) hev
  · exact hn

/-! ## Corollaries `cor:exponenthistogram`, `cor:exponenthistogram32`, `cor:exponenthistogram64` -/

/-- The indicator of `y ≡ 3, 5 (mod 8)`. -/
def ind35 (y : ℤ) : ℤ := if y % 8 = 3 ∨ y % 8 = 5 then 1 else 0

lemma sq_modEq_of_modEq_eight {y r : ℤ} (h : r ≡ y [ZMOD 8]) : r ^ 2 ≡ y ^ 2 [ZMOD 16] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  obtain ⟨s, hs⟩ := h
  refine ⟨s * r + 4 * s ^ 2, ?_⟩
  have hy : y = r + 8 * s := by linarith
  rw [hy]; ring

/-- For odd `y`, `y^2 ≡ 1 + 8 [y ≡ 3, 5 (mod 8)] (mod 16)`. -/
lemma odd_sq_mod16 {y : ℤ} (hy : Odd y) : y ^ 2 ≡ 1 + 8 * ind35 y [ZMOD 16] := by
  have h8 : y % 8 = 1 ∨ y % 8 = 3 ∨ y % 8 = 5 ∨ y % 8 = 7 := by
    have := Int.odd_iff.mp hy; omega
  have hred : y ^ 2 ≡ (y % 8) ^ 2 [ZMOD 16] := (sq_modEq_of_modEq_eight (Int.mod_modEq y 8)).symm
  refine hred.trans ?_
  unfold ind35
  rcases h8 with h | h | h | h <;> rw [h] <;> decide

lemma pow_four_term {y : ℤ} (hy : Odd y) {n : ℕ} (hn : 1 ≤ n) :
    (4 : ℤ) ^ n * y ^ 2 ≡ 4 * (if n = 1 then 1 else 0) + 16 * (if n = 2 then 1 else 0)
      + 32 * (if n = 1 then ind35 y else 0) [ZMOD 64] := by
  rcases Nat.lt_or_ge n 3 with h3 | h3
  · interval_cases n
    · simp only [ite_true, pow_one, (by decide : (1 : ℕ) ≠ 2), ite_false]
      have h := (odd_sq_mod16 hy).mul_left' (c := 4)
      have e1 : (4 : ℤ) * 16 = 64 := by norm_num
      rw [e1] at h
      refine h.trans ?_
      rw [Int.modEq_iff_dvd]; exact ⟨0, by ring⟩
    · simp only [(by decide : (2 : ℕ) ≠ 1), ite_false, ite_true]
      obtain ⟨k, rfl⟩ := hy
      rw [Int.modEq_iff_dvd]
      exact ⟨-(k ^ 2 + k), by ring⟩
  · have hn1 : n ≠ 1 := by omega
    have hn2 : n ≠ 2 := by omega
    simp only [hn1, hn2, ite_false, mul_zero, add_zero]
    apply Int.modEq_zero_iff_dvd.mpr
    have : (4 : ℤ) ^ 3 ∣ 4 ^ n := pow_dvd_pow 4 h3
    exact Dvd.dvd.mul_right (by simpa using this) _

section Histogram

variable (q e : ℤ) (A : ℕ) (x : ℕ → ℤ) (a : ℕ → ℕ)

/-- `u`: the number of unit steps. -/
def u : ℕ := ((range A).filter (fun i => a i = 1)).card
/-- `w`: the number of steps with exponent `2`. -/
def w : ℕ := ((range A).filter (fun i => a i = 2)).card
/-- `v`: the number of states `≡ 3, 5 (mod 8)`. -/
def v : ℕ := ((range A).filter (fun i => x i % 8 = 3 ∨ x i % 8 = 5)).card
/-- `b`: the number of unit steps whose successor is `≡ 3, 5 (mod 8)`. -/
def b : ℕ := ((range A).filter (fun i => a i = 1 ∧ (x (i + 1) % 8 = 3 ∨ x (i + 1) % 8 = 5))).card

theorem histogram_mod64 (hq : Odd q) (he : e ^ 2 = 1) (hper : x A = x 0)
    (hodd : ∀ i, Odd (x i)) (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) = q * x i + e) :
    4 * (u A a : ℤ) + 16 * (w A a : ℤ) + 32 * (b A x a : ℤ)
      ≡ q ^ 2 * ∑ i ∈ range A, x i ^ 2 + 2 * q * e * ∑ i ∈ range A, x i + A [ZMOD 64] := by
  have hsm := second_moment q e he A x a hper hcyc
  have hshift := shift_sum A (fun i => x i ^ 2) (by simp [hper])
  -- the sum of `4^(a_i) x_(i+1)^2` equals the right side
  have hsum : ∑ i ∈ range A, (4 : ℤ) ^ a i * x (i + 1) ^ 2
      = q ^ 2 * ∑ i ∈ range A, x i ^ 2 + 2 * q * e * ∑ i ∈ range A, x i + A := by
    have : ∑ i ∈ range A, ((4 : ℤ) ^ a i - q ^ 2) * x (i + 1) ^ 2
        = ∑ i ∈ range A, (4 : ℤ) ^ a i * x (i + 1) ^ 2 - q ^ 2 * ∑ i ∈ range A, x (i + 1) ^ 2 := by
      rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
    rw [hshift] at this
    linarith
  rw [← hsum]
  have hterm : ∀ i ∈ range A, (4 : ℤ) ^ a i * x (i + 1) ^ 2
      ≡ 4 * (if a i = 1 then 1 else 0) + 16 * (if a i = 2 then 1 else 0)
        + 32 * (if a i = 1 ∧ (x (i + 1) % 8 = 3 ∨ x (i + 1) % 8 = 5) then 1 else 0) [ZMOD 64] := by
    intro i hi
    have hpos := exponent_pos hq (odd_of_sq_eq_one he) (hodd i) (hodd (i + 1))
      (hcyc i (mem_range.mp hi))
    refine (pow_four_term (hodd (i + 1)) hpos).trans ?_
    unfold ind35
    by_cases h1 : a i = 1 <;> simp [h1]
  have hR : ∑ i ∈ range A, (4 * (if a i = 1 then (1 : ℤ) else 0)
        + 16 * (if a i = 2 then 1 else 0)
        + 32 * (if a i = 1 ∧ (x (i + 1) % 8 = 3 ∨ x (i + 1) % 8 = 5) then 1 else 0))
      = 4 * (u A a : ℤ) + 16 * (w A a : ℤ) + 32 * (b A x a : ℤ) := by
    rw [sum_add_distrib, sum_add_distrib, ← mul_sum, ← mul_sum, ← mul_sum]
    simp only [u, w, b, natCast_card_filter]
  rw [← hR]
  exact (modEq_sum _ _ _ _ hterm).symm

theorem histogram_mod32 (hq : Odd q) (he : e ^ 2 = 1) (hper : x A = x 0)
    (hodd : ∀ i, Odd (x i)) (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) = q * x i + e) :
    4 * (u A a : ℤ) + 16 * (w A a : ℤ)
      ≡ q ^ 2 * ∑ i ∈ range A, x i ^ 2 + 2 * q * e * ∑ i ∈ range A, x i + A [ZMOD 32] := by
  have h := (histogram_mod64 q e A x a hq he hper hodd hcyc).of_dvd (by norm_num : (32 : ℤ) ∣ 64)
  refine Int.ModEq.trans ?_ h
  rw [Int.modEq_iff_dvd]; exact ⟨b A x a, by ring⟩

theorem histogram_mod16 (hq : Odd q) (he : e ^ 2 = 1) (hper : x A = x 0)
    (hodd : ∀ i, Odd (x i)) (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) = q * x i + e) :
    4 * (u A a : ℤ)
      ≡ q ^ 2 * (A + 8 * (v A x : ℤ)) + 2 * q * e * ∑ i ∈ range A, x i + A [ZMOD 16] := by
  have h := (histogram_mod32 q e A x a hq he hper hodd hcyc).of_dvd (by norm_num : (16 : ℤ) ∣ 32)
  have hsq : ∑ i ∈ range A, x i ^ 2 ≡ A + 8 * (v A x : ℤ) [ZMOD 16] := by
    refine (modEq_sum _ _ _ _ fun i _ => odd_sq_mod16 (hodd i)).trans ?_
    rw [sum_add_distrib, ← mul_sum]
    simp only [v, natCast_card_filter, ind35, sum_const, card_range, nsmul_eq_mul, mul_one]
    rfl
  have h2 : 4 * (u A a : ℤ) ≡ 4 * (u A a : ℤ) + 16 * (w A a : ℤ) [ZMOD 16] := by
    rw [Int.modEq_iff_dvd]; exact ⟨w A a, by ring⟩
  refine h2.trans (h.trans ?_)
  exact ((hsq.mul_left (q ^ 2)).add_right _).add_right _

end Histogram

/-! ## Lemma `lem:wordrun`: words, copies and the run length -/

/-- The constant `C` of a word: `C [] = 0`, `C (a :: w) = q ^ |w| + 2 ^ a * C w`
(the same value as the recursion of the article, read from the other end). -/
def C (q : ℤ) : List ℕ → ℤ
  | [] => 0
  | a :: w => q ^ w.length + 2 ^ a * C q w

/-- `C` satisfies the recursion of the article, `C_0 = 0`,
`C_j = q C_(j-1) + 2^(a_1 + ... + a_(j-1))`: adding a last letter `a` to a word `w` gives
`C (w ++ [a]) = q C w + 2^(sum w)`. -/
theorem C_append (q : ℤ) (a : ℕ) : ∀ (w : List ℕ), C q (w ++ [a]) = q * C q w + 2 ^ w.sum
  | [] => by simp [C]
  | c :: w => by
    simp only [List.cons_append, C, List.length_append, List.length_singleton,
      List.sum_cons, C_append q a w, pow_add, pow_succ]
    ring

/-- `Reaches q e w x y`: starting at `x`, the steps have exactly the halving exponents of
the word `w`, through odd states, and end at `y`. -/
def Reaches (q e : ℤ) : List ℕ → ℤ → ℤ → Prop
  | [], x, y => x = y
  | a :: w, x, y => ∃ z, Odd z ∧ 2 ^ a * z = q * x + e ∧ Reaches q e w z y

/-- The quantity `B = (q^k - 2^L) x + e C` of the article. -/
def B (q e : ℤ) (w : List ℕ) (x : ℤ) : ℤ := (q ^ w.length - 2 ^ w.sum) * x + e * C q w

theorem reaches_formula {q e : ℤ} :
    ∀ (w : List ℕ) (x y : ℤ), Reaches q e w x y → 2 ^ w.sum * y = q ^ w.length * x + e * C q w
  | [], x, y, h => by simp [Reaches] at h; simp [h, C]
  | a :: w, x, y, ⟨z, _, hz, hr⟩ => by
    have ih := reaches_formula w z y hr
    simp only [List.sum_cons, List.length_cons, C, pow_add, pow_succ]
    linear_combination 2 ^ a * ih + q ^ w.length * hz

lemma C_odd {q : ℤ} (hq : Odd q) :
    ∀ (w : List ℕ), w ≠ [] → (∀ c ∈ w, 1 ≤ c) → Odd (C q w)
  | [], h, _ => absurd rfl h
  | a :: w, _, hpos => by
    simp only [C]
    have ha : a ≠ 0 := by have := hpos a (by simp); omega
    exact (hq.pow).add_even ((Int.even_pow.mpr ⟨even_two, ha⟩).mul_right _)

lemma sum_pos_of_ne_nil : ∀ (w : List ℕ), w ≠ [] → (∀ c ∈ w, 1 ≤ c) → 1 ≤ w.sum
  | [], h, _ => absurd rfl h
  | a :: w, _, hpos => by
    have := hpos a (by simp); simp only [List.sum_cons]; omega

lemma reaches_odd {q e : ℤ} :
    ∀ (w : List ℕ) (x y : ℤ), w ≠ [] → Reaches q e w x y → Odd y
  | [], _, _, h, _ => absurd rfl h
  | [_], _, y, _, ⟨z, hz, _, hr⟩ => by
    have hzy : z = y := hr
    rwa [← hzy]
  | a :: b :: w, _, y, _, ⟨z, _, _, hr⟩ => reaches_odd (b :: w) z y (by simp) hr

/-- The key identity: after a first step `2^a z = q x + e`, `B` of the word `a :: w` at `x`
is `2^a B(w, z) + 2^L (z - x)`. -/
lemma B_cons (q e : ℤ) (a : ℕ) (w : List ℕ) (x z : ℤ) (hz : 2 ^ a * z = q * x + e) :
    B q e (a :: w) x = 2 ^ a * B q e w z + 2 ^ (a :: w).sum * (z - x) := by
  simp only [B, C, List.sum_cons, List.length_cons, pow_add, pow_succ]
  linear_combination (-(q ^ w.length)) * hz

theorem reaches_iff {q e : ℤ} (hq : Odd q) (he : Odd e) :
    ∀ (w : List ℕ) (x : ℤ), Odd x → (∀ c ∈ w, 1 ≤ c) →
      ((∃ y, Reaches q e w x y) ↔ 2 ^ (w.sum + 1) ∣ B q e w x)
  | [], x, _, _ => by simp [Reaches, B, C]
  | a :: w, x, hx, hpos => by
    have hposw : ∀ c ∈ w, 1 ≤ c := fun c hc => hpos c (by simp [hc])
    have ha : 1 ≤ a := hpos a (by simp)
    have hL : (a :: w).sum = a + w.sum := List.sum_cons
    constructor
    · rintro ⟨y, z, hzo, hz, hr⟩
      have ih := (reaches_iff hq he w z hzo hposw).mp ⟨y, hr⟩
      rw [B_cons q e a w x z hz]
      refine dvd_add ?_ (two_pow_succ_dvd_of_even (hzo.sub_odd hx))
      rw [hL, show a + w.sum + 1 = a + (w.sum + 1) by ring, pow_add]
      exact mul_dvd_mul_left _ ih
    · intro hB
      -- Step 1: `2^a ∣ q x + e`.
      have hdiv : (2 : ℤ) ^ a ∣ q * x + e := by
        have hexp : B q e (a :: w) x
            = q ^ w.length * (q * x + e) + 2 ^ a * (e * C q w) - 2 ^ (a + w.sum) * x := by
          simp only [B, C, List.sum_cons, List.length_cons, pow_succ]; ring
        have h1 : (2 : ℤ) ^ a ∣ B q e (a :: w) x :=
          (pow_dvd_pow 2 (by rw [hL]; omega)).trans hB
        have h2 : (2 : ℤ) ^ a ∣ 2 ^ (a + w.sum) * x :=
          Dvd.dvd.mul_right (pow_dvd_pow 2 (by omega)) _
        have h3 : (2 : ℤ) ^ a ∣ q ^ w.length * (q * x + e) := by
          have : q ^ w.length * (q * x + e)
              = B q e (a :: w) x - 2 ^ a * (e * C q w) + 2 ^ (a + w.sum) * x := by
            rw [hexp]; ring
          rw [this]
          exact dvd_add (dvd_sub h1 (dvd_mul_right _ _)) h2
        exact (isCoprime_two_pow hq a w.length).dvd_of_dvd_mul_left h3
      obtain ⟨z, hz⟩ := hdiv
      have hz' : 2 ^ a * z = q * x + e := hz.symm
      have hBz := B_cons q e a w x z hz'
      -- Step 2: `z` is odd.
      have hzo : Odd z := by
        by_contra hne
        have hze : Even z := Int.not_odd_iff_even.mp hne
        have hzx : Odd (z - x) := hze.sub_odd hx
        by_cases hw : w = []
        · subst hw
          have hB0 : B q e [] z = 0 := by simp [B, C]
          rw [hBz, hB0, mul_zero, zero_add] at hB
          exact not_two_pow_succ_dvd_of_odd hzx hB
        · have hS := sum_pos_of_ne_nil w hw hposw
          have hCo := C_odd hq w hw hposw
          have hBo : Odd (B q e w z) := by
            unfold B
            exact (Even.mul_left hze _).add_odd ((he.mul hCo))
          have hsplit : B q e (a :: w) x
              = 2 ^ a * (B q e w z + 2 ^ w.sum * (z - x)) := by
            rw [hBz, hL, pow_add]; ring
          have hodd2 : Odd (B q e w z + 2 ^ w.sum * (z - x)) := by
            refine hBo.add_even ?_
            exact (Int.even_pow.mpr ⟨even_two, by omega⟩).mul_right _
          rw [hsplit] at hB
          have : (2 : ℤ) ^ (a + 1) ∣ 2 ^ a * (B q e w z + 2 ^ w.sum * (z - x)) :=
            (pow_dvd_pow 2 (by rw [hL]; omega)).trans hB
          exact not_two_pow_succ_dvd_of_odd hodd2 this
      -- Step 3: the rest of the word, by induction.
      have hrest : (2 : ℤ) ^ (a + 1 + w.sum) ∣ 2 ^ a * B q e w z := by
        have h2 : (2 : ℤ) ^ ((a :: w).sum + 1) ∣ 2 ^ (a :: w).sum * (z - x) :=
          two_pow_succ_dvd_of_even (hzo.sub_odd hx)
        have : 2 ^ a * B q e w z = B q e (a :: w) x - 2 ^ (a :: w).sum * (z - x) := by
          rw [hBz]; ring
        rw [this, show a + 1 + w.sum = (a :: w).sum + 1 by rw [hL]; ring]
        exact dvd_sub hB h2
      rw [show a + 1 + w.sum = a + (w.sum + 1) by ring, pow_add,
        mul_dvd_mul_iff_left (pow_ne_zero a two_ne_zero)] at hrest
      obtain ⟨y, hr⟩ := (reaches_iff hq he w z hzo hposw).mpr hrest
      exact ⟨y, z, hzo, hz', hr⟩

/-- `Copies q e w n x`: starting at `x`, `n` full consecutive copies of the word `w`. -/
def Copies (q e : ℤ) (w : List ℕ) : ℕ → ℤ → Prop
  | 0, _ => True
  | n + 1, x => ∃ y, Reaches q e w x y ∧ Copies q e w n y

lemma B_even {q e : ℤ} (hq : Odd q) (he : Odd e) (w : List ℕ) (hw : w ≠ [])
    (hpos : ∀ c ∈ w, 1 ≤ c) {x : ℤ} (hx : Odd x) : 2 ∣ B q e w x := by
  have hS := sum_pos_of_ne_nil w hw hpos
  have h1 : Odd ((q ^ w.length - 2 ^ w.sum) * x) :=
    (hq.pow.sub_even (Int.even_pow.mpr ⟨even_two, by omega⟩)).mul hx
  exact even_iff_two_dvd.mp (h1.add_odd (he.mul (C_odd hq w hw hpos)))

/-- `B` after one full copy: `2^L B(y) = q^k B(x)`. -/
lemma B_after {q e : ℤ} (w : List ℕ) {x y : ℤ} (h : Reaches q e w x y) :
    2 ^ w.sum * B q e w y = q ^ w.length * B q e w x := by
  have hf := reaches_formula w x y h
  unfold B
  linear_combination (q ^ w.length - 2 ^ w.sum) * hf

theorem copies_iff {q e : ℤ} (hq : Odd q) (he : Odd e) (w : List ℕ) (hw : w ≠ [])
    (hpos : ∀ c ∈ w, 1 ≤ c) :
    ∀ (n : ℕ) (x : ℤ), Odd x → (Copies q e w n x ↔ 2 ^ (n * w.sum + 1) ∣ B q e w x)
  | 0, x, hx => by simp [Copies, B_even hq he w hw hpos hx]
  | n + 1, x, hx => by
    have hexp : (n + 1) * w.sum + 1 = w.sum + (n * w.sum + 1) := by ring
    constructor
    · rintro ⟨y, hr, hc⟩
      have hy := reaches_odd w x y hw hr
      have h1 := (copies_iff hq he w hw hpos n y hy).mp hc
      have h2 : (2 : ℤ) ^ ((n + 1) * w.sum + 1) ∣ q ^ w.length * B q e w x := by
        rw [← B_after w hr, hexp, pow_add]
        exact mul_dvd_mul_left _ h1
      exact (isCoprime_two_pow hq _ _).dvd_of_dvd_mul_left h2
    · intro hB
      have hB1 : (2 : ℤ) ^ (w.sum + 1) ∣ B q e w x :=
        (pow_dvd_pow 2 (by rw [hexp]; omega)).trans hB
      obtain ⟨y, hr⟩ := (reaches_iff hq he w x hx hpos).mpr hB1
      have hy := reaches_odd w x y hw hr
      refine ⟨y, hr, (copies_iff hq he w hw hpos n y hy).mpr ?_⟩
      have h2 : (2 : ℤ) ^ w.sum * 2 ^ (n * w.sum + 1) ∣ 2 ^ w.sum * B q e w y := by
        rw [B_after w hr, ← pow_add, ← hexp]
        exact Dvd.dvd.mul_left hB _
      exact (mul_dvd_mul_iff_left (pow_ne_zero _ two_ne_zero)).mp h2

/-- The run length: for `B ≠ 0`, exactly the `n ≤ (v_2(B) - 1)/L` copies occur, so the
number of full consecutive copies is `⌊(v_2(B) - 1)/L⌋`. -/
theorem copies_iff_le {q e : ℤ} (hq : Odd q) (he : Odd e) (w : List ℕ) (hw : w ≠ [])
    (hpos : ∀ c ∈ w, 1 ≤ c) (n : ℕ) {x : ℤ} (hx : Odd x) (hB : B q e w x ≠ 0) :
    Copies q e w n x ↔ n ≤ (padicValInt 2 (B q e w x) - 1) / w.sum := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hS := sum_pos_of_ne_nil w hw hpos
  rw [copies_iff hq he w hw hpos n x hx, Nat.le_div_iff_mul_le hS]
  have key : (2 : ℤ) ^ (n * w.sum + 1) ∣ B q e w x ↔ n * w.sum + 1 ≤ padicValInt 2 (B q e w x) := by
    have := padicValInt_dvd_iff (p := 2) (n * w.sum + 1) (B q e w x)
    simpa [hB] using this
  have hv : 1 ≤ padicValInt 2 (B q e w x) := by
    have := padicValInt_dvd_iff (p := 2) 1 (B q e w x)
    simp only [Nat.cast_ofNat, pow_one, hB, false_or] at this
    exact this.mp (B_even hq he w hw hpos hx)
  rw [key]
  clear key
  generalize padicValInt 2 (B q e w x) = v at hv ⊢
  omega

/-- Lemma `lem:fixedexponentrun`: the word `(r)`, with `B_r(x) = (q - 2^r) x + e`. -/
theorem fixed_exponent_run {q e : ℤ} (hq : Odd q) (he : Odd e) {r : ℕ} (hr : 1 ≤ r) (n : ℕ)
    {x : ℤ} (hx : Odd x) (hB : (q - 2 ^ r) * x + e ≠ 0) :
    Copies q e [r] n x ↔ n ≤ (padicValInt 2 ((q - 2 ^ r) * x + e) - 1) / r := by
  have hBr : B q e [r] x = (q - 2 ^ r) * x + e := by simp [B, C]
  have := copies_iff_le hq he [r] (by simp) (by simpa using hr) n hx (by rwa [hBr])
  simpa [hBr] using this

/-- Lemma `lem:unitsteprun`: the word `(1)`, with `B(x) = (q - 2) x + e`. -/
theorem unit_step_run {q e : ℤ} (hq : Odd q) (he : Odd e) (n : ℕ) {x : ℤ} (hx : Odd x)
    (hB : (q - 2) * x + e ≠ 0) :
    Copies q e [1] n x ↔ n ≤ padicValInt 2 ((q - 2) * x + e) - 1 := by
  have := fixed_exponent_run hq he le_rfl n hx (by simpa using hB)
  simpa using this

/-! ## Lemma `lem:prefixpacking` -/

/-- Two states that start the same word of cost `L` and are carried to odd states differ by
a multiple of `2^(L+1)`. -/
theorem prefix_dvd {q e : ℤ} (hq : Odd q) (w : List ℕ) {x y x' y' : ℤ}
    (hx : Reaches q e w x x') (hy : Reaches q e w y y') (hx' : Odd x') (hy' : Odd y') :
    2 ^ (w.sum + 1) ∣ x - y := by
  have h1 := reaches_formula w x x' hx
  have h2 := reaches_formula w y y' hy
  have h3 : (2 : ℤ) ^ (w.sum + 1) ∣ q ^ w.length * (x - y) := by
    have : q ^ w.length * (x - y) = 2 ^ w.sum * (x' - y') := by linear_combination h2 - h1
    rw [this]
    exact two_pow_succ_dvd_of_even (hx'.sub_odd hy')
  exact (isCoprime_two_pow hq _ _).dvd_of_dvd_mul_left h3

/-- Sorted states `s 0 < s 1 < ... < s (m-1)` with pairwise differences divisible by
`d > 0` satisfy `s i ≥ s 0 + i d`; in particular the range is at least `(m-1) d`. -/
theorem range_bound (d : ℤ) (hd : 0 < d) (m : ℕ) (s : ℕ → ℤ)
    (hmono : ∀ i, i + 1 < m → s i < s (i + 1)) (hdvd : ∀ i j, d ∣ s i - s j) :
    ∀ i, i < m → s 0 + i * d ≤ s i
  | 0, _ => by simp
  | i + 1, hi => by
    have ih := range_bound d hd m s hmono hdvd i (by omega)
    have hlt := hmono i hi
    have hgap : d ≤ s (i + 1) - s i := Int.le_of_dvd (by linarith) (hdvd (i + 1) i)
    push_cast
    linarith

end TwoPrimesCollatzIVCycles
