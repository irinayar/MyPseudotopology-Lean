import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-!
# TwoPrimesCollatzIVReciprocal: the reciprocal-mass bound for cycles of `T_q` and `U_q`

Claude, Sunday 2026-12-27 (Phoenix). Second Lean module for TwoPrimesCollatzIV.

Formalizes Lemma `lem:reciprocalmass` of TwoPrimesCollatzIV.tex: on a cycle
`2^(a_i) x_(i+1) = q x_i + e` of distinct positive odd states (`e = 1` for `T_q`,
`e = -1` for `U_q`, odd `q ≥ 3`), with `L = ∑ a_i`, `D = L log 2 - A log q` and any odd
`m` below every state (for instance the minimum),

* `reciprocal_mass_plus`  (`e = 1`):  `q |D| ≤ ∑_(j<A) 1/(m + 2j)`;
* `reciprocal_mass_minus` (`e = -1`): `q |D| ≤ ∑_(j<A) 1/(m + 2j - 1/q)`.

The steps are those of the proof in the article: the product identity
`∏ (q x_i + e)/(q x_i) = 2^L / q^A` (`prod_ratio`), so `D = ∑ log((q x_i + e)/(q x_i))`
(`log_identity`); the bounds `log y ≤ y - 1` and `1 - 1/y ≤ log y` on each term; and the
sorted bound `x_(j) ≥ m + 2j` for distinct odd states (`sorted_bound`, `rearrange`).
Neither nonconstancy of the cycle nor `A ≥ 1` is needed. No `sorry`, no new axiom.
-/

open Finset

namespace TwoPrimesCollatzIVReciprocal

lemma prod_shift (A : ℕ) (f : ℕ → ℝ) (h : f A = f 0) :
    ∏ i ∈ range A, f (i + 1) = ∏ i ∈ range A, f i := by
  cases A with
  | zero => simp
  | succ n => rw [prod_range_succ, prod_range_succ', h]

variable {q A : ℕ} {x a : ℕ → ℕ}

/-- The product identity `∏ (q x_i + e)/(q x_i) = 2^L / q^A`. -/
lemma prod_ratio (e : ℝ) (hq : 0 < q) (hx : ∀ i < A, 0 < x i) (hper : x A = x 0)
    (hcyc : ∀ i < A, (2 : ℝ) ^ a i * x (i + 1) = q * x i + e) :
    ∏ i ∈ range A, (((q : ℝ) * x i + e) / (q * x i))
      = (2 : ℝ) ^ (∑ i ∈ range A, a i) / (q : ℝ) ^ A := by
  have hxne : ∏ i ∈ range A, (x i : ℝ) ≠ 0 :=
    prod_ne_zero_iff.mpr fun i hi => Nat.cast_ne_zero.mpr (hx i (mem_range.mp hi)).ne'
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have h0 : ∏ i ∈ range A, ((q : ℝ) * x i + e) = ∏ i ∈ range A, ((2 : ℝ) ^ a i * x (i + 1)) :=
    prod_congr rfl fun i hi => (hcyc i (mem_range.mp hi)).symm
  have h1 : ∏ i ∈ range A, ((q : ℝ) * x i + e)
      = (2 : ℝ) ^ (∑ i ∈ range A, a i) * ∏ i ∈ range A, (x i : ℝ) := by
    rw [h0, prod_mul_distrib, prod_pow_eq_pow_sum,
      prod_shift A (fun i => (x i : ℝ)) (by simp [hper])]
  rw [prod_div_distrib, h1, prod_mul_distrib, prod_const, card_range]
  field_simp

/-- `L log 2 - A log q = ∑ log((q x_i + e)/(q x_i))`. -/
lemma log_identity (e : ℝ) (hq : 0 < q) (hx : ∀ i < A, 0 < x i)
    (hne : ∀ i < A, (q : ℝ) * x i + e ≠ 0) (hper : x A = x 0)
    (hcyc : ∀ i < A, (2 : ℝ) ^ a i * x (i + 1) = q * x i + e) :
    ∑ i ∈ range A, Real.log (((q : ℝ) * x i + e) / (q * x i))
      = ((∑ i ∈ range A, a i : ℕ) : ℝ) * Real.log 2 - A * Real.log q := by
  have hqne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne'
  have hterm : ∀ i ∈ range A, ((q : ℝ) * x i + e) / (q * x i) ≠ 0 := fun i hi => by
    have hi' := mem_range.mp hi
    have hxne : (x i : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hx i hi').ne'
    exact div_ne_zero (hne i hi') (mul_ne_zero hqne hxne)
  rw [← Real.log_prod hterm, prod_ratio e hq hx hper hcyc,
    Real.log_div (by positivity) (pow_ne_zero _ hqne), Real.log_pow, Real.log_pow]

/-- Distinct odd numbers `≥ m` (`m` odd): the sum of a function decreasing from `m` on is
at most its sum over `m, m + 2, ..., m + 2(n-1)`, `n` the number of them. -/
lemma sorted_bound (g : ℕ → ℝ) (m : ℕ) (hm : m % 2 = 1)
    (hg : ∀ s t, m ≤ s → s ≤ t → g t ≤ g s) :
    ∀ S : Finset ℕ, (∀ s ∈ S, s % 2 = 1 ∧ m ≤ s) →
      ∑ s ∈ S, g s ≤ ∑ j ∈ range S.card, g (m + 2 * j) := by
  intro S
  induction S using Finset.induction_on_max with
  | empty => simp
  | insert M S hlt ih =>
    intro hS
    have hMS : M ∉ S := fun h => lt_irrefl _ (hlt M h)
    rw [sum_insert hMS, card_insert_of_notMem hMS, sum_range_succ]
    have h1 := ih fun s hs => hS s (mem_insert_of_mem hs)
    have hM := hS M (mem_insert_self M S)
    have hcard : S.card + 1 ≤ (M - m) / 2 + 1 := by
      have hsub : insert M S ⊆ (range ((M - m) / 2 + 1)).image (fun j => m + 2 * j) := by
        intro s hs
        obtain ⟨hs1, hs2⟩ := hS s hs
        have hsM : s ≤ M := by
          rcases mem_insert.mp hs with h | h
          · omega
          · exact (hlt s h).le
        rw [mem_image]
        exact ⟨(s - m) / 2, mem_range.mpr (by omega), by omega⟩
      have := card_le_card hsub
      rw [card_insert_of_notMem hMS] at this
      exact this.trans (card_image_le.trans (by simp))
    have hg' : g M ≤ g (m + 2 * S.card) := hg _ _ (by omega) (by omega)
    linarith

/-- The sorted bound for `1/(x - c)`, `c < 1`, over distinct odd states `≥ m`. -/
lemma rearrange (c : ℝ) (hc1 : c < 1) (hodd : ∀ i < A, x i % 2 = 1)
    (hinj : Set.InjOn x (range A)) {m : ℕ} (hm : m % 2 = 1) (hmx : ∀ i < A, m ≤ x i) :
    ∑ i ∈ range A, 1 / ((x i : ℝ) - c) ≤ ∑ j ∈ range A, 1 / ((m : ℝ) + 2 * j - c) := by
  have hg : ∀ s t : ℕ, m ≤ s → s ≤ t → 1 / ((t : ℝ) - c) ≤ 1 / ((s : ℝ) - c) := by
    intro s t hs hst
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
    have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
    apply one_div_le_one_div_of_le <;> linarith
  have key := sorted_bound (fun s => 1 / ((s : ℝ) - c)) m hm hg ((range A).image x) (by
    intro s hs
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
    exact ⟨hodd i (mem_range.mp hi), hmx i (mem_range.mp hi)⟩)
  rw [sum_image hinj, card_image_of_injOn hinj, card_range] at key
  push_cast at key
  exact key

/-- Lemma `lem:reciprocalmass`, `e = 1` (the map `T_q`). -/
theorem reciprocal_mass_plus (hq : 3 ≤ q) (hodd : ∀ i < A, x i % 2 = 1)
    (hinj : Set.InjOn x (range A)) (hper : x A = x 0)
    (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) = q * x i + 1)
    {m : ℕ} (hm : m % 2 = 1) (hmx : ∀ i < A, m ≤ x i) :
    (q : ℝ) * |((∑ i ∈ range A, a i : ℕ) : ℝ) * Real.log 2 - A * Real.log q|
      ≤ ∑ j ∈ range A, 1 / ((m : ℝ) + 2 * j) := by
  have hx : ∀ i < A, 0 < x i := fun i hi => by have := hodd i hi; omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hxR : ∀ i < A, (0 : ℝ) < x i := fun i hi => by exact_mod_cast hx i hi
  have hcycR : ∀ i < A, (2 : ℝ) ^ a i * x (i + 1) = q * x i + 1 := fun i hi => by
    exact_mod_cast hcyc i hi
  have hD := log_identity 1 (by omega) hx
    (fun i hi => by have := hxR i hi; positivity) hper hcycR
  have hterm : ∀ i ∈ range A, 0 ≤ Real.log (((q : ℝ) * x i + 1) / (q * x i)) ∧
      (q : ℝ) * Real.log (((q : ℝ) * x i + 1) / (q * x i)) ≤ 1 / (x i : ℝ) := by
    intro i hi
    have hxi := hxR i (mem_range.mp hi)
    have hqx : (0 : ℝ) < q * x i := mul_pos hq0 hxi
    constructor
    · apply Real.log_nonneg
      rw [le_div_iff₀ hqx]; linarith
    · have h := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < (q * x i + 1) / (q * x i) from div_pos (by linarith) hqx)
      have h2 : ((q : ℝ) * x i + 1) / (q * x i) - 1 = 1 / (q * x i) := by
        field_simp; ring
      rw [h2] at h
      calc (q : ℝ) * Real.log (((q : ℝ) * x i + 1) / (q * x i)) ≤ q * (1 / (q * x i)) :=
            mul_le_mul_of_nonneg_left h hq0.le
        _ = 1 / (x i : ℝ) := by field_simp
  have hD0 : 0 ≤ ((∑ i ∈ range A, a i : ℕ) : ℝ) * Real.log 2 - A * Real.log q := by
    rw [← hD]; exact sum_nonneg fun i hi => (hterm i hi).1
  have hr := rearrange 0 (by norm_num) hodd hinj hm hmx
  simp only [sub_zero] at hr
  rw [abs_of_nonneg hD0, ← hD, mul_sum]
  exact (sum_le_sum fun i hi => (hterm i hi).2).trans hr

/-- Lemma `lem:reciprocalmass`, `e = -1` (the map `U_q`). -/
theorem reciprocal_mass_minus (hq : 3 ≤ q) (hodd : ∀ i < A, x i % 2 = 1)
    (hinj : Set.InjOn x (range A)) (hper : x A = x 0)
    (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) + 1 = q * x i)
    {m : ℕ} (hm : m % 2 = 1) (hmx : ∀ i < A, m ≤ x i) :
    (q : ℝ) * |((∑ i ∈ range A, a i : ℕ) : ℝ) * Real.log 2 - A * Real.log q|
      ≤ ∑ j ∈ range A, 1 / ((m : ℝ) + 2 * j - 1 / q) := by
  have hx : ∀ i < A, 0 < x i := fun i hi => by have := hodd i hi; omega
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hx1 : ∀ i < A, (1 : ℝ) ≤ x i := fun i hi => by exact_mod_cast hx i hi
  have hcycR : ∀ i < A, (2 : ℝ) ^ a i * x (i + 1) = q * x i + -1 := fun i hi => by
    have := (by exact_mod_cast hcyc i hi : (2 : ℝ) ^ a i * x (i + 1) + 1 = q * x i)
    linarith
  have hD := log_identity (-1) (by omega) hx
    (fun i hi => by have := hx1 i hi; nlinarith) hper hcycR
  have hterm : ∀ i ∈ range A, Real.log (((q : ℝ) * x i + -1) / (q * x i)) ≤ 0 ∧
      -((q : ℝ) * Real.log (((q : ℝ) * x i + -1) / (q * x i))) ≤ 1 / ((x i : ℝ) - 1 / q) := by
    intro i hi
    have hxi := hx1 i (mem_range.mp hi)
    have hqx : (1 : ℝ) < q * x i := by nlinarith
    have hqx0 : (0 : ℝ) < q * x i := by linarith
    have ht : (0 : ℝ) < ((q : ℝ) * x i + -1) / (q * x i) := div_pos (by linarith) hqx0
    constructor
    · apply Real.log_nonpos ht.le
      rw [div_le_one hqx0]; linarith
    · have h := Real.one_sub_inv_le_log_of_pos ht
      have hne1 : (q : ℝ) * x i + -1 ≠ 0 := (by linarith : (0 : ℝ) < q * x i + -1).ne'
      have hne2 : (q : ℝ) * x i - 1 ≠ 0 := (by linarith : (0 : ℝ) < q * x i - 1).ne'
      have hne3 : (q : ℝ) ≠ 0 := hq0.ne'
      have hne4 : (x i : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < x i).ne'
      have h2 : 1 - (((q : ℝ) * x i + -1) / (q * x i))⁻¹ = -(1 / (q * x i - 1)) := by
        rw [inv_div]
        field_simp
        ring
      rw [h2] at h
      have h3 : (q : ℝ) * (1 / (q * x i - 1)) = 1 / ((x i : ℝ) - 1 / q) := by
        have hne5 : (x i : ℝ) - 1 / q ≠ 0 := by
          rw [sub_ne_zero]; intro h5
          have : (x i : ℝ) * q = 1 := by rw [h5]; field_simp
          nlinarith
        field_simp
      have h4 := mul_le_mul_of_nonneg_left h hq0.le
      linarith
  have hD0 : ((∑ i ∈ range A, a i : ℕ) : ℝ) * Real.log 2 - A * Real.log q ≤ 0 := by
    rw [← hD]; exact sum_nonpos fun i hi => (hterm i hi).1
  have hc : 1 / (q : ℝ) < 1 := by rw [div_lt_one hq0]; linarith
  rw [abs_of_nonpos hD0, ← hD, ← sum_neg_distrib, mul_sum]
  refine (sum_le_sum fun i hi => ?_).trans (rearrange (1 / q) hc hodd hinj hm hmx)
  rw [mul_neg]
  exact (hterm i hi).2

end TwoPrimesCollatzIVReciprocal
