import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination

/-!
# A problem about real numbers on a line

Let `ν ≥ 5` be odd. There are no `ν + 1` real numbers `z x` such that the products of any
two of them are integers congruent to `-1` modulo `ν - 1`, and
`∑ z² / (ν² + z²) = 1`, `∑ z / (ν² + z²) = 0`.

This is the case of three full groups in the proof that a boundary law on `n` sites uses at
least `n + 5` patterns if `4 ∣ n` and `n ≥ 16`.
-/

open Finset

namespace PVGEight

/-- If `u v ≥ K²` and `K ≤ N`, then `u / (N + u) + v / (N + v) ≥ 2 K / (N + K)`. -/
theorem two_low {N K u v : ℝ} (hN : 0 < N) (hK : 0 < K) (hKN : K ≤ N) (hu : 0 < u) (hv : 0 < v)
    (h : K ^ 2 ≤ u * v) : 2 * K / (N + K) ≤ u / (N + u) + v / (N + v) := by
  have s : 2 * K ≤ u + v := by nlinarith [sq_nonneg (u - v)]
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have a : 0 ≤ N * (N - K) * (u + v - 2 * K) :=
    mul_nonneg (mul_nonneg hN.le (by linarith)) (by linarith)
  have b : 0 ≤ N * (u * v - K ^ 2) := mul_nonneg hN.le (by linarith)
  nlinarith

/-- `a² / (N + a²) + d² / (N + d²) ≥ (a + d)² / (2 N + (a + d)²)`. -/
theorem pair_low {N a d : ℝ} (hN : 0 < N) (ha : 0 < a) (hd : 0 < d) :
    (a + d) ^ 2 / (2 * N + (a + d) ^ 2) ≤ a ^ 2 / (N + a ^ 2) + d ^ 2 / (N + d ^ 2) := by
  rw [div_add_div _ _ (by positivity) (by positivity), div_le_div_iff₀ (by positivity) (by positivity)]
  have e : (a ^ 2 * (N + d ^ 2) + (N + a ^ 2) * d ^ 2) * (2 * N + (a + d) ^ 2)
      - (a + d) ^ 2 * ((N + a ^ 2) * (N + d ^ 2))
      = N ^ 2 * (a - d) ^ 2 + a ^ 2 * d ^ 2 * (4 * N + (a + d) ^ 2) := by ring
  have : 0 ≤ N ^ 2 * (a - d) ^ 2 + a ^ 2 * d ^ 2 * (4 * N + (a + d) ^ 2) := by positivity
  linarith

theorem mono_low {N u v : ℝ} (hN : 0 < N) (hu : 0 ≤ u) (h : u ≤ v) :
    u / (N + u) ≤ v / (N + v) := by
  rw [div_le_div_iff₀ (by linarith) (by linarith)]; nlinarith

/-- Four numbers `a, b, -c, -d`: a lower bound from the product `(a + d) (b + c)`. -/
theorem four_low {N K a b c d : ℝ} (hN : 0 < N) (hK : 0 < K) (hKN : K ≤ 2 * N) (ha : 0 < a)
    (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) (h : K ≤ (a + d) * (b + c)) :
    2 * K / (2 * N + K) ≤ a ^ 2 / (N + a ^ 2) + b ^ 2 / (N + b ^ 2) + c ^ 2 / (N + c ^ 2)
      + d ^ 2 / (N + d ^ 2) := by
  have h1 := pair_low hN ha hd
  have h2 := pair_low hN hb hc
  have h3 := two_low (N := 2 * N) (K := K) (u := (a + d) ^ 2) (v := (b + c) ^ 2) (by linarith) hK
    hKN (by positivity) (by positivity) (by rw [← mul_pow]; exact pow_le_pow_left₀ hK.le h 2)
  linarith

theorem prod_low {N K a b : ℝ} (hN : 0 < N) (hK : 0 < K) (hKN : K ≤ N) (ha : 0 < a)
    (hb : 0 < b) (h : a * b = K) :
    2 * K / (N + K) ≤ a ^ 2 / (N + a ^ 2) + b ^ 2 / (N + b ^ 2) :=
  two_low hN hK hKN (by positivity) (by positivity) (by rw [← mul_pow, h])

/-- The four numbers next to `0`: the integers in their products. -/
theorem four_int {μ i j l m : ℤ} (hμ : 0 < μ) (hi : 1 ≤ i) (hj : 1 ≤ j) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (h : (μ * i - 1) * (μ * j - 1) = (μ * l + 1) * (μ * m + 1)) :
    (i * j - l * m) * μ = i + j + l + m ∧ 1 ≤ i * j - l * m := by
  have e : (i * j - l * m) * μ = i + j + l + m := by
    apply mul_left_cancel₀ hμ.ne'
    linear_combination h
  refine ⟨e, ?_⟩
  by_contra hc
  have : (i * j - l * m) * μ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg (by omega) hμ.le
  omega

/-- Two positive and two negative numbers, the case `ν ≥ 9`. -/
theorem four_nine {n a b c d : ℝ} (hn : 9 ≤ n) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (h : (n - 1) ^ 2 ≤ (a + d) * (b + c)) :
    1 < a ^ 2 / (n ^ 2 + a ^ 2) + b ^ 2 / (n ^ 2 + b ^ 2) + c ^ 2 / (n ^ 2 + c ^ 2)
      + d ^ 2 / (n ^ 2 + d ^ 2) + (n - 3) * ((n - 2) / (n ^ 2 + (n - 2))) := by
  have h1 := four_low (N := n ^ 2) (K := (n - 1) ^ 2) (by positivity) (by nlinarith) (by nlinarith)
    ha hb hc hd h
  refine lt_of_lt_of_le ?_ (add_le_add_left h1 _)
  rw [← mul_div_assoc, div_add_div _ _ (by nlinarith) (by nlinarith), lt_div_iff₀ (by
    apply mul_pos <;> nlinarith)]
  obtain ⟨e, rfl⟩ : ∃ e, n = 9 + e := ⟨n - 9, by ring⟩
  have he : 0 ≤ e := by linarith
  have : 0 ≤ e ^ 2 := by positivity
  have : 0 ≤ e ^ 3 := by positivity
  have : 0 ≤ e ^ 4 := by positivity
  nlinarith

/-- The case `ν = 7`. -/
theorem four_seven {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    {i j l m : ℤ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (e1 : a * b = 6 * i - 1) (e2 : c * d = 6 * j - 1) (e3 : a * c = 6 * l + 1)
    (e4 : b * d = 6 * m + 1) :
    1 < a ^ 2 / (49 + a ^ 2) + b ^ 2 / (49 + b ^ 2) + c ^ 2 / (49 + c ^ 2)
      + d ^ 2 / (49 + d ^ 2) + 4 * (5 / 54) := by
  obtain ⟨e, ht⟩ := four_int (μ := 6) (by norm_num) hi hj hl hm (by
    have : (6 * (i : ℝ) - 1) * (6 * j - 1) = (6 * l + 1) * (6 * m + 1) := by
      rw [← e1, ← e2, ← e3, ← e4]; ring
    exact_mod_cast this)
  have S : (a + d) * (b + c) = 6 * ((i : ℝ) + j + l + m) := by
    linear_combination e1 + e2 + e3 + e4
  rcases eq_or_lt_of_le ht with ht | ht
  · rw [← ht, one_mul] at e
    have : i ≤ 5 := by omega
    have : j ≤ 5 := by omega
    have : l ≤ 4 := by omega
    have hh : (l = 0 ∧ m = 4) ∨ (l = 4 ∧ m = 0) := by
      obtain rfl : m = 6 - i - j - l := by omega
      interval_cases i <;> interval_cases j <;> interval_cases l <;> omega
    rcases hh with ⟨-, rfl⟩ | ⟨rfl, -⟩
    · have := prod_low (N := 49) (K := 25) (by norm_num) (by norm_num) (by norm_num) hb hd
        (by rw [e4]; norm_num)
      have : 0 < a ^ 2 / (49 + a ^ 2) := by positivity
      have : 0 < c ^ 2 / (49 + c ^ 2) := by positivity
      norm_num at *; linarith
    · have := prod_low (N := 49) (K := 25) (by norm_num) (by norm_num) (by norm_num) ha hc
        (by rw [e3]; norm_num)
      have : 0 < b ^ 2 / (49 + b ^ 2) := by positivity
      have : 0 < d ^ 2 / (49 + d ^ 2) := by positivity
      norm_num at *; linarith
  · have : 12 ≤ i + j + l + m := by nlinarith
    have : (12 : ℝ) ≤ (i : ℝ) + j + l + m := by exact_mod_cast this
    have := four_low (N := 49) (K := 72) (by norm_num) (by norm_num) (by norm_num) ha hb hc hd
      (by rw [S]; linarith)
    norm_num at *; linarith

/-- The case `ν = 5`: only one possibility is left. -/
theorem four_five {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hab : a ≤ b) (hcd : c ≤ d)
    {i j l m : ℤ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hl : 0 ≤ l) (hm : 0 ≤ m)
    (e1 : a * b = 4 * i - 1) (e2 : c * d = 4 * j - 1) (e3 : a * c = 4 * l + 1)
    (e4 : b * d = 4 * m + 1)
    (hs : a ^ 2 / (25 + a ^ 2) + b ^ 2 / (25 + b ^ 2) + c ^ 2 / (25 + c ^ 2)
      + d ^ 2 / (25 + d ^ 2) + 2 * (3 / 28) ≤ 1) :
    a * b = 3 ∧ c * d = 3 ∧ a * c = 1 ∧ b * d = 9 := by
  have lm : l ≤ m := by
    have : a * c ≤ b * d := mul_le_mul hab hcd hc.le hb.le
    rw [e3, e4] at this
    have : (l : ℝ) ≤ m := by linarith
    exact_mod_cast this
  obtain ⟨e, ht⟩ := four_int (μ := 4) (by norm_num) hi hj hl hm (by
    have : (4 * (i : ℝ) - 1) * (4 * j - 1) = (4 * l + 1) * (4 * m + 1) := by
      rw [← e1, ← e2, ← e3, ← e4]; ring
    exact_mod_cast this)
  have S : (a + d) * (b + c) = 4 * ((i : ℝ) + j + l + m) := by
    linear_combination e1 + e2 + e3 + e4
  have t2 : i * j - l * m ≤ 2 := by
    by_contra hc'
    have : 12 ≤ i + j + l + m := by nlinarith
    have : (12 : ℝ) ≤ (i : ℝ) + j + l + m := by exact_mod_cast this
    have := four_low (N := 25) (K := 48) (by norm_num) (by norm_num) (by norm_num) ha hb hc hd
      (by rw [S]; linarith)
    norm_num at *; linarith
  have hh : (i = 1 ∧ j = 1 ∧ l = 0 ∧ m = 2) ∨ (l = 0 ∧ m = 5) ∨ (l = 1 ∧ m = 2) := by
    obtain h | h : i * j - l * m = 1 ∨ i * j - l * m = 2 := by omega
    · rw [h] at e
      have : i ≤ 4 := by omega
      have : j ≤ 4 := by omega
      have : l ≤ 4 := by omega
      obtain rfl : m = 4 - i - j - l := by omega
      interval_cases i <;> interval_cases j <;> interval_cases l <;> omega
    · rw [h] at e
      have : i ≤ 8 := by omega
      have : j ≤ 8 := by omega
      have : l ≤ 4 := by omega
      obtain rfl : m = 8 - i - j - l := by omega
      interval_cases i <;> interval_cases j <;> interval_cases l <;> omega
  rcases hh with ⟨rfl, rfl, rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨rfl, rfl⟩
  · refine ⟨?_, ?_, ?_, ?_⟩ <;> [rw [e1]; rw [e2]; rw [e3]; rw [e4]] <;> norm_num
  · have := prod_low (N := 25) (K := 21) (by norm_num) (by norm_num) (by norm_num) hb hd
      (by rw [e4]; norm_num)
    have : 0 < a ^ 2 / (25 + a ^ 2) := by positivity
    have : 0 < c ^ 2 / (25 + c ^ 2) := by positivity
    norm_num at *; linarith
  · have := prod_low (N := 25) (K := 9) (by norm_num) (by norm_num) (by norm_num) hb hd
      (by rw [e4]; norm_num)
    have := prod_low (N := 25) (K := 5) (by norm_num) (by norm_num) (by norm_num) ha hc
      (by rw [e3]; norm_num)
    norm_num at *; linarith

/-- The case `ν = 5`: a further number `w` with the sign of `a` and `b`. -/
theorem five_rest {a b c d w w' : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hw : 0 < w) (hab : a ≤ b)
    (e1 : a * b = 3) (e3 : a * c = 1) (e4 : b * d = 9)
    (hw' : 3 / 28 ≤ w' ^ 2 / (25 + w' ^ 2))
    {k k' : ℤ} (hk : w * a = 4 * k - 1) (hk' : w * c = 4 * k' + 1)
    (hs : a ^ 2 / (25 + a ^ 2) + b ^ 2 / (25 + b ^ 2) + c ^ 2 / (25 + c ^ 2)
      + d ^ 2 / (25 + d ^ 2) + (w ^ 2 / (25 + w ^ 2) + w' ^ 2 / (25 + w' ^ 2)) = 1) :
    a ^ 2 = 3 ∧ w ^ 2 = 3 := by
  have p1 := prod_low (N := 25) (K := 9) (by norm_num) (by norm_num) (by norm_num) hb hd e4
  have p2 := prod_low (N := 25) (K := 1) (by norm_num) (by norm_num) (by norm_num) ha hc e3
  have a3 : a ^ 2 ≤ 3 := by nlinarith
  have k1 : 1 ≤ k := by
    by_contra h
    have : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
    have : 0 < w * a := by positivity
    linarith
  have k0 : 0 ≤ k' := by
    by_contra h
    have : (k' : ℝ) ≤ -1 := by exact_mod_cast (by omega : k' ≤ -1)
    have : 0 < w * c := by positivity
    linarith
  rcases eq_or_lt_of_le k1 with h | h
  · rw [← h] at hk
    have wb : w = b := mul_right_cancel₀ ha.ne' (by push_cast at hk; linarith)
    subst wb
    rcases eq_or_lt_of_le k0 with h' | h'
    · rw [← h'] at hk'
      have wa : w = a := mul_right_cancel₀ hc.ne' (by rw [hk', e3]; norm_num)
      subst wa
      exact ⟨by rw [pow_two]; exact e1, by rw [pow_two]; exact e1⟩
    · have : (1 : ℝ) ≤ k' := by exact_mod_cast h'
      have h5 : 5 ≤ w * c := by linarith
      have : 15 ≤ w ^ 2 := by
        have : w ^ 2 = (w * c) * (a * w) := by linear_combination (-(w ^ 2)) * e3
        rw [this, e1]; linarith
      have := mono_low (N := 25) (u := 15) (v := w ^ 2) (by norm_num) (by norm_num) this
      norm_num at *; linarith
  · have : (2 : ℝ) ≤ k := by exact_mod_cast h
    have h7 : 7 ≤ w * a := by linarith
    have : 49 / 3 ≤ w ^ 2 := by
      have : 49 ≤ w ^ 2 * a ^ 2 := by rw [← mul_pow]; nlinarith
      have : w ^ 2 * a ^ 2 ≤ w ^ 2 * 3 := mul_le_mul_of_nonneg_left a3 (by positivity)
      linarith
    have := mono_low (N := 25) (u := 49 / 3) (v := w ^ 2) (by norm_num) (by norm_num) this
    norm_num at *; linarith

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The numbers do not all but one have the same sign. -/
theorem one_sign {ν : ℕ} (hν : 5 ≤ ν) (hc : ν + 1 ≤ Fintype.card κ) (z : κ → ℝ)
    (h0 : ∀ x, z x ≠ 0)
    (hz : ∀ x y, x ≠ y → ∃ k : ℤ, z x * z y = ((ν : ℝ) - 1) * k - 1)
    (h1 : ∑ x, z x ^ 2 / ((ν : ℝ) ^ 2 + z x ^ 2) = 1)
    (h2 : ∑ x, z x / ((ν : ℝ) ^ 2 + z x ^ 2) = 0)
    (hn : (univ.filter fun x => z x < 0).card ≤ 1) : False := by
  have n5 : (5 : ℝ) ≤ ν := by exact_mod_cast hν
  have hN : (0 : ℝ) < (ν : ℝ) ^ 2 := by positivity
  set A := univ.filter fun x => z x < 0 with hA
  set B := univ.filter fun x => 0 < z x ∧ z x < 1 with hB
  set C := univ.filter fun x => (ν : ℝ) < z x with hC
  set M := univ.filter fun x => 1 ≤ z x ∧ z x ≤ ν with hM
  have cB : B.card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    by_contra hne
    obtain ⟨k, hk⟩ := hz x y hne
    obtain ⟨-, a1, a2⟩ := mem_filter.mp hx
    obtain ⟨-, b1, b2⟩ := mem_filter.mp hy
    have p : 0 < z x * z y := by positivity
    have q : z x * z y < 1 := by nlinarith
    have : 1 ≤ k := by
      by_contra h
      have : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
      nlinarith
    have : (1 : ℝ) ≤ k := by exact_mod_cast this
    nlinarith
  have cC : C.card ≤ 1 := by
    rw [card_le_one]
    intro x hx y hy
    by_contra hne
    have a := (mem_filter.mp hx).2
    have b := (mem_filter.mp hy).2
    have f : ∀ w, (ν : ℝ) < w → 1 / 2 < w ^ 2 / ((ν : ℝ) ^ 2 + w ^ 2) := by
      intro w hw
      rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; nlinarith
    have : z x ^ 2 / ((ν : ℝ) ^ 2 + z x ^ 2) + z y ^ 2 / ((ν : ℝ) ^ 2 + z y ^ 2) ≤ 1 := by
      rw [← h1, ← sum_pair (f := fun x => z x ^ 2 / ((ν : ℝ) ^ 2 + z x ^ 2)) hne]
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => by positivity
    linarith [f _ a, f _ b]
  have cov : univ ⊆ A ∪ B ∪ C ∪ M := by
    intro x _
    simp only [hA, hB, hC, hM, mem_union, mem_filter, mem_univ, true_and]
    rcases lt_or_gt_of_ne (h0 x) with h | h
    · simp [h]
    · by_cases h' : z x < 1
      · simp [h, h']
      · by_cases h'' : (ν : ℝ) < z x
        · simp [h'']
        · right; exact ⟨not_lt.mp h', not_lt.mp h''⟩
  have cM : ν - 2 ≤ M.card := by
    have := (card_le_card cov).trans (card_union_le _ _)
    have := card_union_le (A ∪ B) C
    have := card_union_le A B
    rw [card_univ] at *
    omega
  have low : ∑ x ∈ M, 1 / ((ν : ℝ) ^ 2 + 1) ≤ ∑ x ∈ M, z x / ((ν : ℝ) ^ 2 + z x ^ 2) := by
    refine sum_le_sum fun x hx => ?_
    obtain ⟨-, a, b⟩ := mem_filter.mp hx
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr b), mul_nonneg (sub_nonneg.mpr a)
      (mul_nonneg (by linarith : (0 : ℝ) ≤ ν) (sub_nonneg.mpr (by linarith : (1 : ℝ) ≤ ν)))]
  have up : -(1 / (2 * (ν : ℝ))) ≤ ∑ x ∈ A, z x / ((ν : ℝ) ^ 2 + z x ^ 2) := by
    have f : ∀ x, -(1 / (2 * (ν : ℝ))) ≤ z x / ((ν : ℝ) ^ 2 + z x ^ 2) := by
      intro x
      rw [neg_le, ← neg_div, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [sq_nonneg ((ν : ℝ) + z x)]
    rcases (by omega : A.card = 0 ∨ A.card = 1) with h | h
    · rw [card_eq_zero.mp h, sum_empty]
      have : 0 < 1 / (2 * (ν : ℝ)) := by positivity
      linarith
    · obtain ⟨x, hx⟩ := card_eq_one.mp h
      rw [hx, sum_singleton]; exact f x
  have dAM : Disjoint A M := by
    rw [disjoint_left]; intro x hx hx'
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hx').2.1
    linarith
  have tot : ∑ x ∈ A ∪ M, z x / ((ν : ℝ) ^ 2 + z x ^ 2) ≤ 0 := by
    rw [← h2]
    refine sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ hx => ?_
    have : ¬ z x < 0 := fun h => hx (mem_union_left _ (mem_filter.mpr ⟨mem_univ _, h⟩))
    exact div_nonneg (not_lt.mp this) (by positivity)
  rw [sum_union dAM] at tot
  rw [sum_const, nsmul_eq_mul] at low
  have cM' : (ν : ℝ) - 2 ≤ M.card := by
    have : ν ≤ M.card + 2 := by omega
    have : (ν : ℝ) ≤ M.card + 2 := by exact_mod_cast this
    linarith
  have l2 : ((ν : ℝ) - 2) * (1 / ((ν : ℝ) ^ 2 + 1)) ≤ M.card * (1 / ((ν : ℝ) ^ 2 + 1)) :=
    mul_le_mul_of_nonneg_right cM' (by positivity)
  have l3 : 1 / (2 * (ν : ℝ)) < ((ν : ℝ) - 2) * (1 / ((ν : ℝ) ^ 2 + 1)) := by
    rw [mul_one_div, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  linarith

/-- The case `ν = 5`: the last two numbers `u` and `v`. -/
theorem five_end {a b c d u v : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (hu : u ≠ 0) (hv : v ≠ 0) (hab : a ≤ b) (hcd : c ≤ d)
    (e1 : a * b = 3) (e2 : c * d = 3) (e3 : a * c = 1) (e4 : b * d = 9)
    (lu : 3 / 28 ≤ u ^ 2 / (25 + u ^ 2)) (lv : 3 / 28 ≤ v ^ 2 / (25 + v ^ 2))
    (ua : ∃ k : ℤ, u * a = 4 * k - 1) (uc : ∃ k : ℤ, u * c = 4 * k + 1)
    (va : ∃ k : ℤ, v * a = 4 * k - 1) (vc : ∃ k : ℤ, v * c = 4 * k + 1)
    (hs : a ^ 2 / (25 + a ^ 2) + b ^ 2 / (25 + b ^ 2) + c ^ 2 / (25 + c ^ 2)
      + d ^ 2 / (25 + d ^ 2) + (u ^ 2 / (25 + u ^ 2) + v ^ 2 / (25 + v ^ 2)) = 1) : False := by
  have pos : ∀ w w' : ℝ, 0 < w → 3 / 28 ≤ w' ^ 2 / (25 + w' ^ 2) →
      (∃ k : ℤ, w * a = 4 * k - 1) → (∃ k : ℤ, w * c = 4 * k + 1) →
      a ^ 2 / (25 + a ^ 2) + b ^ 2 / (25 + b ^ 2) + c ^ 2 / (25 + c ^ 2)
      + d ^ 2 / (25 + d ^ 2) + (w ^ 2 / (25 + w ^ 2) + w' ^ 2 / (25 + w' ^ 2)) = 1 →
      a ^ 2 = 3 ∧ w ^ 2 = 3 := by
    rintro w w' hw hw' ⟨k, hk⟩ ⟨k', hk'⟩ h
    exact five_rest ha hb hc hd hw hab e1 e3 e4 hw' hk hk' h
  have neg : ∀ w w' : ℝ, w < 0 → 3 / 28 ≤ w' ^ 2 / (25 + w' ^ 2) →
      (∃ k : ℤ, w * a = 4 * k - 1) → (∃ k : ℤ, w * c = 4 * k + 1) →
      a ^ 2 / (25 + a ^ 2) + b ^ 2 / (25 + b ^ 2) + c ^ 2 / (25 + c ^ 2)
      + d ^ 2 / (25 + d ^ 2) + (w ^ 2 / (25 + w ^ 2) + w' ^ 2 / (25 + w' ^ 2)) = 1 →
      c ^ 2 = 3 ∧ w ^ 2 = 3 := by
    rintro w w' hw hw' ⟨k, hk⟩ ⟨k', hk'⟩ h
    have := five_rest (w := -w) (k := -k') (k' := -k) hc hd ha hb (by linarith) hcd e2
      (by linarith) (by linarith) hw' (by push_cast; linarith) (by push_cast; linarith)
      (by rw [neg_sq]; linarith)
    rwa [neg_sq] at this
  have prod : a ^ 2 * c ^ 2 = 1 := by rw [← mul_pow, e3]; norm_num
  have prod1 : a ^ 2 * b ^ 2 = 9 := by rw [← mul_pow, e1]; norm_num
  have prod2 : c ^ 2 * d ^ 2 = 9 := by rw [← mul_pow, e2]; norm_num
  have fin : ∀ A B C D : ℝ, A = 3 → A * C = 1 → A * B = 9 → C * D = 9 →
      A / (25 + A) + B / (25 + B) + C / (25 + C) + D / (25 + D)
        + (3 / (25 + 3) + 3 / (25 + 3)) ≠ 1 := by
    intro A B C D hA h1 h2 h3
    subst hA
    obtain rfl : C = 1 / 3 := by linarith
    obtain rfl : B = 3 := by linarith
    obtain rfl : D = 27 := by linarith
    norm_num
  rcases lt_or_gt_of_ne hu with su | su <;> rcases lt_or_gt_of_ne hv with sv | sv
  · obtain ⟨r1, r2⟩ := neg u v su lv ua uc hs
    obtain ⟨-, r3⟩ := neg v u sv lu va vc (by linarith)
    rw [r2, r3] at hs
    exact fin _ _ _ _ r1 (by rw [mul_comm]; exact prod) prod2 prod1 (by linarith)
  · obtain ⟨r1, -⟩ := neg u v su lv ua uc hs
    obtain ⟨r2, -⟩ := pos v u sv lu va vc (by linarith)
    rw [r1, r2] at prod; norm_num at prod
  · obtain ⟨r1, -⟩ := pos u v su lv ua uc hs
    obtain ⟨r2, -⟩ := neg v u sv lu va vc (by linarith)
    rw [r1, r2] at prod; norm_num at prod
  · obtain ⟨r1, r2⟩ := pos u v su lv ua uc hs
    obtain ⟨-, r3⟩ := pos v u sv lu va vc (by linarith)
    rw [r2, r3] at hs
    exact fin _ _ _ _ r1 prod prod1 prod2 hs

omit [Fintype κ] in
/-- The two smallest elements of a finite set for a function. -/
theorem two_min {A : Finset κ} (f : κ → ℝ) (h : 2 ≤ A.card) :
    ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ f x ≤ f y ∧ ∀ w ∈ A, w ≠ x → f y ≤ f w := by
  obtain ⟨x, hx, mx⟩ := exists_min_image A f (card_pos.mp (by omega))
  obtain ⟨y, hy, my⟩ := exists_min_image (A.erase x) f
    (card_pos.mp (by rw [card_erase_of_mem hx]; omega))
  exact ⟨x, hx, y, mem_of_mem_erase hy, (ne_of_mem_erase hy).symm, mx y (mem_of_mem_erase hy),
    fun w hw hne => my w (mem_erase.mpr ⟨hne, hw⟩)⟩

set_option maxHeartbeats 800000 in
/-- **The line problem has no solution.** -/
theorem line_false {ν : ℕ} (hν : 5 ≤ ν) (hodd : Odd ν) (hc : Fintype.card κ = ν + 1) (z : κ → ℝ)
    (hz : ∀ x y, x ≠ y → ∃ k : ℤ, z x * z y = ((ν : ℝ) - 1) * k - 1)
    (h1 : ∑ x, z x ^ 2 / ((ν : ℝ) ^ 2 + z x ^ 2) = 1)
    (h2 : ∑ x, z x / ((ν : ℝ) ^ 2 + z x ^ 2) = 0) : False := by
  have n5 : (5 : ℝ) ≤ ν := by exact_mod_cast hν
  have h0 : ∀ x, z x ≠ 0 := by
    intro x hx
    obtain ⟨y, hy⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card κ) x
    obtain ⟨k, hk⟩ := hz x y hy.symm
    rw [hx, zero_mul] at hk
    have : ((ν : ℤ) - 1) * k = 1 := by
      have : ((ν : ℝ) - 1) * k = 1 := by linarith
      exact_mod_cast this
    have := Int.le_of_dvd one_pos ⟨k, this.symm⟩
    omega
  set P := univ.filter fun x => 0 < z x with hP
  set N := univ.filter fun x => z x < 0 with hN
  have cN : 2 ≤ N.card := by
    by_contra h
    exact one_sign hν (by omega) z h0 hz h1 h2 (by convert (by omega : N.card ≤ 1))
  have cP : 2 ≤ P.card := by
    by_contra h
    refine one_sign hν (by omega) (fun x => -z x) (fun x => neg_ne_zero.mpr (h0 x)) ?_ ?_ ?_ ?_
    · intro x y hne
      obtain ⟨k, hk⟩ := hz x y hne
      exact ⟨k, by rw [neg_mul_neg]; exact hk⟩
    · simpa using h1
    · simp only [even_two, Even.neg_pow, neg_div, sum_neg_distrib, h2, neg_zero]
    · simp only [neg_lt_zero]; convert (by omega : P.card ≤ 1)
  obtain ⟨x1, hx1, x2, hx2, hx, lx, mx⟩ := two_min z cP
  obtain ⟨y1, hy1, y2, hy2, hy, ly, my⟩ := two_min (fun x => -z x) cN
  have a0 := (mem_filter.mp hx1).2
  have b0 := (mem_filter.mp hx2).2
  have c0 : 0 < -z y1 := by linarith [(mem_filter.mp hy1).2]
  have d0 : 0 < -z y2 := by linarith [(mem_filter.mp hy2).2]
  have ne : ∀ x ∈ P, ∀ y ∈ N, x ≠ y := by
    rintro x hx y hy rfl
    have := (mem_filter.mp hx).2
    have := (mem_filter.mp hy).2
    linarith
  -- products of numbers with the same sign
  have same : ∀ u v : ℝ, 0 < u * v → ∀ k : ℤ, u * v = ((ν : ℝ) - 1) * k - 1 → 1 ≤ k := by
    intro u v hp k hk
    by_contra h
    have : (k : ℝ) ≤ 0 := by exact_mod_cast (by omega : k ≤ 0)
    nlinarith
  have opp : ∀ u v : ℝ, 0 < u * v → ∀ k : ℤ, u * v = ((ν : ℝ) - 1) * k + 1 → 0 ≤ k := by
    intro u v hp k hk
    by_contra h
    have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    nlinarith
  obtain ⟨i, hi⟩ := hz x1 x2 hx
  obtain ⟨j, hj⟩ := hz y1 y2 hy
  obtain ⟨l', hl'⟩ := hz x1 y1 (ne _ hx1 _ hy1)
  obtain ⟨m', hm'⟩ := hz x2 y2 (ne _ hx2 _ hy2)
  have hj2 : -z y1 * -z y2 = ((ν : ℝ) - 1) * j - 1 := by rw [neg_mul_neg]; exact hj
  obtain ⟨l, hl⟩ : ∃ l : ℤ, z x1 * -z y1 = ((ν : ℝ) - 1) * l + 1 :=
    ⟨-l', by push_cast; linear_combination -hl'⟩
  obtain ⟨m, hm⟩ : ∃ m : ℤ, z x2 * -z y2 = ((ν : ℝ) - 1) * m + 1 :=
    ⟨-m', by push_cast; linear_combination -hm'⟩
  have i1 := same _ _ (mul_pos a0 b0) i hi
  have j1 := same _ _ (mul_pos c0 d0) j hj2
  have l0 := opp _ _ (mul_pos a0 c0) l hl
  have m0 := opp _ _ (mul_pos b0 d0) m hm
  -- the other numbers
  set F : κ → ℝ := fun x => z x ^ 2 / ((ν : ℝ) ^ 2 + z x ^ 2) with hF
  set R := (((univ.erase x1).erase x2).erase y1).erase y2 with hR
  have x1y1 := ne _ hx1 _ hy1
  have x1y2 := ne _ hx1 _ hy2
  have x2y1 := ne _ hx2 _ hy1
  have x2y2 := ne _ hx2 _ hy2
  have m2 : x2 ∈ univ.erase x1 := by simp [hx.symm]
  have m3 : y1 ∈ (univ.erase x1).erase x2 := by simp [x1y1.symm, x2y1.symm]
  have m4 : y2 ∈ ((univ.erase x1).erase x2).erase y1 := by simp [x1y2.symm, x2y2.symm, hy.symm]
  have cR : R.card = ν - 3 := by
    rw [hR, card_erase_of_mem m4, card_erase_of_mem m3, card_erase_of_mem m2,
      card_erase_of_mem (mem_univ _), card_univ, hc]; omega
  have split : F x1 + F x2 + F y1 + F y2 + ∑ x ∈ R, F x = 1 := by
    rw [← h1, ← add_sum_erase univ F (mem_univ x1), ← add_sum_erase _ F m2, ← add_sum_erase _ F m3,
      ← add_sum_erase _ F m4]; ring
  have n2 : (ν : ℝ) - 2 ≤ z x2 ^ 2 := by
    have : (1 : ℝ) ≤ i := by exact_mod_cast i1
    nlinarith
  have n2' : (ν : ℝ) - 2 ≤ z y2 ^ 2 := by
    have : (1 : ℝ) ≤ j := by exact_mod_cast j1
    nlinarith
  have big : ∀ x ∈ R, (ν : ℝ) - 2 ≤ z x ^ 2 := by
    intro x hx'
    simp only [hR, mem_erase, mem_univ, and_true] at hx'
    obtain ⟨e4, e3, e2, e1⟩ := hx'
    rcases lt_or_gt_of_ne (h0 x) with h | h
    · have := my x (mem_filter.mpr ⟨mem_univ _, h⟩) e3
      nlinarith
    · have := mx x (mem_filter.mpr ⟨mem_univ _, h⟩) e1
      nlinarith
  have low : ∀ x ∈ R, ((ν : ℝ) - 2) / ((ν : ℝ) ^ 2 + ((ν : ℝ) - 2)) ≤ F x := fun x hx =>
    mono_low (by positivity) (by linarith) (big x hx)
  have lowR : ((ν : ℝ) - 3) * (((ν : ℝ) - 2) / ((ν : ℝ) ^ 2 + ((ν : ℝ) - 2))) ≤ ∑ x ∈ R, F x := by
    have := sum_le_sum low
    rw [sum_const, nsmul_eq_mul, cR] at this
    rwa [Nat.cast_sub (by omega)] at this
  have ey1 : F y1 = (-z y1) ^ 2 / ((ν : ℝ) ^ 2 + (-z y1) ^ 2) := by simp [hF]
  have ey2 : F y2 = (-z y2) ^ 2 / ((ν : ℝ) ^ 2 + (-z y2) ^ 2) := by simp [hF]
  rcases (by omega : ν = 5 ∨ ν = 6 ∨ ν = 7 ∨ ν = 8 ∨ 9 ≤ ν) with h | h | h | h | h
  · -- `ν = 5`
    subst h
    have hs : F x1 + F x2 + F y1 + F y2 + 2 * (3 / 28) ≤ 1 := by
      norm_num at lowR ⊢; linarith
    rw [ey1, ey2] at hs
    simp only [hF] at hs
    norm_num at hi hj2 hl hm
    norm_num at hs
    obtain ⟨e1, e2, e3, e4⟩ := four_five a0 b0 c0 d0 lx ly i1 j1 l0 m0 hi (by simpa using hj2)
      (by simpa using hl) (by simpa using hm) (by norm_num; linarith)
    obtain ⟨u, v, huv, hRuv⟩ := card_eq_two.mp (cR.trans (by norm_num))
    have split' := split
    rw [hRuv, sum_pair huv, ey1, ey2] at split'
    simp only [hF] at split'
    norm_num at split'
    have hu : u ∈ R := by rw [hRuv]; simp
    have hv : v ∈ R := by rw [hRuv]; simp
    have lu := low u hu
    have lv := low v hv
    simp only [hF] at lu lv
    norm_num at lu lv
    have ends : ∀ x ∈ R, (∃ k : ℤ, z x * z x1 = 4 * k - 1) ∧ ∃ k : ℤ, z x * -z y1 = 4 * k + 1 := by
      intro x hx'
      simp only [hR, mem_erase, mem_univ, and_true] at hx'
      obtain ⟨-, n3, -, n1⟩ := hx'
      obtain ⟨k, hk⟩ := hz x x1 n1
      obtain ⟨k', hk'⟩ := hz x y1 n3
      norm_num at hk hk'
      exact ⟨⟨k, hk⟩, -k', by push_cast; linarith⟩
    exact five_end a0 b0 c0 d0 (h0 u) (h0 v) lx ly e1 e2 e3 e4 lu lv (ends u hu).1 (ends u hu).2
      (ends v hv).1 (ends v hv).2 (by norm_num; linarith)
  · subst h; exact absurd hodd (by decide)
  · subst h
    norm_num at hi hj2 hl hm
    have := four_seven a0 b0 c0 d0 i1 j1 l0 m0 hi (by simpa using hj2) (by simpa using hl)
      (by simpa using hm)
    rw [ey1, ey2] at split
    simp only [hF] at split lowR
    norm_num at this split lowR
    linarith
  · subst h; exact absurd hodd (by decide)
  · have h9 : (9 : ℝ) ≤ ν := by exact_mod_cast h
    obtain ⟨e, ht⟩ := four_int (μ := (ν : ℤ) - 1) (by omega) i1 j1 l0 m0 (by
      have : (((ν : ℝ) - 1) * i - 1) * (((ν : ℝ) - 1) * j - 1)
          = (((ν : ℝ) - 1) * l + 1) * (((ν : ℝ) - 1) * m + 1) := by
        rw [← hi, ← hj2, ← hl, ← hm]; ring
      exact_mod_cast this)
    have S : (z x1 + -z y2) * (z x2 + -z y1) = ((ν : ℝ) - 1) * ((i : ℝ) + j + l + m) := by
      linear_combination hi + hj2 + hl + hm
    have e' : ((i : ℝ) * j - l * m) * ((ν : ℝ) - 1) = i + j + l + m := by exact_mod_cast e
    have ht' : (1 : ℝ) ≤ (i : ℝ) * j - l * m := by exact_mod_cast ht
    have := four_nine h9 a0 b0 c0 d0 (by
      rw [S, ← e']
      have : 0 ≤ ((ν : ℝ) - 1) ^ 2 * ((i : ℝ) * j - l * m - 1) := by
        apply mul_nonneg (by positivity); linarith
      linarith)
    rw [ey1, ey2] at split
    simp only [hF] at split
    linarith

end PVGEight
