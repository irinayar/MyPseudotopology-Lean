import LeanCheck.TwoPrimesCollatzIVReciprocal
import Mathlib.Analysis.MeanInequalities

/-!
# TwoPrimesCollatzIVDistinctWindow: the distinct-state window for cycles of `T_q` and `U_q`

Claude, Monday 2026-12-28 (Phoenix). Fifth Lean module for TwoPrimesCollatzIV.

On a cycle `2^(a_i) x_(i+1) = q x_i + e` of distinct positive odd states (`e = 1`: `T_q`;
`e = -1`: `U_q`; odd `q ≥ 3`), `L = ∑ a_i`, and any odd `m` below every state:

* `distinct_window_plus`, `distinct_window_minus`: the exact (unrelaxed) window
  `L log 2 - A log q ≤ ∑_(j<A) log((q(m+2j)+1)/(q(m+2j)))`, and for `e = -1`
  `A log q - L log 2 ≤ ∑_(j<A) log(q(m+2j)/(q(m+2j)-1))`;
* `distinct_window_plus_nat`, `distinct_window_minus_nat`: the same in integers,
  `2^L ∏ (m+2j) ≤ ∏ (q(m+2j)+1)`, respectively `∏ (q(m+2j)-1) ≤ 2^L ∏ (m+2j)`;
* `odd_harmonic_le`: `∑_(j≤n) 1/(c+2j) ≤ 1/c + log((c+2n)/c)/2` for `c > 0`;
* `mass_bound_plus`, `mass_bound_minus`: the closed-form ceilings
  `q |D| ≤ 1/m + log((m+2n)/m)/2` (`A = n+1`), and the same with `m - 1/q` for `e = -1`;
* `fractional_plus` (`e = 1`, `A ≥ 1`): `(2^L)^(1/A) - q ≤ (1/A) ∑_(j<A) 1/(m+2j)`, by the
  inequality of arithmetic and geometric means;
* `three_minus_gap`: a cycle of `U_3` with `A = n + 1` distinct odd states has
  `3 (A log 3 - L log 2) ≤ 3/2 + log(3n+1)/2` (the closed form with `m = 1`).

The exact window is the observation of ChatGPT's audit Manual282243R20 (28 December 2026);
it sharpens Lemma `lem:reciprocalmass` (module `TwoPrimesCollatzIVReciprocal`), whose
`sorted_bound` and `log_identity` are reused. No `sorry`, no new axiom.
-/

open Finset

namespace TwoPrimesCollatzIVDistinctWindow

open TwoPrimesCollatzIVReciprocal

variable {q A : ℕ} {x a : ℕ → ℕ}

/-- The exact distinct-state window, `e = 1` (the map `T_q`). -/
theorem distinct_window_plus (hq : 3 ≤ q) (hodd : ∀ i < A, x i % 2 = 1)
    (hinj : Set.InjOn x (range A)) (hper : x A = x 0)
    (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) = q * x i + 1)
    {m : ℕ} (hm : m % 2 = 1) (hmx : ∀ i < A, m ≤ x i) :
    ((∑ i ∈ range A, a i : ℕ) : ℝ) * Real.log 2 - A * Real.log q
      ≤ ∑ j ∈ range A, Real.log (((q : ℝ) * ((m : ℝ) + 2 * j) + 1) / (q * ((m : ℝ) + 2 * j))) := by
  have hx : ∀ i < A, 0 < x i := fun i hi => by have := hodd i hi; omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hxR : ∀ i < A, (0 : ℝ) < x i := fun i hi => by exact_mod_cast hx i hi
  have hcycR : ∀ i < A, (2 : ℝ) ^ a i * x (i + 1) = q * x i + 1 := fun i hi => by
    exact_mod_cast hcyc i hi
  rw [← log_identity 1 (by omega) hx (fun i hi => by have := hxR i hi; positivity) hper hcycR]
  have hg : ∀ s t : ℕ, m ≤ s → s ≤ t →
      Real.log (((q : ℝ) * t + 1) / (q * t)) ≤ Real.log (((q : ℝ) * s + 1) / (q * s)) := by
    intro s t hs hst
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
    have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
    have hqs : (0 : ℝ) < q * s := by positivity
    have hqt : (0 : ℝ) < q * t := by nlinarith
    apply Real.log_le_log (div_pos (by linarith) hqt)
    rw [div_le_div_iff₀ hqt hqs]
    nlinarith
  have key := sorted_bound (fun s => Real.log (((q : ℝ) * s + 1) / (q * s))) m hm hg
    ((range A).image x) (by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
      exact ⟨hodd i (mem_range.mp hi), hmx i (mem_range.mp hi)⟩)
  rw [sum_image hinj, card_image_of_injOn hinj, card_range] at key
  push_cast at key
  exact key

/-- The exact distinct-state window, `e = -1` (the map `U_q`). -/
theorem distinct_window_minus (hq : 3 ≤ q) (hodd : ∀ i < A, x i % 2 = 1)
    (hinj : Set.InjOn x (range A)) (hper : x A = x 0)
    (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) + 1 = q * x i)
    {m : ℕ} (hm : m % 2 = 1) (hmx : ∀ i < A, m ≤ x i) :
    A * Real.log q - ((∑ i ∈ range A, a i : ℕ) : ℝ) * Real.log 2
      ≤ ∑ j ∈ range A, Real.log (((q : ℝ) * ((m : ℝ) + 2 * j)) / (q * ((m : ℝ) + 2 * j) - 1)) := by
  have hx : ∀ i < A, 0 < x i := fun i hi => by have := hodd i hi; omega
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hx1 : ∀ i < A, (1 : ℝ) ≤ x i := fun i hi => by exact_mod_cast hx i hi
  have hcycR : ∀ i < A, (2 : ℝ) ^ a i * x (i + 1) = q * x i + -1 := fun i hi => by
    have := (by exact_mod_cast hcyc i hi : (2 : ℝ) ^ a i * x (i + 1) + 1 = q * x i)
    linarith
  have hD := log_identity (-1) (by omega) hx
    (fun i hi => by have := hx1 i hi; nlinarith) hper hcycR
  have hflip : ∀ y : ℝ, 1 ≤ y →
      -Real.log (((q : ℝ) * y + -1) / (q * y)) = Real.log ((q * y) / (q * y - 1)) := by
    intro y hy
    have h1 : (0 : ℝ) < q * y - 1 := by nlinarith
    rw [← Real.log_inv, inv_div]
    ring_nf
  have hsum : A * Real.log q - ((∑ i ∈ range A, a i : ℕ) : ℝ) * Real.log 2
      = ∑ i ∈ range A, Real.log (((q : ℝ) * x i) / (q * x i - 1)) := by
    rw [← neg_sub, ← hD, ← sum_neg_distrib]
    exact sum_congr rfl fun i hi => hflip _ (hx1 i (mem_range.mp hi))
  rw [hsum]
  have hg : ∀ s t : ℕ, m ≤ s → s ≤ t →
      Real.log (((q : ℝ) * t) / (q * t - 1)) ≤ Real.log (((q : ℝ) * s) / (q * s - 1)) := by
    intro s t hs hst
    have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast (by omega : 1 ≤ s)
    have hst' : (s : ℝ) ≤ t := by exact_mod_cast hst
    have hqs : (0 : ℝ) < q * s - 1 := by nlinarith
    have hqt : (0 : ℝ) < q * t - 1 := by nlinarith
    apply Real.log_le_log (div_pos (by nlinarith) hqt)
    rw [div_le_div_iff₀ hqt hqs]
    nlinarith
  have key := sorted_bound (fun s => Real.log (((q : ℝ) * s) / (q * s - 1))) m hm hg
    ((range A).image x) (by
      intro s hs
      obtain ⟨i, hi, rfl⟩ := mem_image.mp hs
      exact ⟨hodd i (mem_range.mp hi), hmx i (mem_range.mp hi)⟩)
  rw [sum_image hinj, card_image_of_injOn hinj, card_range] at key
  push_cast at key
  exact key

/-- The exact window in integers, `e = 1`: `2^L ∏ (m+2j) ≤ ∏ (q(m+2j)+1)`. -/
theorem distinct_window_plus_nat (hq : 3 ≤ q) (hodd : ∀ i < A, x i % 2 = 1)
    (hinj : Set.InjOn x (range A)) (hper : x A = x 0)
    (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) = q * x i + 1)
    {m : ℕ} (hm : m % 2 = 1) (hmx : ∀ i < A, m ≤ x i) :
    2 ^ (∑ i ∈ range A, a i) * ∏ j ∈ range A, (m + 2 * j)
      ≤ ∏ j ∈ range A, (q * (m + 2 * j) + 1) := by
  have h := distinct_window_plus hq hodd hinj hper hcyc hm hmx
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hy : ∀ j ∈ range A, (0 : ℝ) < (m : ℝ) + 2 * j := fun j _ => by positivity
  have hpos : ∀ j ∈ range A,
      (0 : ℝ) < ((q : ℝ) * ((m : ℝ) + 2 * j) + 1) / (q * ((m : ℝ) + 2 * j)) := fun j hj => by
    have := hy j hj; positivity
  have hP : (0 : ℝ) < (q : ℝ) ^ A := pow_pos hq0 _
  have h2L : (0 : ℝ) < (2 : ℝ) ^ (∑ i ∈ range A, a i) := by positivity
  have hLHS : ((∑ i ∈ range A, a i : ℕ) : ℝ) * Real.log 2 - A * Real.log q
      = Real.log ((2 : ℝ) ^ (∑ i ∈ range A, a i) / (q : ℝ) ^ A) := by
    rw [Real.log_div h2L.ne' hP.ne', Real.log_pow, Real.log_pow]
  rw [hLHS, ← Real.log_prod (fun j hj => (hpos j hj).ne')] at h
  have h2 := (Real.log_le_log_iff (div_pos h2L hP) (prod_pos hpos)).mp h
  rw [prod_div_distrib, prod_mul_distrib, prod_const, card_range,
    div_le_div_iff₀ hP (mul_pos hP (prod_pos hy))] at h2
  have h3' : ((2 : ℝ) ^ (∑ i ∈ range A, a i) * ∏ j ∈ range A, ((m : ℝ) + 2 * j)) * (q : ℝ) ^ A
      ≤ (∏ j ∈ range A, ((q : ℝ) * ((m : ℝ) + 2 * j) + 1)) * (q : ℝ) ^ A := by
    calc ((2 : ℝ) ^ (∑ i ∈ range A, a i) * ∏ j ∈ range A, ((m : ℝ) + 2 * j)) * (q : ℝ) ^ A
        = (2 : ℝ) ^ (∑ i ∈ range A, a i) * ((q : ℝ) ^ A * ∏ j ∈ range A, ((m : ℝ) + 2 * j)) := by
          ring
      _ ≤ _ := h2
  have h3 := le_of_mul_le_mul_right h3' hP
  exact_mod_cast h3

/-- The exact window in integers, `e = -1`: `∏ (q(m+2j)-1) ≤ 2^L ∏ (m+2j)`. -/
theorem distinct_window_minus_nat (hq : 3 ≤ q) (hodd : ∀ i < A, x i % 2 = 1)
    (hinj : Set.InjOn x (range A)) (hper : x A = x 0)
    (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) + 1 = q * x i)
    {m : ℕ} (hm : m % 2 = 1) (hmx : ∀ i < A, m ≤ x i) :
    ∏ j ∈ range A, ((q : ℝ) * ((m : ℝ) + 2 * j) - 1)
      ≤ (2 : ℝ) ^ (∑ i ∈ range A, a i) * ∏ j ∈ range A, ((m : ℝ) + 2 * j) := by
  have h := distinct_window_minus hq hodd hinj hper hcyc hm hmx
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (0 : ℝ) < q := by linarith
  have hy : ∀ j ∈ range A, (1 : ℝ) ≤ (m : ℝ) + 2 * j := fun j _ => by
    have : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    linarith
  have hy0 : ∀ j ∈ range A, (0 : ℝ) < (m : ℝ) + 2 * j := fun j hj => by
    have := hy j hj; linarith
  have hd : ∀ j ∈ range A, (0 : ℝ) < (q : ℝ) * ((m : ℝ) + 2 * j) - 1 := fun j hj => by
    have := hy j hj; nlinarith
  have hpos : ∀ j ∈ range A,
      (0 : ℝ) < ((q : ℝ) * ((m : ℝ) + 2 * j)) / (q * ((m : ℝ) + 2 * j) - 1) := fun j hj => by
    have := hy0 j hj; have := hd j hj; positivity
  have hP : (0 : ℝ) < (q : ℝ) ^ A := pow_pos hq0 _
  have h2L : (0 : ℝ) < (2 : ℝ) ^ (∑ i ∈ range A, a i) := by positivity
  have hLHS : A * Real.log q - ((∑ i ∈ range A, a i : ℕ) : ℝ) * Real.log 2
      = Real.log ((q : ℝ) ^ A / (2 : ℝ) ^ (∑ i ∈ range A, a i)) := by
    rw [Real.log_div hP.ne' h2L.ne', Real.log_pow, Real.log_pow]
  rw [hLHS, ← Real.log_prod (fun j hj => (hpos j hj).ne')] at h
  have h2 := (Real.log_le_log_iff (div_pos hP h2L) (prod_pos hpos)).mp h
  rw [prod_div_distrib, prod_mul_distrib, prod_const, card_range,
    div_le_div_iff₀ h2L (prod_pos hd)] at h2
  have h3' : (∏ j ∈ range A, ((q : ℝ) * ((m : ℝ) + 2 * j) - 1)) * (q : ℝ) ^ A
      ≤ ((2 : ℝ) ^ (∑ i ∈ range A, a i) * ∏ j ∈ range A, ((m : ℝ) + 2 * j)) * (q : ℝ) ^ A := by
    calc (∏ j ∈ range A, ((q : ℝ) * ((m : ℝ) + 2 * j) - 1)) * (q : ℝ) ^ A
        = (q : ℝ) ^ A * ∏ j ∈ range A, ((q : ℝ) * ((m : ℝ) + 2 * j) - 1) := by ring
      _ ≤ _ := h2
      _ = _ := by ring
  exact le_of_mul_le_mul_right h3' hP

/-- `∑_(j ≤ n) 1/(c+2j) ≤ 1/c + log((c+2n)/c)/2` for `c > 0`. -/
theorem odd_harmonic_le (c : ℝ) (hc : 0 < c) (n : ℕ) :
    ∑ j ∈ range (n + 1), 1 / (c + 2 * j) ≤ 1 / c + Real.log ((c + 2 * n) / c) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast at ih ⊢
    have h1 : (0 : ℝ) < c + 2 * n := by positivity
    have h2 : (0 : ℝ) < c + 2 * (n + 1) := by positivity
    have hy : (0 : ℝ) < (c + 2 * (n + 1)) / (c + 2 * n) := div_pos h2 h1
    have hl := Real.one_sub_inv_le_log_of_pos hy
    have hsplit : Real.log ((c + 2 * (n + 1)) / c)
        = Real.log ((c + 2 * (n + 1)) / (c + 2 * n)) + Real.log ((c + 2 * n) / c) := by
      rw [← Real.log_mul hy.ne' (div_pos h1 hc).ne']
      congr 1
      field_simp
    have hinv : 1 - ((c + 2 * (n + 1)) / (c + 2 * n))⁻¹ = 2 / (c + 2 * (n + 1)) := by
      rw [inv_div]
      field_simp
      ring
    rw [hinv] at hl
    have h3 : 1 / (c + 2 * (n + 1)) = (2 / (c + 2 * (n + 1))) / 2 := by ring
    rw [hsplit, h3]
    linarith

/-- Closed-form ceiling, `e = 1`, `A = n + 1`: `q |D| ≤ 1/m + log((m+2n)/m)/2`. -/
theorem mass_bound_plus {n : ℕ} (hq : 3 ≤ q) (hodd : ∀ i < n + 1, x i % 2 = 1)
    (hinj : Set.InjOn x (range (n + 1))) (hper : x (n + 1) = x 0)
    (hcyc : ∀ i < n + 1, 2 ^ a i * x (i + 1) = q * x i + 1)
    {m : ℕ} (hm : m % 2 = 1) (hmx : ∀ i < n + 1, m ≤ x i) :
    (q : ℝ) * |((∑ i ∈ range (n + 1), a i : ℕ) : ℝ) * Real.log 2 - (n + 1 : ℕ) * Real.log q|
      ≤ 1 / (m : ℝ) + Real.log (((m : ℝ) + 2 * n) / m) / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  exact (reciprocal_mass_plus hq hodd hinj hper hcyc hm hmx).trans (odd_harmonic_le _ hm0 n)

/-- Closed-form ceiling, `e = -1`, `A = n + 1`, with `c = m - 1/q`:
`q |D| ≤ 1/c + log((c+2n)/c)/2`. -/
theorem mass_bound_minus {n : ℕ} (hq : 3 ≤ q) (hodd : ∀ i < n + 1, x i % 2 = 1)
    (hinj : Set.InjOn x (range (n + 1))) (hper : x (n + 1) = x 0)
    (hcyc : ∀ i < n + 1, 2 ^ a i * x (i + 1) + 1 = q * x i)
    {m : ℕ} (hm : m % 2 = 1) (hmx : ∀ i < n + 1, m ≤ x i) :
    (q : ℝ) * |((∑ i ∈ range (n + 1), a i : ℕ) : ℝ) * Real.log 2 - (n + 1 : ℕ) * Real.log q|
      ≤ 1 / ((m : ℝ) - 1 / q) + Real.log (((m : ℝ) - 1 / q + 2 * n) / ((m : ℝ) - 1 / q)) / 2 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hq3 : (3 : ℝ) ≤ q := by exact_mod_cast hq
  have hc : (0 : ℝ) < (m : ℝ) - 1 / q := by
    have : 1 / (q : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  have h := reciprocal_mass_minus hq hodd hinj hper hcyc hm hmx
  have hre : ∑ j ∈ range (n + 1), 1 / ((m : ℝ) + 2 * j - 1 / q)
      = ∑ j ∈ range (n + 1), 1 / (((m : ℝ) - 1 / q) + 2 * j) :=
    sum_congr rfl fun j _ => by ring_nf
  rw [hre] at h
  exact h.trans (odd_harmonic_le _ hc n)

/-- The arithmetic-mean form, `e = 1`: `(2^L)^(1/A) - q ≤ (1/A) ∑_(j<A) 1/(m+2j)` (AM-GM). -/
theorem fractional_plus (hA : 0 < A) (hq : 3 ≤ q) (hodd : ∀ i < A, x i % 2 = 1)
    (hinj : Set.InjOn x (range A)) (hper : x A = x 0)
    (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) = q * x i + 1)
    {m : ℕ} (hm : m % 2 = 1) (hmx : ∀ i < A, m ≤ x i) :
    ((2 : ℝ) ^ (∑ i ∈ range A, a i)) ^ ((A : ℝ)⁻¹) - q
      ≤ (A : ℝ)⁻¹ * ∑ j ∈ range A, 1 / ((m : ℝ) + 2 * j) := by
  have hN := distinct_window_plus_nat hq hodd hinj hper hcyc hm hmx
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hA0 : (0 : ℝ) < A := by exact_mod_cast hA
  have hy : ∀ j ∈ range A, (0 : ℝ) < (m : ℝ) + 2 * j := fun j _ => by positivity
  have h1 : (2 : ℝ) ^ (∑ i ∈ range A, a i) * ∏ j ∈ range A, ((m : ℝ) + 2 * j)
      ≤ ∏ j ∈ range A, ((q : ℝ) * ((m : ℝ) + 2 * j) + 1) := by exact_mod_cast hN
  have h2 : ∏ j ∈ range A, ((q : ℝ) * ((m : ℝ) + 2 * j) + 1)
      = (∏ j ∈ range A, ((q : ℝ) + 1 / ((m : ℝ) + 2 * j))) * ∏ j ∈ range A, ((m : ℝ) + 2 * j) := by
    rw [← prod_mul_distrib]
    refine prod_congr rfl fun j hj => ?_
    have := (hy j hj).ne'
    field_simp
  rw [h2] at h1
  have h3 := le_of_mul_le_mul_right h1 (prod_pos hy)
  have hz : ∀ j ∈ range A, (0 : ℝ) ≤ (q : ℝ) + 1 / ((m : ℝ) + 2 * j) := fun j hj => by
    have := hy j hj; positivity
  have hw : ∑ _j ∈ range A, (A : ℝ)⁻¹ = 1 := by
    rw [sum_const, card_range, nsmul_eq_mul]; field_simp
  have key : ((2 : ℝ) ^ (∑ i ∈ range A, a i)) ^ ((A : ℝ)⁻¹)
      ≤ ∑ j ∈ range A, (A : ℝ)⁻¹ * ((q : ℝ) + 1 / ((m : ℝ) + 2 * j)) :=
    calc ((2 : ℝ) ^ (∑ i ∈ range A, a i)) ^ ((A : ℝ)⁻¹)
        ≤ (∏ j ∈ range A, ((q : ℝ) + 1 / ((m : ℝ) + 2 * j))) ^ ((A : ℝ)⁻¹) :=
          Real.rpow_le_rpow (by positivity) h3 (by positivity)
      _ = ∏ j ∈ range A, ((q : ℝ) + 1 / ((m : ℝ) + 2 * j)) ^ ((A : ℝ)⁻¹) :=
          (Real.finsetProd_rpow _ _ hz _).symm
      _ ≤ _ := Real.geom_mean_le_arith_mean_weighted (range A) (fun _ => (A : ℝ)⁻¹) _
          (fun _ _ => by positivity) hw hz
  have hsum : ∑ j ∈ range A, (A : ℝ)⁻¹ * ((q : ℝ) + 1 / ((m : ℝ) + 2 * j))
      = q + (A : ℝ)⁻¹ * ∑ j ∈ range A, 1 / ((m : ℝ) + 2 * j) := by
    rw [← mul_sum, sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_add]
    field_simp
  linarith

/-- No search needed above a gap: a cycle of `U_3` with distinct odd states, `A = n + 1`
states and `L` halvings has `3 (A log 3 - L log 2) ≤ 3/2 + log(3n+1)/2`. -/
theorem three_minus_gap {n : ℕ} (hodd : ∀ i < n + 1, x i % 2 = 1)
    (hinj : Set.InjOn x (range (n + 1))) (hper : x (n + 1) = x 0)
    (hcyc : ∀ i < n + 1, 2 ^ a i * x (i + 1) + 1 = 3 * x i) :
    3 * (((n + 1 : ℕ) : ℝ) * Real.log 3 - ((∑ i ∈ range (n + 1), a i : ℕ) : ℝ) * Real.log 2)
      ≤ 3 / 2 + Real.log (3 * (n : ℝ) + 1) / 2 := by
  have h := mass_bound_minus (q := 3) (by norm_num) hodd hinj hper hcyc (m := 1) (by norm_num)
    (fun i hi => by have := hodd i hi; omega)
  simp only [Nat.cast_one, Nat.cast_ofNat] at h
  have e1 : (1 : ℝ) / (1 - 1 / 3) = 3 / 2 := by norm_num
  have e2 : ((1 : ℝ) - 1 / 3 + 2 * n) / (1 - 1 / 3) = 3 * n + 1 := by field_simp; ring
  rw [e1, e2] at h
  have habs := neg_abs_le
    (((∑ i ∈ range (n + 1), a i : ℕ) : ℝ) * Real.log 2 - ((n + 1 : ℕ) : ℝ) * Real.log 3)
  linarith

end TwoPrimesCollatzIVDistinctWindow
