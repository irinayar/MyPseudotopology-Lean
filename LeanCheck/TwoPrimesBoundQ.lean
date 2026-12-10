import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# TwoPrimesVII: the product formula and the first bound for cycles of `T_q`

Proposition `prop:qxbound` of TwoPrimesVII, up to the choice of the integer `L`.  A cycle of `A` odd elements
`n 0, ..., n (A-1)` (with `n A = n 0`) and `2^(v i) * n (i+1) = q * n i + 1`, `L = sum v i`:

* `product_formula`: `2^L = prod (q + 1 / n i)` (in `ℚ`).
* `delta_bounds`: `0 < L log 2 - A log q < A / (q m)` when `0 < m ≤ n i` for all `i < A` and `0 < A`.

Not formalized: that `L ≥ ⌈A log₂ q⌉` (irrationality of `log₂ q`), and the passage to `δ₊(A)`; the searches.
No cited theorem is used.
-/

open Finset

namespace TwoPrimesBoundQ

/-- Product formula round a cycle of `T_q`. -/
theorem product_formula (A q : ℕ) (n v : ℕ → ℕ) (hn : ∀ i, 0 < n i)
    (hstep : ∀ i, 2 ^ (v i) * n (i + 1) = q * n i + 1) (hper : n A = n 0) :
    (2 : ℚ) ^ (∑ i ∈ range A, v i) = ∏ i ∈ range A, ((q : ℚ) + 1 / (n i : ℚ)) := by
  have hcyc : ∏ i ∈ range A, (n (i + 1) : ℚ) = ∏ i ∈ range A, (n i : ℚ) := by
    have h1 := Finset.prod_range_succ (fun i => (n i : ℚ)) A
    have h2 := Finset.prod_range_succ' (fun i => (n i : ℚ)) A
    have h3 : ((n A : ℕ) : ℚ) = (n 0 : ℚ) := by rw [hper]
    have h0 : (n 0 : ℚ) ≠ 0 := by exact_mod_cast (hn 0).ne'
    have : (∏ i ∈ range A, (n (i + 1) : ℚ)) * (n 0 : ℚ) = (∏ i ∈ range A, (n i : ℚ)) * (n 0 : ℚ) := by
      rw [← h2, h1, h3]
    exact mul_right_cancel₀ h0 this
  have hprod : ∏ i ∈ range A, ((2 : ℚ) ^ (v i) * (n (i + 1) : ℚ)) = ∏ i ∈ range A, ((q : ℚ) * (n i : ℚ) + 1) := by
    apply Finset.prod_congr rfl
    intro i _
    exact_mod_cast hstep i
  have hL : ∏ i ∈ range A, ((2 : ℚ) ^ (v i) * (n (i + 1) : ℚ)) = (2 : ℚ) ^ (∑ i ∈ range A, v i) * ∏ i ∈ range A, (n i : ℚ) := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hcyc]
  have hR : ∏ i ∈ range A, ((q : ℚ) * (n i : ℚ) + 1) = (∏ i ∈ range A, (n i : ℚ)) * ∏ i ∈ range A, ((q : ℚ) + 1 / (n i : ℚ)) := by
    rw [← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro i _
    have : (n i : ℚ) ≠ 0 := by exact_mod_cast (hn i).ne'
    field_simp
  have hne : (∏ i ∈ range A, (n i : ℚ)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro i _
    exact_mod_cast (hn i).ne'
  rw [hL, hR] at hprod
  have h2 : (∏ i ∈ range A, (n i : ℚ)) * (2 : ℚ) ^ (∑ i ∈ range A, v i)
      = (∏ i ∈ range A, (n i : ℚ)) * ∏ i ∈ range A, ((q : ℚ) + 1 / (n i : ℚ)) := by
    rw [mul_comm]; exact hprod
  exact mul_left_cancel₀ hne h2

/-- The logarithmic bounds: `0 < L log 2 - A log q < A / (q m)`. -/
theorem delta_bounds (A q m : ℕ) (n v : ℕ → ℕ) (hq : 0 < q) (hm : 0 < m) (hA : 0 < A)
    (hn : ∀ i, 0 < n i) (hmin : ∀ i, m ≤ n i)
    (hstep : ∀ i, 2 ^ (v i) * n (i + 1) = q * n i + 1) (hper : n A = n 0) :
    0 < (∑ i ∈ range A, v i : ℕ) * Real.log 2 - A * Real.log q ∧
    (∑ i ∈ range A, v i : ℕ) * Real.log 2 - A * Real.log q < A / (q * m) := by
  have hpf := product_formula A q n v hn hstep hper
  have hpfR : (2 : ℝ) ^ (∑ i ∈ range A, v i) = ∏ i ∈ range A, ((q : ℝ) + 1 / (n i : ℝ)) := by
    have h := congrArg (fun x : ℚ => (x : ℝ)) hpf
    push_cast at h
    exact h
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hnR : ∀ i, (0 : ℝ) < n i := fun i => by exact_mod_cast hn i
  have hlog : ((∑ i ∈ range A, v i : ℕ) : ℝ) * Real.log 2
      = ∑ i ∈ range A, Real.log ((q : ℝ) + 1 / (n i : ℝ)) := by
    rw [← Real.log_pow, hpfR, Real.log_prod]
    intro i _
    have := hnR i
    positivity
  have hterm : ∀ i, Real.log ((q : ℝ) + 1 / (n i : ℝ)) = Real.log q + Real.log (1 + 1 / ((q : ℝ) * n i)) := by
    intro i
    have := hnR i
    rw [← Real.log_mul hqR.ne' (by positivity)]
    congr 1
    field_simp
  have hsum : ((∑ i ∈ range A, v i : ℕ) : ℝ) * Real.log 2 - A * Real.log q
      = ∑ i ∈ range A, Real.log (1 + 1 / ((q : ℝ) * n i)) := by
    rw [hlog]
    simp only [hterm, Finset.sum_add_distrib]
    simp
  have hne : (range A).Nonempty := Finset.nonempty_range_iff.mpr hA.ne'
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  rw [hsum]
  constructor
  · apply Finset.sum_pos _ hne
    intro i _
    apply Real.log_pos
    have := hnR i
    have : 0 < 1 / ((q : ℝ) * n i) := by positivity
    linarith
  · calc ∑ i ∈ range A, Real.log (1 + 1 / ((q : ℝ) * n i))
        < ∑ i ∈ range A, 1 / ((q : ℝ) * n i) := by
          apply Finset.sum_lt_sum_of_nonempty hne
          intro i _
          have := hnR i
          have hx : 0 < 1 / ((q : ℝ) * n i) := by positivity
          have := Real.log_lt_sub_one_of_pos (x := 1 + 1 / ((q : ℝ) * n i)) (by linarith) (by linarith)
          linarith
      _ ≤ ∑ i ∈ range A, 1 / ((q : ℝ) * m) := by
          apply Finset.sum_le_sum
          intro i _
          have := hnR i
          have hmi : (m : ℝ) ≤ n i := by exact_mod_cast hmin i
          apply one_div_le_one_div_of_le (by positivity)
          exact mul_le_mul_of_nonneg_left hmi hqR.le
      _ = A / (q * m) := by
          rw [Finset.sum_const, Finset.card_range]
          simp [div_eq_mul_inv]

end TwoPrimesBoundQ
