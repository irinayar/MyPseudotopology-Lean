import Mathlib

/-!
# ThreePrimesProductGeneralM166: the product constants of the rate for every p >= 2 and radius r

Claude, Monday 2026-12-28 (Phoenix). For `p ≥ 2`, `0 < r ≤ s`, `B_i = 2 s p^{2i-1}`, `L_i = max(1, B_i-1)`,
`x_i = 2 r T_i = 2 r p^{2i-1}`, `q = p^2`, and every `i0 ≥ 1` with `x_{i0} ≥ 2`:
`∏ (B_i+1)/L_i ≤ 3^{i0-1} exp(2q/((q-1)(x_{i0}-1)))` and `∏ L_i/x_i ≥ 2^{1-i0} (1 - q/((q-1) x_{i0}))`,
uniformly in the number of levels.

* `factor_le_three`, `half_le_ratio` (every level), `factor_tail`, `ratio_tail` (levels with `x ≥ 2`, worst case `B = x`);
* `prod_one_add_le_exp`, `one_sub_sum_le_prod` (Weierstrass), `geom_tail`, `shift_le`, `tail_upper`, `tail_lower`;
* `level_shift` (`x_{i0+k} = x_{i0} q^k`), `prod_upper_general`, `prod_lower_general`;
* `lower_instance`, `upper_instance` (`p = 3`, `r = 1/3`: `15/32` and `3 exp(9/68)`), `c_improves` (`34/73 < 15/32`),
  `main_constant_new` (`3·1368/1207 · (4W+4)/(15/32) = 252928/6035 < 41.92` at `W = 4/9`).

No `sorry`, no new axiom.
-/

namespace ThreePrimesProductGeneralM166

open Finset Real

/-- Every level: `(B+1)/max(1, B-1) ≤ 3` for every real `B`. -/
theorem factor_le_three (B : ℝ) : (B + 1) / max 1 (B - 1) ≤ 3 := by
  have hm : 0 < max 1 (B - 1) := lt_of_lt_of_le one_pos (le_max_left _ _)
  rw [div_le_iff₀ hm]
  rcases le_total B 2 with h | h
  · have := le_max_left (1 : ℝ) (B - 1); nlinarith
  · have := le_max_right (1 : ℝ) (B - 1); nlinarith

/-- Every level: `max(1, B-1)/x ≥ 1/2` for `0 < x ≤ B`. -/
theorem half_le_ratio (B x : ℝ) (hx : 0 < x) (h : x ≤ B) : 1 / 2 ≤ max 1 (B - 1) / x := by
  rw [le_div_iff₀ hx]
  rcases le_total x 2 with h2 | h2
  · have := le_max_left (1 : ℝ) (B - 1); linarith
  · have := le_max_right (1 : ℝ) (B - 1); linarith

/-- Levels with `x ≥ 2`: the factor `(B+1)/L` is at most `1 + 2/(x-1)` (worst case `B = x`). -/
theorem factor_tail (B x : ℝ) (hx : 2 ≤ x) (h : x ≤ B) :
    (B + 1) / max 1 (B - 1) ≤ 1 + 2 / (x - 1) := by
  have hL : max 1 (B - 1) = B - 1 := max_eq_right (by linarith)
  rw [hL, div_le_iff₀ (by linarith)]
  have hx1 : 0 < x - 1 := by linarith
  have e : (1 + 2 / (x - 1)) * (B - 1) = (B - 1) + 2 * (B - 1) / (x - 1) := by ring
  rw [e]
  have : 2 ≤ 2 * (B - 1) / (x - 1) := by
    rw [le_div_iff₀ hx1]; linarith
  linarith

/-- Levels with `x ≥ 2`: `L/x ≥ 1 - 1/x`. -/
theorem ratio_tail (B x : ℝ) (hx : 2 ≤ x) (h : x ≤ B) : 1 - 1 / x ≤ max 1 (B - 1) / x := by
  have hx0 : 0 < x := by linarith
  rw [show 1 - 1 / x = (x - 1) / x by field_simp]
  exact div_le_div_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) hx0.le

/-- `∏ (1 + a_i) ≤ exp (∑ a_i)` for `a_i ≥ 0`. -/
theorem prod_one_add_le_exp (s : Finset ℕ) (a : ℕ → ℝ) (ha : ∀ i ∈ s, 0 ≤ a i) :
    ∏ i ∈ s, (1 + a i) ≤ exp (∑ i ∈ s, a i) := by
  rw [exp_sum]
  apply Finset.prod_le_prod₀
  · intro i hi; linarith [ha i hi]
  · intro i _; rw [add_comm]; exact add_one_le_exp _

/-- Weierstrass product inequality: `1 - ∑ a_i ≤ ∏ (1 - a_i)` for `0 ≤ a_i ≤ 1`. -/
theorem one_sub_sum_le_prod (s : Finset ℕ) (a : ℕ → ℝ) (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [sum_insert hj, prod_insert hj]
    have ih' := ih (fun i hi => ha0 i (mem_insert_of_mem hi)) (fun i hi => ha1 i (mem_insert_of_mem hi))
    have h0 := ha0 j (mem_insert_self j s)
    have h1 := ha1 j (mem_insert_self j s)
    have hP : 0 ≤ ∏ i ∈ s, (1 - a i) :=
      prod_nonneg (fun i hi => by linarith [ha1 i (mem_insert_of_mem hi)])
    have hS : 0 ≤ ∑ i ∈ s, a i := sum_nonneg (fun i hi => ha0 i (mem_insert_of_mem hi))
    nlinarith

/-- Geometric tail: `∑_{k<n} 1/(y q^k) ≤ q/((q-1) y)` for `y > 0`, `q > 1`. -/
theorem geom_tail (y q : ℝ) (hy : 0 < y) (hq : 1 < q) (n : ℕ) :
    ∑ k ∈ range n, 1 / (y * q ^ k) ≤ q / ((q - 1) * y) := by
  have hq0 : 0 < q := by linarith
  have e : ∀ k, 1 / (y * q ^ k) = (1 / y) * (1 / q) ^ k := by
    intro k; rw [one_div_pow]; field_simp
  simp_rw [e]
  rw [← mul_sum]
  have h1 : (0 : ℝ) ≤ 1 / q := by positivity
  have h2 : 1 / q < 1 := by rw [div_lt_one hq0]; exact hq
  have hg := geom_sum_Ico_le_of_lt_one (m := 0) (n := n) h1 h2
  rw [Finset.range_eq_Ico]
  have e2 : (1 / q) ^ 0 / (1 - 1 / q) = q / (q - 1) := by
    field_simp
  rw [e2] at hg
  calc 1 / y * ∑ i ∈ Ico 0 n, (1 / q) ^ i ≤ 1 / y * (q / (q - 1)) :=
        mul_le_mul_of_nonneg_left hg (by positivity)
    _ = q / ((q - 1) * y) := by field_simp

/-- `(x-1) q^k ≤ x q^k - 1` for `x ≥ 1`, `q ≥ 1`. -/
theorem shift_le (x q : ℝ) (hq : 1 ≤ q) (k : ℕ) : (x - 1) * q ^ k ≤ x * q ^ k - 1 := by
  have : (1 : ℝ) ≤ q ^ k := one_le_pow₀ hq
  nlinarith

/-- Tail of the upper product: for `x ≥ 2`, `q > 1`,
`∏_{k<n} (1 + 2/(x q^k - 1)) ≤ exp (2q/((q-1)(x-1)))`. -/
theorem tail_upper (x q : ℝ) (hx : 2 ≤ x) (hq : 1 < q) (n : ℕ) :
    ∏ k ∈ range n, (1 + 2 / (x * q ^ k - 1)) ≤ exp (2 * q / ((q - 1) * (x - 1))) := by
  have hx1 : 0 < x - 1 := by linarith
  have hpos : ∀ k, 0 < x * q ^ k - 1 := by
    intro k
    have := shift_le x q hq.le k
    have : 0 < (x - 1) * q ^ k := by positivity
    linarith
  refine le_trans (prod_one_add_le_exp _ _ (fun k _ => by have := hpos k; positivity)) ?_
  apply exp_le_exp.mpr
  have hle : ∀ k ∈ range n, 2 / (x * q ^ k - 1) ≤ 2 * (1 / ((x - 1) * q ^ k)) := by
    intro k _
    rw [← div_eq_mul_one_div]
    apply div_le_div_of_nonneg_left (by norm_num) (by positivity) (shift_le x q hq.le k)
  refine le_trans (sum_le_sum hle) ?_
  rw [← mul_sum]
  have := geom_tail (x - 1) q hx1 hq n
  have e : 2 * q / ((q - 1) * (x - 1)) = 2 * (q / ((q - 1) * (x - 1))) := by ring
  rw [e]
  linarith

/-- Tail of the lower product: for `x ≥ 2`, `q > 1`,
`∏_{k<n} (1 - 1/(x q^k)) ≥ 1 - q/((q-1) x)`. -/
theorem tail_lower (x q : ℝ) (hx : 2 ≤ x) (hq : 1 < q) (n : ℕ) :
    1 - q / ((q - 1) * x) ≤ ∏ k ∈ range n, (1 - 1 / (x * q ^ k)) := by
  have hx0 : 0 < x := by linarith
  have hge : ∀ k, 1 ≤ x * q ^ k := by
    intro k; have : (1 : ℝ) ≤ q ^ k := one_le_pow₀ hq.le; nlinarith
  refine le_trans ?_ (one_sub_sum_le_prod _ _ (fun k _ => by have := hge k; positivity)
    (fun k _ => by rw [div_le_one (by linarith [hge k])]; exact hge k))
  linarith [geom_tail x q hx0 hq n]

/-- Levels `x_{i0+k} = x_{i0} q^k` from `x_i = 2 r p^{2i-1}`, `q = p^2`, `i0 ≥ 1`. -/
theorem level_shift (p r : ℝ) (i0 k : ℕ) (h : 1 ≤ i0) :
    2 * r * p ^ (2 * (i0 + k) - 1) = (2 * r * p ^ (2 * i0 - 1)) * (p ^ 2) ^ k := by
  have e : 2 * (i0 + k) - 1 = (2 * i0 - 1) + 2 * k := by omega
  rw [e, pow_add, pow_mul]; ring

/-- The general upper constant. Let `p > 1`, `0 < r ≤ s`, `B_i = 2 s p^{2i-1}`,
`x_i = 2 r p^{2i-1}`, and `i0 ≥ 1` with `x_{i0} ≥ 2`. Then for every `n`,
`∏_{1 ≤ i < i0+n} (B_i+1)/max(1, B_i-1) ≤ 3^{i0-1} exp (2q/((q-1)(x_{i0}-1)))`, `q = p^2`. -/
theorem prod_upper_general (p r s : ℝ) (hp : 1 < p) (hr : 0 < r) (hrs : r ≤ s)
    (i0 n : ℕ) (hi0 : 1 ≤ i0) (hx : 2 ≤ 2 * r * p ^ (2 * i0 - 1)) :
    ∏ i ∈ Ico 1 (i0 + n), (2 * s * p ^ (2 * i - 1) + 1) / max 1 (2 * s * p ^ (2 * i - 1) - 1)
      ≤ 3 ^ (i0 - 1) * exp (2 * p ^ 2 / ((p ^ 2 - 1) * (2 * r * p ^ (2 * i0 - 1) - 1))) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 < p ^ 2 := by nlinarith
  set x := 2 * r * p ^ (2 * i0 - 1) with hxdef
  rw [← prod_Ico_consecutive _ hi0 (by omega : i0 ≤ i0 + n)]
  have hBnn : ∀ i : ℕ, 0 ≤ 2 * s * p ^ (2 * i - 1) := fun i => by
    have : 0 < s := lt_of_lt_of_le hr hrs; positivity
  have hfnn : ∀ i : ℕ, 0 ≤ (2 * s * p ^ (2 * i - 1) + 1) / max 1 (2 * s * p ^ (2 * i - 1) - 1) := by
    intro i
    have := hBnn i
    exact div_nonneg (by linarith) (le_trans zero_le_one (le_max_left _ _))
  apply mul_le_mul
  · calc ∏ i ∈ Ico 1 i0, (2 * s * p ^ (2 * i - 1) + 1) / max 1 (2 * s * p ^ (2 * i - 1) - 1)
        ≤ ∏ _i ∈ Ico 1 i0, (3 : ℝ) := Finset.prod_le_prod₀ (fun i _ => hfnn i) (fun i _ => factor_le_three _)
      _ = 3 ^ (i0 - 1) := by rw [prod_const, Nat.card_Ico]
  · rw [prod_Ico_eq_prod_range, show i0 + n - i0 = n by omega]
    refine le_trans (Finset.prod_le_prod₀ (fun k _ => hfnn (i0 + k)) (fun k _ => ?_)) (tail_upper x (p ^ 2) hx hq n)
    have hlev := level_shift p r i0 k hi0
    have hlevs := level_shift p s i0 k hi0
    apply factor_tail
    · rw [← hlev]
      have : x ≤ 2 * r * p ^ (2 * (i0 + k) - 1) := by
        rw [hlev]; have : (1 : ℝ) ≤ (p ^ 2) ^ k := one_le_pow₀ hq.le; nlinarith
      linarith
    · rw [← hlev]
      have : 0 < p ^ (2 * (i0 + k) - 1) := by positivity
      nlinarith
  · exact prod_nonneg (fun i _ => hfnn i)
  · positivity

/-- The general lower constant. Let `p ≥ 2`, `0 < r ≤ s`, `B_i = 2 s p^{2i-1}`, `x_i = 2 r p^{2i-1}`,
and `i0 ≥ 1` with `x_{i0} ≥ 2`. Then for every `n`,
`∏_{1 ≤ i < i0+n} max(1, B_i-1)/x_i ≥ (1/2)^{i0-1} (1 - q/((q-1) x_{i0}))`, `q = p^2`. -/
theorem prod_lower_general (p r s : ℝ) (hp : 2 ≤ p) (hr : 0 < r) (hrs : r ≤ s)
    (i0 n : ℕ) (hi0 : 1 ≤ i0) (hx : 2 ≤ 2 * r * p ^ (2 * i0 - 1)) :
    (1 / 2) ^ (i0 - 1) * (1 - p ^ 2 / ((p ^ 2 - 1) * (2 * r * p ^ (2 * i0 - 1))))
      ≤ ∏ i ∈ Ico 1 (i0 + n), max 1 (2 * s * p ^ (2 * i - 1) - 1) / (2 * r * p ^ (2 * i - 1)) := by
  have hp0 : 0 < p := by linarith
  have hq : 1 < p ^ 2 := by nlinarith
  set x := 2 * r * p ^ (2 * i0 - 1) with hxdef
  rw [← prod_Ico_consecutive _ hi0 (by omega : i0 ≤ i0 + n)]
  have hxi : ∀ i : ℕ, 0 < 2 * r * p ^ (2 * i - 1) := fun i => by positivity
  have hxB : ∀ i : ℕ, 2 * r * p ^ (2 * i - 1) ≤ 2 * s * p ^ (2 * i - 1) := fun i => by
    have : 0 < p ^ (2 * i - 1) := by positivity
    nlinarith
  have hc : 0 ≤ 1 - p ^ 2 / ((p ^ 2 - 1) * x) := by
    have hq1 : 0 < p ^ 2 - 1 := by linarith
    have : p ^ 2 / ((p ^ 2 - 1) * x) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have : 4 ≤ p ^ 2 := by nlinarith
      nlinarith
    linarith
  apply mul_le_mul
  · calc (1 / 2 : ℝ) ^ (i0 - 1) = ∏ _i ∈ Ico 1 i0, (1 / 2 : ℝ) := by rw [prod_const, Nat.card_Ico]
      _ ≤ ∏ i ∈ Ico 1 i0, max 1 (2 * s * p ^ (2 * i - 1) - 1) / (2 * r * p ^ (2 * i - 1)) :=
          Finset.prod_le_prod₀ (fun _ _ => by norm_num) (fun i _ => half_le_ratio _ _ (hxi i) (hxB i))
  · rw [prod_Ico_eq_prod_range, show i0 + n - i0 = n by omega]
    refine le_trans (tail_lower x (p ^ 2) hx hq n) (Finset.prod_le_prod₀ (fun k _ => ?_) (fun k _ => ?_))
    · have : 1 ≤ x * (p ^ 2) ^ k := by
        have : (1 : ℝ) ≤ (p ^ 2) ^ k := one_le_pow₀ hq.le; nlinarith
      have : 1 / (x * (p ^ 2) ^ k) ≤ 1 := by rw [div_le_one (by linarith)]; exact this
      linarith
    · have hlev := level_shift p r i0 k hi0
      rw [← hlev]
      apply ratio_tail _ _ _ (hxB (i0 + k))
      rw [hlev]; have : (1 : ℝ) ≤ (p ^ 2) ^ k := one_le_pow₀ hq.le; nlinarith
  · exact hc
  · exact prod_nonneg (fun i _ => div_nonneg (le_trans zero_le_one (le_max_left _ _)) (hxi i).le)

/-- Instance `p = 3`, `r = 1/3`, `i0 = 2` (`x_2 = 18`): the lower constant is `15/32`,
better than `34/73` of module M165. -/
theorem lower_instance (s : ℝ) (hs : 1 / 3 ≤ s) (n : ℕ) :
    (15 / 32 : ℝ) ≤ ∏ i ∈ Ico 1 (2 + n), max 1 (2 * s * 3 ^ (2 * i - 1) - 1) / (2 * (1 / 3) * 3 ^ (2 * i - 1)) := by
  have h := prod_lower_general 3 (1 / 3) s (by norm_num) (by norm_num) hs 2 n (by norm_num) (by norm_num)
  norm_num at h ⊢
  linarith

/-- Instance `p = 3`, `r = 1/3`, `i0 = 2`: the general upper constant is `3 exp(9/68)`. -/
theorem upper_instance (s : ℝ) (hs : 1 / 3 ≤ s) (n : ℕ) :
    ∏ i ∈ Ico 1 (2 + n), (2 * s * 3 ^ (2 * i - 1) + 1) / max 1 (2 * s * 3 ^ (2 * i - 1) - 1)
      ≤ 3 * exp (9 / 68) := by
  have h := prod_upper_general 3 (1 / 3) s (by norm_num) (by norm_num) hs 2 n (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

theorem c_improves : (34 / 73 : ℚ) < 15 / 32 := by norm_num

/-- Main-term constant with `C = 3·1368/1207` (M165) and the new `c = 15/32`, at `W = 4/9`. -/
theorem main_constant_new :
    (3 * (1368 / 1207) : ℚ) * (4 * (4 / 9) + 4) / (15 / 32) = 252928 / 6035 ∧ (252928 / 6035 : ℚ) < 41.92 := by
  constructor <;> norm_num

end ThreePrimesProductGeneralM166
