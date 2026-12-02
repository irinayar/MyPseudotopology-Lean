import Mathlib

/-!
# ThreePrimesMultiplierM52: two geometric progressions and the telescoping recursion

Elementary lemmas behind the multiplier recursion of the binary-block argument.

* `J B a = {0, ..., a} ∪ {B - a, ..., B - 1}` is the two-interval set (an initial and a final segment of
  `{0, ..., B - 1}`).  For `2 * a + 1 ≤ B` the two pieces are disjoint and `card_J` gives `2 * a + 1` points.
* The multiplier `C_N (l; m) = ∑_{t ∈ J*} e (l Q t / m)` of the binary child blocks is, with
  `z = e (l Q / m)`, the sum `∑_{t ∈ J} z ^ t` of two geometric progressions: `two_interval_sum`.
* `two_interval_norm_le`: for `‖z‖ = 1`, `z ≠ 1`, it has norm at most `4 / ‖1 - z‖`; trivially at most `2 * a + 1`.
* `norm_one_sub_exp`: `‖1 - e (x)‖ = 2 |sin (π x)|`, hence `two_interval_norm_le_sin`: the norm is at most
  `2 / |sin (π x)|` when `sin (π x) ≠ 0`.
* `telescope`: if `X_j = C_j X_{j-1} + R_j` for `N0 < j ≤ N`, then
  `X_N = (∏ C_j) X_{N0} + ∑_j R_j ∏_{k > j} C_k`; `telescope_norm_le`: if every `‖C_j‖ ≤ 1`, then
  `‖X_N‖ ≤ ‖X_{N0}‖ + ∑_j ‖R_j‖`.
No new hypothesis or axiom is used.
-/

namespace ThreePrimesMultiplierM52

open Finset

/-- The two-interval set: initial segment `0..a` and final segment `B-a..B-1`. -/
def J (B a : ℕ) : Finset ℕ := Finset.range (a + 1) ∪ Finset.Ico (B - a) B

lemma disjoint_J (B a : ℕ) (h : 2 * a + 1 ≤ B) :
    Disjoint (Finset.range (a + 1)) (Finset.Ico (B - a) B) := by
  rw [Finset.disjoint_left]
  intro t ht ht'
  rw [Finset.mem_range] at ht
  rw [Finset.mem_Ico] at ht'
  omega

/-- The two-interval set has `2 a + 1` points. -/
lemma card_J (B a : ℕ) (h : 2 * a + 1 ≤ B) : (J B a).card = 2 * a + 1 := by
  unfold J
  rw [Finset.card_union_of_disjoint (disjoint_J B a h), Finset.card_range, Nat.card_Ico]
  omega

/-- The multiplier is a sum of two geometric progressions. -/
lemma two_interval_sum (B a : ℕ) (h : 2 * a + 1 ≤ B) (z : ℂ) (hz : z ≠ 1) :
    ∑ t ∈ J B a, z ^ t = (1 - z ^ (a + 1)) / (1 - z) + z ^ (B - a) * (1 - z ^ a) / (1 - z) := by
  have h1 : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hz' : z - 1 ≠ 0 := sub_ne_zero.mpr hz
  unfold J
  rw [Finset.sum_union (disjoint_J B a h), Finset.sum_Ico_eq_sum_range]
  have e1 : B - (B - a) = a := by omega
  rw [e1]
  have g1 : ∑ i ∈ Finset.range (a + 1), z ^ i = (1 - z ^ (a + 1)) / (1 - z) := by
    rw [geom_sum_eq hz]
    field_simp
    ring
  have g2 : ∑ i ∈ Finset.range a, z ^ (B - a + i) = z ^ (B - a) * (1 - z ^ a) / (1 - z) := by
    have : ∑ i ∈ Finset.range a, z ^ (B - a + i) = z ^ (B - a) * ∑ i ∈ Finset.range a, z ^ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun i _ => pow_add z (B - a) i)
    rw [this, geom_sum_eq hz]
    field_simp
    ring
  rw [g1, g2]

/-- Norm bound `4 / ‖1 - z‖` for the two-interval sum when `‖z‖ = 1`, `z ≠ 1`. -/
lemma two_interval_norm_le (B a : ℕ) (h : 2 * a + 1 ≤ B) (z : ℂ) (hn : ‖z‖ = 1) (hz : z ≠ 1) :
    ‖∑ t ∈ J B a, z ^ t‖ ≤ 4 / ‖1 - z‖ := by
  have h1 : (1 - z) ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have hpos : 0 < ‖1 - z‖ := norm_pos_iff.mpr h1
  rw [two_interval_sum B a h z hz]
  have b1 : ‖1 - z ^ (a + 1)‖ ≤ 2 := by
    calc ‖1 - z ^ (a + 1)‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ (a + 1)‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hn]; norm_num
  have b2 : ‖z ^ (B - a) * (1 - z ^ a)‖ ≤ 2 := by
    rw [norm_mul, norm_pow, hn, one_pow, one_mul]
    calc ‖1 - z ^ a‖ ≤ ‖(1 : ℂ)‖ + ‖z ^ a‖ := norm_sub_le _ _
      _ = 2 := by rw [norm_pow, hn]; norm_num
  calc ‖(1 - z ^ (a + 1)) / (1 - z) + z ^ (B - a) * (1 - z ^ a) / (1 - z)‖
      ≤ ‖(1 - z ^ (a + 1)) / (1 - z)‖ + ‖z ^ (B - a) * (1 - z ^ a) / (1 - z)‖ := norm_add_le _ _
    _ = ‖1 - z ^ (a + 1)‖ / ‖1 - z‖ + ‖z ^ (B - a) * (1 - z ^ a)‖ / ‖1 - z‖ := by
        rw [norm_div, norm_div]
    _ ≤ 2 / ‖1 - z‖ + 2 / ‖1 - z‖ := by
        gcongr
    _ = 4 / ‖1 - z‖ := by ring

/-- The trivial bound `2 a + 1` (for `‖z‖ = 1`). -/
lemma two_interval_norm_le_card (B a : ℕ) (h : 2 * a + 1 ≤ B) (z : ℂ) (hn : ‖z‖ = 1) :
    ‖∑ t ∈ J B a, z ^ t‖ ≤ 2 * a + 1 := by
  calc ‖∑ t ∈ J B a, z ^ t‖ ≤ ∑ t ∈ J B a, ‖z ^ t‖ := norm_sum_le _ _
    _ = ∑ t ∈ J B a, (1 : ℝ) := by
        refine Finset.sum_congr rfl (fun t _ => ?_)
        rw [norm_pow, hn, one_pow]
    _ = 2 * a + 1 := by
        rw [Finset.sum_const, card_J B a h]
        simp

/-- `‖1 - e (x)‖ = 2 |sin (π x)|`. -/
lemma norm_one_sub_exp (x : ℝ) :
    ‖1 - Complex.exp (2 * Real.pi * Complex.I * x)‖ = 2 * |Real.sin (Real.pi * x)| := by
  set θ : ℝ := Real.pi * x with hθ
  have e1 : Complex.exp (2 * Real.pi * Complex.I * x)
      = Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp ((θ : ℂ) * Complex.I) := by
    rw [← Complex.exp_add, hθ]
    congr 1
    push_cast
    ring
  have e2 : Complex.exp ((θ : ℂ) * Complex.I) * Complex.exp (-(θ : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add]
    have : (θ : ℂ) * Complex.I + -(θ : ℂ) * Complex.I = 0 := by ring
    rw [this, Complex.exp_zero]
  have key : 1 - Complex.exp (2 * Real.pi * Complex.I * x)
      = Complex.exp ((θ : ℂ) * Complex.I) * (-2 * Complex.I * ((Real.sin θ : ℝ) : ℂ)) := by
    rw [Complex.ofReal_sin, Complex.sin, e1]
    linear_combination (-1 : ℂ) * e2 + (Complex.exp ((θ : ℂ) * Complex.I) *
      (Complex.exp (-(θ : ℂ) * Complex.I) - Complex.exp ((θ : ℂ) * Complex.I))) * Complex.I_mul_I
  rw [key, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul, Complex.norm_real,
    Complex.norm_I, Real.norm_eq_abs]
  norm_num

/-- Norm bound `2 / |sin (π x)|` for `z = e (x)`. -/
lemma two_interval_norm_le_sin (B a : ℕ) (h : 2 * a + 1 ≤ B) (x : ℝ)
    (hs : Real.sin (Real.pi * x) ≠ 0) :
    ‖∑ t ∈ J B a, (Complex.exp (2 * Real.pi * Complex.I * x)) ^ t‖ ≤ 2 / |Real.sin (Real.pi * x)| := by
  set z := Complex.exp (2 * Real.pi * Complex.I * x) with hz
  have hn : ‖z‖ = 1 := by
    rw [hz]
    have : (2 * Real.pi * Complex.I * x : ℂ) = ((2 * Real.pi * x : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have hs' : 0 < |Real.sin (Real.pi * x)| := abs_pos.mpr hs
  have hnorm := norm_one_sub_exp x
  have hz1 : z ≠ 1 := by
    intro h1
    rw [← hz, h1, sub_self, norm_zero] at hnorm
    linarith
  have := two_interval_norm_le B a h z hn hz1
  rw [← hz, hnorm] at *
  calc ‖∑ t ∈ J B a, z ^ t‖ ≤ 4 / (2 * |Real.sin (Real.pi * x)|) := this
    _ = 2 / |Real.sin (Real.pi * x)| := by field_simp; norm_num

/-- Telescoping solution of `X_j = C_j X_{j-1} + R_j`. -/
lemma telescope (X C R : ℕ → ℂ) (N0 N : ℕ) (hN : N0 ≤ N)
    (h : ∀ j, N0 < j → j ≤ N → X j = C j * X (j - 1) + R j) :
    X N = (∏ j ∈ Finset.Ioc N0 N, C j) * X N0
      + ∑ j ∈ Finset.Ioc N0 N, R j * ∏ k ∈ Finset.Ioc j N, C k := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have ih' := ih (fun j h1 h2 => h j h1 (by omega))
    have hs := h (N + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hs
    rw [hs, ih', Finset.prod_Ioc_succ_top hN, Finset.sum_Ioc_succ_top hN]
    have hinner : ∀ j ∈ Finset.Ioc N0 N, R j * ∏ k ∈ Finset.Ioc j (N + 1), C k
        = (R j * ∏ k ∈ Finset.Ioc j N, C k) * C (N + 1) := by
      intro j hj
      rw [Finset.mem_Ioc] at hj
      rw [Finset.prod_Ioc_succ_top (by omega)]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    simp
    ring

/-- Norm version: if every `‖C j‖ ≤ 1`, then `‖X N‖ ≤ ‖X N0‖ + ∑ ‖R j‖`. -/
lemma telescope_norm_le (X C R : ℕ → ℂ) (N0 N : ℕ) (hN : N0 ≤ N)
    (h : ∀ j, N0 < j → j ≤ N → X j = C j * X (j - 1) + R j)
    (hC : ∀ j, N0 < j → j ≤ N → ‖C j‖ ≤ 1) :
    ‖X N‖ ≤ ‖X N0‖ + ∑ j ∈ Finset.Ioc N0 N, ‖R j‖ := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ N hN ih =>
    have ih' := ih (fun j h1 h2 => h j h1 (by omega)) (fun j h1 h2 => hC j h1 (by omega))
    have hs := h (N + 1) (by omega) le_rfl
    have hc := hC (N + 1) (by omega) le_rfl
    rw [Nat.add_sub_cancel] at hs
    rw [Finset.sum_Ioc_succ_top hN]
    calc ‖X (N + 1)‖ = ‖C (N + 1) * X N + R (N + 1)‖ := by rw [hs]
      _ ≤ ‖C (N + 1)‖ * ‖X N‖ + ‖R (N + 1)‖ := by
          calc _ ≤ ‖C (N + 1) * X N‖ + ‖R (N + 1)‖ := norm_add_le _ _
            _ = _ := by rw [norm_mul]
      _ ≤ 1 * ‖X N‖ + ‖R (N + 1)‖ := by gcongr
      _ ≤ ‖X N0‖ + (∑ j ∈ Finset.Ioc N0 N, ‖R j‖ + ‖R (N + 1)‖) := by linarith

end ThreePrimesMultiplierM52
