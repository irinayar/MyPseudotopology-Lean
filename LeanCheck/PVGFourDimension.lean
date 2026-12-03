import Mathlib

/-!
# PVGfour: the suitable scaling parameters form a set of Hausdorff dimension zero

For `p, q > 1` the set of the `r > 0` for which `|q ^ (m ^ 2) - r * p ^ (n ^ 2)| < 1` happens
for arbitrarily large `n` has Hausdorff dimension `0`. This contains every `r` for which the
numbers `q ^ (m ^ 2) - r * p ^ (n ^ 2)` with large `n` come near `0`.

The `G δ` and density statements are not formalized here.
-/

namespace PVGFour

open MeasureTheory Filter Topology
open scoped ENNReal NNReal

/-- The parameters with returns for arbitrarily large `n`. -/
def returns (p q : ℝ) : Set ℝ :=
  {r | 0 < r ∧ ∀ N : ℕ, ∃ n m : ℕ, N < n ∧ |q ^ (m ^ 2) - r * p ^ (n ^ 2)| < 1}

lemma measure_returns_inter {p q b d : ℝ} (hp : 1 < p) (hq : 1 < q) (hb : 0 < b) (hd : 0 < d) :
    μH[d] (returns p q ∩ Set.Iic b) = 0 := by
  have hp0 : 0 < p := lt_trans one_pos hp
  have hq0 : 0 < q := lt_trans one_pos hq
  have hlq : 0 < Real.log q := Real.log_pos hq
  have hlp : 0 < Real.log p := Real.log_pos hp
  obtain ⟨K, hK⟩ := exists_nat_gt ((Real.log (b + 1) + Real.log p) / Real.log q)
  -- the radius attached to `n`
  set ρ : ℕ → ℝ := fun n => (p ^ (n ^ 2))⁻¹ with hρ
  have hρ0 : ∀ n, 0 < ρ n := fun n => inv_pos.2 (pow_pos hp0 _)
  -- the bound of the terms
  set f : ℕ → ℝ≥0∞ := fun n => ENNReal.ofReal (((K : ℝ) * n + 1) * (2 * ρ n) ^ d) with hf
  -- summability of the bounds
  have hsum : Summable fun n : ℕ => ((K : ℝ) * n + 1) * (2 * ρ n) ^ d := by
    set s : ℝ := (p⁻¹) ^ d with hs
    have hs0 : 0 < s := Real.rpow_pos_of_pos (inv_pos.2 hp0) _
    have hs1 : s < 1 := Real.rpow_lt_one (inv_pos.2 hp0).le (inv_lt_one_of_one_lt₀ hp) hd
    have hgeo : Summable fun n : ℕ => ((K : ℝ) * n + 1) * s ^ n := by
      have h1 : Summable fun n : ℕ => (n : ℝ) ^ 1 * s ^ n :=
        summable_pow_mul_geometric_of_norm_lt_one 1 (by rwa [Real.norm_of_nonneg hs0.le])
      have h2 : Summable fun n : ℕ => s ^ n := summable_geometric_of_lt_one hs0.le hs1
      refine ((h1.mul_left (K : ℝ)).add h2).congr fun n => ?_
      rw [pow_one]; ring
    refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (hgeo.mul_left ((2 : ℝ) ^ d))
    · exact mul_nonneg (by positivity) (Real.rpow_nonneg (mul_nonneg two_pos.le (hρ0 n).le) _)
    · have h1 : ρ n ≤ (p⁻¹) ^ n := by
        rw [hρ, inv_pow]
        exact inv_anti₀ (pow_pos hp0 _) (pow_le_pow_right₀ hp.le (Nat.le_self_pow two_ne_zero n))
      have h2 : ρ n ^ d ≤ s ^ n := by
        have h3 : ((p⁻¹) ^ n) ^ d = s ^ n := by
          rw [hs, ← Real.rpow_natCast (p⁻¹) n, ← Real.rpow_mul (inv_pos.2 hp0).le, mul_comm,
            Real.rpow_mul (inv_pos.2 hp0).le, Real.rpow_natCast]
        exact h3 ▸ Real.rpow_le_rpow (hρ0 n).le h1 hd.le
      rw [Real.mul_rpow two_pos.le (hρ0 n).le]
      have h4 : 0 ≤ (2 : ℝ) ^ d := Real.rpow_nonneg two_pos.le _
      have h5 : 0 ≤ (K : ℝ) * n + 1 := by positivity
      calc ((K : ℝ) * n + 1) * ((2 : ℝ) ^ d * ρ n ^ d)
          = (2 : ℝ) ^ d * (((K : ℝ) * n + 1) * ρ n ^ d) := by ring
        _ ≤ (2 : ℝ) ^ d * (((K : ℝ) * n + 1) * s ^ n) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h2 h5) h4
  have hfsum : ∑' n, f n ≠ ∞ := by
    rw [hf]
    exact hsum.tsum_ofReal_ne_top
  -- the covers
  let ι : ℕ → Type := fun N => (n : {n : ℕ // N < n}) × Fin (K * n.1 + 1)
  let t : ∀ N, ι N → Set ℝ := fun N x =>
    Metric.closedBall (q ^ (x.2.1 ^ 2) / p ^ (x.1.1 ^ 2)) (ρ x.1.1) ∩ Set.univ
  have htail : Tendsto (fun N : ℕ => ∑' n : {n : ℕ // N < n}, f n.1) atTop (𝓝 0) := by
    have h1 := ENNReal.tendsto_sum_nat_add f hfsum
    have h2 : ∀ N : ℕ, ∑' n : {n : ℕ // N < n}, f n.1 = ∑' k, f (k + (N + 1)) := by
      intro N
      let e : ℕ ≃ {n : ℕ // N < n} :=
        { toFun := fun k => ⟨k + (N + 1), by omega⟩
          invFun := fun n => n.1 - (N + 1)
          left_inv := fun k => by simp
          right_inv := fun n => by
            ext; have := n.2; simp; omega }
      exact (e.tsum_eq fun n => f n.1).symm
    simp only [h2]
    exact h1.comp (tendsto_add_atTop_nat 1)
  have hdiam : ∀ N (x : ι N), Metric.ediam (t N x) ≤ ENNReal.ofReal (2 * ρ x.1.1) := by
    intro N x
    refine Metric.ediam_le fun y hy z hz => ?_
    rw [edist_dist]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 := Metric.mem_closedBall.1 hy.1
    have h2 := Metric.mem_closedBall'.1 hz.1
    have h3 := dist_triangle y (q ^ (x.2.1 ^ 2) / p ^ (x.1.1 ^ 2)) z
    linarith
  have hcover : ∀ N, returns p q ∩ Set.Iic b ⊆ ⋃ x : ι N, t N x := by
    intro N r hr
    obtain ⟨⟨hr0, hret⟩, hrb⟩ := hr
    obtain ⟨n, m, hn, hnm⟩ := hret N
    have hP : 0 < p ^ (n ^ 2) := pow_pos hp0 _
    have hP1 : 1 ≤ p ^ (n ^ 2) := one_le_pow₀ hp.le
    have hm : m ≤ K * n := by
      have h1 : q ^ (m ^ 2) < (b + 1) * p ^ (n ^ 2) := by
        have h2 := (abs_lt.1 hnm).2
        have h3 : r * p ^ (n ^ 2) ≤ b * p ^ (n ^ 2) :=
          mul_le_mul_of_nonneg_right hrb hP.le
        linarith
      have h4 := Real.log_lt_log (pow_pos hq0 _) h1
      rw [Real.log_mul (by positivity) hP.ne', Real.log_pow, Real.log_pow] at h4
      push_cast at h4
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
      have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := one_le_pow₀ hn1
      have hlb : 0 ≤ Real.log (b + 1) := Real.log_nonneg (by linarith)
      have h5 : (m : ℝ) ^ 2 * Real.log q < (K : ℝ) * Real.log q * (n : ℝ) ^ 2 := by
        have h6 : Real.log (b + 1) + Real.log p < (K : ℝ) * Real.log q := by
          rwa [div_lt_iff₀ hlq] at hK
        have h7 : Real.log (b + 1) + (n : ℝ) ^ 2 * Real.log p
            ≤ (Real.log (b + 1) + Real.log p) * (n : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_left hn2 hlb
          nlinarith
        have h8 := mul_lt_mul_of_pos_right h6 (lt_of_lt_of_le one_pos hn2)
        linarith
      have h9 : (m : ℝ) ^ 2 < (K : ℝ) * (n : ℝ) ^ 2 := by
        have : (m : ℝ) ^ 2 * Real.log q < ((K : ℝ) * (n : ℝ) ^ 2) * Real.log q := by
          linarith [h5]
        exact lt_of_mul_lt_mul_right this hlq.le
      have h10 : m ^ 2 < K * n ^ 2 := by exact_mod_cast h9
      have hK1 : 1 ≤ K := by
        rcases Nat.eq_zero_or_pos K with h | h
        · simp [h] at h10
        · exact h
      have h11 : m ^ 2 ≤ (K * n) ^ 2 := by
        have : K * n ^ 2 ≤ (K * n) ^ 2 := by
          rw [mul_pow]
          exact Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero K)
        omega
      exact (pow_le_pow_iff_left₀ (Nat.zero_le _) (Nat.zero_le _) two_ne_zero).1 h11
    refine Set.mem_iUnion.2 ⟨⟨⟨n, hn⟩, ⟨m, Nat.lt_succ_of_le hm⟩⟩, ?_, Set.mem_univ _⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    show |r - q ^ (m ^ 2) / p ^ (n ^ 2)| ≤ (p ^ (n ^ 2))⁻¹
    have h12 : r - q ^ (m ^ 2) / p ^ (n ^ 2) = -((q ^ (m ^ 2) - r * p ^ (n ^ 2)) / p ^ (n ^ 2)) := by
      field_simp; ring
    rw [h12, abs_neg, abs_div, abs_of_pos hP, inv_eq_one_div]
    exact div_le_div_of_nonneg_right hnm.le hP.le
  -- the sums over the covers are small
  have hbound : ∀ N, ∑' x : ι N, Metric.ediam (t N x) ^ d ≤ ∑' n : {n : ℕ // N < n}, f n.1 := by
    intro N
    rw [ENNReal.tsum_sigma' (fun x : ι N => Metric.ediam (t N x) ^ d)]
    refine ENNReal.tsum_le_tsum fun n => ?_
    rw [tsum_fintype]
    have h1 : ∀ j : Fin (K * n.1 + 1), Metric.ediam (t N ⟨n, j⟩) ^ d
        ≤ ENNReal.ofReal ((2 * ρ n.1) ^ d) := by
      intro j
      refine le_trans (ENNReal.rpow_le_rpow (hdiam N ⟨n, j⟩) hd.le) ?_
      rw [ENNReal.ofReal_rpow_of_pos (mul_pos two_pos (hρ0 _))]
    refine le_trans (Finset.sum_le_sum fun j _ => h1 j) ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    refine le_of_eq ?_
    show _ = ENNReal.ofReal (((K : ℝ) * (n.1 : ℝ) + 1) * (2 * ρ n.1) ^ d)
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast]
    push_cast
    ring_nf
  -- conclude
  have hr : Tendsto (fun N : ℕ => ENNReal.ofReal (2 * ρ N)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N : ℕ => 2 * ρ N) atTop (𝓝 0) := by
      have h2 : Tendsto (fun N : ℕ => p ^ (N ^ 2)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt hp).comp (tendsto_pow_atTop two_ne_zero)
      have h3 := h2.inv_tendsto_atTop.const_mul (2 : ℝ)
      rwa [mul_zero] at h3
    have := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_zero] at this
  have hmain := Measure.hausdorffMeasure_le_liminf_tsum d (returns p q ∩ Set.Iic b)
    (l := atTop) (fun N : ℕ => ENNReal.ofReal (2 * ρ N)) hr t
    (Eventually.of_forall fun N x => by
      refine le_trans (hdiam N x) (ENNReal.ofReal_le_ofReal ?_)
      refine mul_le_mul_of_nonneg_left ?_ two_pos.le
      have h : N ≤ x.1.1 := le_of_lt x.1.2
      exact inv_anti₀ (pow_pos hp0 _)
        (pow_le_pow_right₀ hp.le (Nat.pow_le_pow_left h 2)))
    (Eventually.of_forall hcover)
  refine le_antisymm (le_trans hmain ?_) bot_le
  have hz : Tendsto (fun N : ℕ => ∑' x : ι N, Metric.ediam (t N x) ^ d) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htail (fun _ => bot_le) hbound
  rw [hz.liminf_eq]

/-- The set of the parameters with returns has Hausdorff dimension `0`. -/
theorem dimH_returns {p q : ℝ} (hp : 1 < p) (hq : 1 < q) : dimH (returns p q) = 0 := by
  have hcov : returns p q = ⋃ j : ℕ, returns p q ∩ Set.Iic ((j : ℝ) + 1) := by
    refine Set.Subset.antisymm (fun r hr => ?_) (Set.iUnion_subset fun j => Set.inter_subset_left)
    obtain ⟨j, hj⟩ := exists_nat_gt r
    exact Set.mem_iUnion.2 ⟨j, hr, le_of_lt (lt_trans hj (lt_add_one _))⟩
  rw [hcov, dimH_iUnion]
  refine le_antisymm (iSup_le fun j => ?_) bot_le
  refine le_of_forall_gt_imp_ge_of_dense fun e he => ?_
  rcases eq_or_ne e ∞ with h | h
  · rw [h]; exact le_top
  have he0 : 0 < e.toReal := ENNReal.toReal_pos he.ne' h
  have hm := measure_returns_inter (b := (j : ℝ) + 1) hp hq (by positivity) he0
  have hle : dimH (returns p q ∩ Set.Iic ((j : ℝ) + 1)) ≤ (e.toNNReal : ℝ≥0∞) := by
    refine dimH_le_of_hausdorffMeasure_ne_top ?_
    show μH[((e.toNNReal : ℝ≥0) : ℝ)] (returns p q ∩ Set.Iic ((j : ℝ) + 1)) ≠ ∞
    rw [show ((e.toNNReal : ℝ≥0) : ℝ) = e.toReal from rfl, hm]
    exact ENNReal.zero_ne_top
  rwa [ENNReal.coe_toNNReal h] at hle

end PVGFour

#print axioms PVGFour.dimH_returns
