import Mathlib
import LeanCheck.PGFiveOneBohr
import LeanCheck.PGFiveNonMetric

/-!
# PGfive: a dense subgroup of the Bohr compactification of `ℤ` with three different filters (Lean check)

The witness is the set of the even terms of the lacunary sequence `4 ^ (k * k)`.

* `interp` : the multiples of a point of the circle by the terms can be prescribed asymptotically,
  with the point in any given interval;
* `indep` : the limits of the terms along distinct free ultrafilters are linearly independent from `ℤ`;
* `rank_one` : there is a countable dense subgroup `M` of the compactification which meets `ℤ` only in `0`
  and for which the three filters at `0` are different.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology
open PG PG.BelowFive PG.OneBohrFive

namespace PG
namespace RankOneFive

/-- The lacunary sequence. -/
def n (k : ℕ) : ℕ := 4 ^ (k * k)

theorem n_cast (k : ℕ) : (n k : ℝ) = 4 ^ (k * k) := by
  simp [n]

theorem n_pos (k : ℕ) : (0 : ℝ) < n k := by
  rw [n_cast]
  positivity

theorem ratio (k i : ℕ) : (n k : ℝ) / n (k + 1 + i) ≤ (4 : ℝ)⁻¹ ^ (2 * k + 1) * (4 : ℝ)⁻¹ ^ i := by
  rw [div_le_iff₀ (n_pos _), n_cast, n_cast]
  have h : (k + 1 + i) * (k + 1 + i) = k * k + (2 * k + 1) + i + (i * i + 2 * k * i + i) := by ring
  have c : ∀ a : ℕ, (4 : ℝ)⁻¹ ^ a * 4 ^ a = 1 := fun a => by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (4 : ℝ) ≠ 0), one_pow]
  have h2 : (4 : ℝ)⁻¹ ^ (2 * k + 1) * (4 : ℝ)⁻¹ ^ i
      * (4 : ℝ) ^ (k * k + (2 * k + 1) + i + (i * i + 2 * k * i + i))
      = (4 : ℝ) ^ (k * k) * (4 : ℝ) ^ (i * i + 2 * k * i + i) := by
    rw [pow_add, pow_add, pow_add]
    calc _ = ((4 : ℝ)⁻¹ ^ (2 * k + 1) * 4 ^ (2 * k + 1)) * ((4 : ℝ)⁻¹ ^ i * 4 ^ i)
          * ((4 : ℝ) ^ (k * k) * 4 ^ (i * i + 2 * k * i + i)) := by ring
      _ = _ := by rw [c, c, one_mul, one_mul]
  rw [h, h2]
  exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by norm_num))

theorem inv_n_le (j : ℕ) : 1 / (n j : ℝ) ≤ (4 : ℝ)⁻¹ ^ j := by
  rw [one_div, inv_pow, n_cast]
  exact inv_anti₀ (by positivity) (pow_le_pow_right₀ (by norm_num) (Nat.le_mul_self j))

theorem geo : Summable (fun i : ℕ => (4 : ℝ)⁻¹ ^ i) ∧ ∑' i : ℕ, (4 : ℝ)⁻¹ ^ i = 4 / 3 := by
  refine ⟨summable_geometric_of_lt_one (by norm_num) (by norm_num), ?_⟩
  rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
  norm_num

theorem summable_x (x : ℕ → ℝ) (x0 : ∀ j, 0 ≤ x j) (x1 : ∀ j, x j ≤ 1) :
    Summable (fun j => x j / (n j : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun j => div_nonneg (x0 j) (n_pos j).le) (fun j => ?_) geo.1
  exact le_trans (div_le_div_of_nonneg_right (x1 j) (n_pos j).le) (inv_n_le j)

/-- The tail after the term `k`, multiplied by `n k`. -/
noncomputable def tail (x : ℕ → ℝ) (k : ℕ) : ℝ := ∑' i, x (k + 1 + i) * ((n k : ℝ) / n (k + 1 + i))

theorem tail_term (x : ℕ → ℝ) (x0 : ∀ j, 0 ≤ x j) (x1 : ∀ j, x j ≤ 1) (k i : ℕ) :
    0 ≤ x (k + 1 + i) * ((n k : ℝ) / n (k + 1 + i)) ∧
      x (k + 1 + i) * ((n k : ℝ) / n (k + 1 + i)) ≤ (4 : ℝ)⁻¹ ^ (2 * k + 1) * (4 : ℝ)⁻¹ ^ i := by
  have h0 : 0 ≤ (n k : ℝ) / n (k + 1 + i) := div_nonneg (n_pos _).le (n_pos _).le
  exact ⟨mul_nonneg (x0 _) h0, le_trans (mul_le_of_le_one_left h0 (x1 _)) (ratio k i)⟩

theorem tail_summable (x : ℕ → ℝ) (x0 : ∀ j, 0 ≤ x j) (x1 : ∀ j, x j ≤ 1) (k : ℕ) :
    Summable (fun i => x (k + 1 + i) * ((n k : ℝ) / n (k + 1 + i))) :=
  Summable.of_nonneg_of_le (fun i => (tail_term x x0 x1 k i).1) (fun i => (tail_term x x0 x1 k i).2)
    (geo.1.mul_left _)

theorem tail_nonneg (x : ℕ → ℝ) (x0 : ∀ j, 0 ≤ x j) (x1 : ∀ j, x j ≤ 1) (k : ℕ) : 0 ≤ tail x k :=
  tsum_nonneg fun i => (tail_term x x0 x1 k i).1

theorem tail_le (x : ℕ → ℝ) (x0 : ∀ j, 0 ≤ x j) (x1 : ∀ j, x j ≤ 1) (k : ℕ) :
    tail x k ≤ (4 : ℝ)⁻¹ ^ (2 * k + 1) * (4 / 3) := by
  rw [← geo.2, ← tsum_mul_left]
  exact (tail_summable x x0 x1 k).tsum_le_tsum (fun i => (tail_term x x0 x1 k i).2) (geo.1.mul_left _)

theorem tail_tendsto (x : ℕ → ℝ) (x0 : ∀ j, 0 ≤ x j) (x1 : ∀ j, x j ≤ 1) : Tendsto (tail x) atTop (𝓝 0) := by
  refine squeeze_zero (tail_nonneg x x0 x1) (fun k => tail_le x x0 x1 k) ?_
  have h1 : Tendsto (fun k : ℕ => 2 * k + 1) atTop atTop :=
    tendsto_atTop_mono (fun k => show k ≤ 2 * k + 1 by omega) tendsto_id
  have h2 := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (4 : ℝ)⁻¹) (by norm_num) (by norm_num)).comp h1
  simpa using h2.mul_const (4 / 3 : ℝ)

/-- `n k` times the sum of the series, split at `k`. -/
theorem split_series (x : ℕ → ℝ) (x0 : ∀ j, 0 ≤ x j) (x1 : ∀ j, x j ≤ 1) (k : ℕ) :
    (n k : ℝ) * ∑' j, x j / (n j : ℝ)
      = (n k : ℝ) * (∑ j ∈ Finset.range k, x j / (n j : ℝ)) + x k + tail x k := by
  have h1 := (summable_x x x0 x1).sum_add_tsum_nat_add (k + 1)
  have h2 : (n k : ℝ) * ∑' i, x (i + (k + 1)) / (n (i + (k + 1)) : ℝ) = tail x k := by
    rw [tail, ← tsum_mul_left]
    refine tsum_congr fun i => ?_
    rw [add_comm i]
    ring
  have h3 : (n k : ℝ) * (x k / (n k : ℝ)) = x k := mul_div_cancel₀ _ (n_pos k).ne'
  rw [← h1, mul_add, h2, Finset.sum_range_succ, mul_add, h3]

theorem coe_int (j : ℤ) : ((j : ℝ) : UnitAddCircle) = 0 :=
  (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨j, by simp⟩

theorem zsmul_coe (m : ℕ) (y : ℝ) : (m : ℤ) • (y : UnitAddCircle) = (((m : ℝ) * y : ℝ) : UnitAddCircle) := by
  rw [← AddCircle.coe_zsmul, zsmul_eq_mul, Int.cast_natCast]

theorem coe_tendsto {u : ℕ → ℝ} (h : Tendsto u atTop (𝓝 0)) :
    Tendsto (fun k => (u k : UnitAddCircle)) atTop (𝓝 0) :=
  ((AddCircle.continuous_mk' (1 : ℝ)).tendsto 0).comp h

theorem interp (z : ℕ → UnitAddCircle) (θ0 ε : ℝ) (hε : 0 < ε) :
    ∃ θ : ℝ, |θ - θ0| ≤ ε ∧ Tendsto (fun k => (n k : ℤ) • (θ : UnitAddCircle) - z k) atTop (𝓝 0) := by
  choose r hr using fun k => QuotientAddGroup.mk_surjective (z k)
  obtain ⟨K, hK⟩ : ∃ K : ℕ, (4 : ℝ)⁻¹ ^ K < ε / 2 :=
    exists_pow_lt_of_lt_one (half_pos hε) (by norm_num)
  let S : ℕ → ℝ := fun k => Nat.rec (motive := fun _ => ℝ) 0
    (fun j s => s + (if j < K then 0 else Int.fract (r j - n j * (θ0 + s))) / n j) k
  let x : ℕ → ℝ := fun j => if j < K then 0 else Int.fract (r j - n j * (θ0 + S j))
  have S0 : S 0 = 0 := rfl
  have Ss : ∀ j, S (j + 1) = S j + x j / n j := fun j => rfl
  have Ssum : ∀ k, S k = ∑ j ∈ Finset.range k, x j / (n j : ℝ) := by
    intro k
    induction k with
    | zero => rw [S0, Finset.sum_range_zero]
    | succ k ih => rw [Finset.sum_range_succ, ← ih, Ss]
  have x0 : ∀ j, 0 ≤ x j := by
    intro j
    simp only [x]
    split
    · exact le_refl 0
    · exact Int.fract_nonneg _
  have x1 : ∀ j, x j ≤ 1 := by
    intro j
    simp only [x]
    split
    · exact zero_le_one
    · exact (Int.fract_lt_one _).le
  have sm := summable_x x x0 x1
  refine ⟨θ0 + ∑' j, x j / (n j : ℝ), ?_, ?_⟩
  · rw [add_sub_cancel_left, abs_of_nonneg (tsum_nonneg fun j => div_nonneg (x0 j) (n_pos j).le)]
    have h1 := sm.sum_add_tsum_nat_add K
    have h2 : ∑ j ∈ Finset.range K, x j / (n j : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      have : x j = 0 := if_pos (Finset.mem_range.1 hj)
      rw [this, zero_div]
    have h3 : ∑' i, x (i + K) / (n (i + K) : ℝ) ≤ ∑' i, (4 : ℝ)⁻¹ ^ K * (4 : ℝ)⁻¹ ^ i := by
      refine Summable.tsum_le_tsum (fun i => ?_) ((summable_nat_add_iff K).2 sm) (geo.1.mul_left _)
      refine le_trans (div_le_div_of_nonneg_right (x1 _) (n_pos _).le) (le_trans (inv_n_le _) ?_)
      rw [pow_add, mul_comm]
    rw [tsum_mul_left, geo.2] at h3
    rw [← h1, h2, zero_add]
    have h4 : (0 : ℝ) ≤ (4 : ℝ)⁻¹ ^ K := by positivity
    linarith
  · have key : ∀ k, K ≤ k →
        (n k : ℤ) • ((θ0 + ∑' j, x j / (n j : ℝ) : ℝ) : UnitAddCircle) - z k = (tail x k : UnitAddCircle) := by
      intro k hk
      have h1 := split_series x x0 x1 k
      have h2 : x k = Int.fract (r k - n k * (θ0 + S k)) := if_neg (by omega)
      have h3 : (n k : ℝ) * (θ0 + ∑' j, x j / (n j : ℝ))
          = r k - (⌊r k - n k * (θ0 + S k)⌋ : ℝ) + tail x k := by
        rw [mul_add, h1, ← Ssum, h2, Int.fract]
        ring
      have hz : z k = (r k : UnitAddCircle) := (hr k).symm
      rw [zsmul_coe, h3, hz, AddCircle.coe_add, AddCircle.coe_sub, coe_int]
      abel
    refine (coe_tendsto (tail_tendsto x x0 x1)).congr' ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    exact (key k hk).symm

/-! ### A point of infinite order which the terms send to `0` -/

noncomputable def kap : ℝ := ∑' j, 1 / (n j : ℝ)

theorem one0 : ∀ _ : ℕ, (0 : ℝ) ≤ 1 := fun _ => zero_le_one

theorem one1 : ∀ _ : ℕ, (1 : ℝ) ≤ 1 := fun _ => le_refl 1

theorem head_int (k : ℕ) : ∃ N : ℤ, (n k : ℝ) * (∑ j ∈ Finset.range k, 1 / (n j : ℝ)) = N := by
  refine ⟨∑ j ∈ Finset.range k, (4 : ℤ) ^ (k * k - j * j), ?_⟩
  rw [Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have h1 : j * j ≤ k * k := Nat.mul_le_mul (Finset.mem_range.1 hj).le (Finset.mem_range.1 hj).le
  rw [Int.cast_pow, n_cast, n_cast, mul_one_div, div_eq_iff (by positivity), Int.cast_ofNat, ← pow_add,
    Nat.sub_add_cancel h1]

theorem kap_split (k : ℕ) : ∃ N : ℤ, (n k : ℝ) * kap = N + tail (fun _ => 1) k := by
  obtain ⟨N, hN⟩ := head_int k
  refine ⟨N + 1, ?_⟩
  rw [kap, split_series (fun _ => 1) one0 one1 k, hN]
  push_cast
  ring

theorem kap_tendsto : Tendsto (fun k => (n k : ℤ) • (kap : UnitAddCircle)) atTop (𝓝 0) := by
  refine (coe_tendsto (tail_tendsto (fun _ => 1) one0 one1)).congr fun k => ?_
  obtain ⟨N, hN⟩ := kap_split k
  rw [zsmul_coe, hN, AddCircle.coe_add, coe_int, zero_add]

theorem kap_irr (m j : ℤ) (h : (m : ℝ) * kap = j) : m = 0 := by
  by_contra hm
  have hm' : (m : ℝ) ≠ 0 := Int.cast_ne_zero.2 hm
  have h0 : Tendsto (fun k => (m : ℝ) * tail (fun _ => 1) k) atTop (𝓝 0) := by
    simpa using (tail_tendsto (fun _ => 1) one0 one1).const_mul (m : ℝ)
  have h1 : ∀ᶠ k in atTop, |(m : ℝ) * tail (fun _ => 1) k| < 1 := by
    have := (tendsto_zero_iff_abs_tendsto_zero _).1 h0
    exact this.eventually_lt_const one_pos
  obtain ⟨k, hk⟩ := h1.exists
  obtain ⟨N, hN⟩ := kap_split k
  have h2 : (m : ℝ) * tail (fun _ => 1) k = ((n k : ℤ) * j - m * N : ℤ) := by
    push_cast
    rw [← h]
    linear_combination (-(m : ℝ)) * hN
  have h3 : (0 : ℝ) < tail (fun _ => 1) k := by
    refine (tail_summable (fun _ => 1) one0 one1 k).tsum_pos (fun i => (tail_term _ one0 one1 k i).1) 0 ?_
    rw [one_mul]
    exact div_pos (n_pos _) (n_pos _)
  rw [h2, ← Int.cast_abs] at hk
  have h4 : |(n k : ℤ) * j - m * N| < 1 := by exact_mod_cast hk
  have h5 : (n k : ℤ) * j - m * N = 0 := Int.abs_lt_one_iff.1 h4
  rw [h5, Int.cast_zero] at h2
  exact (mul_ne_zero hm' h3.ne') h2

/-! ### Limits of the terms along ultrafilters -/

noncomputable def L (p : Ultrafilter ℕ) : bZ := lam e (p.map fun k => (n k : ℤ))

theorem tendsto_L (p : Ultrafilter ℕ) : Tendsto (fun k => e (n k : ℤ)) (p : Filter ℕ) (𝓝 (L p)) := by
  have h := tendsto_lam e (p.map fun k => (n k : ℤ))
  rwa [Ultrafilter.coe_map, tendsto_map'_iff] at h

theorem tendsto_L_val (p : Ultrafilter ℕ) (t : UnitAddCircle) :
    Tendsto (fun k => (n k : ℤ) • t) (p : Filter ℕ)
      (𝓝 ((L p : UnitAddCircle → UnitAddCircle) t)) :=
  (((continuous_apply t).comp continuous_subtype_val).tendsto (L p)).comp (tendsto_L p)

theorem L_val (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop) (t : UnitAddCircle) (z : ℕ → UnitAddCircle)
    (hz : Tendsto (fun k => (n k : ℤ) • t - z k) atTop (𝓝 0)) (w : UnitAddCircle) (P : Set ℕ) (hP : P ∈ p)
    (hw : ∀ k ∈ P, z k = w) : (L p : UnitAddCircle → UnitAddCircle) t = w := by
  have h1 : Tendsto z (p : Filter ℕ) (𝓝 w) :=
    tendsto_const_nhds.congr' (Filter.mem_of_superset hP fun k hk => (hw k hk).symm)
  have h2 := (hz.mono_left hp).add h1
  rw [zero_add] at h2
  exact tendsto_nhds_unique (tendsto_L_val p t) (h2.congr fun k => sub_add_cancel _ _)

theorem L_kap (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop) :
    (L p : UnitAddCircle → UnitAddCircle) (kap : UnitAddCircle) = 0 :=
  tendsto_nhds_unique (tendsto_L_val p _) (kap_tendsto.mono_left hp)

/-- Evaluation at a point of the circle. -/
def ev (t : UnitAddCircle) : bZ →+ UnitAddCircle where
  toFun f := (f : UnitAddCircle → UnitAddCircle) t
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ev_e (t : UnitAddCircle) (m : ℤ) : ev t (e m) = m • t := rfl

theorem indep (C : Ultrafilter ℕ →₀ ℤ) (hC : ∀ p ∈ C.support, (p : Filter ℕ) ≤ atTop) (g : ℤ)
    (h : (C.sum fun p a => a • L p) = e g) : g = 0 ∧ C = 0 := by
  classical
  set s := C.support with hs
  have sep : ∀ p q : Ultrafilter ℕ, ∃ A : Set ℕ, p ≠ q → A ∈ p ∧ Aᶜ ∈ q := by
    intro p q
    by_cases hpq : p = q
    · exact ⟨univ, fun h => absurd hpq h⟩
    have : ∃ A ∈ p, A ∉ q := by
      by_contra hc
      push Not at hc
      exact hpq (Ultrafilter.coe_le_coe.1 (fun A hA => by
        by_contra hAp
        have h1 : Aᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.2 hAp
        exact (Ultrafilter.compl_mem_iff_notMem.1 (hc _ h1)) hA)).symm.symm
    obtain ⟨A, h1, h2⟩ := this
    exact ⟨A, fun _ => ⟨h1, Ultrafilter.compl_mem_iff_notMem.2 h2⟩⟩
  choose A hA using sep
  let P : Ultrafilter ℕ → Set ℕ := fun p => ⋂ q ∈ s.erase p, A p q ∩ (A q p)ᶜ
  have Pm : ∀ p, P p ∈ p := by
    intro p
    refine (biInter_finset_mem _).2 fun q hq => ?_
    have hne : q ≠ p := (Finset.mem_erase.1 hq).1
    exact inter_mem (hA p q hne.symm).1 (hA q p hne).2
  have Pd : ∀ p ∈ s, ∀ q ∈ s, p ≠ q → ∀ k, k ∈ P p → k ∉ P q := by
    intro p hp q hq hne k hkp hkq
    have h1 := mem_iInter₂.1 hkp q (Finset.mem_erase.2 ⟨hne.symm, hq⟩)
    have h2 := mem_iInter₂.1 hkq p (Finset.mem_erase.2 ⟨hne, hp⟩)
    exact h2.2 h1.1
  have key : ∀ (w : Ultrafilter ℕ → UnitAddCircle) (θ0 ε : ℝ), 0 < ε →
      ∃ θ : ℝ, |θ - θ0| ≤ ε ∧ ∑ p ∈ s, C p • w p = g • (θ : UnitAddCircle) := by
    intro w θ0 ε hε
    let z : ℕ → UnitAddCircle := fun k => ∑ p ∈ s, if k ∈ P p then w p else 0
    obtain ⟨θ, hθ, hz⟩ := interp z θ0 ε hε
    refine ⟨θ, hθ, ?_⟩
    have h1 := congrArg (ev (θ : UnitAddCircle)) h
    rw [ev_e, Finsupp.sum, map_sum] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_zsmul]
    refine congrArg (fun y => C p • y) (Eq.symm ?_)
    refine L_val p (hC p hp) _ z hz (w p) (P p) (Pm p) fun k hk => ?_
    refine (Finset.sum_eq_single p (fun q hq hne => if_neg fun hkq => ?_) (fun h => absurd hp h)).trans (if_pos hk)
    exact Pd q hq p hp hne k hkq hk
  have g0 : g = 0 := by
    by_contra hg
    have hg' : (0 : ℝ) < |(g : ℝ)| := abs_pos.2 (Int.cast_ne_zero.2 hg)
    obtain ⟨θ, hθ, h1⟩ := key (fun _ => 0) (1 / (2 * |(g : ℝ)|)) (1 / (4 * |(g : ℝ)|)) (by positivity)
    simp only [smul_zero, Finset.sum_const_zero] at h1
    rw [← AddCircle.coe_zsmul, zsmul_eq_mul] at h1
    obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h1.symm
    rw [zsmul_eq_mul, mul_one] at hj
    have h2 : |(g : ℝ)| * |θ - 1 / (2 * |(g : ℝ)|)| ≤ 1 / 4 := by
      refine le_trans (mul_le_mul_of_nonneg_left hθ hg'.le) (le_of_eq ?_)
      field_simp
    have h3 : |(g : ℝ) * θ| = |(g : ℝ)| * θ := by
      have hpos : 0 ≤ θ := by
        have h4 := (abs_le.1 hθ).1
        have h5 : 1 / (4 * |(g : ℝ)|) ≤ 1 / (2 * |(g : ℝ)|) :=
          one_div_le_one_div_of_le (by positivity) (by linarith)
        linarith
      rw [abs_mul, abs_of_nonneg hpos]
    have h6 : |(g : ℝ)| * |θ - 1 / (2 * |(g : ℝ)|)| = abs (|(g : ℝ)| * θ - 1 / 2) := by
      have e1 : |(g : ℝ)| * θ - 1 / 2 = |(g : ℝ)| * (θ - 1 / (2 * |(g : ℝ)|)) := by
        have := hg'.ne'
        field_simp
      rw [e1, abs_mul, abs_abs]
    rw [h6] at h2
    have h7 := abs_le.1 h2
    have h8 : |(j : ℝ)| = |(g : ℝ)| * θ := by rw [hj, h3]
    have h9 : (0 : ℝ) < |(j : ℝ)| := by rw [h8]; linarith [h7.1]
    have h10 : |(j : ℝ)| < 1 := by rw [h8]; linarith [h7.2]
    rw [← Int.cast_abs] at h9 h10
    have h11 : (0 : ℤ) < |j| := by exact_mod_cast h9
    have h12 : |j| < (1 : ℤ) := by exact_mod_cast h10
    omega
  refine ⟨g0, ?_⟩
  ext p0
  by_cases hp0 : p0 ∈ s
  · obtain ⟨θ, _, h1⟩ := key (fun p => if p = p0 then (((((C p0).natAbs : ℝ) + 1)⁻¹ : ℝ) : UnitAddCircle) else 0)
      0 1 one_pos
    rw [g0, zero_smul, Finset.sum_eq_single p0 (fun q _ hne => by rw [if_neg hne, smul_zero])
      (fun h => absurd hp0 h), if_pos rfl] at h1
    exact small _ h1
  · exact Finsupp.notMem_support_iff.1 hp0

/-! ### The automorphism of the circle -/

theorem exists_h : ∃ h : bZ, DenseRange (fun m : ℤ => m • h) ∧
    ∀ d m : ℤ, d • (h : UnitAddCircle → UnitAddCircle) (kap : UnitAddCircle) = m • (kap : UnitAddCircle) → d = 0 := by
  obtain ⟨l, hl⟩ : ∃ l : ℝ, l ∉ Submodule.span ℚ (Set.range ![(1 : ℝ), kap]) := by
    by_contra hc
    push Not at hc
    have h1 : (Submodule.span ℚ (Set.range ![(1 : ℝ), kap]) : Set ℝ).Countable := by
      have : Countable (Submodule.span ℚ (Set.range ![(1 : ℝ), kap])) := by
        rw [← Finsupp.range_linearCombination]
        exact (Set.countable_range _).to_subtype
      exact Set.countable_coe_iff.1 this
    have h2 : (Set.univ : Set ℝ) ⊆ (Submodule.span ℚ (Set.range ![(1 : ℝ), kap]) : Set ℝ) := fun y _ => hc y
    exact Cardinal.not_countable_real (h1.mono h2)
  have li2 : LinearIndependent ℚ ![(1 : ℝ), kap] := by
    refine (LinearIndependent.pair_iff' one_ne_zero).2 fun q hq => ?_
    rw [Rat.smul_def, mul_one] at hq
    have h1 : ((q.den : ℤ) : ℝ) * kap = q.num := by
      rw [← hq, Int.cast_natCast, mul_comm]
      exact_mod_cast Rat.mul_den_eq_num q
    have h2 := kap_irr _ _ h1
    exact q.den_nz (by exact_mod_cast h2)
  have li3 : LinearIndependent ℚ ![l, (1 : ℝ), kap] := linearIndependent_finCons.2 ⟨li2, hl⟩
  set v : Fin 3 → ℝ := ![l, (1 : ℝ), kap] with hv
  set W : Submodule ℚ ℝ := Submodule.span ℚ (Set.range v) with hW
  let b : Module.Basis (Fin 3) ℚ W := Module.Basis.span li3
  let σ : W ≃ₗ[ℚ] W := b.equiv b (Equiv.swap 0 2)
  obtain ⟨P, hP⟩ := LinearMap.exists_leftInverse_of_injective W.subtype W.ker_subtype
  have Pfix : ∀ y : W, P (y : ℝ) = y := fun y => LinearMap.congr_fun hP y
  have σb : ∀ i, σ (b i) = b (Equiv.swap 0 2 i) := fun i => b.equiv_apply i b _
  have σσ : ∀ y : W, σ (σ y) = y := by
    have : (σ : W →ₗ[ℚ] W).comp (σ : W →ₗ[ℚ] W) = LinearMap.id := by
      refine b.ext fun i => ?_
      show σ (σ (b i)) = b i
      rw [σb, σb, Equiv.swap_apply_self]
    exact fun y => LinearMap.congr_fun this y
  let f : ℝ →ₗ[ℚ] ℝ := W.subtype.comp ((σ : W →ₗ[ℚ] W).comp P) + (LinearMap.id - W.subtype.comp P)
  have fapp : ∀ y, f y = (σ (P y) : ℝ) + (y - (P y : ℝ)) := fun _ => rfl
  have Pf : ∀ y, P (f y) = σ (P y) := by
    intro y
    rw [fapp, map_add, map_sub, Pfix, Pfix, sub_self, add_zero]
  have ff : ∀ y, f (f y) = y := by
    intro y
    rw [fapp (f y), Pf, σσ, fapp y]
    ring
  have fW : ∀ i, f (v i) = v (Equiv.swap 0 2 i) := by
    intro i
    have h1 : (b i : ℝ) = v i := congrArg Subtype.val (Module.Basis.span_apply li3 i)
    have h2 : (b (Equiv.swap 0 2 i) : ℝ) = v (Equiv.swap 0 2 i) :=
      congrArg Subtype.val (Module.Basis.span_apply li3 (Equiv.swap 0 2 i))
    rw [← h1, fapp, Pfix, σb, h2, sub_self, add_zero]
  have f1 : f 1 = 1 := by
    have h1 := fW 1
    rw [Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)] at h1
    exact h1
  have fk : f kap = l := by
    have h1 := fW 2
    rw [Equiv.swap_apply_right] at h1
    exact h1
  have keep : AddSubgroup.zmultiples (1 : ℝ) ≤ (AddSubgroup.zmultiples (1 : ℝ)).comap f.toAddMonoidHom := by
    intro y hy
    obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 hy
    have h1 : f y = y := by rw [← hj, map_zsmul, f1]
    rw [AddSubgroup.mem_comap]
    show f y ∈ AddSubgroup.zmultiples (1 : ℝ)
    rw [h1]
    exact hy
  let τ : UnitAddCircle →+ UnitAddCircle := QuotientAddGroup.map _ _ f.toAddMonoidHom keep
  have τapp : ∀ y : ℝ, τ (y : UnitAddCircle) = ((f y : ℝ) : UnitAddCircle) := fun _ => rfl
  have ττ : ∀ t : UnitAddCircle, τ (τ t) = t := by
    intro t
    induction t using QuotientAddGroup.induction_on with
    | H y =>
      show τ (τ (y : UnitAddCircle)) = (y : UnitAddCircle)
      rw [τapp, τapp, ff]
  let h : bZ := ⟨fun t => τ t, fun s t => map_add τ s t⟩
  let Φ : bZ → bZ := fun φ => ⟨fun t => (φ : UnitAddCircle → UnitAddCircle) (τ t), fun s t => by
    show (φ : UnitAddCircle → UnitAddCircle) (τ (s + t)) = _
    rw [map_add]
    exact φ.2 _ _⟩
  have Φc : Continuous Φ := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun t => (continuous_apply (τ t)).comp continuous_subtype_val
  have Φs : Function.Surjective Φ := by
    intro ψ
    refine ⟨Φ ψ, Subtype.ext (funext fun t => ?_)⟩
    show (ψ : UnitAddCircle → UnitAddCircle) (τ (τ t)) = _
    rw [ττ]
  have Φe : Φ ∘ e = fun m : ℤ => m • h := by
    funext m
    exact Subtype.ext (funext fun t => rfl)
  refine ⟨h, ?_, fun d m hd => ?_⟩
  · rw [← Φe]
    exact Φs.denseRange.comp dense_e Φc
  have h1 : d • ((l : ℝ) : UnitAddCircle) = m • (kap : UnitAddCircle) := by
    rw [← fk, ← τapp]
    exact hd
  rw [← sub_eq_zero, ← AddCircle.coe_zsmul, ← AddCircle.coe_zsmul, ← AddCircle.coe_sub] at h1
  obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h1
  rw [zsmul_eq_mul, mul_one, zsmul_eq_mul, zsmul_eq_mul] at hj
  by_contra hd0
  have hd' : (d : ℝ) ≠ 0 := Int.cast_ne_zero.2 hd0
  refine hl ?_
  have h2 : l = ((j : ℚ) / d) • (1 : ℝ) + ((m : ℚ) / d) • kap := by
    rw [Rat.smul_def, Rat.smul_def]
    push_cast
    field_simp
    linear_combination -hj
  rw [h2]
  refine add_mem (Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩))
    (Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩))

/-! ### The subgroup and the three filters -/

/-- The adherence of the PG of `M`. -/
def D (M : AddSubgroup bZ) (A : Set ℤ) : Set ℤ := {g | ∃ m ∈ M, e g - m ∈ closure (e '' A)}

theorem D_mono (M : AddSubgroup bZ) {A B : Set ℤ} (h : A ⊆ B) : D M A ⊆ D M B :=
  fun _ ⟨m, hm, hc⟩ => ⟨m, hm, closure_mono (image_mono h) hc⟩

theorem closed_of_open (M : AddSubgroup bZ) {U : Set ℤ} (hU : IsOpenMod (Cm e M) U) : D M Uᶜ ⊆ Uᶜ := by
  rintro g ⟨m, hm, h⟩ hgU
  have hne : (comap e (𝓝 (e g - m)) ⊓ 𝓟 Uᶜ).NeBot := by
    refine inf_principal_neBot_iff.2 fun V hV => ?_
    obtain ⟨W, hW, hWV⟩ := mem_comap.1 hV
    obtain ⟨_, hzW, y, hy, rfl⟩ := mem_closure_iff_nhds.1 h W hW
    exact ⟨y, hWV hzW, hy⟩
  haveI := hne
  set r : Ultrafilter ℤ := Ultrafilter.of (comap e (𝓝 (e g - m)) ⊓ 𝓟 Uᶜ) with hr
  have h1 : lam e r = e g - m :=
    lam_eq e (tendsto_comap.mono_left (le_trans (Ultrafilter.of_le _) inf_le_left))
  have h2 : Uᶜ ∈ r := Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
  have h3 : conv (Cm e M) (r : Filter ℤ) g := by
    refine ⟨r.neBot.map _, fun s hs => ?_⟩
    have hs' : s = r.map (fun y => y - g) := Ultrafilter.coe_le_coe.1 (by rwa [Ultrafilter.coe_map])
    have h4 : lam e s = -m := by
      refine lam_eq e ?_
      rw [hs', Ultrafilter.coe_map, tendsto_map'_iff]
      have he : ((e : ℤ →+ bZ) ∘ fun y => y - g) = fun y => e y - e g := by
        funext y
        simp
      rw [he]
      have h5 := (tendsto_lam e r).sub_const (e g)
      rwa [h1, sub_sub_cancel_left] at h5
    rw [h4]
    exact M.neg_mem hm
  exact (Ultrafilter.compl_mem_iff_notMem.1 h2) (hU g hgU _ r.neBot h3)

theorem vicinity_of_notMem (M : AddSubgroup bZ) {A : Set ℤ} (h : (0 : ℤ) ∉ D M A) : Aᶜ ∈ sSup (Cm e M) := by
  refine mem_sSup.2 fun F hF => Filter.mem_iff_ultrafilter.2 fun r hr => ?_
  refine Ultrafilter.compl_mem_iff_notMem.2 fun hA => h ?_
  have h1 : lam e r ∈ M := hF.2 r hr
  have h2 : lam e r ∈ closure (e '' A) :=
    mem_closure_of_tendsto (tendsto_lam e r) (Filter.mem_of_superset hA fun y hy => ⟨y, hy, rfl⟩)
  refine ⟨-lam e r, M.neg_mem h1, ?_⟩
  rwa [map_zero, zero_sub, neg_neg]

/-- A countable dense subgroup of the Bohr compactification of `ℤ` which meets `ℤ` only in `0`, a set `A` whose
adherence does not contain `0` while the adherence of the adherence does, and the three different filters. -/
theorem rank_one : ∃ M : AddSubgroup bZ, (M : Set bZ).Countable ∧ Dense (M : Set bZ) ∧
    (∀ g : ℤ, e g ∈ M → g = 0) ∧
    (∃ A : Set ℤ, (0 : ℤ) ∉ D M A ∧ (0 : ℤ) ∈ D M (D M A)) ∧
    (∃ A ∈ sSup (Cm e M), ∀ O ⊆ A, (0 : ℤ) ∈ O → ¬ IsOpenMod (Cm e M) O) ∧
    (∃ O : Set ℤ, IsOpenMod (Cm e M) O ∧ (0 : ℤ) ∈ O ∧ O ∉ @nhds ℤ (quo e M.topologicalClosure) 0) := by
  classical
  obtain ⟨h, hdense, hind⟩ := exists_h
  let R : ℕ → Set ℕ := fun j => range fun i => 2 * Nat.pair j i
  have Rinf : ∀ j, (atTop ⊓ 𝓟 (R j)).NeBot := by
    intro j
    refine frequently_mem_iff_neBot.1 (frequently_atTop.2 fun a => ?_)
    refine ⟨2 * Nat.pair j a, ?_, a, rfl⟩
    have := Nat.right_le_pair j a
    omega
  have Oinf : (atTop ⊓ 𝓟 (range fun i : ℕ => 2 * i + 1)).NeBot := by
    refine frequently_mem_iff_neBot.1 (frequently_atTop.2 fun a => ?_)
    exact ⟨2 * a + 1, by omega, a, rfl⟩
  let p : ℕ → Ultrafilter ℕ := fun j => @Ultrafilter.of ℕ (atTop ⊓ 𝓟 (R j)) (Rinf j)
  let q : Ultrafilter ℕ := @Ultrafilter.of ℕ (atTop ⊓ 𝓟 (range fun i : ℕ => 2 * i + 1)) Oinf
  have pt : ∀ j, (p j : Filter ℕ) ≤ atTop := fun j =>
    le_trans (@Ultrafilter.of_le ℕ _ (Rinf j)) inf_le_left
  have pR : ∀ j, R j ∈ p j := fun j =>
    (@Ultrafilter.of_le ℕ _ (Rinf j)) (mem_inf_of_right (mem_principal_self _))
  have qt : (q : Filter ℕ) ≤ atTop := le_trans (@Ultrafilter.of_le ℕ _ Oinf) inf_le_left
  have qO : (range fun i : ℕ => 2 * i + 1) ∈ q :=
    (@Ultrafilter.of_le ℕ _ Oinf) (mem_inf_of_right (mem_principal_self _))
  have pinj : Function.Injective p := by
    intro i j hij
    obtain ⟨k, ⟨a, ha⟩, b, hb⟩ := Ultrafilter.nonempty_of_mem (inter_mem (pR i) (hij ▸ pR j : R j ∈ p i))
    have h1 : Nat.pair i a = Nat.pair j b := by
      simp only at ha hb
      omega
    exact (Nat.pair_eq_pair.1 h1).1
  have odd_not : ∀ s : Ultrafilter ℕ, range (fun i : ℕ => 2 * i) ∈ s → s ≠ q := by
    intro s hs hsq
    obtain ⟨k, ⟨a, ha⟩, b, hb⟩ := Ultrafilter.nonempty_of_mem (inter_mem (hsq ▸ hs) qO)
    simp only at ha hb
    omega
  have pE : ∀ j, range (fun i : ℕ => 2 * i) ∈ p j := fun j =>
    Filter.mem_of_superset (pR j) (by rintro _ ⟨i, rfl⟩; exact ⟨_, rfl⟩)
  have pq : ∀ j, p j ≠ q := fun j => odd_not _ (pE j)
  let b : ℕ → ℤ := fun j => (n (2 * j + 1) : ℤ)
  let v : ℕ → bZ := fun j => L (p j) - e (b j)
  let φ : (ℕ →₀ ℤ) × ℤ × ℤ →+ bZ :=
    (Finsupp.liftAddHom fun j => zmultiplesHom bZ (v j)).coprod
      ((zmultiplesHom bZ (L q)).coprod (zmultiplesHom bZ h))
  have φapp : ∀ (c : ℕ →₀ ℤ) (a d : ℤ), φ (c, a, d) = (c.sum fun j x => x • v j) + (a • L q + d • h) :=
    fun _ _ _ => rfl
  let M : AddSubgroup bZ := φ.range
  have Mv : ∀ j, v j ∈ M := by
    intro j
    refine ⟨(Finsupp.single j 1, 0, 0), ?_⟩
    rw [φapp, Finsupp.sum_single_index (h := fun i (x : ℤ) => x • v i) (by exact zero_smul ℤ (v j)), one_smul, zero_smul, zero_smul, add_zero, add_zero]
  have Mq : L q ∈ M := by
    refine ⟨(0, 1, 0), ?_⟩
    rw [φapp, Finsupp.sum_zero_index, one_smul, zero_smul, add_zero, zero_add]
  have Mh : ∀ d : ℤ, d • h ∈ M := by
    intro d
    refine ⟨(0, 0, d), ?_⟩
    rw [φapp, Finsupp.sum_zero_index, zero_smul, zero_add, zero_add]
  -- the value of an element at `kap`
  have atk : ∀ (c : ℕ →₀ ℤ) (a d : ℤ), ev (kap : UnitAddCircle) (φ (c, a, d))
      = d • ev (kap : UnitAddCircle) h - (c.sum fun j x => x * b j) • (kap : UnitAddCircle) := by
    intro c a d
    have h1 : ev (kap : UnitAddCircle) (c.sum fun j x => x • v j)
        = -((c.sum fun j x => x * b j) • (kap : UnitAddCircle)) := by
      rw [Finsupp.sum, Finsupp.sum, map_sum, Finset.sum_smul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : ev (kap : UnitAddCircle) (v j) = -(b j • (kap : UnitAddCircle)) := by
        have h3 : ev (kap : UnitAddCircle) (L (p j)) = 0 := L_kap _ (pt j)
        simp only [v]
        rw [map_sub, h3, ev_e, zero_sub]
      rw [map_zsmul, h2, smul_neg, mul_smul]
    have h4 : ev (kap : UnitAddCircle) (L q) = 0 := L_kap _ qt
    rw [φapp, map_add, map_add, map_zsmul, map_zsmul, h1, h4, smul_zero, zero_add]
    abel
  -- the combination of limits behind an element without the `h` part
  let Cf : (ℕ →₀ ℤ) → ℤ → (Ultrafilter ℕ →₀ ℤ) := fun c a => Finsupp.mapDomain p c + Finsupp.single q a
  have Cfsum : ∀ c a, ((Cf c a).sum fun r x => x • L r)
      = φ (c, a, 0) + e (c.sum fun j x => x * b j) := by
    intro c a
    have h1 : ((Cf c a).sum fun r x => x • L r) = (c.sum fun j x => x • L (p j)) + a • L q := by
      simp only [Cf]
      rw [Finsupp.sum_add_index' (h := fun r (x : ℤ) => x • L r) (fun r => zero_smul ℤ (L r))
          (fun r x y => add_smul x y (L r)),
        Finsupp.sum_mapDomain_index (h := fun r (x : ℤ) => x • L r) (fun r => zero_smul ℤ (L r))
          (fun r x y => add_smul x y (L r)),
        Finsupp.sum_single_index (h := fun r (x : ℤ) => x • L r) (by exact zero_smul ℤ (L q))]
    have h2 : (c.sum fun j x => x • L (p j)) = (c.sum fun j x => x • v j) + e (c.sum fun j x => x * b j) := by
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h3 : e (c j * b j) = c j • e (b j) := by
        rw [← map_zsmul, smul_eq_mul]
      rw [h3, ← smul_add]
      simp only [v, sub_add_cancel]
    rw [h1, h2, φapp, zero_smul, add_zero]
    abel
  have Cfq : ∀ c a, Cf c a q = a := by
    intro c a
    have h1 : Finsupp.mapDomain p c q = 0 := Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨j, hj⟩ => pq j hj)
    simp only [Cf, Finsupp.add_apply, h1, Finsupp.single_eq_same, zero_add]
  have Cfp : ∀ c a j, Cf c a (p j) = c j := by
    intro c a j
    simp only [Cf, Finsupp.add_apply]
    rw [Finsupp.mapDomain_apply_of_injective pinj, Finsupp.single_eq_of_ne (pq j), add_zero]
  have Cffree : ∀ c a, ∀ r ∈ (Cf c a).support, (r : Filter ℕ) ≤ atTop := by
    intro c a r hr
    rcases Finset.mem_union.1 (Finsupp.support_add hr) with h1 | h1
    · obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support h1)
      exact pt j
    · have := Finset.mem_singleton.1 (Finsupp.support_single_subset h1)
      rw [this]
      exact qt
  have trace : ∀ (c : ℕ →₀ ℤ) (a d g : ℤ), φ (c, a, d) = e g → φ (c, a, d) = 0 := by
    intro c a d g hg
    have h1 := congrArg (ev (kap : UnitAddCircle)) hg
    rw [atk, ev_e, sub_eq_iff_eq_add, ← add_smul] at h1
    have d0 : d = 0 := hind d _ h1
    subst d0
    have h2 : ((Cf c a).sum fun r x => x • L r) = e (g + c.sum fun j x => x * b j) := by
      rw [Cfsum, hg, map_add]
    have h3 := (indep _ (Cffree c a) _ h2).2
    have a0 : a = 0 := by
      have := Cfq c a
      rw [h3] at this
      exact this.symm
    have c0 : c = 0 := by
      ext j
      have := Cfp c a j
      rw [h3] at this
      exact this.symm
    rw [φapp, c0, a0, Finsupp.sum_zero_index, zero_smul, zero_smul, add_zero, add_zero]
  have hG : ∀ g : ℤ, e g ∈ M → g = 0 := by
    intro g hg
    obtain ⟨⟨c, a, d⟩, hx⟩ := hg
    have h1 := trace c a d g hx
    rw [hx] at h1
    exact e_injective (by rw [h1, map_zero])
  let A : Set ℤ := range fun i : ℕ => (n (2 * i) : ℤ)
  have notin : ∀ y ∈ M, y ∉ closure (e '' A) := by
    intro y hy hcl
    obtain ⟨⟨c, a, d⟩, hx⟩ := hy
    let F : ℕ → bZ := fun i => e (n (2 * i) : ℤ)
    have hF : e '' A = range F := (range_comp e fun i : ℕ => (n (2 * i) : ℤ)).symm
    rw [hF] at hcl
    have hne : (comap F (𝓝 y)).NeBot := by
      refine comap_neBot fun V hV => ?_
      obtain ⟨_, hzV, i, rfl⟩ := mem_closure_iff_nhds.1 hcl V hV
      exact ⟨i, hzV⟩
    haveI := hne
    set r : Ultrafilter ℕ := Ultrafilter.of (comap F (𝓝 y)) with hr
    have ht : Tendsto F (r : Filter ℕ) (𝓝 y) := tendsto_comap.mono_left (Ultrafilter.of_le _)
    rcases Ultrafilter.le_cofinite_or_eq_pure r with hc | ⟨i, hi⟩
    · set s : Ultrafilter ℕ := r.map (fun i => 2 * i) with hs
      have st : (s : Filter ℕ) ≤ atTop := by
        rw [Nat.cofinite_eq_atTop] at hc
        exact (tendsto_atTop_mono (fun i => show i ≤ 2 * i by omega) tendsto_id).mono_left hc
      have sE : range (fun i : ℕ => 2 * i) ∈ s :=
        mem_map.2 (Filter.univ_mem' fun i => ⟨i, rfl⟩)
      have ys : y = L s := by
        refine tendsto_nhds_unique ht ?_
        have h1 : Tendsto (fun k => e (n k : ℤ)) (s : Filter ℕ) (𝓝 (L s)) := tendsto_L s
        rw [hs, Ultrafilter.coe_map, tendsto_map'_iff] at h1
        exact h1
      have hx' : φ (c, a, d) = L s := by rw [hx, ys]
      have h1 := congrArg (ev (kap : UnitAddCircle)) hx'
      have h2 : ev (kap : UnitAddCircle) (L s) = 0 := L_kap _ st
      rw [atk, h2, sub_eq_zero] at h1
      have d0 : d = 0 := hind d _ h1
      subst d0
      let C : Ultrafilter ℕ →₀ ℤ := Cf c a - Finsupp.single s 1
      have h3 : (C.sum fun r x => x • L r) = e (c.sum fun j x => x * b j) := by
        simp only [C]
        rw [Finsupp.sum_sub_index (h := fun r (x : ℤ) => x • L r) (fun r x y => sub_smul x y (L r)), Cfsum, hx',
          Finsupp.sum_single_index (h := fun r (x : ℤ) => x • L r) (by exact zero_smul ℤ (L s)), one_smul,
          add_sub_cancel_left]
      have Cfree : ∀ r ∈ C.support, (r : Filter ℕ) ≤ atTop := by
        intro r' hr'
        rcases Finset.mem_union.1 (Finsupp.support_sub hr') with h4 | h4
        · exact Cffree c a r' h4
        · have := Finset.mem_singleton.1 (Finsupp.support_single_subset h4)
          rw [this]
          exact st
      obtain ⟨g0, C0⟩ := indep C Cfree _ h3
      have Ceq : Cf c a = Finsupp.single s 1 := sub_eq_zero.1 C0
      have sq : s ≠ q := odd_not s sE
      have a0 : a = 0 := by
        have := Cfq c a
        rw [Ceq, Finsupp.single_eq_of_ne sq.symm] at this
        exact this.symm
      obtain ⟨j0, hj0⟩ : ∃ j0, p j0 = s := by
        by_contra hcon
        have h4 : Cf c a s = 1 := by rw [Ceq, Finsupp.single_eq_same]
        have h5 : Cf c a s = 0 := by
          have h6 : Finsupp.mapDomain p c s = 0 :=
            Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨j, hj⟩ => hcon ⟨j, hj⟩)
          simp only [Cf, Finsupp.add_apply, h6, a0, Finsupp.single_zero, Finsupp.coe_zero, Pi.zero_apply, add_zero]
        omega
      have cs : c = Finsupp.single j0 1 := by
        ext j
        have h4 := Cfp c a j
        rw [Ceq] at h4
        by_cases hj : j = j0
        · subst hj
          rw [hj0, Finsupp.single_eq_same] at h4
          rw [Finsupp.single_eq_same, ← h4]
        · have h5 : p j ≠ s := fun h6 => hj (pinj (h6.trans hj0.symm))
          rw [Finsupp.single_eq_of_ne h5] at h4
          rw [Finsupp.single_eq_of_ne hj, ← h4]
      rw [cs, Finsupp.sum_single_index (h := fun i (x : ℤ) => x * b i) (by exact zero_mul (b j0)), one_mul] at g0
      have h7 : (0 : ℝ) < n (2 * j0 + 1) := n_pos _
      have h8 : n (2 * j0 + 1) = 0 := by
        have : (n (2 * j0 + 1) : ℤ) = 0 := g0
        exact_mod_cast this
      rw [h8, Nat.cast_zero] at h7
      exact lt_irrefl _ h7
    · have yi : y = e (n (2 * i) : ℤ) := by
        refine tendsto_nhds_unique ht ?_
        rw [hi, Ultrafilter.coe_pure]
        exact tendsto_pure_nhds F i
      have h1 := trace c a d _ (hx.trans yi)
      rw [hx, yi] at h1
      have h2 : (n (2 * i) : ℤ) = 0 := e_injective (by rw [h1, map_zero])
      have h3 : n (2 * i) = 0 := by exact_mod_cast h2
      have h4 : (0 : ℝ) < n (2 * i) := n_pos _
      rw [h3, Nat.cast_zero] at h4
      exact lt_irrefl _ h4
  have h0 : (0 : ℤ) ∉ D M A := by
    rintro ⟨m, hm, hc⟩
    rw [map_zero, zero_sub] at hc
    exact notin _ (M.neg_mem hm) hc
  have bD : ∀ j, b j ∈ D M A := by
    intro j
    refine ⟨-v j, M.neg_mem (Mv j), ?_⟩
    have h1 : e (b j) - -v j = L (p j) := by
      simp only [v]
      abel
    rw [h1]
    refine mem_closure_of_tendsto (tendsto_L (p j)) (Filter.mem_of_superset (pR j) ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨_, ⟨Nat.pair j i, rfl⟩, rfl⟩
  have h00 : (0 : ℤ) ∈ D M (D M A) := by
    refine ⟨-L q, M.neg_mem Mq, ?_⟩
    rw [map_zero, zero_sub, neg_neg]
    refine mem_closure_of_tendsto (tendsto_L q) (Filter.mem_of_superset qO ?_)
    rintro _ ⟨i, rfl⟩
    exact ⟨_, bD i, rfl⟩
  have Md : Dense (M : Set bZ) := by
    refine Dense.mono ?_ hdense
    rintro _ ⟨d, rfl⟩
    exact Mh d
  refine ⟨M, countable_range _, Md, hG, ⟨A, h0, h00⟩, ?_, ?_⟩
  · refine ⟨Aᶜ, vicinity_of_notMem M h0, fun O hO h0O hopen => ?_⟩
    have h1 : A ⊆ Oᶜ := fun a ha haO => hO haO ha
    have h2 : D M (D M A) ⊆ Oᶜ :=
      (D_mono M ((D_mono M h1).trans (closed_of_open M hopen))).trans (closed_of_open M hopen)
    exact h2 h00 h0O
  · have hcl : e 1 ∈ M.topologicalClosure := by
      rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe]
      exact Md _
    exact PG.NonMetricFive.first_strict_kernel e M hG 1 one_ne_zero hcl

end RankOneFive
end PG
