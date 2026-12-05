import LeanCheck.ThreePrimesSharpRangeM59
import LeanCheck.ThreePrimesParentsM62

/-!
# ThreePrimesSigmaM64: a sharper constant for moduli up to `p^(c₀ N^(3/2))`, targets `0`

Let `σ(r) = sup_{u ≥ 1/2} |sin(π r u)/(π r u) · cos(π (1-r) u)|` (`sigma r`).

* `sigma_pos`, `sigma_lt_one`: `0 < σ(r) < 1` for `0 < r < 1/2`.
* `block_sigma`: for every `ρ > σ(r)` and all large levels, the mean of the character over the
  digits of one block has modulus at most `ρ` at every `x` with `‖x‖ ≥ 1/(2T)`.
* `prod_runs`: the product over consecutive runs of different lengths.
* `decay_of_factor`: the argument from any limiting bound for the factor of one long block.
* `targets_decay`: arbitrary targets with `1 < 2 r p`, with the factor `(1 + cos(π r/8))/2`.
* `sigma_decay`: if `c₀ > 0` and `c₀^2 < 4 log(1/σ(r)) / log(1/(2r))`, the residues of the ball
  with targets `0` are within `C e^(-c √N)` of uniform for all `q` prime to `p` with
  `log_p q ≤ c₀ N^(3/2)`.
No `sorry`, no new axiom.
-/

namespace ThreePrimesSigmaM64

open Finset Real Filter ThreePrimesAllBlocksM54 ThreePrimesAllModuliM55
  ThreePrimesSharpRangeM59 ThreePrimesParentsM62
open scoped Classical Topology

/-! ### The constant `σ(r)` -/

noncomputable def sigmaFun (r u : ℝ) : ℝ :=
  |sin (π * r * u) / (π * r * u) * cos (π * (1 - r) * u)|

noncomputable def sigma (r : ℝ) : ℝ := sSup (sigmaFun r '' Set.Ici (1 / 2))

lemma sigmaFun_le (r u : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) (hu : 1 / 2 ≤ u) :
    sigmaFun r u ≤ sin (π * r / 2) / (π * r / 2) := by
  set x0 := π * r / 2 with hx0
  have hx00 : 0 < x0 := by
    have := mul_pos pi_pos hr0
    rw [hx0]
    linarith
  have hx0u : x0 ≤ π / 4 := by
    rw [hx0]
    nlinarith [pi_pos]
  set x := π * r * u with hx
  have hxx0 : x0 ≤ x := by
    have := mul_le_mul_of_nonneg_left hu (mul_pos pi_pos hr0).le
    rw [hx0, hx]
    linarith
  have hx00' : 0 < x := lt_of_lt_of_le hx00 hxx0
  have hs0 : 2 / π ≤ sin x0 / x0 := by
    rw [le_div_iff₀ hx00]
    exact mul_le_sin hx00.le (by linarith [pi_pos])
  have h1 : sigmaFun r u ≤ |sin x / x| := by
    unfold sigmaFun
    rw [← hx, abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one _)
  refine le_trans h1 ?_
  rcases le_or_gt x π with h | h
  · have h2 : 0 ≤ sin x := sin_nonneg_of_nonneg_of_le_pi hx00'.le h
    rw [abs_of_nonneg (div_nonneg h2 hx00'.le)]
    have h3 := sin_mul_le (k := x / x0) (v := x0) (by rwa [one_le_div hx00]) hx00.le (by
      rw [div_mul_cancel₀ _ hx00.ne']
      exact h)
    rw [div_mul_cancel₀ _ hx00.ne'] at h3
    rw [div_le_div_iff₀ hx00' hx00]
    have h4 := mul_le_mul_of_nonneg_right h3 hx00.le
    have e : x / x0 * sin x0 * x0 = sin x0 * x := by
      field_simp
    linarith
  · have h2 : |sin x / x| ≤ 1 / π := by
      rw [abs_div, abs_of_pos hx00']
      exact div_le_div₀ zero_le_one (abs_sin_le_one _) pi_pos h.le
    refine le_trans h2 (le_trans ?_ hs0)
    exact div_le_div_of_nonneg_right one_le_two pi_pos.le

lemma sigma_bdd (r : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) :
    BddAbove (sigmaFun r '' Set.Ici (1 / 2)) :=
  ⟨sin (π * r / 2) / (π * r / 2), fun _ hy => by
    obtain ⟨u, hu, rfl⟩ := hy
    exact sigmaFun_le r u hr0 hr hu⟩

lemma le_sigma (r u : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) (hu : 1 / 2 ≤ u) :
    sigmaFun r u ≤ sigma r :=
  le_csSup (sigma_bdd r hr0 hr) ⟨u, hu, rfl⟩

theorem sigma_lt_one (r : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) : sigma r < 1 := by
  have h1 : sigma r ≤ sin (π * r / 2) / (π * r / 2) := by
    refine csSup_le ⟨_, ⟨1 / 2, Set.self_mem_Ici, rfl⟩⟩ (fun y hy => ?_)
    obtain ⟨u, hu, rfl⟩ := hy
    exact sigmaFun_le r u hr0 hr hu
  refine lt_of_le_of_lt h1 ?_
  have h2 : 0 < π * r / 2 := by
    have := mul_pos pi_pos hr0
    linarith
  rw [div_lt_one h2]
  exact sin_lt h2

theorem sigma_pos (r : ℝ) (hr0 : 0 < r) (hr : r < 1 / 2) : 0 < sigma r := by
  have h1r : 0 < 1 - r := by linarith
  have hu : (1 : ℝ) / 2 ≤ 1 / (1 - r) := by
    rw [div_le_div_iff₀ two_pos h1r]
    linarith
  refine lt_of_lt_of_le ?_ (le_sigma r _ hr0 hr hu)
  unfold sigmaFun
  have e : π * (1 - r) * (1 / (1 - r)) = π := by field_simp
  rw [e, cos_pi, mul_neg_one, abs_neg]
  have h2 : 0 < π * r * (1 / (1 - r)) := mul_pos (mul_pos pi_pos hr0) (one_div_pos.mpr h1r)
  have h3 : π * r * (1 / (1 - r)) < π := by
    have e2 : π * r * (1 / (1 - r)) = π * (r / (1 - r)) := by ring
    have h4 : r / (1 - r) < 1 := by
      rw [div_lt_one h1r]
      linarith
    rw [e2]
    have := mul_lt_mul_of_pos_left h4 pi_pos
    linarith
  exact abs_pos.mpr (div_pos (sin_pos_of_pos_of_lt_pi h2 h3) h2).ne'

/-! ### One block -/

lemma nd_neg' (x : ℝ) : nd (-x) = nd x := by
  have key : ∀ y : ℝ, nd (-y) ≤ nd y := by
    intro y
    refine le_trans (nd_le (-y) (-round y)) (le_of_eq ?_)
    unfold nd
    rw [← abs_neg]
    congr 1
    push_cast
    ring
  refine le_antisymm (key x) ?_
  have := key (-x)
  rwa [neg_neg] at this

lemma nd_unit {y r : ℝ} (hy0 : 0 ≤ y) (hy1 : y < 1) (hr : r < 1 / 2) :
    nd y < r ↔ y < r ∨ 1 - y < r := by
  rw [nd_lt_iff]
  constructor
  · rintro ⟨n, hn⟩
    rw [abs_lt] at hn
    have h1 : (-1 : ℝ) < n := by linarith [hn.1, hn.2]
    have h2 : (n : ℝ) < 2 := by linarith [hn.1, hn.2]
    have h1' : (-1 : ℤ) < n := by exact_mod_cast h1
    have h2' : n < (2 : ℤ) := by exact_mod_cast h2
    have h3 : n = 0 ∨ n = 1 := by omega
    rcases h3 with h | h <;> subst h
    · left
      simp only [Int.cast_zero, sub_zero] at hn
      exact hn.2
    · right
      simp only [Int.cast_one] at hn
      linarith [hn.1]
  · rintro (h | h)
    · refine ⟨0, ?_⟩
      simpa [abs_of_nonneg hy0] using h
    · refine ⟨1, ?_⟩
      rw [Int.cast_one, abs_sub_comm, abs_of_nonneg (by linarith)]
      exact h

/-- the digits of one block, targets `0` -/
lemma J_zero_eq (r : ℝ) (p j : ℕ) (hp : 0 < p) (hr : r < 1 / 2) (L : ℕ)
    (hL : L = ⌈r * (T p j : ℝ)⌉₊) (hbig : 2 * L ≤ T p j) (hL1 : 1 ≤ L) :
    J (fun _ => 0) r p j = range L ∪ Ico (T p j - L + 1) (T p j) := by
  set n := T p j with hn
  have hn0 : 0 < n := T_pos hp
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn0
  ext t
  rw [J, ← hn, Win, mem_filter, mem_range, mem_union, mem_range, mem_Ico]
  have hlt : ∀ k : ℕ, (k : ℝ) < r * n ↔ k < L := fun k => by
    rw [hL, Nat.lt_ceil]
  constructor
  · rintro ⟨ht, h⟩
    simp only [add_zero, sub_zero] at h
    have h0 : (0 : ℝ) ≤ (t : ℝ) / n := by positivity
    have h1 : (t : ℝ) / n < 1 := by
      rw [div_lt_one hnr]
      exact_mod_cast ht
    rcases (nd_unit h0 h1 hr).mp h with h2 | h2
    · rw [div_lt_iff₀ hnr] at h2
      exact Or.inl ((hlt t).mp h2)
    · have h3 : ((n - t : ℕ) : ℝ) < r * n := by
        rw [Nat.cast_sub ht.le]
        have h4 := mul_lt_mul_of_pos_right h2 hnr
        have e : (1 - (t : ℝ) / n) * n = n - t := by
          field_simp
        linarith
      have h5 := (hlt _).mp h3
      exact Or.inr ⟨by omega, ht⟩
  · intro h
    have ht : t < n := by omega
    refine ⟨ht, ?_⟩
    simp only [add_zero, sub_zero]
    have h0 : (0 : ℝ) ≤ (t : ℝ) / n := by positivity
    have h1 : (t : ℝ) / n < 1 := by
      rw [div_lt_one hnr]
      exact_mod_cast ht
    rw [nd_unit h0 h1 hr]
    rcases h with h | h
    · left
      rw [div_lt_iff₀ hnr]
      exact (hlt t).mpr h
    · right
      have h3 : ((n - t : ℕ) : ℝ) < r * n := (hlt _).mpr (by omega)
      rw [Nat.cast_sub ht.le] at h3
      have e : 1 - (t : ℝ) / n = (n - t) / n := by
        field_simp
      rw [e, div_lt_iff₀ hnr]
      exact h3

lemma conj_e' (x : ℝ) : (starRingEnd ℂ) (e x) = e (-x) := conj_e x

lemma norm_e_add_e (a b : ℝ) : ‖e a + e b‖ = 2 * |cos (π * (a - b))| := by
  have h1 : e a + e b = e ((a + b) / 2) * (e ((a - b) / 2) + e (-((a - b) / 2))) := by
    rw [mul_add, ← e_add, ← e_add]
    congr 2 <;> ring
  have h2 : e ((a - b) / 2) + e (-((a - b) / 2)) = ((2 * cos (π * (a - b)) : ℝ) : ℂ) := by
    rw [e_as_I, e_as_I, mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I,
      Complex.exp_mul_I]
    have e3 : ((2 * π * -((a - b) / 2) : ℝ) : ℂ) = -((π * (a - b) : ℝ) : ℂ) := by
      push_cast
      ring
    have e4 : (2 * π * ((a - b) / 2) : ℝ) = π * (a - b) := by ring
    rw [e3, e4, Complex.cos_neg, Complex.sin_neg]
    push_cast [Complex.ofReal_cos]
    ring
  rw [h1, h2, norm_mul, norm_e, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_two]

/-- the bound for the symmetric digit set in terms of the geometric sum -/
lemma sym_bound (T L : ℕ) (x : ℝ) (hL1 : 1 ≤ L) (hbig : 2 * L ≤ T) :
    ‖∑ t ∈ range L ∪ Ico (T - L + 1) T, e (t * x)‖
      ≤ 2 * ‖∑ s ∈ range L, e (s * x)‖ * |cos (π * (T * x - ((L : ℝ) - 1) * x))| + 1 := by
  set A := ∑ s ∈ range L, e (s * x) with hA
  have hdisj : Disjoint (range L) (Ico (T - L + 1) T) := by
    rw [disjoint_left]
    intro t h1 h2
    rw [mem_range] at h1
    rw [mem_Ico] at h2
    omega
  have hsecond : ∑ t ∈ Ico (T - L + 1) T, e (t * x)
      = e (T * x) * ((starRingEnd ℂ) A - 1) := by
    have h1 : ∑ t ∈ Ico (T - L + 1) T, e (t * x) = ∑ s ∈ Ico 1 L, e (T * x) * e (-(s * x)) := by
      refine sum_bij' (fun t _ => T - t) (fun s _ => T - s) (fun t ht => ?_) (fun s hs => ?_)
        (fun t ht => ?_) (fun s hs => ?_) (fun t ht => ?_)
      · rw [mem_Ico] at ht ⊢
        omega
      · rw [mem_Ico] at hs ⊢
        omega
      · rw [mem_Ico] at ht
        omega
      · rw [mem_Ico] at hs
        omega
      · rw [mem_Ico] at ht
        rw [← e_add, Nat.cast_sub ht.2.le]
        congr 1
        ring
    have h2 : (starRingEnd ℂ) A = ∑ s ∈ range L, e (-(s * x)) := by
      rw [hA, map_sum]
      exact sum_congr rfl (fun s _ => conj_e _)
    have h3 : ∑ s ∈ range L, e (-(s * x)) = 1 + ∑ s ∈ Ico 1 L, e (-(s * x)) := by
      rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega : 0 < L)]
      simp [e_zero]
    rw [h1, ← mul_sum, h2, h3, add_sub_cancel_left]
  -- the centred sum is real
  set c : ℝ := ((L : ℝ) - 1) / 2 * x with hc
  set B := e (-c) * A with hB
  have hBconj : (starRingEnd ℂ) B = B := by
    have h1 : B = ∑ s ∈ range L, e (s * x - c) := by
      rw [hB, hA, mul_sum]
      refine sum_congr rfl (fun s _ => ?_)
      rw [← e_add]
      congr 1
      ring
    rw [h1, map_sum, ← sum_range_reflect (fun s => e (s * x - c)) L]
    refine sum_congr rfl (fun s hs => ?_)
    rw [mem_range] at hs
    rw [conj_e]
    congr 1
    have : ((L - 1 - s : ℕ) : ℝ) = (L : ℝ) - 1 - s := by
      rw [Nat.cast_sub (by omega), Nat.cast_sub hL1, Nat.cast_one]
    rw [this, hc]
    ring
  have hAB : A = e c * B := by
    rw [hB, ← mul_assoc, ← e_add, add_neg_cancel, e_zero, one_mul]
  have hAc : (starRingEnd ℂ) A = e (-c) * B := by
    rw [hAB, map_mul, conj_e, hBconj]
  have hsum : ∑ t ∈ range L ∪ Ico (T - L + 1) T, e (t * x)
      = B * (e c + e (T * x - c)) - e (T * x) := by
    rw [sum_union hdisj, hsecond, ← hA, hAc]
    conv_lhs => rw [hAB]
    rw [show (T : ℝ) * x - c = T * x + -c by ring, e_add]
    ring
  have hBA : ‖B‖ = ‖A‖ := by
    rw [hB, norm_mul, norm_e, one_mul]
  rw [hsum]
  refine le_trans (norm_sub_le _ _) ?_
  rw [norm_e, norm_mul, norm_e_add_e, hBA]
  have h4 : π * (c - (T * x - c)) = -(π * (T * x - ((L : ℝ) - 1) * x)) := by
    rw [hc]
    ring
  rw [h4, cos_neg]
  exact le_of_eq (by ring)

lemma norm_geom (L : ℕ) (x : ℝ) (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    ‖∑ s ∈ range L, e (s * x)‖ = |sin (π * (L * x))| / sin (π * x) := by
  have hs : 0 < sin (π * x) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hx0) (by nlinarith [pi_pos])
  have h1 : ‖e x - 1‖ = 2 * sin (π * x) := by rw [norm_e_sub_one, abs_of_pos hs]
  have hne : e x ≠ 1 := by
    intro h
    rw [h, sub_self, norm_zero] at h1
    linarith
  have h2 : ∑ s ∈ range L, e (s * x) = ∑ s ∈ range L, e x ^ s :=
    sum_congr rfl (fun s _ => e_nat_mul _ _)
  rw [h2, geom_sum_eq hne, norm_div, ← e_nat_mul, norm_e_sub_one, h1,
    mul_div_mul_left _ _ two_ne_zero]

/-- the mean at `-x` and at integer shifts has the same modulus -/
lemma norm_mean_nd (F : Finset ℕ) (x : ℝ) : ‖mean F x‖ = ‖mean F (nd x)‖ := by
  have hshift : ∀ (y : ℝ) (n : ℤ), mean F (y + n) = mean F y := by
    intro y n
    unfold mean
    congr 1
    refine sum_congr rfl (fun t _ => ?_)
    have : (t : ℝ) * (y + n) = t * y + (((t : ℤ) * n : ℤ) : ℝ) := by
      push_cast
      ring
    rw [this, e_add, e_int, mul_one]
  have hneg : ∀ y : ℝ, ‖mean F (-y)‖ = ‖mean F y‖ := by
    intro y
    have h1 : mean F (-y) = (starRingEnd ℂ) (mean F y) := by
      unfold mean
      rw [map_div₀, map_sum, map_natCast]
      congr 1
      refine sum_congr rfl (fun t _ => ?_)
      rw [conj_e]
      congr 1
      ring
    rw [h1, RCLike.norm_conj]
  have h2 : mean F x = mean F (x - round x) := by
    have := hshift (x - round x) (round x)
    rw [sub_add_cancel] at this
    exact this
  rw [h2]
  unfold nd
  rcases abs_cases (x - round x) with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, hneg]

set_option maxHeartbeats 1000000 in
/-- **One block**: eventually the factor is at most any `ρ > σ(r)`. -/
theorem block_sigma (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (ρ : ℝ)
    (hρ : sigma r < ρ) :
    ∀ᶠ j : ℕ in atTop, ∀ x : ℝ, 1 / (2 * (T p j : ℝ)) ≤ nd x →
      ‖mean (J (fun _ => 0) r p j) x‖ ≤ ρ := by
  have hp0 : 0 < p := by omega
  have hpr : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hσ0 := sigma_pos r hr0 hr
  set σ := sigma r with hσ
  clear_value σ
  set K : ℝ := 1 / (r * σ) + 1 with hK
  have hK0 : 0 < K := add_pos (one_div_pos.mpr (mul_pos hr0 hσ0)) one_pos
  set Tn : ℕ → ℝ := fun j => (T p j : ℝ) with hTn
  have hTlim : Tendsto Tn atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ (tendsto_pow_atTop_atTop_of_one_lt hpr)
    filter_upwards [eventually_ge_atTop 1] with j hj
    simp only [hTn]
    have : p ^ j ≤ T p j := Nat.pow_le_pow_right hp0 (by omega)
    exact_mod_cast this
  have hinv : Tendsto (fun j => (Tn j)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hTlim
  -- the two upper bounds
  set G1 : ℕ → ℝ := fun j => (Tn j / K + 1) / (2 * r * Tn j - 1) with hG1
  set e1 : ℕ → ℝ := fun j => 2 * K / r * (Tn j)⁻¹ with he1
  set cT : ℕ → ℝ := fun j => (1 - (Tn j)⁻¹ / (2 * r)) * (1 - (π * K * (Tn j)⁻¹) ^ 2 / 6) with hcT
  set G2 : ℕ → ℝ := fun j =>
    (σ + π * K * (Tn j)⁻¹ + e1 j * (1 + π * K * (Tn j)⁻¹)) / cT j + 1 / (2 * r * Tn j - 1) with hG2
  have hden : Tendsto (fun j => 2 * r * Tn j - 1) atTop atTop := by
    have h1 := hTlim.const_mul_atTop (show (0 : ℝ) < 2 * r by positivity)
    simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) h1
  have hinvden : Tendsto (fun j => 1 / (2 * r * Tn j - 1)) atTop (𝓝 0) := by
    exact (tendsto_inv_atTop_zero.comp hden).congr (fun j => (one_div _).symm)
  have hG1lim : Tendsto G1 atTop (𝓝 (1 / (2 * r * K))) := by
    have h1 : Tendsto (fun j => (1 / K + (Tn j)⁻¹) / (2 * r - (Tn j)⁻¹)) atTop
        (𝓝 ((1 / K + 0) / (2 * r - 0))) :=
      (tendsto_const_nhds.add hinv).div (tendsto_const_nhds.sub hinv)
        (by rw [sub_zero]; positivity)
    have e : (1 / K + 0) / (2 * r - 0) = 1 / (2 * r * K) := by
      rw [add_zero, sub_zero]
      field_simp
    rw [e] at h1
    refine h1.congr' ?_
    filter_upwards [hTlim.eventually_gt_atTop 0] with j hj
    simp only [hG1]
    have hT0 : Tn j ≠ 0 := hj.ne'
    rw [show Tn j / K + 1 = Tn j * (1 / K + (Tn j)⁻¹) by field_simp,
      show 2 * r * Tn j - 1 = Tn j * (2 * r - (Tn j)⁻¹) by field_simp,
      mul_div_mul_left _ _ hT0]
  have hG2lim : Tendsto G2 atTop (𝓝 σ) := by
    have h1 : Tendsto (fun j => π * K * (Tn j)⁻¹) atTop (𝓝 0) := by
      simpa using hinv.const_mul (π * K)
    have h2 : Tendsto e1 atTop (𝓝 0) := by
      simpa [he1] using hinv.const_mul (2 * K / r)
    have h3 : Tendsto cT atTop (𝓝 1) := by
      have a := (tendsto_const_nhds (x := (1 : ℝ))).sub (hinv.div_const (2 * r))
      have b := (tendsto_const_nhds (x := (1 : ℝ))).sub ((h1.pow 2).div_const 6)
      have := a.mul b
      simpa [hcT] using this
    have h4 := (((tendsto_const_nhds (x := σ)).add h1).add
      (h2.mul ((tendsto_const_nhds (x := (1 : ℝ))).add h1))).div h3 one_ne_zero
    have h5 := h4.add hinvden
    simpa [hG2] using h5
  have hlimK : 1 / (2 * r * K) < ρ := by
    have h1 : 1 / (r * σ) ≤ K := by
      rw [hK]
      linarith
    have h2 : 1 ≤ K * (r * σ) := (div_le_iff₀ (mul_pos hr0 hσ0)).mp h1
    have h3 : 1 / (2 * r * K) ≤ σ / 2 := by
      rw [div_le_div_iff₀ (mul_pos (mul_pos two_pos hr0) hK0) two_pos]
      have e : σ * (2 * r * K) = 2 * (K * (r * σ)) := by ring
      linarith
    linarith
  have hTval : ∀ j, (T p j : ℝ) = Tn j := fun j => by rw [hTn]
  clear_value G1 G2 e1 cT K Tn
  filter_upwards [hG1lim.eventually_lt_const hlimK, hG2lim.eventually_lt_const hρ,
    hTlim.eventually_gt_atTop (2 / r), hTlim.eventually_gt_atTop (2 / (1 - 2 * r)),
    hTlim.eventually_gt_atTop (π * K)] with j h1 h2 h3 h4 h5 x hx
  have hT0 : 0 < Tn j := lt_trans (by positivity) h3
  have hrT : 2 < r * Tn j := by
    rw [div_lt_iff₀ hr0] at h3
    linarith
  set n := T p j with hn
  have hnT : (n : ℝ) = Tn j := hTval j
  set L := ⌈r * (n : ℝ)⌉₊ with hL
  have hLge : r * (n : ℝ) ≤ L := Nat.le_ceil _
  have hLlt : (L : ℝ) < r * n + 1 := Nat.ceil_lt_add_one (by positivity)
  have hL1 : 1 ≤ L := by
    have : (0 : ℝ) < L := lt_of_lt_of_le (by rw [hnT]; linarith) hLge
    exact_mod_cast this
  have hbig : 2 * L ≤ n := by
    have h6 : 2 < (1 - 2 * r) * Tn j := by
      rw [div_lt_iff₀ (by linarith)] at h4
      linarith
    have h7 : (2 : ℝ) * L ≤ n := by
      rw [hnT]
      rw [hnT] at hLlt
      have e : (1 - 2 * r) * Tn j = Tn j - 2 * (r * Tn j) := by ring
      linarith
    exact_mod_cast h7
  have hJ := J_zero_eq r p j hp0 hr L (by rw [hL]) (by rwa [← hn]) hL1
  rw [← hn] at hJ
  have hcard : (J (fun _ => 0) r p j).card = 2 * L - 1 := by
    rw [hJ, card_union_of_disjoint, card_range, Nat.card_Ico]
    · omega
    · rw [disjoint_left]
      intro t ha hb
      rw [mem_range] at ha
      rw [mem_Ico] at hb
      omega
  rw [norm_mean_nd]
  set y := nd x with hy
  have hy2 : y ≤ 1 / 2 := nd_le_half x
  have hy1 : 1 / (2 * (n : ℝ)) ≤ y := hx
  have hy0 : 0 < y := lt_of_lt_of_le (by rw [hnT]; positivity) hy1
  set u := (n : ℝ) * y with hu
  have hu2 : 1 / 2 ≤ u := by
    have h6 := mul_le_mul_of_nonneg_left hy1 (Nat.cast_nonneg (α := ℝ) n)
    have e : (n : ℝ) * (1 / (2 * n)) = 1 / 2 := by
      have : (n : ℝ) ≠ 0 := by
        rw [hnT]
        exact hT0.ne'
      field_simp
    rw [e] at h6
    exact h6
  have hsin : 0 < sin (π * y) :=
    sin_pos_of_pos_of_lt_pi (mul_pos pi_pos hy0) (by nlinarith [pi_pos])
  set A := ‖∑ s ∈ range L, e (s * y)‖ with hAdef
  have hA : A = |sin (π * (L * y))| / sin (π * y) := norm_geom L y hy0 hy2
  have hA0 : 0 ≤ A := norm_nonneg _
  have hcr : (((2 * L - 1 : ℕ)) : ℝ) = 2 * (L : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
  have hLden : 0 < 2 * (L : ℝ) - 1 := by
    have : (1 : ℝ) ≤ L := by exact_mod_cast hL1
    linarith
  have hden0 : 0 < 2 * r * Tn j - 1 := by linarith
  have hdenle : 2 * r * Tn j - 1 ≤ 2 * (L : ℝ) - 1 := by
    rw [← hnT]
    linarith
  set C := |cos (π * ((n : ℝ) * y - ((L : ℝ) - 1) * y))| with hC
  have hC0 : 0 ≤ C := abs_nonneg _
  have hC1 : C ≤ 1 := abs_cos_le_one _
  have hmean : ‖mean (J (fun _ => 0) r p j) y‖ ≤ (2 * A * C + 1) / (2 * (L : ℝ) - 1) := by
    unfold mean
    rw [norm_div, Complex.norm_natCast, hcard, hcr]
    refine div_le_div_of_nonneg_right ?_ hLden.le
    rw [hJ]
    exact sym_bound n L y hL1 hbig
  refine le_trans hmean ?_
  rcases le_or_gt K u with hbig_u | hsmall_u
  · have hA2 : A ≤ Tn j / (2 * K) := by
      have h6 : 2 * y ≤ sin (π * y) := by
        have h7 := mul_le_sin (x := π * y) (by positivity) (by nlinarith [pi_pos])
        have e : 2 / π * (π * y) = 2 * y := by field_simp
        linarith
      have h8 : A ≤ 1 / (2 * y) := by
        rw [hA]
        exact div_le_div₀ zero_le_one (abs_sin_le_one _) (by positivity) h6
      refine le_trans h8 ?_
      rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
      have e : Tn j * (2 * y) = 2 * u := by
        rw [hu, hnT]
        ring
      linarith
    have h9 : (2 * A * C + 1) / (2 * (L : ℝ) - 1) ≤ G1 j := by
      have e0 : G1 j = (Tn j / K + 1) / (2 * r * Tn j - 1) := by rw [hG1]
      rw [e0]
      refine div_le_div₀ (add_nonneg (div_nonneg hT0.le hK0.le) zero_le_one) ?_ hden0 hdenle
      have h10 : 2 * A * C ≤ 2 * A := mul_le_of_le_one_right (by positivity) hC1
      have e : Tn j / K = 2 * (Tn j / (2 * K)) := by ring
      linarith
    exact le_trans h9 h1.le
  · -- bounded `u`: compare with the limit
    have hyK : y ≤ K * (Tn j)⁻¹ := by
      rw [← div_eq_mul_inv, le_div_iff₀ hT0]
      have e : y * Tn j = u := by
        rw [hu, hnT]
        ring
      linarith
    set δ : ℝ := (L : ℝ) - r * n with hδ
    have hδ0 : 0 ≤ δ := by
      rw [hδ]
      linarith
    have hδ1 : δ ≤ 1 := by
      rw [hδ]
      linarith
    have hLy : π * (L * y) = π * r * u + π * (δ * y) := by
      rw [hδ, hu]
      ring
    have hπy : π * y ≤ π * K * (Tn j)⁻¹ := by
      have := mul_le_mul_of_nonneg_left hyK pi_pos.le
      rw [mul_assoc]
      exact this
    have hδy : π * (δ * y) ≤ π * y := by
      refine mul_le_mul_of_nonneg_left ?_ pi_pos.le
      exact mul_le_of_le_one_left hy0.le hδ1
    have hδy0 : 0 ≤ π * (δ * y) := by positivity
    have hsinL : |sin (π * (L * y))| ≤ |sin (π * r * u)| + π * K * (Tn j)⁻¹ := by
      have h6 := abs_sin_sub_sin_le (π * (L * y)) (π * r * u)
      have e : π * (L * y) - π * r * u = π * (δ * y) := by linarith
      rw [e, abs_of_nonneg hδy0] at h6
      have h7 := abs_sub_abs_le_abs_sub (sin (π * (L * y))) (sin (π * r * u))
      linarith
    have hcos : C ≤ |cos (π * (1 - r) * u)| + π * K * (Tn j)⁻¹ := by
      have e : π * ((n : ℝ) * y - ((L : ℝ) - 1) * y)
          = π * (1 - r) * u + π * ((1 - δ) * y) := by
        rw [hδ, hu]
        ring
      have h6 := abs_cos_sub_cos_le (π * ((n : ℝ) * y - ((L : ℝ) - 1) * y)) (π * (1 - r) * u)
      have e2 : π * ((n : ℝ) * y - ((L : ℝ) - 1) * y) - π * (1 - r) * u = π * ((1 - δ) * y) := by
        linarith
      have h8 : 0 ≤ π * ((1 - δ) * y) :=
        mul_nonneg pi_pos.le (mul_nonneg (by linarith) hy0.le)
      have h9 : π * ((1 - δ) * y) ≤ π * y := by
        refine mul_le_mul_of_nonneg_left ?_ pi_pos.le
        exact mul_le_of_le_one_left hy0.le (by linarith)
      rw [e2, abs_of_nonneg h8] at h6
      have h7 := abs_sub_abs_le_abs_sub (cos (π * ((n : ℝ) * y - ((L : ℝ) - 1) * y)))
        (cos (π * (1 - r) * u))
      rw [hC]
      linarith
    -- the denominator
    have hπKT : π * K * (Tn j)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hT0]
      exact h5
    have hfac1 : 0 < 1 - (Tn j)⁻¹ / (2 * r) := by
      rw [sub_pos, div_lt_one (by positivity), inv_lt_iff_one_lt_mul₀ hT0]
      have e : 2 * r * Tn j = 2 * (r * Tn j) := by ring
      linarith
    have hz0 : 0 ≤ π * K * (Tn j)⁻¹ := by positivity
    have hfac2 : 0 < 1 - (π * K * (Tn j)⁻¹) ^ 2 / 6 := by
      have := pow_le_one₀ (n := 2) hz0 hπKT.le
      linarith
    have hcT0 : 0 < cT j := by
      rw [hcT]
      exact mul_pos hfac1 hfac2
    have hsinlow : π * y * (1 - (π * K * (Tn j)⁻¹) ^ 2 / 6) ≤ sin (π * y) := by
      have h6 := sin_gt_sub_cube (x := π * y) (mul_pos pi_pos hy0)
      have h7 : (π * y) ^ 2 ≤ (π * K * (Tn j)⁻¹) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hπy 2
      have h8 : π * y * (π * y) ^ 2 ≤ π * y * (π * K * (Tn j)⁻¹) ^ 2 :=
        mul_le_mul_of_nonneg_left h7 (by positivity)
      have e : (π * y) ^ 3 = π * y * (π * y) ^ 2 := by ring
      have e2 : π * y * (1 - (π * K * (Tn j)⁻¹) ^ 2 / 6)
          = π * y - π * y * (π * K * (Tn j)⁻¹) ^ 2 / 6 := by ring
      linarith
    have hden2 : 2 * (π * r * u) * cT j ≤ (2 * (L : ℝ) - 1) * sin (π * y) := by
      have h6 : (2 * r * Tn j - 1) * (π * y * (1 - (π * K * (Tn j)⁻¹) ^ 2 / 6))
          ≤ (2 * (L : ℝ) - 1) * sin (π * y) :=
        mul_le_mul hdenle hsinlow (mul_nonneg (by positivity) hfac2.le) hLden.le
      refine le_trans (le_of_eq ?_) h6
      have hTne : Tn j ≠ 0 := hT0.ne'
      have hrne : r ≠ 0 := hr0.ne'
      simp only [hcT]
      rw [hu, hnT]
      field_simp
    have hru : 0 < π * r * u := mul_pos (mul_pos pi_pos hr0) (lt_of_lt_of_le (by norm_num) hu2)
    set S := |sin (π * r * u) / (π * r * u)| with hS
    set C0 := |cos (π * (1 - r) * u)| with hC00
    have hS0 : 0 ≤ S := abs_nonneg _
    have hS1 : S ≤ 1 := by
      rw [hS, abs_div, abs_of_pos hru, div_le_one hru]
      exact le_of_le_of_eq (abs_sin_le_abs) (abs_of_pos hru)
    have hSC : S * C0 ≤ σ := by
      have h6 := le_sigma r u hr0 hr hu2
      rw [← hσ] at h6
      unfold sigmaFun at h6
      rwa [abs_mul] at h6
    have hsinS : |sin (π * r * u)| = S * (π * r * u) := by
      rw [hS, abs_div, abs_of_pos hru, div_mul_cancel₀ _ hru.ne']
    have he1u : π * K * (Tn j)⁻¹ ≤ e1 j * (π * r * u) := by
      have h6 : π * r * (1 / 2) ≤ π * r * u :=
        mul_le_mul_of_nonneg_left hu2 (mul_pos pi_pos hr0).le
      have h7 : 0 ≤ e1 j := by
        simp only [he1]
        positivity
      have h8 := mul_le_mul_of_nonneg_left h6 h7
      have e : e1 j * (π * r * (1 / 2)) = π * K * (Tn j)⁻¹ := by
        have hrne : r ≠ 0 := hr0.ne'
        simp only [he1]
        field_simp
      linarith
    have he10 : 0 ≤ e1 j := by
      simp only [he1]
      positivity
    have hmain : 2 * A * C / (2 * (L : ℝ) - 1)
        ≤ (σ + π * K * (Tn j)⁻¹ + e1 j * (1 + π * K * (Tn j)⁻¹)) / cT j := by
      have h6 : 2 * A * C / (2 * (L : ℝ) - 1)
          = 2 * |sin (π * (L * y))| * C / ((2 * (L : ℝ) - 1) * sin (π * y)) := by
        rw [hA]
        field_simp
      have h7 : |sin (π * (L * y))| ≤ (S + e1 j) * (π * r * u) := by
        have e : (S + e1 j) * (π * r * u) = S * (π * r * u) + e1 j * (π * r * u) := by ring
        linarith
      have h8 : 2 * |sin (π * (L * y))| * C
          ≤ 2 * ((S + e1 j) * (π * r * u)) * (C0 + π * K * (Tn j)⁻¹) :=
        mul_le_mul (mul_le_mul_of_nonneg_left h7 zero_le_two) hcos hC0
          (mul_nonneg zero_le_two (mul_nonneg (add_nonneg hS0 he10) hru.le))
      have h9 := div_le_div₀ (mul_nonneg (mul_nonneg zero_le_two
        (mul_nonneg (add_nonneg hS0 he10) hru.le)) (add_nonneg (abs_nonneg _) hz0)) h8
        (mul_pos (mul_pos two_pos hru) hcT0) hden2
      rw [h6]
      refine le_trans h9 ?_
      have h10 : 2 * ((S + e1 j) * (π * r * u)) * (C0 + π * K * (Tn j)⁻¹)
          / (2 * (π * r * u) * cT j)
          = (S + e1 j) * (C0 + π * K * (Tn j)⁻¹) / cT j := by
        have a1 : π * r * u ≠ 0 := hru.ne'
        have a2 : cT j ≠ 0 := hcT0.ne'
        field_simp
      rw [h10]
      refine div_le_div_of_nonneg_right ?_ hcT0.le
      have b1 : S * (π * K * (Tn j)⁻¹) ≤ 1 * (π * K * (Tn j)⁻¹) :=
        mul_le_mul_of_nonneg_right hS1 hz0
      have b2 : e1 j * C0 ≤ e1 j * 1 :=
        mul_le_mul_of_nonneg_left (abs_cos_le_one _) he10
      have e : (S + e1 j) * (C0 + π * K * (Tn j)⁻¹)
          = S * C0 + S * (π * K * (Tn j)⁻¹) + e1 j * C0 + e1 j * (π * K * (Tn j)⁻¹) := by ring
      have e2 : e1 j * (1 + π * K * (Tn j)⁻¹) = e1 j * 1 + e1 j * (π * K * (Tn j)⁻¹) := by ring
      linarith
    have hone : 1 / (2 * (L : ℝ) - 1) ≤ 1 / (2 * r * Tn j - 1) :=
      one_div_le_one_div_of_le hden0 hdenle
    have hsplit : (2 * A * C + 1) / (2 * (L : ℝ) - 1)
        = 2 * A * C / (2 * (L : ℝ) - 1) + 1 / (2 * (L : ℝ) - 1) := add_div _ _ _
    have hG : (2 * A * C + 1) / (2 * (L : ℝ) - 1) ≤ G2 j := by
      have e0 : G2 j = (σ + π * K * (Tn j)⁻¹ + e1 j * (1 + π * K * (Tn j)⁻¹)) / cT j
          + 1 / (2 * r * Tn j - 1) := by rw [hG2]
      rw [hsplit, e0]
      exact add_le_add hmain hone
    exact le_trans hG h2.le

/-! ### Runs of different lengths -/

lemma prod_runs (f : ℕ → ℝ) (ρ : ℝ) (g : ℕ → ℕ) (lo b gmax : ℕ) (Δ B : ℝ)
    (hf0 : ∀ j, 0 ≤ f j) (hf1 : ∀ j, f j ≤ 1) (hρ : 0 ≤ ρ) (hB0 : 0 ≤ B) (hΔ0 : 0 < Δ)
    (hB : B + gmax ≤ (b : ℝ) + 1) (hgmax : ∀ j, lo ≤ j → g j ≤ gmax)
    (hg1 : ∀ j, lo ≤ j → 1 ≤ g j)
    (hΔ : ∀ j, lo ≤ j → j ≤ b → (g j : ℝ) * (2 * j + g j) ≤ Δ)
    (hrun : ∀ j, lo ≤ j → j + g j ≤ b + 1 → ∃ l ∈ Ico j (j + g j), f l ≤ ρ) :
    ∀ n j : ℕ, lo ≤ j → (j : ℝ) ^ 2 + n * Δ ≤ B ^ 2 → ∏ l ∈ Ico j (b + 1), f l ≤ ρ ^ n := by
  intro n
  induction n with
  | zero =>
    intro j _ _
    rw [pow_zero]
    exact prod_le_one₀ (fun l _ => hf0 l) (fun l _ => hf1 l)
  | succ n ih =>
    intro j hj hsq
    have hg := hg1 j hj
    have hnΔ : 0 ≤ (n : ℝ) * Δ := mul_nonneg (Nat.cast_nonneg _) hΔ0.le
    have e : ((n + 1 : ℕ) : ℝ) * Δ = n * Δ + Δ := by
      push_cast
      ring
    have hjB : (j : ℝ) < B := by
      have h1 : (j : ℝ) ^ 2 < B ^ 2 := by linarith
      exact lt_of_pow_lt_pow_left₀ 2 hB0 h1
    have hfit : j + g j ≤ b + 1 := by
      have h1 : (j : ℝ) + gmax < (b : ℝ) + 1 := by linarith
      have h2 : j + gmax < b + 1 := by exact_mod_cast h1
      have := hgmax j hj
      omega
    have hjb : j ≤ b := by omega
    have hstep : ((j + g j : ℕ) : ℝ) ^ 2 + n * Δ ≤ B ^ 2 := by
      have h1 := hΔ j hj hjb
      have e2 : ((j + g j : ℕ) : ℝ) ^ 2 = (j : ℝ) ^ 2 + (g j : ℝ) * (2 * j + g j) := by
        push_cast
        ring
      linarith
    have hrest := ih (j + g j) (by omega) hstep
    obtain ⟨l, hl, hlρ⟩ := hrun j hj hfit
    have hfirst : ∏ i ∈ Ico j (j + g j), f i ≤ ρ := by
      rw [← mul_prod_erase _ f hl]
      have h1 : ∏ i ∈ (Ico j (j + g j)).erase l, f i ≤ 1 :=
        prod_le_one₀ (fun i _ => hf0 i) (fun i _ => hf1 i)
      calc f l * ∏ i ∈ (Ico j (j + g j)).erase l, f i ≤ ρ * 1 :=
            mul_le_mul hlρ h1 (prod_nonneg (fun i _ => hf0 i)) hρ
        _ = ρ := mul_one _
    rw [← prod_Ico_consecutive f (by omega : j ≤ j + g j) hfit, pow_succ, mul_comm (ρ ^ n)]
    exact mul_le_mul hfirst hrest (prod_nonneg (fun i _ => hf0 i)) hρ

/-! ### The theorem -/

/-- the bound of Theorem `allBlocks` with any estimate `P` for the product below the top blocks -/
lemma allBlocks_prod (θ : ℕ → ℝ) (r : ℝ) (p q m k N : ℕ) [NeZero q] (hp : 0 < p) (hr : r < 1 / 2)
    (hcop : Nat.Coprime p q) (hN : m + k ≤ N) (hbase : (ball θ r p m).Nonempty)
    (hT : ∀ j ∈ Ioc m N, 1 < r * (T p j : ℝ)) (P : ℝ) (hP0 : 0 ≤ P)
    (hP : ∀ h ∈ Ioo 0 q, ‖∏ j ∈ Ioc m (N - k), fac θ r p q h j‖ ≤ P) :
    E (ball θ r p N) q ≤ beta r p m N
      + P * √(((∏ j ∈ Ioc (N - k) N, (T p j : ℝ)) + q)
            / ∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ)) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hmi : m + (N - m) = N := by omega
  obtain ⟨hd, _, hJ⟩ := dist_ball_ext θ r p m hp hr hbase (N - m) (by rwa [hmi])
  rw [hmi] at hd hJ
  set X := ThreePrimesAllBlocksM54.ext θ r p (ball θ r p m) m (N - m) with hX
  have hXne : X.Nonempty := ext_nonempty hbase _ (by rwa [hmi])
  have hJtop : ∀ j ∈ Ioc (N - k) (N - k + k), (J θ r p j).Nonempty := by
    intro j hj
    rw [mem_Ioc] at hj
    exact hJ j (by
      rw [mem_Ioc]
      omega)
  set S := ThreePrimesAllBlocksM54.ext θ r p {0} (N - k) k with hS
  have hSne : S.Nonempty := ext_nonempty (singleton_nonempty 0) _ hJtop
  have hkk : N - k + k = N := by omega
  have hb0 : ∀ x ∈ ({0} : Finset ℕ), x < Q p (N - k + 1) := by
    intro x hx
    rw [mem_singleton] at hx
    rw [hx]
    exact Q_pos hp
  have hhatS : ∀ h, hat S q h = ∏ j ∈ Ioc (N - k) N, fac θ r p q h j := by
    intro h
    rw [hS, hat_ext hp hb0, hkk]
    have : hat ({0} : Finset ℕ) q h = 1 := by
      simp [hat, mean, e_zero]
    rw [this, one_mul]
  have hScard : (S.card : ℝ) = ∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ) := by
    rw [hS, card_ext hp hb0, hkk, card_singleton, one_mul]
    push_cast
    rfl
  have hfreq : ∀ h ∈ Ioo 0 q, ‖hat X q h‖ ≤ P * ‖hat S q h‖ := by
    intro h hh
    have hXhat : hat X q h = hat (ball θ r p m) q h * ∏ j ∈ Ioc m N, fac θ r p q h j := by
      rw [hX, hat_ext hp (ball_lt hp m), hmi]
    have hsplit : ∏ j ∈ Ioc m N, fac θ r p q h j
        = (∏ j ∈ Ioc m (N - k), fac θ r p q h j) * ∏ j ∈ Ioc (N - k) N, fac θ r p q h j :=
      (prod_Ioc_consecutive _ (by omega) (by omega)).symm
    rw [hXhat, hsplit, norm_mul, norm_mul, ← hhatS]
    have hbase1 : ‖hat (ball θ r p m) q h‖ ≤ 1 := norm_mean_le_one _ _
    calc ‖hat (ball θ r p m) q h‖ * (‖∏ j ∈ Ioc m (N - k), fac θ r p q h j‖ * ‖hat S q h‖)
        ≤ 1 * (P * ‖hat S q h‖) :=
          mul_le_mul hbase1 (mul_le_mul_of_nonneg_right (hP h hh) (norm_nonneg _))
            (mul_nonneg (norm_nonneg _) (norm_nonneg _)) zero_le_one
      _ = P * ‖hat S q h‖ := one_mul _
  set V : ℝ := ((∏ j ∈ Ioc (N - k) N, (T p j : ℝ)) + q)
    / ∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ) with hV
  have hsumS : ∑ h ∈ range q, ‖hat S q h‖ ^ 2 ≤ V := by
    have := sum_hat_top θ r p (N - k) k q hp hcop hSne
    rw [hkk, ← hS, hScard] at this
    exact this
  have hV0 : 0 ≤ V := le_trans (sum_nonneg (fun h _ => sq_nonneg _)) hsumS
  have hEsq : E X q ^ 2 ≤ P ^ 2 * V := by
    refine le_trans (E_sq_le X hXne q) ?_
    have h1 : ∑ h ∈ Ioo 0 q, ‖hat X q h‖ ^ 2 ≤ ∑ h ∈ Ioo 0 q, P ^ 2 * ‖hat S q h‖ ^ 2 := by
      refine sum_le_sum (fun h hh => ?_)
      rw [← mul_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hfreq h hh) 2
    refine le_trans h1 ?_
    rw [← mul_sum]
    refine mul_le_mul_of_nonneg_left (le_trans ?_ hsumS) (sq_nonneg _)
    exact sum_le_sum_of_subset_of_nonneg (fun x hx => mem_range.mpr (mem_Ioo.mp hx).2)
      (fun _ _ _ => sq_nonneg _)
  have hEX : E X q ≤ P * √V := by
    have h0 : 0 ≤ E X q := sum_nonneg (fun _ _ => abs_nonneg _)
    refine le_trans (le_of_eq (Real.sqrt_sq h0).symm) (le_trans (Real.sqrt_le_sqrt hEsq) ?_)
    rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hP0]
  calc E (ball θ r p N) q ≤ E X q + ThreePrimesAllBlocksM54.dist (ball θ r p N) X :=
        E_le_E_add_dist _ _ q
    _ ≤ P * √V + beta r p m N := add_le_add hEX hd
    _ = _ := add_comm _ _

set_option maxHeartbeats 1000000 in
/-- the same argument from any limiting bound `σ` for the factor of one long block -/
theorem decay_of_factor (θ : ℕ → ℝ) (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2)
    (σ : ℝ) (hσ0 : 0 < σ) (hσ1 : σ < 1)
    (hfac : ∀ ρ : ℝ, σ < ρ → ∀ᶠ j : ℕ in atTop, ∀ x : ℝ, 1 / (2 * (T p j : ℝ)) ≤ nd x →
      ‖mean (J θ r p j) x‖ ≤ ρ)
    (hne : ∀ n, (ball θ r p n).Nonempty) (c0 : ℝ) (hc0 : 0 < c0)
    (hcond : c0 ^ 2 < 4 * log (1 / σ) / log (1 / (2 * r))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (N q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ c0 * (N : ℝ) ^ (3 / 2 : ℝ) →
        E (ball θ r p N) q ≤ C * exp (-c * √N) := by
  have hp0 : 0 < p := by omega
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hlogp : 0 < log p := log_pos hp1
  have h2r : 0 < log (1 / (2 * r)) := by
    refine log_pos ?_
    rw [lt_div_iff₀ (by positivity)]
    linarith
  have hcond' : c0 ^ 2 * (-log (2 * r)) < 4 * (-log σ) := by
    have h1 : log (1 / (2 * r)) = -log (2 * r) := by rw [one_div, log_inv]
    have h2 : log (1 / σ) = -log σ := by rw [one_div, log_inv]
    rw [lt_div_iff₀ h2r, h1, h2] at hcond
    exact hcond
  -- choose `ρ`, `r₁`, `η`
  obtain ⟨t, ht0, htσ, htr, hth, hF⟩ : ∃ t : ℝ, 0 < t ∧ σ + t < 1 ∧ t < r ∧ t < 1 / 2 ∧
      c0 ^ 2 * (-log (2 * (r - t))) < 4 * (1 - 2 * t ^ 2) * (-log (σ + t)) := by
    set F : ℝ → ℝ := fun t => 4 * (1 - 2 * t ^ 2) * (-log (σ + t))
      - c0 ^ 2 * (-log (2 * (r - t))) with hFd
    have hcont : ContinuousAt F 0 := by
      have c1 : ContinuousAt (fun t : ℝ => log (σ + t)) 0 :=
        ContinuousAt.log (by fun_prop) (by rw [add_zero]; exact hσ0.ne')
      have c2 : ContinuousAt (fun t : ℝ => log (2 * (r - t))) 0 :=
        ContinuousAt.log (by fun_prop) (by rw [sub_zero]; positivity)
      have c3 : ContinuousAt (fun t : ℝ => 4 * (1 - 2 * t ^ 2)) 0 := by fun_prop
      exact (c3.mul c1.neg).sub (continuousAt_const.mul c2.neg)
    have hF0 : 0 < F 0 := by
      simp only [hFd, add_zero, sub_zero]
      have e : (1 : ℝ) - 2 * 0 ^ 2 = 1 := by ring
      rw [e, mul_one]
      linarith
    have h1 : ∀ᶠ t in 𝓝 (0 : ℝ), 0 < F t ∧ σ + t < 1 ∧ t < r ∧ t < 1 / 2 := by
      refine (hcont.eventually_const_lt hF0).and ?_
      refine Filter.Eventually.and ?_ (Filter.Eventually.and (eventually_lt_nhds hr0)
        (eventually_lt_nhds (by norm_num)))
      filter_upwards [eventually_lt_nhds (show (0 : ℝ) < 1 - σ by linarith)] with t ht
      linarith
    have h2 : ∀ᶠ t in 𝓝[>] (0 : ℝ), (0 < F t ∧ σ + t < 1 ∧ t < r ∧ t < 1 / 2) ∧ 0 < t :=
      (h1.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin
    obtain ⟨t, ⟨h3, h4, h5, h6⟩, h7⟩ := h2.exists
    refine ⟨t, h7, h4, h5, h6, ?_⟩
    simp only [hFd] at h3
    linarith
  set ρ := σ + t with hρ
  set r1 := r - t with hr1
  have hρ0 : 0 < ρ := add_pos hσ0 ht0
  have hr10 : 0 < r1 := by
    rw [hr1]
    linarith
  set η := t with hη
  set a := -log ρ with ha
  have ha0 : 0 < a := neg_pos.mpr (log_neg hρ0 htσ)
  set b1 := -log (2 * r1) with hb1
  have hr1h : 2 * r1 < 1 := by
    rw [hr1]
    linarith
  have hb10 : 0 < b1 := neg_pos.mpr (log_neg (by positivity) hr1h)
  set c2 := a * (1 - 2 * η ^ 2) / c0 - b1 * c0 / 4 with hc2
  have hc20 : 0 < c2 := by
    have e : c2 = (4 * (1 - 2 * η ^ 2) * a - c0 ^ 2 * b1) / (4 * c0) := by
      rw [hc2]
      field_simp
    rw [e]
    exact div_pos (by linarith) (by positivity)
  have hη20 : 0 ≤ 1 - 2 * η ^ 2 := by
    have : η ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ ht0.le hth.le 2
    linarith
  set c := min c2 (2 * η * log p) with hc
  have hc0' : 0 < c := lt_min hc20 (mul_pos (mul_pos two_pos ht0) hlogp)
  have hcc1 : c ≤ c2 := min_le_left _ _
  have hcc2 : c ≤ 2 * η * log p := min_le_right _ _
  have hrho : σ < ρ := by
    rw [hρ]
    linarith
  set C3 := 16 / (3 * r) + exp (a + b1 * (c0 ^ 2 + 2) / 2) * √2 with hC3
  have hC30 : 0 < C3 := by
    have h1 : 0 < 16 / (3 * r) := div_pos (by norm_num) (mul_pos (by norm_num) hr0)
    have h2 : 0 ≤ exp (a + b1 * (c0 ^ 2 + 2) / 2) * √2 :=
      mul_nonneg (exp_pos _).le (Real.sqrt_nonneg _)
    linarith
  -- how large `N` has to be
  set c1 := c0 / (2 * η) + 1 with hc1
  set c3 := c0 / 2 + c0 ^ 2 + 2 with hc3
  have hc10 : 0 < c1 := by positivity
  have hc30 : 0 < c3 := by positivity
  set S0 : ℝ := 1 + 16 * c1 / η ^ 2 + 16 * c3 / η ^ 2 + 20 / η ^ 2 + 12 / (c0 * η ^ 2)
    + 6 * c1 ^ 2 / (c0 * η ^ 2) + 6 / η ^ 3 + (c0 ^ 2 + 2) * (c0 + c0 ^ 2 + 2) with hS0
  have hsqrt : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  obtain ⟨J0, hJ0⟩ := eventually_atTop.mp (hfac ρ hrho)
  have hpow : Tendsto (fun j : ℕ => (p : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hp1
  obtain ⟨J1, hJ1⟩ := eventually_atTop.mp
    ((hpow.eventually_ge_atTop (2 / r)).and (hpow.eventually_ge_atTop (1 / (2 * t))))
  have hev : ∀ᶠ N : ℕ in atTop, S0 ≤ √(N : ℝ) ∧ ((J0 : ℝ) + J1) ≤ η * N := by
    refine (hsqrt.eventually_ge_atTop S0).and ?_
    exact (tendsto_natCast_atTop_atTop.const_mul_atTop ht0).eventually_ge_atTop _
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨max C3 (2 * exp (c * N0)), c, lt_max_of_lt_left hC30, hc0', fun N q _ hcop hq => ?_⟩
  have hsqN : √(N : ℝ) ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast h
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
  refine Block.all_N (f := fun N' => E (ball θ r p N) q) C3 c hC30 hc0' N0 N
    (E_le_two _ _) (√(N : ℝ)) (fun h => le_trans hsqN (by exact_mod_cast h.le)) (fun hN => ?_)
  obtain ⟨hs, hJN⟩ := hN0 N hN
  set s := √(N : ℝ) with hsdef
  have hss : s ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  -- the separate lower bounds for `s`
  have p1 : 0 ≤ 16 * c1 / η ^ 2 := by positivity
  have p2 : 0 ≤ 16 * c3 / η ^ 2 := by positivity
  have p3 : 0 ≤ 20 / η ^ 2 := by positivity
  have p4 : 0 ≤ 12 / (c0 * η ^ 2) := by positivity
  have p5 : 0 ≤ 6 * c1 ^ 2 / (c0 * η ^ 2) := by positivity
  have p6 : 0 ≤ 6 / η ^ 3 := by positivity
  have p7 : 0 ≤ (c0 ^ 2 + 2) * (c0 + c0 ^ 2 + 2) := by positivity
  rw [hS0] at hs
  have hs1 : 1 ≤ s := by linarith
  have q1 : 16 * c1 / η ^ 2 ≤ s := by linarith
  have q2 : 16 * c3 / η ^ 2 ≤ s := by linarith
  have q3 : 20 / η ^ 2 ≤ s := by linarith
  have q4 : 12 / (c0 * η ^ 2) ≤ s := by linarith
  have q5 : 6 * c1 ^ 2 / (c0 * η ^ 2) ≤ s := by linarith
  have q6 : 6 / η ^ 3 ≤ s := by linarith
  have q7 : (c0 ^ 2 + 2) * (c0 + c0 ^ 2 + 2) ≤ s := by linarith
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  have hNr : (0 : ℝ) < N := by
    rw [← hss]
    positivity
  have hsN : s ≤ N := hsqN
  have hss2 : s * s = N := by rw [← hss]; ring
  have hη2 : 0 < η ^ 2 := pow_pos ht0 2
  have r1' : 16 * c1 ≤ η ^ 2 * s := by
    rw [div_le_iff₀ hη2] at q1
    linarith
  have r2' : 16 * c3 ≤ η ^ 2 * s := by
    rw [div_le_iff₀ hη2] at q2
    linarith
  have r3' : 20 ≤ η ^ 2 * s := by
    rw [div_le_iff₀ hη2] at q3
    linarith
  have r4' : 12 ≤ c0 * η ^ 2 * s := by
    rw [div_le_iff₀ (mul_pos hc0 hη2)] at q4
    linarith
  have r5' : 6 * c1 ^ 2 ≤ c0 * η ^ 2 * s := by
    rw [div_le_iff₀ (mul_pos hc0 hη2)] at q5
    linarith
  have r6' : 6 ≤ η ^ 3 * N := by
    have h1 : 6 / η ^ 3 ≤ (N : ℝ) := le_trans q6 hsN
    rw [div_le_iff₀ (pow_pos ht0 3)] at h1
    linarith
  have hη1 : η ≤ 1 / 2 := hth.le
  have hηN : 20 ≤ η * N := by
    have h1 : η ^ 2 * s ≤ η * N := by
      have h2 : η ^ 2 * s ≤ η * s := by
        refine mul_le_mul_of_nonneg_right ?_ hs0.le
        rw [sq]
        exact mul_le_of_le_one_left ht0.le (by linarith)
      exact le_trans h2 (mul_le_mul_of_nonneg_left hsN ht0.le)
    linarith
  set m := ⌈η * N⌉₊ with hm
  have hmlow : η * N ≤ m := Nat.le_ceil _
  have hmup : (m : ℝ) < η * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hm20 : (20 : ℝ) ≤ m := le_trans hηN hmlow
  have hm2 : 2 ≤ m := by
    have : (2 : ℝ) ≤ m := by linarith
    exact_mod_cast this
  set M0 := c0 * (s * N) with hM0
  have hM00 : 0 < M0 := mul_pos hc0 (mul_pos hs0 hNr)
  set g : ℕ → ℕ := fun j => ⌈M0 / (2 * j - 2)⌉₊ with hg
  set gmax := g (m + 1) with hgmax
  set k := ⌈c0 / 2 * s + c0 ^ 2 + 1⌉₊ with hk
  have hklow : c0 / 2 * s + c0 ^ 2 + 1 ≤ k := Nat.le_ceil _
  have hkup : (k : ℝ) < c0 / 2 * s + c0 ^ 2 + 1 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hgm_up : (gmax : ℝ) ≤ c1 * s := by
    have h1 : (gmax : ℝ) < M0 / (2 * ((m + 1 : ℕ) : ℝ) - 2) + 1 := by
      rw [hgmax, hg]
      refine Nat.ceil_lt_add_one (div_nonneg hM00.le ?_)
      push_cast
      linarith
    have h2 : M0 / (2 * ((m + 1 : ℕ) : ℝ) - 2) ≤ c0 / (2 * η) * s := by
      have e : 2 * ((m + 1 : ℕ) : ℝ) - 2 = 2 * m := by
        push_cast
        ring
      rw [e, div_le_iff₀ (by linarith)]
      have h3 : c0 / (2 * η) * s * (2 * (η * N)) ≤ c0 / (2 * η) * s * (2 * m) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      have e2 : c0 / (2 * η) * s * (2 * (η * N)) = M0 := by
        rw [hM0]
        have : η ≠ 0 := ht0.ne'
        field_simp
      linarith
    have e3 : c1 * s = c0 / (2 * η) * s + s := by
      rw [hc1]
      ring
    linarith
  have hksmall : (k : ℝ) ≤ c3 * s := by
    have h1 : c0 ^ 2 + 2 ≤ (c0 ^ 2 + 2) * s := le_mul_of_one_le_right (by positivity) hs1
    have e : c3 * s = c0 / 2 * s + (c0 ^ 2 + 2) * s := by
      rw [hc3]
      ring
    linarith
  have hgN : (gmax : ℝ) ≤ η ^ 2 * N / 16 := by
    have h1 := mul_le_mul_of_nonneg_right r1' hs0.le
    have e : η ^ 2 * s * s = η ^ 2 * N := by
      rw [mul_assoc, hss2]
    have e2 : 16 * c1 * s = 16 * (c1 * s) := by ring
    linarith
  have hkN : (k : ℝ) ≤ η ^ 2 * N / 16 := by
    have h1 := mul_le_mul_of_nonneg_right r2' hs0.le
    have e : η ^ 2 * s * s = η ^ 2 * N := by
      rw [mul_assoc, hss2]
    have e2 : 16 * c3 * s = 16 * (c3 * s) := by ring
    linarith
  have hηsq : η ^ 2 ≤ 1 / 4 := by
    have : η ^ 2 ≤ (1 / 2) ^ 2 := pow_le_pow_left₀ ht0.le hη1 2
    linarith
  have hsmallN : η ^ 2 * N / 16 ≤ N / 64 := by
    have := mul_le_mul_of_nonneg_right hηsq hNr.le
    linarith
  have hmN : (m : ℝ) ≤ N / 2 + 1 := by
    have := mul_le_mul_of_nonneg_right hη1 hNr.le
    linarith
  have hmkN : m + k ≤ N := by
    have h1 : (m : ℝ) + k ≤ N := by
      have h2 : (20 : ℝ) ≤ η * N := hηN
      have h3 : η * N ≤ 1 / 2 * N := mul_le_mul_of_nonneg_right hη1 hNr.le
      linarith
    exact_mod_cast h1
  have hkN' : k ≤ N := by omega
  set b := N - k with hb
  have hbr : (b : ℝ) = (N : ℝ) - k := by rw [hb, Nat.cast_sub hkN']
  -- long blocks above level `m`
  have hmJ : J0 + J1 ≤ m := by
    have : ((J0 + J1 : ℕ) : ℝ) ≤ m := by
      push_cast
      linarith
    exact_mod_cast this
  have hTbig : ∀ j, m < j → 2 ≤ r * (T p j : ℝ) ∧ 1 ≤ 2 * t * (T p j : ℝ) := by
    intro j hj
    have h1 := hJ1 j (by omega)
    have h2 : (p : ℝ) ^ j ≤ (T p j : ℝ) := by
      have : p ^ j ≤ T p j := Nat.pow_le_pow_right hp0 (by omega)
      exact_mod_cast this
    have h3 := le_trans h1.1 h2
    have h4 := le_trans h1.2 h2
    rw [div_le_iff₀ hr0] at h3
    rw [div_le_iff₀ (mul_pos two_pos ht0)] at h4
    constructor <;> linarith
  -- `log_p q ≤ M0`
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hM32 : logb p q ≤ M0 := by
    have e1 : (N : ℝ) ^ (3 / 2 : ℝ) = s * N := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add hNr, rpow_one, hsdef,
        Real.sqrt_eq_rpow]
    rwa [e1] at hq
  have hqpow : ∀ n : ℕ, M0 ≤ (n : ℝ) → q ≤ p ^ n := by
    intro n hn
    have h1 : (q : ℝ) ≤ (p : ℝ) ^ n := by
      rw [← rpow_logb hpr hp1.ne' hq0, ← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le hp1.le (le_trans hM32 hn)
    exact_mod_cast h1
  -- the runs
  set Δ := M0 * (1 + (m : ℝ)⁻¹) + 2 * N + (gmax : ℝ) ^ 2 with hΔd
  set Bb : ℝ := (b : ℝ) + 1 - gmax with hBb
  have hm0 : (0 : ℝ) < m := by linarith
  have hΔ0 : 0 < Δ := by
    have h1 : 0 < M0 * (1 + (m : ℝ)⁻¹) := mul_pos hM00 (by positivity)
    have h2 : (0 : ℝ) ≤ (gmax : ℝ) ^ 2 := sq_nonneg _
    linarith
  have hBbN : (N : ℝ) * (1 - η ^ 2 / 8) ≤ Bb := by
    have e : (N : ℝ) * (1 - η ^ 2 / 8) = N - η ^ 2 * N / 16 - η ^ 2 * N / 16 := by ring
    rw [hBb, hbr]
    linarith
  have hBb0 : 0 ≤ Bb := by
    refine le_trans (mul_nonneg hNr.le ?_) hBbN
    linarith
  have hg_anti : ∀ j, m + 1 ≤ j → g j ≤ gmax := by
    intro j hj
    rw [hgmax, hg]
    refine Nat.ceil_mono (div_le_div_of_nonneg_left hM00.le ?_ ?_)
    · push_cast
      linarith
    · have : ((m + 1 : ℕ) : ℝ) ≤ j := by exact_mod_cast hj
      linarith
  have hg_pos : ∀ j, m + 1 ≤ j → 1 ≤ g j := by
    intro j hj
    have h1 : (3 : ℝ) ≤ j := by
      have : 3 ≤ j := by omega
      exact_mod_cast this
    exact Nat.one_le_iff_ne_zero.mpr (Nat.ceil_pos.mpr (div_pos hM00 (by linarith))).ne'
  have hg_size : ∀ j, m + 1 ≤ j → M0 ≤ (g j : ℝ) * (2 * j - 2) := by
    intro j hj
    have h1 : (3 : ℝ) ≤ j := by
      have : 3 ≤ j := by omega
      exact_mod_cast this
    have h2 : M0 / (2 * j - 2) ≤ (g j : ℝ) := Nat.le_ceil _
    rwa [div_le_iff₀ (by linarith)] at h2
  have hg_Δ : ∀ j, m + 1 ≤ j → j ≤ b → (g j : ℝ) * (2 * j + g j) ≤ Δ := by
    intro j hj hjb
    have h1 : (m : ℝ) + 1 ≤ j := by exact_mod_cast hj
    have h2 : (j : ℝ) ≤ N := by
      have : j ≤ N := by omega
      exact_mod_cast this
    have h3 : (g j : ℝ) < M0 / (2 * j - 2) + 1 :=
      Nat.ceil_lt_add_one (div_nonneg hM00.le (by linarith))
    have h4 : (g j : ℝ) ≤ gmax := by exact_mod_cast hg_anti j hj
    have h5 : (g j : ℝ) * (2 * j) ≤ M0 * (1 + (m : ℝ)⁻¹) + 2 * N := by
      have h6 := mul_le_mul_of_nonneg_right h3.le (show (0 : ℝ) ≤ 2 * j by positivity)
      have h7 : (M0 / (2 * j - 2) + 1) * (2 * j) = M0 * (j / (j - 1)) + 2 * j := by
        have a1 : (j : ℝ) - 1 ≠ 0 := by
          have : (0 : ℝ) < (j : ℝ) - 1 := by linarith
          exact this.ne'
        have a2 : (2 : ℝ) * j - 2 ≠ 0 := by
          have : (0 : ℝ) < 2 * (j : ℝ) - 2 := by linarith
          exact this.ne'
        field_simp
      have h8 : (j : ℝ) / (j - 1) ≤ 1 + (m : ℝ)⁻¹ := by
        rw [div_le_iff₀ (by linarith)]
        have h9 : 1 ≤ (m : ℝ)⁻¹ * ((j : ℝ) - 1) := by
          rw [inv_mul_eq_div, one_le_div hm0]
          linarith
        have e : (1 + (m : ℝ)⁻¹) * ((j : ℝ) - 1) = (j : ℝ) - 1 + (m : ℝ)⁻¹ * ((j : ℝ) - 1) := by
          ring
        linarith
      have h10 := mul_le_mul_of_nonneg_left h8 hM00.le
      linarith
    have h11 : (g j : ℝ) * (g j) ≤ (gmax : ℝ) ^ 2 := by
      rw [sq]
      exact mul_le_mul h4 h4 (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    have e : (g j : ℝ) * (2 * j + g j) = (g j : ℝ) * (2 * j) + (g j : ℝ) * (g j) := by ring
    rw [hΔd]
    linarith
  set n := ⌊(Bb ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2) / Δ⌋₊ with hn
  -- the size of `n`
  have hnum : (N : ℝ) ^ 2 * (1 - 3 / 2 * η ^ 2) ≤ Bb ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2 := by
    have h1 : (N : ℝ) ^ 2 * (1 - η ^ 2 / 4) ≤ Bb ^ 2 := by
      have h2 := pow_le_pow_left₀ (mul_nonneg hNr.le (by linarith)) hBbN 2
      have h3 : (N : ℝ) ^ 2 * (1 - η ^ 2 / 4) ≤ ((N : ℝ) * (1 - η ^ 2 / 8)) ^ 2 := by
        have e : ((N : ℝ) * (1 - η ^ 2 / 8)) ^ 2
            = (N : ℝ) ^ 2 * (1 - η ^ 2 / 4) + (N : ℝ) ^ 2 * (η ^ 2 / 8) ^ 2 := by ring
        have : 0 ≤ (N : ℝ) ^ 2 * (η ^ 2 / 8) ^ 2 := by positivity
        linarith
      linarith
    have h4 : ((m + 1 : ℕ) : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 * (η ^ 2 + η ^ 2 / 4) := by
      have h5 : ((m + 1 : ℕ) : ℝ) ≤ η * N + 2 := by
        push_cast
        linarith
      have h6 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) (m + 1)) h5 2
      have h7 : (η * N + 2) ^ 2 ≤ (N : ℝ) ^ 2 * (η ^ 2 + η ^ 2 / 4) := by
        have h8 : 4 * (η * N) + 4 ≤ (η * N) ^ 2 / 4 := by
          have h9 := mul_le_mul_of_nonneg_right hηN (show (0 : ℝ) ≤ η * N by positivity)
          have e : (η * N) ^ 2 / 4 = (η * N) * (η * N) / 4 := by ring
          linarith
        have e1 : (η * N + 2) ^ 2 = (η * N) ^ 2 + (4 * (η * N) + 4) := by ring
        have e2 : (N : ℝ) ^ 2 * (η ^ 2 + η ^ 2 / 4) = (η * N) ^ 2 + (η * N) ^ 2 / 4 := by ring
        linarith
      linarith
    have e : (N : ℝ) ^ 2 * (1 - 3 / 2 * η ^ 2)
        = (N : ℝ) ^ 2 * (1 - η ^ 2 / 4) - (N : ℝ) ^ 2 * (η ^ 2 + η ^ 2 / 4) := by ring
    linarith
  have hΔup : Δ ≤ M0 * (1 + η ^ 2 / 2) := by
    have h1 : M0 * (m : ℝ)⁻¹ ≤ M0 * (η ^ 2 / 6) := by
      refine mul_le_mul_of_nonneg_left ?_ hM00.le
      rw [inv_le_iff_one_le_mul₀ hm0]
      have h2 : η ^ 2 / 6 * (η * N) ≤ η ^ 2 / 6 * m :=
        mul_le_mul_of_nonneg_left hmlow (by positivity)
      have e : η ^ 2 / 6 * (η * N) = η ^ 3 * N / 6 := by ring
      linarith
    have h3 : 2 * (N : ℝ) ≤ M0 * (η ^ 2 / 6) := by
      have h4 := mul_le_mul_of_nonneg_right r4' hNr.le
      have e : c0 * η ^ 2 * s * N = M0 * η ^ 2 := by
        rw [hM0]
        ring
      linarith
    have h5 : (gmax : ℝ) ^ 2 ≤ M0 * (η ^ 2 / 6) := by
      have h6 := pow_le_pow_left₀ (Nat.cast_nonneg (α := ℝ) gmax) hgm_up 2
      have h7 := mul_le_mul_of_nonneg_right r5' (sq_nonneg s)
      have e1 : (c1 * s) ^ 2 = c1 ^ 2 * s ^ 2 := by ring
      have e2 : c0 * η ^ 2 * s * s ^ 2 = M0 * η ^ 2 := by
        rw [hM0, ← hss]
        ring
      have e3 : 6 * c1 ^ 2 * s ^ 2 = 6 * (c1 ^ 2 * s ^ 2) := by ring
      linarith
    have e : M0 * (1 + (m : ℝ)⁻¹) = M0 + M0 * (m : ℝ)⁻¹ := by ring
    have e2 : M0 * (1 + η ^ 2 / 2) = M0 + 3 * (M0 * (η ^ 2 / 6)) := by ring
    rw [hΔd]
    linarith
  have hratio : (1 - 2 * η ^ 2) * s / c0 ≤ (Bb ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2) / Δ := by
    rw [div_le_div_iff₀ hc0 hΔ0]
    have h1 : (1 - 2 * η ^ 2) * s * Δ ≤ (1 - 2 * η ^ 2) * s * (M0 * (1 + η ^ 2 / 2)) :=
      mul_le_mul_of_nonneg_left hΔup (mul_nonneg hη20 hs0.le)
    have h2 : (1 - 2 * η ^ 2) * (1 + η ^ 2 / 2) ≤ 1 - 3 / 2 * η ^ 2 := by
      have e : (1 - 2 * η ^ 2) * (1 + η ^ 2 / 2) = 1 - 3 / 2 * η ^ 2 - (η ^ 2) ^ 2 := by ring
      have := sq_nonneg (η ^ 2)
      linarith
    have h3 : (1 - 2 * η ^ 2) * s * (M0 * (1 + η ^ 2 / 2))
        = ((1 - 2 * η ^ 2) * (1 + η ^ 2 / 2)) * (c0 * (N : ℝ) ^ 2) := by
      have e : s * M0 = c0 * (N : ℝ) ^ 2 := by
        rw [hM0]
        have : s * (c0 * (s * N)) = c0 * ((s * s) * N) := by ring
        rw [this, hss2]
        ring
      have : (1 - 2 * η ^ 2) * s * (M0 * (1 + η ^ 2 / 2))
          = ((1 - 2 * η ^ 2) * (1 + η ^ 2 / 2)) * (s * M0) := by ring
      rw [this, e]
    have h4 := mul_le_mul_of_nonneg_right h2 (show (0 : ℝ) ≤ c0 * (N : ℝ) ^ 2 by positivity)
    have h5 := mul_le_mul_of_nonneg_left hnum hc0.le
    have e : (1 - 3 / 2 * η ^ 2) * (c0 * (N : ℝ) ^ 2)
        = c0 * ((N : ℝ) ^ 2 * (1 - 3 / 2 * η ^ 2)) := by ring
    have e2 : (Bb ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2) * c0 = c0 * (Bb ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2) := by
      ring
    linarith
  have hnlow : (1 - 2 * η ^ 2) * s / c0 - 1 ≤ (n : ℝ) := by
    have h1 := Nat.lt_floor_add_one ((Bb ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2) / Δ)
    rw [← hn] at h1
    linarith
  have hnsq : ((m + 1 : ℕ) : ℝ) ^ 2 + n * Δ ≤ Bb ^ 2 := by
    have h0 : 0 ≤ (Bb ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2) / Δ := by
      refine div_nonneg ?_ hΔ0.le
      refine le_trans (mul_nonneg (sq_nonneg _) ?_) hnum
      linarith
    have h1 : (n : ℝ) ≤ (Bb ^ 2 - ((m + 1 : ℕ) : ℝ) ^ 2) / Δ := Nat.floor_le h0
    rw [le_div_iff₀ hΔ0] at h1
    linarith
  -- the product below the top blocks
  have hprod : ∀ h ∈ Ioo 0 q,
      ‖∏ j ∈ Ioc m (N - k), fac θ r p q h j‖ ≤ ρ ^ n := by
    intro h hh
    rw [mem_Ioo] at hh
    have hqh : ¬q ∣ h := fun hd => by
      have := Nat.le_of_dvd hh.1 hd
      omega
    have hI : Ioc m (N - k) = Ico (m + 1) (b + 1) := by
      ext j
      rw [mem_Ioc, mem_Ico]
      omega
    rw [norm_prod, hI]
    set f : ℕ → ℝ := fun j => if m < j then ‖fac θ r p q h j‖ else 1 with hf
    have hfI : ∀ j ∈ Ico (m + 1) (b + 1), ‖fac θ r p q h j‖ = f j := by
      intro j hj
      rw [mem_Ico] at hj
      simp only [hf, ite_eq_left (show m < j by omega)]
    rw [prod_congr rfl hfI]
    refine prod_runs f ρ g (m + 1) b gmax Δ Bb (fun j => ?_) (fun j => ?_) hρ0.le hBb0 hΔ0
      (le_of_eq (by rw [hBb]; ring)) hg_anti hg_pos hg_Δ (fun j hj hfit => ?_) n (m + 1) le_rfl
      hnsq
    · simp only [hf]
      split_ifs
      exacts [norm_nonneg _, zero_le_one]
    · simp only [hf]
      split_ifs
      exacts [norm_mean_le_one _ _, le_rfl]
    · have hgj := hg_pos j hj
      have hsize : q ≤ 2 * p ^ (g j * (2 * j + g j - 2)) := by
        have h1 : q ≤ p ^ (g j * (2 * j + g j - 2)) := by
          refine hqpow _ (le_trans (hg_size j hj) ?_)
          have h2 : g j * (2 * j - 2) ≤ g j * (2 * j + g j - 2) :=
            Nat.mul_le_mul_left _ (by omega)
          have h3 : ((g j * (2 * j - 2) : ℕ) : ℝ) = (g j : ℝ) * (2 * j - 2) := by
            rw [Nat.cast_mul, Nat.cast_sub (by omega)]
            push_cast
            ring
          rw [← h3]
          exact_mod_cast h2
        omega
      obtain ⟨l, hl, hnd⟩ := exists_resonance_free p q h j (g j) hp0
        (Nat.pos_of_ne_zero (NeZero.ne q)) hcop hqh (by omega) hgj hsize
      refine ⟨l, hl, ?_⟩
      have hml : m < l := by
        rw [mem_Ico] at hl
        omega
      simp only [hf, ite_eq_left hml]
      exact hJ0 l (by omega) _ hnd
  -- assemble
  have hT : ∀ j ∈ Ioc m N, 1 < r * (T p j : ℝ) := fun j hj => by
    have := (hTbig j (mem_Ioc.mp hj).1).1
    linarith
  have hmain := allBlocks_prod θ r p q m k N hp0 hr hcop hmkN
    (hne m) hT (ρ ^ n) (pow_nonneg hρ0.le _) hprod
  -- the top blocks
  have hcard : (Ioc (N - k) N).card = k := by
    rw [Nat.card_Ioc]
    omega
  set Pr := ∏ j ∈ Ioc (N - k) N, (T p j : ℝ) with hPr
  have hP0 : 0 < Pr := prod_pos (fun j _ => by exact_mod_cast T_pos hp0)
  have htop : ∀ j ∈ Ioc (N - k) N, m < j := fun j hj => by
    rw [mem_Ioc] at hj
    omega
  have hL : (2 * r1) ^ k * Pr
      ≤ ∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ) := by
    have h1 : ∀ j ∈ Ioc (N - k) N, 2 * r1 * (T p j : ℝ)
        ≤ ((J θ r p j).card : ℝ) := by
      intro j hj
      have h2 := hTbig j (htop j hj)
      have h3 := (card_Win_bounds (θ := θ j) (s := 0) (T_pos hp0 (j := j)) hr
        (by linarith [h2.1])).1
      have e : 2 * r1 * (T p j : ℝ) = 2 * r * (T p j : ℝ) - 2 * t * (T p j : ℝ) := by
        rw [hr1]
        ring
      refine le_trans ?_ h3
      linarith [h2.2]
    have h4 := prod_le_prod₀ (s := Ioc (N - k) N) (f := fun j => 2 * r1 * (T p j : ℝ))
      (fun j _ => mul_nonneg (by positivity) (Nat.cast_nonneg _)) h1
    rwa [prod_mul_distrib, prod_const, hcard] at h4
  have hqP : (q : ℝ) ≤ Pr := by
    set d := N - k with hd
    have hNd : N = d + k := by omega
    have h1 := prod_T p d k
    rw [← hNd] at h1
    have h2 : ∏ j ∈ Ioc d N, T p j = p ^ (k * (2 * d + k)) := by
      have h3 : p ^ (N ^ 2) = p ^ (k * (2 * d + k)) * p ^ (d ^ 2) := by
        rw [← pow_add]
        congr 1
        rw [hNd]
        ring
      exact Nat.eq_of_mul_eq_mul_right (pow_pos hp0 _) (by rw [h1, h3])
    have h4 : q ≤ p ^ (k * (2 * d + k)) := by
      refine hqpow _ ?_
      have hkr : ((k * (2 * d + k) : ℕ) : ℝ) = 2 * (N : ℝ) * k - (k : ℝ) ^ 2 := by
        have : (N : ℝ) = (d : ℝ) + k := by exact_mod_cast hNd
        rw [this]
        push_cast
        ring
      rw [hkr]
      have h5 : (k : ℝ) ^ 2 ≤ 2 * (c0 ^ 2 + 1) * N := by
        have h6 : (k : ℝ) ≤ c0 / 2 * s + (c0 ^ 2 + 2) := by linarith
        have h7 := pow_le_pow_left₀ (Nat.cast_nonneg k) h6 2
        have e1 : (c0 / 2 * s + (c0 ^ 2 + 2)) ^ 2
            = c0 ^ 2 / 4 * s ^ 2 + (c0 ^ 2 + 2) * (c0 * s + (c0 ^ 2 + 2)) := by ring
        have h8 : (c0 ^ 2 + 2) * (c0 * s + (c0 ^ 2 + 2)) ≤ s ^ 2 := by
          have h9 : (c0 ^ 2 + 2) * (c0 * s + (c0 ^ 2 + 2))
              ≤ (c0 ^ 2 + 2) * ((c0 + c0 ^ 2 + 2) * s) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have := le_mul_of_one_le_right (show 0 ≤ c0 ^ 2 + 2 by positivity) hs1
            have e : (c0 + c0 ^ 2 + 2) * s = c0 * s + (c0 ^ 2 + 2) * s := by ring
            linarith
          have h10 := mul_le_mul_of_nonneg_right q7 hs0.le
          have e2 : (c0 ^ 2 + 2) * ((c0 + c0 ^ 2 + 2) * s)
              = (c0 ^ 2 + 2) * (c0 + c0 ^ 2 + 2) * s := by ring
          have e3 : s * s = s ^ 2 := by ring
          linarith
        rw [e1] at h7
        rw [← hss]
        have h11 : c0 ^ 2 / 4 * s ^ 2 + s ^ 2 ≤ 2 * (c0 ^ 2 + 1) * s ^ 2 := by
          have h12 : (c0 ^ 2 / 4 + 1) * s ^ 2 ≤ (2 * (c0 ^ 2 + 1)) * s ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have := sq_nonneg c0
            linarith
          have e4 : (c0 ^ 2 / 4 + 1) * s ^ 2 = c0 ^ 2 / 4 * s ^ 2 + s ^ 2 := by ring
          linarith
        linarith
      have h13 : 2 * (N : ℝ) * (c0 / 2 * s + c0 ^ 2 + 1) ≤ 2 * (N : ℝ) * k :=
        mul_le_mul_of_nonneg_left hklow (by positivity)
      have e5 : 2 * (N : ℝ) * (c0 / 2 * s + c0 ^ 2 + 1)
          = M0 + 2 * (c0 ^ 2 + 1) * N := by
        rw [hM0]
        ring
      linarith
    have h14 : Pr = ((∏ j ∈ Ioc d N, T p j : ℕ) : ℝ) := by
      rw [hPr]
      push_cast
      rfl
    rw [h14, h2]
    exact_mod_cast h4
  have hrk : 0 < (2 * r1) ^ k := pow_pos (by positivity) _
  have hV : (Pr + q) / (∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ))
      ≤ ((2 * r1) ^ k)⁻¹ * 2 := by
    have h2 : (Pr + q) / (∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ))
        ≤ (2 * Pr) / ((2 * r1) ^ k * Pr) := by
      refine div_le_div₀ (by positivity) ?_ (mul_pos hrk hP0) hL
      linarith
    refine le_trans h2 (le_of_eq ?_)
    rw [mul_div_mul_right _ _ hP0.ne', div_eq_inv_mul]
  -- the two terms
  have hbeta : beta r p m N ≤ 16 / (3 * r) * exp (-c * s) := by
    have h1 := beta_le_geom r p m N hp hr0 (by omega) (hTbig (m + 1) (by omega)).1
    set w : ℝ := (p : ℝ)⁻¹ with hw
    have hw0 : 0 < w := inv_pos.mpr hpr
    have hwhalf : w ≤ 1 / 2 := by
      rw [hw, one_div]
      exact inv_anti₀ two_pos (by exact_mod_cast hp)
    have hw2 : w ^ 2 ≤ 1 / 4 := by
      have := pow_le_pow_left₀ hw0.le hwhalf 2
      linarith
    have h2 : 4 * w ^ (2 * m + 1) / (r * (1 - w ^ 2)) ≤ 16 / (3 * r) * w ^ (2 * m + 1) := by
      have h3 : 4 * w ^ (2 * m + 1) / (r * (1 - w ^ 2))
          ≤ 4 * w ^ (2 * m + 1) / (r * (3 / 4)) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_left (by linarith) hr0.le
      refine le_trans h3 (le_of_eq ?_)
      field_simp
      ring
    have h4 : w ^ (2 * m + 1) ≤ exp (-c * s) := by
      have h5 : w ^ (2 * m + 1) = exp (-log p * ((2 * m + 1 : ℕ) : ℝ)) := by
        rw [show -log p * ((2 * m + 1 : ℕ) : ℝ) = ((2 * m + 1 : ℕ) : ℝ) * (-log p) by ring,
          exp_nat_mul, exp_neg, exp_log hpr]
      rw [h5]
      refine exp_le_exp.mpr ?_
      have h6 : c * s ≤ log p * ((2 * m + 1 : ℕ) : ℝ) := by
        have h7 : c * s ≤ 2 * η * log p * N :=
          mul_le_mul hcc2 hsN hs0.le (by positivity)
        have h8 : 2 * (η * N) ≤ ((2 * m + 1 : ℕ) : ℝ) := by
          push_cast
          linarith
        have h9 := mul_le_mul_of_nonneg_left h8 hlogp.le
        have e : 2 * η * log p * N = log p * (2 * (η * N)) := by ring
        linarith
      have e1 : -log p * ((2 * m + 1 : ℕ) : ℝ) = -(log p * ((2 * m + 1 : ℕ) : ℝ)) := by ring
      have e2 : -c * s = -(c * s) := by ring
      linarith
    exact le_trans h1 (le_trans h2 (mul_le_mul_of_nonneg_left h4
      (div_nonneg (by norm_num) (by positivity))))
  have htail : ρ ^ n * √(((2 * r1) ^ k)⁻¹ * 2)
      ≤ exp (a + b1 * (c0 ^ 2 + 2) / 2) * √2 * exp (-c * s) := by
    have h2 : ρ ^ n = exp (-a * n) := by
      rw [ha, neg_neg, mul_comm, exp_nat_mul, exp_log hρ0]
    have h3 : √(((2 * r1) ^ k)⁻¹ * 2) = exp (b1 * k / 2) * √2 := by
      have h4 : ((2 * r1) ^ k)⁻¹ = exp (b1 * k / 2) ^ 2 := by
        rw [← exp_nat_mul]
        have : ((2 : ℕ) : ℝ) * (b1 * k / 2) = (k : ℝ) * b1 := by
          push_cast
          ring
        rw [this, exp_nat_mul, hb1, exp_neg, exp_log (by positivity), inv_pow]
      rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (exp_pos _).le]
    have h5 : exp (-a * n) * exp (b1 * k / 2)
        ≤ exp (a + b1 * (c0 ^ 2 + 2) / 2) * exp (-c * s) := by
      rw [← exp_add, ← exp_add]
      refine exp_le_exp.mpr ?_
      have h6 := mul_le_mul_of_nonneg_left hnlow ha0.le
      have h7 : b1 * k ≤ b1 * (c0 / 2 * s + c0 ^ 2 + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hb10.le
      have h8 : c * s ≤ c2 * s := mul_le_mul_of_nonneg_right hcc1 hs0.le
      have e1 : c2 * s = a * ((1 - 2 * η ^ 2) * s / c0) - b1 * (c0 / 2 * s) / 2 := by
        rw [hc2]
        field_simp
        ring
      have e2 : a * ((1 - 2 * η ^ 2) * s / c0 - 1) = a * ((1 - 2 * η ^ 2) * s / c0) - a := by ring
      have e3 : b1 * (c0 / 2 * s + c0 ^ 2 + 2) = b1 * (c0 / 2 * s) + b1 * (c0 ^ 2 + 2) := by ring
      have e4 : -a * (n : ℝ) = -(a * n) := by ring
      have e5 : -c * s = -(c * s) := by ring
      linarith
    rw [h2, h3]
    calc exp (-a * n) * (exp (b1 * k / 2) * √2)
        = (exp (-a * n) * exp (b1 * k / 2)) * √2 := by ring
      _ ≤ (exp (a + b1 * (c0 ^ 2 + 2) / 2) * exp (-c * s)) * √2 :=
          mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)
      _ = _ := by ring
  refine le_trans hmain ?_
  have h8 : ρ ^ n * √((Pr + q) / (∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ)))
      ≤ ρ ^ n * √(((2 * r1) ^ k)⁻¹ * 2) :=
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hV) (pow_nonneg hρ0.le _)
  refine le_trans (add_le_add hbeta (le_trans h8 htail)) (le_of_eq ?_)
  rw [hC3]
  ring

/-- **The sharper constant** for targets `0`. -/
theorem sigma_decay (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (c0 : ℝ)
    (hc0 : 0 < c0) (hcond : c0 ^ 2 < 4 * log (1 / sigma r) / log (1 / (2 * r))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (N q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ c0 * (N : ℝ) ^ (3 / 2 : ℝ) →
        E (ball (fun _ => 0) r p N) q ≤ C * exp (-c * √N) :=
  decay_of_factor (fun _ => 0) r p hp hr0 hr (sigma r) (sigma_pos r hr0 hr)
    (sigma_lt_one r hr0 hr) (fun ρ h => block_sigma r p hp hr0 hr ρ h)
    (fun n => ⟨0, zero_mem_ball r p (by omega) hr0 n⟩) c0 hc0 hcond

/-- arbitrary targets with `1 < 2 r p`: the same runs and penalty with the factor of one run -/
theorem targets_decay (θ : ℕ → ℝ) (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr : r < 1 / 2)
    (hrp : 1 < 2 * r * p) (c0 : ℝ) (hc0 : 0 < c0)
    (hcond : c0 ^ 2 < 4 * log (1 / ((1 + cos (π * r / 8)) / 2)) / log (1 / (2 * r))) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (N q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ c0 * (N : ℝ) ^ (3 / 2 : ℝ) →
        E (ball θ r p N) q ≤ C * exp (-c * √N) := by
  have hp0 : 0 < p := by omega
  have B := block_targets θ r p hp hr hrp
  have hr0 : 0 < r := B.pos
  have hpr : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  refine decay_of_factor θ r p hp hr0 hr _ B.rho_pos B.rho_lt (fun ρ h => ?_)
    B.nonempty c0 hc0 hcond
  have h1 : Tendsto (fun j : ℕ => (p : ℝ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hpr
  filter_upwards [h1.eventually_ge_atTop (2 / r), eventually_ge_atTop 1] with j hj hj1 x hx
  have h2 : (p : ℝ) ^ j ≤ (T p j : ℝ) := by
    have : p ^ j ≤ T p j := Nat.pow_le_pow_right hp0 (by omega)
    exact_mod_cast this
  have h3 := le_trans hj h2
  rw [div_le_iff₀ hr0] at h3
  exact le_trans (B.factor j (by linarith) x hx) h.le

end ThreePrimesSigmaM64
