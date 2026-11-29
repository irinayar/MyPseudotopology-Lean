import LeanCheck.ThreePrimesShiftsM23

/-!
# The finite support theorem (diagonal density for three bases, Theorem 6.9)

`support_theorem`: for a buffered `X` there are at least `X^2 / (K V0)` pairs of shifts, where
`V0` is the value at `0` of the normalized convolution of all the kernels, and `K` does not
depend on `X`.  In the text `V0 = exp L_X`.
-/

namespace ThreePrimesSupportM24

open Finset Complex ThreePrimesKernelsM22 ThreePrimesShiftsM23

variable {R s : ℝ}

/-! ### A Fejér estimate on a cyclic group -/

section Fejer

variable {N : ℕ} [NeZero N]

lemma norm_geom_le (y : ZMod N) (ℓ : ℕ) :
    ‖∑ a ∈ range ℓ, ee ((a : ZMod N) * y)‖ ≤ ℓ := by
  refine le_trans (norm_sum_le _ _) (le_of_eq ?_)
  simp [ee_norm]

lemma ee_sub_one_ge (y : ZMod N) : 4 * dist0 y ≤ ‖ee y - 1‖ := by
  set v := y.valMinAbs with hv
  have hN : (0:ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have e : ee y = Complex.exp (I * ((2 * Real.pi * v / N : ℝ) : ℂ)) := by
    conv_lhs => rw [← ZMod.coe_valMinAbs y]
    rw [← hv, ee_int]
    congr 1
    push_cast
    ring
  rw [e, norm_exp_I_mul_ofReal_sub_one]
  have e2 : 2 * Real.pi * v / N / 2 = Real.pi * (v / N) := by ring
  rw [e2, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (show (0:ℝ) < 2 by norm_num)]
  have hd : dist0 y = |(v:ℝ) / N| := by
    unfold dist0
    rw [← hv, abs_div, abs_of_pos hN, Nat.cast_natAbs, Int.cast_abs]
  have hhalf : |(v:ℝ) / N| ≤ 1 / 2 := by
    have h := ZMod.valMinAbs_mem_Ioc y
    rw [← hv, Set.mem_Ioc] at h
    have h1 : -(N:ℝ) < (v:ℝ) * 2 := by exact_mod_cast h.1
    have h2 : (v:ℝ) * 2 ≤ N := by exact_mod_cast h.2
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    have : |(v:ℝ)| ≤ N / 2 := by
      rw [abs_le]; constructor <;> linarith
    linarith
  set t : ℝ := |(v:ℝ) / N| with ht
  have ht0 : 0 ≤ t := abs_nonneg _
  have hsin : 2 * t ≤ |Real.sin (Real.pi * (v / N))| := by
    have h1 : Real.sin (Real.pi * t) ≤ |Real.sin (Real.pi * (v / N))| := by
      rcases abs_cases ((v:ℝ) / N) with ⟨h, _⟩ | ⟨h, _⟩
      · rw [ht, h]; exact le_abs_self _
      · rw [ht, h, mul_neg, Real.sin_neg]; exact neg_le_abs _
    have h2 := Real.mul_le_sin (x := Real.pi * t) (mul_nonneg Real.pi_pos.le ht0)
      (by
        have := mul_le_mul_of_nonneg_left hhalf Real.pi_pos.le
        linarith)
    have e3 : 2 / Real.pi * (Real.pi * t) = 2 * t := by
      have := Real.pi_ne_zero
      field_simp
    linarith
  rw [hd]
  linarith

lemma norm_geom_le_inv (y : ZMod N) (ℓ : ℕ) (hy : 0 < dist0 y) :
    ‖∑ a ∈ range ℓ, ee ((a : ZMod N) * y)‖ ≤ 1 / (2 * dist0 y) := by
  have hpow : ∀ a : ℕ, ee ((a : ZMod N) * y) = ee y ^ a := by
    intro a
    unfold ee
    rw [← nsmul_eq_mul, AddChar.map_nsmul_eq_pow]
  rw [Finset.sum_congr rfl fun a _ => hpow a]
  have h := geom_sum_mul (ee y) ℓ
  have h1 : ‖∑ a ∈ range ℓ, ee y ^ a‖ * ‖ee y - 1‖ ≤ 2 := by
    rw [← norm_mul, h]
    refine le_trans (norm_sub_le _ _) ?_
    rw [norm_pow, ee_norm, one_pow, norm_one]
    norm_num
  have h2 := ee_sub_one_ge y
  have h3 : ‖∑ a ∈ range ℓ, ee y ^ a‖ * (4 * dist0 y) ≤ 2 :=
    le_trans (mul_le_mul_of_nonneg_left h2 (norm_nonneg _)) h1
  rw [le_div_iff₀ (by linarith)]
  linarith

lemma sum_inv_sq_le (n : ℕ) : ∑ j ∈ Finset.Ico 1 (n + 1), (1:ℝ) / j ^ 2 ≤ 2 := by
  have strong : ∀ n : ℕ, 1 ≤ n → ∑ j ∈ Finset.Ico 1 (n + 1), (1:ℝ) / j ^ 2 ≤ 2 - 1 / n := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => norm_num
    | succ n hn ih =>
      rw [Finset.sum_Ico_succ_top (by omega)]
      have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
      have h2 : (1:ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / n - 1 / ((n + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (by positivity) (by positivity),
          div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith
  rcases Nat.eq_zero_or_pos n with h | h
  · subst h; norm_num
  · have h1 := strong n h
    have : (0:ℝ) ≤ 1 / n := by positivity
    linarith

/-- The Fejér estimate: for a measure with non-negative transform, the mass seen by the Fejér
kernel of length `ℓ` is at most `3 ℓ^2` times the mass of the `1/ℓ`-neighbourhood of `0`. -/
lemma fejer {F a : ZMod N → ℝ} (ha : Rep F a) (hF : ∀ h, 0 ≤ F h) (ℓ : ℕ) (hℓ : 2 ≤ ℓ)
    (hdvd : 2 * ℓ ∣ N) :
    ∑ y, a y * ‖∑ x ∈ range ℓ, ee ((x : ZMod N) * y)‖ ^ 2
      ≤ 3 * ℓ ^ 2 * ∑ y ∈ univ.filter (fun y : ZMod N => dist0 y < 1 / ℓ), a y := by
  obtain ⟨M, hM⟩ := hdvd
  have hN : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNr : (0:ℝ) < N := by exact_mod_cast hN
  have hM0 : 0 < M := by
    rcases Nat.eq_zero_or_pos M with h | h
    · rw [h, mul_zero] at hM; omega
    · exact h
  have hℓr : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hMr : (0:ℝ) < M := by exact_mod_cast hM0
  have hNM : (N:ℝ) = 2 * ℓ * M := by exact_mod_cast hM
  have hdiv : N / ℓ = 2 * M := by
    rw [hM, show 2 * ℓ * M = ℓ * (2 * M) by ring]
    exact Nat.mul_div_cancel_left _ (by omega)
  set ν0 := ∑ y ∈ univ.filter (fun y : ZMod N => dist0 y < 1 / ℓ), a y with hν0
  have hν0n : 0 ≤ ν0 := Finset.sum_nonneg fun y _ => ha.1 y
  -- the mass of an arc
  have arc : ∀ c : ZMod N, ∀ A : Finset (ZMod N),
      (∀ y ∈ A, (y - c).valMinAbs.natAbs ≤ M) → ∑ y ∈ A, a y ≤ 2 * ν0 := by
    intro c A hA
    have hm1 : 1 ≤ 2 * M := by omega
    have hmN : 2 * M ≤ N := by
      rw [hM]
      exact Nat.mul_le_mul_right _ (by omega)
    have hPD := tri_isPD (N := N) hm1
    have h1 : ∑ y ∈ A, a y ≤ ∑ y ∈ A, 2 * (a y * tri (2 * M) (y - c)) := by
      refine Finset.sum_le_sum fun y hy => ?_
      have h2 := tri_ge_half (N := N) hm1 (y := y - c) (by have := hA y hy; omega)
      have h3 := mul_le_mul_of_nonneg_left h2 (ha.1 y)
      linarith
    have h4 : ∑ y ∈ A, 2 * (a y * tri (2 * M) (y - c))
        ≤ 2 * ∑ y, a y * tri (2 * M) (y - c) := by
      rw [← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.subset_univ _) (fun y _ _ => mul_nonneg (ha.1 y) (tri_nonneg _ _))) (by norm_num)
    have h5 := hPD.pair_shift_le ha hF c
    have h6 : ∑ y, a y * tri (2 * M) y ≤ ν0 := by
      rw [hν0, Finset.sum_filter]
      refine Finset.sum_le_sum fun y _ => ?_
      by_cases h : tri (2 * M) y = 0
      · rw [h, mul_zero]
        split_ifs
        · exact ha.1 y
        · exact le_rfl
      · have h7 := tri_support h
        have h8 : dist0 y < 1 / ℓ := by
          unfold dist0
          rw [div_lt_div_iff₀ hNr hℓr, one_mul, hNM]
          have h9 : (y.valMinAbs.natAbs : ℝ) < 2 * M := by exact_mod_cast h7
          have h10 := mul_lt_mul_of_pos_right h9 hℓr
          have e : 2 * (M:ℝ) * ℓ = 2 * ℓ * M := by ring
          linarith
        rw [if_pos h8]
        exact mul_le_of_le_one_right (ha.1 y) (tri_le_one hmN _)
    linarith
  -- split by the size of the distance
  set j : ZMod N → ℕ := fun y => ⌊(ℓ:ℝ) * dist0 y⌋₊ with hj
  have hjmaps : ∀ y ∈ (univ : Finset (ZMod N)), j y ∈ range (ℓ + 1) := by
    intro y _
    rw [Finset.mem_range]
    refine Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)
    refine mul_le_of_le_one_right hℓr.le ?_
    unfold dist0
    rw [div_le_one hNr]
    have h := ZMod.natAbs_valMinAbs_le y
    exact_mod_cast le_trans h (Nat.div_le_self _ _)
  set E : ZMod N → ℝ := fun y => ‖∑ x ∈ range ℓ, ee ((x : ZMod N) * y)‖ with hE
  have hsplit := Finset.sum_fiberwise_of_maps_to hjmaps (fun y => a y * E y ^ 2)
  have h0 : ∑ y ∈ univ.filter (fun y => j y = 0), a y * E y ^ 2 ≤ ℓ ^ 2 * ν0 := by
    have h1 : ∑ y ∈ univ.filter (fun y => j y = 0), a y * E y ^ 2
        ≤ ∑ y ∈ univ.filter (fun y => j y = 0), a y * ℓ ^ 2 := by
      refine Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left ?_ (ha.1 y)
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_geom_le y ℓ) 2
    rw [← Finset.sum_mul, mul_comm] at h1
    refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun y hy => ?_) (fun y _ _ => ha.1 y)
    rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    have h2 := Nat.floor_eq_zero.mp hy.2
    rw [lt_div_iff₀ hℓr, mul_comm]
    exact h2
  have hk : ∀ k ∈ Finset.Ico 1 (ℓ + 1),
      ∑ y ∈ univ.filter (fun y => j y = k), a y * E y ^ 2 ≤ ℓ ^ 2 * ν0 * (1 / k ^ 2) := by
    intro k hk
    rw [Finset.mem_Ico] at hk
    have hkr : (1:ℝ) ≤ k := by exact_mod_cast hk.1
    set A := univ.filter (fun y => j y = k) with hA
    have hrange : ∀ y ∈ A, (k:ℝ) ≤ ℓ * dist0 y ∧ (ℓ:ℝ) * dist0 y < k + 1 := by
      intro y hy
      rw [hA, Finset.mem_filter] at hy
      have h0d : 0 ≤ (ℓ:ℝ) * dist0 y := by
        unfold dist0; positivity
      have h1 := Nat.floor_le h0d
      have h2 := Nat.lt_floor_add_one ((ℓ:ℝ) * dist0 y)
      have e : ⌊(ℓ:ℝ) * dist0 y⌋₊ = k := hy.2
      rw [e] at h1 h2
      exact ⟨h1, h2⟩
    have hEk : ∀ y ∈ A, E y ^ 2 ≤ ℓ ^ 2 / (4 * k ^ 2) := by
      intro y hy
      have h1 := (hrange y hy).1
      have hd : 0 < dist0 y := by
        have h2 : (0:ℝ) < ℓ * dist0 y := lt_of_lt_of_le (lt_of_lt_of_le one_pos hkr) h1
        exact (mul_pos_iff_of_pos_left hℓr).mp h2
      have h3 := norm_geom_le_inv y ℓ hd
      have h4 : 1 / (2 * dist0 y) ≤ ℓ / (2 * k) := by
        rw [div_le_div_iff₀ (by linarith) (by linarith)]
        linarith
      have h5 := pow_le_pow_left₀ (norm_nonneg _) (le_trans h3 h4) 2
      have e : (ℓ / (2 * (k:ℝ))) ^ 2 = ℓ ^ 2 / (4 * k ^ 2) := by ring
      rwa [e] at h5
    have hmass : ∑ y ∈ A, a y ≤ 4 * ν0 := by
      set c : ZMod N := (((2 * k + 1) * M : ℕ) : ZMod N) with hc
      have hsub : ∑ y ∈ A, a y ≤ ∑ y ∈ A.filter (fun y => 0 ≤ y.valMinAbs), a y
          + ∑ y ∈ A.filter (fun y => ¬ 0 ≤ y.valMinAbs), a y :=
        (Finset.sum_filter_add_sum_filter_not A (fun y => 0 ≤ y.valMinAbs) a).ge
      have hv : ∀ y ∈ A, 2 * k * M ≤ y.valMinAbs.natAbs
          ∧ y.valMinAbs.natAbs < 2 * (k + 1) * M := by
        intro y hy
        obtain ⟨h1, h2⟩ := hrange y hy
        have e : (ℓ:ℝ) * dist0 y = (y.valMinAbs.natAbs : ℝ) / (2 * M) := by
          unfold dist0
          rw [hNM]; field_simp
        rw [e] at h1 h2
        rw [le_div_iff₀ (by linarith)] at h1
        rw [div_lt_iff₀ (by linarith)] at h2
        constructor
        · have : ((2 * k * M : ℕ) : ℝ) ≤ (y.valMinAbs.natAbs : ℝ) := by
            push_cast
            have e2 : (k:ℝ) * (2 * M) = 2 * k * M := by ring
            linarith
          exact_mod_cast this
        · have : (y.valMinAbs.natAbs : ℝ) < ((2 * (k + 1) * M : ℕ) : ℝ) := by
            push_cast
            have e2 : ((k:ℝ) + 1) * (2 * M) = 2 * (k + 1) * M := by ring
            linarith
          exact_mod_cast this
      have e1 : 2 * (k + 1) * M = 2 * k * M + 2 * M := by ring
      have e2 : (2 * k + 1) * M = 2 * k * M + M := by ring
      have pos : ∑ y ∈ A.filter (fun y => 0 ≤ y.valMinAbs), a y ≤ 2 * ν0 := by
        refine arc c _ (fun y hy => ?_)
        rw [Finset.mem_filter] at hy
        obtain ⟨h1, h2⟩ := hv y hy.1
        have e : y - c = ((y.valMinAbs - (((2 * k + 1) * M : ℕ) : ℤ) : ℤ) : ZMod N) := by
          rw [Int.cast_sub, ZMod.coe_valMinAbs, Int.cast_natCast]
        rw [e]
        refine le_trans (natAbs_valMinAbs_le_int _) ?_
        have h3 := hy.2
        omega
      have neg : ∑ y ∈ A.filter (fun y => ¬ 0 ≤ y.valMinAbs), a y ≤ 2 * ν0 := by
        refine arc (-c) _ (fun y hy => ?_)
        rw [Finset.mem_filter] at hy
        obtain ⟨h1, h2⟩ := hv y hy.1
        have e : y - -c = ((y.valMinAbs + (((2 * k + 1) * M : ℕ) : ℤ) : ℤ) : ZMod N) := by
          rw [Int.cast_add, ZMod.coe_valMinAbs, Int.cast_natCast, sub_neg_eq_add]
        rw [e]
        refine le_trans (natAbs_valMinAbs_le_int _) ?_
        have h3 := hy.2
        omega
      linarith
    have h1 : ∑ y ∈ A, a y * E y ^ 2 ≤ (∑ y ∈ A, a y) * (ℓ ^ 2 / (4 * k ^ 2)) := by
      rw [Finset.sum_mul]
      exact Finset.sum_le_sum fun y hy => mul_le_mul_of_nonneg_left (hEk y hy) (ha.1 y)
    refine le_trans h1 (le_trans (mul_le_mul_of_nonneg_right hmass (by positivity))
      (le_of_eq ?_))
    field_simp
  show ∑ y, a y * E y ^ 2 ≤ 3 * ℓ ^ 2 * ν0
  have hrange : range (ℓ + 1) = insert 0 (Finset.Ico 1 (ℓ + 1)) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
    omega
  have h00 : (0:ℕ) ∉ Finset.Ico 1 (ℓ + 1) := by simp
  rw [← hsplit, hrange, Finset.sum_insert h00]
  have h2 := Finset.sum_le_sum hk
  rw [← Finset.mul_sum] at h2
  have h3 := mul_le_mul_of_nonneg_left (sum_inv_sq_le ℓ)
    (show (0:ℝ) ≤ ℓ ^ 2 * ν0 from mul_nonneg (sq_nonneg _) hν0n)
  have e : 3 * (ℓ:ℝ) ^ 2 * ν0 = ℓ ^ 2 * ν0 + ℓ ^ 2 * ν0 * 2 := by ring
  rw [e]
  exact add_le_add h0 (le_trans h2 h3)

/-- Pairs grouped by their difference. -/
lemma sum_differences (ℓ : ℕ) (f : ℤ → ℝ) :
    ∑ x ∈ range ℓ, ∑ x' ∈ range ℓ, f ((x:ℤ) - x')
      = ∑ h ∈ Finset.Ioo (-(ℓ:ℤ)) ℓ, ((ℓ - h.natAbs : ℕ) : ℝ) * f h := by
  rw [← Finset.sum_product' (range ℓ) (range ℓ) (fun x x' => f ((x:ℤ) - x'))]
  have hmaps : ∀ p ∈ range ℓ ×ˢ range ℓ, ((p.1:ℤ) - p.2) ∈ Finset.Ioo (-(ℓ:ℤ)) ℓ := by
    intro p hp
    rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
    rw [Finset.mem_Ioo]; omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_congr rfl fun h hh => ?_
  rw [Finset.mem_Ioo] at hh
  have hval : ∀ p ∈ (range ℓ ×ˢ range ℓ).filter (fun p => (p.1:ℤ) - p.2 = h),
      f ((p.1:ℤ) - p.2) = f h := fun p hp => by rw [(Finset.mem_filter.mp hp).2]
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  congr 2
  have himg : (range ℓ ×ˢ range ℓ).filter (fun p => (p.1:ℤ) - p.2 = h)
      = (range (ℓ - h.natAbs)).image
          (fun k => if 0 ≤ h then (k + h.natAbs, k) else (k, k + h.natAbs)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      by_cases h0 : 0 ≤ h
      · refine ⟨p.2, by omega, ?_⟩
        rw [if_pos h0]
        exact Prod.ext (by simp only; omega) rfl
      · refine ⟨p.1, by omega, ?_⟩
        rw [if_neg h0]
        exact Prod.ext rfl (by simp only; omega)
    · rintro ⟨k, hk, rfl⟩
      split_ifs with h0
      · simp only; omega
      · simp only; omega
  rw [himg, Finset.card_image_of_injective, Finset.card_range]
  intro k k' hkk
  simp only at hkk
  split_ifs at hkk
  · exact (Prod.ext_iff.mp hkk).2
  · exact (Prod.ext_iff.mp hkk).1

end Fejer

/-! ### Autocorrelations are transforms of measures -/

lemma autocorr_sum (q : ℕ) [NeZero q] (f : ZMod q → ℝ) (h : ZMod q) :
    ∑ r : ZMod q, ((‖∑ x : ZMod q, (f x : ℂ) * ee (r * x)‖ ^ 2 : ℝ) : ℂ) * ee (r * h)
      = (q : ℂ) * ∑ x : ZMod q, (f x : ℂ) * (f (x + h) : ℂ) := by
  have e : ∀ r : ZMod q, ((‖∑ x : ZMod q, (f x : ℂ) * ee (r * x)‖ ^ 2 : ℝ) : ℂ) * ee (r * h)
      = ∑ x : ZMod q, ∑ y : ZMod q, (f x : ℂ) * (f y : ℂ) * ee (r * (x - y + h)) := by
    intro r
    rw [normSq_sum_ee Finset.univ (fun x => f x) (fun x => r * x), Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [mul_assoc, ← ee_add]
    congr 2
    ring
  rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  rw [Finset.sum_eq_single (x + h)]
  · rw [← Finset.mul_sum, sum_ee]
    have : x - (x + h) + h = 0 := by ring
    rw [if_pos this]
    ring
  · intro y _ hy
    rw [← Finset.mul_sum, sum_ee, if_neg, mul_zero]
    intro h0
    apply hy
    linear_combination -h0
  · simp

lemma isMeas_autocorr {N q : ℕ} [NeZero N] [NeZero q] (hq : q ∣ N) (f : ZMod q → ℝ) {c : ℝ}
    (hc : 0 ≤ c) :
    IsMeas (fun h : ZMod N =>
      c * (q * ∑ x : ZMod q, f x * f (x + ZMod.castHom hq (ZMod q) h))) := by
  set w : ZMod q → ℝ := fun r => c * ‖∑ x : ZMod q, (f x : ℂ) * ee (r * x)‖ ^ 2 with hw
  refine ⟨fun z => ∑ r : ZMod q, if emb q N r = z then w r else 0, fun z =>
    Finset.sum_nonneg fun r _ => ?_, fun h => ?_⟩
  · split_ifs
    · exact mul_nonneg hc (sq_nonneg _)
    · exact le_rfl
  have e1 : ∑ z : ZMod N, (((∑ r : ZMod q, if emb q N r = z then w r else 0) : ℝ) : ℂ) * ee (h * z)
      = ∑ r : ZMod q, (w r : ℂ) * ee (h * emb q N r) := by
    simp only [ofReal_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_eq_single (emb q N r)]
    · rw [if_pos rfl]
    · intro z _ hz
      rw [if_neg (Ne.symm hz)]
      simp
    · simp
  rw [e1]
  have e2 : ∀ r : ZMod q, (w r : ℂ) * ee (h * emb q N r)
      = (c:ℂ) * (((‖∑ x : ZMod q, (f x : ℂ) * ee (r * x)‖ ^ 2 : ℝ) : ℂ)
          * ee (r * ZMod.castHom hq (ZMod q) h)) := by
    intro r
    rw [ee_emb hq, mul_comm (ZMod.castHom hq (ZMod q) h)]
    simp only [hw]
    rw [ofReal_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun r _ => e2 r, ← Finset.mul_sum, autocorr_sum]
  push_cast
  ring

/-! ### Levels and witnesses -/

section Chain

variable (p : ℕ) [NeZero p] (W : ℕ → Window R s) (m0 : ℕ)

lemma CC_per (n : ℕ) (θ : Th p m0 n) (h h' : ℤ)
    (e : (h : ZMod (qq p (m0 + n))) = h') : CC p W m0 n θ h = CC p W m0 n θ h' := by
  unfold CC PS
  refine Finset.sum_congr rfl fun y _ => ?_
  beta_reduce
  rw [G_per p W m0 n θ ((y.val:ℤ) + h) ((y.val:ℤ) + h') (by rw [Int.cast_add, Int.cast_add, e])]

lemma cc_per (n : ℕ) (θ : Th p m0 n) (h h' : ℤ)
    (e : (h : ZMod (qq p (m0 + n))) = h') : cc p W m0 n θ h = cc p W m0 n θ h' := by
  unfold cc
  rw [CC_per p W m0 n θ h h' e]

lemma khat_per (k : ℕ) (h h' : ℤ) (e : (h : ZMod (qq p k)) = h') :
    khat p W k h = khat p W k h' := by
  unfold khat
  rw [e]

lemma CC_nonneg (n : ℕ) (θ : Th p m0 n) (h : ℤ) : 0 ≤ CC p W m0 n θ h :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (G_nonneg _ _ _ _ _ _) (G_nonneg _ _ _ _ _ _)

lemma cc_nonneg (n : ℕ) (θ : Th p m0 n) (h : ℤ) : 0 ≤ cc p W m0 n θ h :=
  div_nonneg (mul_nonneg (Nat.cast_nonneg _) (CC_nonneg _ _ _ _ _ _)) (sq_nonneg _)

lemma cc_seed_pos : 0 < cc p W m0 0 () 0 := by
  have hq : (0:ℝ) < qq p (m0 + 0) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (qq p (m0 + 0)))
  have hS := SS_zero_pos p W m0
  have hC : 0 < CC p W m0 0 () 0 := by
    obtain ⟨y, -, hy⟩ := Finset.exists_lt_of_sum_lt
      (s := (univ : Finset (ZMod (qq p (m0 + 0))))) (f := fun _ => (0:ℝ))
      (g := fun y => G p W m0 0 () (y.val:ℤ)) (by
        rw [Finset.sum_const_zero]; exact hS)
    unfold CC PS
    refine lt_of_lt_of_le ?_ (Finset.single_le_sum
      (f := fun y : ZMod (qq p (m0 + 0)) =>
        G p W m0 0 () (y.val:ℤ) * G p W m0 0 () ((y.val:ℤ) + 0))
      (fun z _ => mul_nonneg (G_nonneg _ _ _ _ _ _) (G_nonneg _ _ _ _ _ _)) (Finset.mem_univ y))
    show 0 < _ * G p W m0 0 () ((y.val:ℤ) + 0)
    rw [Int.add_zero]
    exact mul_pos hy hy
  unfold cc
  exact div_pos (mul_pos hq hC) (pow_pos hS 2)

/-- The seed measure of one chain. -/
lemma isMeas_seed {N : ℕ} [NeZero N] (hq : qq p (m0 + 0) ∣ N) :
    IsMeas (fun h : ZMod N => cc p W m0 0 () (h.val : ℤ)) := by
  set f : ZMod (qq p (m0 + 0)) → ℝ := fun x => G p W m0 0 () (x.val:ℤ) with hf
  have h := isMeas_autocorr hq f (c := (ZZ p W m0 0 ^ 2)⁻¹) (inv_nonneg.mpr (sq_nonneg _))
  have e : (fun h : ZMod N => cc p W m0 0 () (h.val : ℤ))
      = fun h : ZMod N => (ZZ p W m0 0 ^ 2)⁻¹ * ((qq p (m0 + 0) : ℝ)
          * ∑ x : ZMod (qq p (m0 + 0)),
              f x * f (x + ZMod.castHom hq (ZMod (qq p (m0 + 0))) h)) := by
    funext h
    have e1 : CC p W m0 0 () (h.val : ℤ)
        = ∑ x : ZMod (qq p (m0 + 0)),
            f x * f (x + ZMod.castHom hq (ZMod (qq p (m0 + 0))) h) := by
      unfold CC PS
      refine Finset.sum_congr rfl fun x _ => ?_
      simp only [hf]
      congr 1
      refine G_per p W m0 0 () _ _ ?_
      rw [Int.cast_add, val_int_cast, val_int_cast]
      congr 1
      rw [Int.cast_natCast]
      conv_rhs => rw [← ZMod.natCast_zmod_val h]
      rw [map_natCast]
    unfold cc
    rw [e1]
    ring
  rw [e]
  exact h

lemma offsets : ∀ (n : ℕ) (θ : Th p m0 n), ∃ c : ℕ → ℤ, ∀ z : ℤ, G p W m0 n θ z ≠ 0 →
    ∀ k ∈ Finset.Icc 1 (m0 + n), AA (W k) (qq p k) (z - c k) ≠ 0
  | 0, _ => ⟨fun _ => 0, fun z hz k hk => by
    rw [sub_zero]
    exact Finset.prod_ne_zero_iff.mp hz k (by simpa using hk)⟩
  | n + 1, θ => by
    obtain ⟨c, hc⟩ := offsets n θ.1
    refine ⟨fun k => if k = m0 + n + 1 then 0 else c k + (θ.2.val : ℤ), fun z hz k hk => ?_⟩
    have hz' : G p W m0 n θ.1 (z - (θ.2.val : ℤ)) * AA (W (m0 + n + 1)) (qq p (m0 + n + 1)) z ≠ 0 :=
      hz
    obtain ⟨h1, h2⟩ := mul_ne_zero_iff.mp hz'
    simp only
    split_ifs with h
    · rw [h, sub_zero]; exact h2
    · rw [Finset.mem_Icc] at hk
      have e : z - (c k + (θ.2.val : ℤ)) = z - (θ.2.val : ℤ) - c k := by ring
      rw [e]
      exact hc _ h1 k (Finset.mem_Icc.mpr ⟨hk.1, by omega⟩)

lemma window_close (V : Window R s) (q : ℕ) [NeZero q] (z z' c : ℤ)
    (h : AA V q (z - c) ≠ 0) (h' : AA V q (z' - c) ≠ 0) :
    |((z - z' : ℤ) : ℝ) / q - round (((z - z' : ℤ) : ℝ) / q)| < 2 * R := by
  have hq : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have small : ∀ w : ℤ, AA V q w ≠ 0 →
      (((w : ZMod q).valMinAbs.natAbs : ℝ)) / q < R := by
    intro w hw
    have h1 := V.supp _ hw
    exact lt_of_le_of_lt (le_abs_self _) h1
  set v1 := ((z - c : ℤ) : ZMod q).valMinAbs with hv1
  set v2 := ((z' - c : ℤ) : ZMod q).valMinAbs with hv2
  have d1 : (q : ℤ) ∣ (z - c) - v1 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub v1 (z - c) q).mp (ZMod.coe_valMinAbs _)
  have d2 : (q : ℤ) ∣ (z' - c) - v2 :=
    (ZMod.intCast_eq_intCast_iff_dvd_sub v2 (z' - c) q).mp (ZMod.coe_valMinAbs _)
  obtain ⟨k, hk⟩ := dvd_sub d1 d2
  have e : ((z - z' : ℤ) : ℝ) / q - k = ((v1 : ℝ) - v2) / q := by
    have h1 : z - z' = (q:ℤ) * k + (v1 - v2) := by linear_combination hk
    rw [h1]; push_cast; field_simp; ring
  refine lt_of_le_of_lt (round_le _ k) ?_
  rw [e, abs_div, abs_of_pos hq]
  have a1 := small _ h
  have a2 := small _ h'
  rw [← hv1] at a1
  rw [← hv2] at a2
  have b1 : |(v1:ℝ)| = (v1.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have b2 : |(v2:ℝ)| = (v2.natAbs : ℝ) := by rw [Nat.cast_natAbs, Int.cast_abs]
  have h3 : |(v1:ℝ) - v2| / q ≤ (v1.natAbs : ℝ) / q + (v2.natAbs : ℝ) / q := by
    rw [← add_div]
    refine div_le_div_of_nonneg_right ?_ hq.le
    rw [← b1, ← b2]
    exact abs_sub _ _
  linarith

end Chain

/-! ### The set of differences and Cauchy--Schwarz -/

/-- Triples from `[0, n)` weighted by `g`, and the correlations restricted to `[0, n)`. -/
lemma shifts_count (n : ℕ) (g : Fin 3 → ℤ → ℝ) (hg : ∀ i z, 0 ≤ g i z) :
    (∏ i, ∑ x ∈ range n, g i x) ^ 2
      ≤ (((Fintype.piFinset (fun _ : Fin 3 => range n)).filter
            (fun x => ∏ i, g i (x i) ≠ 0)).image
          (fun x => (![(x 0 : ℤ) - x 1, (x 0 : ℤ) - x 2] : Fin 2 → ℤ))).card
        * ∑ h ∈ Finset.Ioo (-(n:ℤ)) n, ∏ i, ∑ x ∈ range n,
            if 0 ≤ (x:ℤ) + h ∧ (x:ℤ) + h < n then g i x * g i ((x:ℤ) + h) else 0 := by
  classical
  set P := Fintype.piFinset (fun _ : Fin 3 => range n) with hP
  set w : (Fin 3 → ℕ) → ℝ := fun x => ∏ i, g i (x i) with hw
  set D : (Fin 3 → ℕ) → Fin 2 → ℤ := fun x => ![(x 0 : ℤ) - x 1, (x 0 : ℤ) - x 2] with hD
  set P' := P.filter (fun x => w x ≠ 0) with hP'
  set V := P'.image D with hV
  have hw0 : ∀ x, 0 ≤ w x := fun x => Finset.prod_nonneg fun i _ => hg _ _
  have htot : ∏ i, ∑ x ∈ range n, g i x = ∑ x ∈ P', w x := by
    rw [Finset.prod_univ_sum, ← hP, hP', Finset.sum_filter_ne_zero]
  set ρ : (Fin 2 → ℤ) → ℝ := fun v => ∑ x ∈ P'.filter (fun x => D x = v), w x with hρ
  have hfib : ∑ x ∈ P', w x = ∑ v ∈ V, ρ v :=
    (Finset.sum_fiberwise_of_maps_to (fun x hx => Finset.mem_image_of_mem _ hx) w).symm
  have hCS : (∑ v ∈ V, ρ v) ^ 2 ≤ (V.card : ℝ) * ∑ v ∈ V, ρ v ^ 2 :=
    sq_sum_le_card_mul_sum_sq
  set Pairs := (P' ×ˢ P').filter (fun p => D p.1 = D p.2) with hPairs
  have hE : ∑ v ∈ V, ρ v ^ 2 = ∑ p ∈ Pairs, w p.1 * w p.2 := by
    have hmaps : ∀ p ∈ Pairs, D p.1 ∈ V := by
      intro p hp
      rw [hPairs, Finset.mem_filter, Finset.mem_product] at hp
      exact Finset.mem_image_of_mem _ hp.1.1
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun v _ => ?_
    have e : Pairs.filter (fun p => D p.1 = v)
        = (P'.filter (fun x => D x = v)) ×ˢ (P'.filter (fun x => D x = v)) := by
      ext p
      simp only [hPairs, Finset.mem_filter, Finset.mem_product]
      constructor
      · rintro ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        exact ⟨⟨h1, h4⟩, h2, h3 ▸ h4⟩
      · rintro ⟨⟨h1, h2⟩, h3, h4⟩
        exact ⟨⟨⟨h1, h3⟩, h2.trans h4.symm⟩, h2⟩
    rw [e, Finset.sum_product, sq, Finset.sum_mul_sum]
  set F : ℤ × (Fin 3 → ℕ) → ℝ := fun q => ∏ i,
      (if 0 ≤ (q.2 i : ℤ) + q.1 ∧ (q.2 i : ℤ) + q.1 < n
        then g i (q.2 i) * g i ((q.2 i : ℤ) + q.1) else 0) with hF
  have hF0 : ∀ q, 0 ≤ F q := by
    intro q
    refine Finset.prod_nonneg fun i _ => ?_
    split_ifs
    · exact mul_nonneg (hg _ _) (hg _ _)
    · exact le_rfl
  have hle : ∑ p ∈ Pairs, w p.1 * w p.2
      ≤ ∑ h ∈ Finset.Ioo (-(n:ℤ)) n, ∑ x ∈ P, F (h, x) := by
    rw [← Finset.sum_product' (Finset.Ioo (-(n:ℤ)) n) P (fun h x => F (h, x))]
    set φ : (Fin 3 → ℕ) × (Fin 3 → ℕ) → ℤ × (Fin 3 → ℕ) :=
      fun p => ((p.2 0 : ℤ) - p.1 0, p.1) with hφ
    have hmem : ∀ p ∈ Pairs, (∀ i, p.1 i < n) ∧ (∀ i, p.2 i < n) ∧
        (∀ i, (p.2 i : ℤ) = p.1 i + ((p.2 0 : ℤ) - p.1 0)) := by
      intro p hp
      rw [hPairs, Finset.mem_filter, Finset.mem_product, hP', Finset.mem_filter,
        Finset.mem_filter, hP, Fintype.mem_piFinset, Fintype.mem_piFinset] at hp
      obtain ⟨⟨⟨h1, -⟩, h2, -⟩, h3⟩ := hp
      refine ⟨fun i => Finset.mem_range.mp (h1 i), fun i => Finset.mem_range.mp (h2 i), ?_⟩
      have a := congrFun h3 0
      have b := congrFun h3 1
      simp only [hD, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at a b
      intro i
      fin_cases i
      · show (p.2 0 : ℤ) = p.1 0 + ((p.2 0 : ℤ) - p.1 0)
        ring
      · show (p.2 1 : ℤ) = p.1 1 + ((p.2 0 : ℤ) - p.1 0)
        omega
      · show (p.2 2 : ℤ) = p.1 2 + ((p.2 0 : ℤ) - p.1 0)
        omega
    have hinj : Set.InjOn φ Pairs := by
      intro p hp p' hp' h
      obtain ⟨-, -, a3⟩ := hmem p hp
      obtain ⟨-, -, b3⟩ := hmem p' hp'
      obtain ⟨h1, h2⟩ := Prod.ext_iff.mp h
      simp only [hφ] at h1 h2
      refine Prod.ext h2 (funext fun i => ?_)
      have a := a3 i
      have b := b3 i
      rw [h1, h2] at a
      omega
    have hval : ∀ p ∈ Pairs, w p.1 * w p.2 = F (φ p) := by
      intro p hp
      obtain ⟨-, a2, a3⟩ := hmem p hp
      simp only [hw, hF, hφ]
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i _ => ?_
      have e := a3 i
      have h2 := a2 i
      rw [if_pos (by omega), ← e]
    rw [Finset.sum_congr rfl hval, ← Finset.sum_image hinj]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun q hq => ?_) (fun q _ _ => hF0 q)
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨a1, a2, -⟩ := hmem p hp
    rw [Finset.mem_product, Finset.mem_Ioo, hP, Fintype.mem_piFinset]
    have b1 := a1 0
    have b2 := a2 0
    refine ⟨?_, fun i => Finset.mem_range.mpr (a1 i)⟩
    simp only [hφ]
    omega
  have hprod : ∀ h : ℤ, ∑ x ∈ P, F (h, x)
      = ∏ i, ∑ x ∈ range n,
          if 0 ≤ (x:ℤ) + h ∧ (x:ℤ) + h < n then g i x * g i ((x:ℤ) + h) else 0 := by
    intro h
    rw [Finset.prod_univ_sum, ← hP]
  rw [htot, hfib]
  refine le_trans hCS (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  rw [hE]
  refine le_trans hle (le_of_eq (Finset.sum_congr rfl fun h _ => hprod h))

/-! ### Theorem 6.9 -/

variable (ps : Fin 3 → ℕ) [∀ i, NeZero (ps i)] (W : Fin 3 → ℕ → Window R s) (m0 : Fin 3 → ℕ)

/-- The largest level with `p^(m^2) <= X / R`. -/
noncomputable def MM (R : ℝ) (ps : Fin 3 → ℕ) (i : Fin 3) (X : ℕ) : ℕ :=
  Nat.findGreatest (fun m => (qq (ps i) m : ℝ) * R ≤ X) ⌈(X:ℝ) / R⌉₊

noncomputable def Qmax (R : ℝ) (ps : Fin 3 → ℕ) (X : ℕ) : ℕ :=
  Finset.univ.sup (fun i => qq (ps i) (MM R ps i X))

/-- The Fourier coefficients of the triangle `F_X` on `ZMod N`. -/
noncomputable def cF (N X : ℕ) [NeZero N] (h : ZMod N) : ℝ :=
  ‖∑ a ∈ range (2 * (N / X)), ((1:ℝ) : ℂ) * ee (h * (a : ZMod N))‖ ^ 2 / ((2 * (N / X) : ℕ) : ℝ)

/-- The product of the transforms of all the kernels. -/
noncomputable def KP (N X : ℕ) (h : ZMod N) : ℝ :=
  ∏ i, ∏ j ∈ range (MM R ps i X - m0 i), khat (ps i) (W i) (m0 i + j + 1) (h.val : ℤ)

/-- The value at `0` of the normalized convolution; `exp L_X` in the text. -/
noncomputable def V0 (N X : ℕ) [NeZero N] : ℝ :=
  (N : ℝ)⁻¹ * ∑ h : ZMod N, cF N X h * KP ps W m0 N X h

/-- `V0` is the value at `0` of the iterated convolution, whatever the order of the kernels. -/
lemma Vf_value {N : ℕ} [NeZero N] {β : ℝ} {m : ℕ} (hm : 1 ≤ m) (L : List (Ker N β)) :
    Vf (tri m) L 0 = (N : ℝ)⁻¹ * ∑ h : ZMod N,
      ‖∑ a ∈ range m, ((1:ℝ) : ℂ) * ee (h * (a : ZMod N))‖ ^ 2 / m * (L.map (fun K => K.k h)).prod
      := by
  have h := (Vf_isPD (tri_isPD (N := N) hm) L).value_zero
  rw [h]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  have e : ∀ (c : ZMod N → ℝ) (L : List (Ker N β)),
      coef c L h = c h * (L.map (fun K => K.k h)).prod := by
    intro c L
    induction L with
    | nil => simp [coef]
    | cons K L ih =>
      rw [List.map_cons, List.prod_cons]
      show coef c L h * K.k h = _
      rw [ih]; ring
  rw [e]

set_option maxHeartbeats 2000000 in
/-- **Theorem 6.9 (realised shifts).** -/
theorem support_theorem (hps : ∀ i, 2 ≤ ps i) (hR : 0 < R) (hR1 : R ≤ 1 / 16)
    (hseed : ∀ i, 16 * s ≤ 2 ^ m0 i) :
    ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X → Buffered R ps X →
      ∀ (N : ℕ) [NeZero N], X ∣ N → 2 * (X + 1 + Qmax R ps X) ∣ N →
        (∀ i, qq (ps i) (MM R ps i X) ∣ N) →
        ∃ (S : Finset (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℤ),
          (X:ℝ) ^ 2 ≤ K * V0 ps W m0 N X * S.card ∧
          (∀ w ∈ S, ∀ i, |w i| ≤ 2 * (X:ℤ)) ∧ (∀ w ∈ S, |u w| ≤ (X:ℤ)) ∧
          (∀ w ∈ S, TwoPrimesEffective.Small (ps 0) (2 * R) (u w)) ∧
          (∀ w ∈ S, ∀ i : Fin 2, TwoPrimesEffective.Small (ps i.succ) (2 * R) (u w - w i)) := by
  classical
  set Mmass : ℝ := ∏ i, cc (ps i) (W i) (m0 i) 0 () 0 with hMmass
  have hMpos : 0 < Mmass := Finset.prod_pos fun i _ => cc_seed_pos _ _ _
  set K : ℝ := (64 / 9) ^ 3 * 6 * (5 / 4) ^ 4 * Mmass with hK
  have hKpos : 0 < K := by rw [hK]; positivity
  set X0 : ℕ := max 4 (Finset.univ.sup (fun i => qq (ps i) (m0 i + 1))) with hX0
  refine ⟨K, hKpos, X0, fun X hX hbuf N _ hXN h2l hqN => ?_⟩
  have hX4 : 4 ≤ X := le_trans (le_max_left _ _) hX
  have hXr : (0:ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hR1' : R ≤ 1 := le_trans hR1 (by norm_num)
  -- the top levels
  have hbound : ∀ i m, (qq (ps i) m : ℝ) * R ≤ X → m ≤ ⌈(X:ℝ) / R⌉₊ := by
    intro i m h
    have h1 : (qq (ps i) m : ℝ) ≤ X / R := by rwa [le_div_iff₀ hR]
    have h2 : m ≤ qq (ps i) m :=
      le_trans (Nat.lt_two_pow_self).le (qq_ge _ _ (hps i))
    have h3 : (m:ℝ) ≤ (⌈(X:ℝ) / R⌉₊ : ℝ) :=
      le_trans (by exact_mod_cast h2) (le_trans h1 (Nat.le_ceil _))
    exact_mod_cast h3
  have hP0 : ∀ i, (qq (ps i) (m0 i + 1) : ℝ) * R ≤ X := by
    intro i
    have h1 : qq (ps i) (m0 i + 1) ≤ X :=
      le_trans (Finset.le_sup (f := fun i => qq (ps i) (m0 i + 1)) (Finset.mem_univ i))
        (le_trans (le_max_right _ _) hX)
    have h2 : (qq (ps i) (m0 i + 1) : ℝ) ≤ X := by exact_mod_cast h1
    exact le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hR1') h2
  have hMge : ∀ i, m0 i + 1 ≤ MM R ps i X := fun i =>
    Nat.le_findGreatest (hbound i _ (hP0 i)) (hP0 i)
  have hMP : ∀ i, (qq (ps i) (MM R ps i X) : ℝ) * R ≤ X := fun i =>
    Nat.findGreatest_spec (P := fun m => (qq (ps i) m : ℝ) * R ≤ X)
      (hbound i _ (hP0 i)) (hP0 i)
  have hMmax : ∀ i m, MM R ps i X < m → ¬ (qq (ps i) m : ℝ) * R ≤ X := by
    intro i m hm h
    exact Nat.findGreatest_is_greatest (P := fun m => (qq (ps i) m : ℝ) * R ≤ X) hm
      (hbound i m h) h
  set nn : Fin 3 → ℕ := fun i => MM R ps i X - m0 i with hnn
  have hlev : ∀ i, m0 i + nn i = MM R ps i X := fun i => by
    have := hMge i; simp only [hnn]; omega
  have hq4 : ∀ i, 4 * qq (ps i) (MM R ps i X) ≤ X := by
    intro i
    by_contra h
    refine hbuf i (MM R ps i X) ⟨?_, hMP i⟩
    exact_mod_cast not_le.mp h
  set n : ℕ := X + 1 with hn
  set ℓ : ℕ := n + Qmax R ps X with hℓ
  have hqmax : ∀ i, qq (ps i) (m0 i + nn i) ≤ Qmax R ps X := fun i => by
    rw [hlev]
    exact Finset.le_sup (f := fun i => qq (ps i) (MM R ps i X)) (Finset.mem_univ i)
  have hQ4 : 4 * Qmax R ps X ≤ X := by
    have h : Qmax R ps X ≤ X / 4 := by
      refine Finset.sup_le fun i _ => ?_
      rw [Nat.le_div_iff_mul_le (by norm_num), mul_comm]; exact hq4 i
    omega
  have hℓ2 : 2 ≤ ℓ := by omega
  have hnr : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hℓr : (0:ℝ) < ℓ := by exact_mod_cast (show 0 < ℓ by omega)
  have hℓn : (ℓ:ℝ) ≤ 5 / 4 * n := by
    have h1 : 4 * ℓ ≤ 5 * n := by omega
    have h2 : (4:ℝ) * ℓ ≤ 5 * n := by exact_mod_cast h1
    linarith
  have hqN' : ∀ i, qq (ps i) (m0 i + nn i) ∣ N := fun i => by rw [hlev]; exact hqN i
  have hqNk : ∀ i k, k ≤ MM R ps i X → qq (ps i) k ∣ N := fun i k hk =>
    (qq_dvd (ps i) hk).trans (hqN i)
  have hseedN : ∀ i, qq (ps i) (m0 i + 0) ∣ N := fun i =>
    hqNk i _ (by have := hMge i; omega)
  -- the measure whose transform is the product of the seed measures and the kernels
  set mu0 : ZMod N → ℝ := fun h => ∏ i, cc (ps i) (W i) (m0 i) 0 () (h.val : ℤ) with hmu0
  set kp : ZMod N → ℝ := KP ps W m0 N X with hkp
  set nu : ZMod N → ℝ := fun h => mu0 h * kp h with hnu
  have hmu0M : IsMeas mu0 := IsMeas.prod _ _ fun i _ => isMeas_seed _ _ _ (hseedN i)
  have hkpM : IsMeas kp := by
    refine IsMeas.prod _ _ fun i _ => IsMeas.prod _ _ fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hk : m0 i + j + 1 ≤ MM R ps i X := by have := hMge i; omega
    have hd := hqNk i _ hk
    have h := rep_kernel (W i (m0 i + j + 1)) (N := N) hd
    have e : (fun h : ZMod N => khat (ps i) (W i) (m0 i + j + 1) (h.val : ℤ))
        = fun h : ZMod N => kk (W i (m0 i + j + 1)) (qq (ps i) (m0 i + j + 1))
            (ZMod.castHom hd (ZMod (qq (ps i) (m0 i + j + 1))) h) := by
      funext h
      unfold khat
      congr 1
      rw [Int.cast_natCast]
      conv_rhs => rw [← ZMod.natCast_zmod_val h]
      rw [map_natCast]
    rw [e]
    exact ⟨_, h⟩
  have hkp0 : ∀ h, 0 ≤ kp h := fun h =>
    Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ => kk_nonneg _ _ _
  have hmu00 : ∀ h, 0 ≤ mu0 h := fun h => Finset.prod_nonneg fun i _ => cc_nonneg _ _ _ _ _ _
  have hnu0 : ∀ h, 0 ≤ nu h := fun h => mul_nonneg (hmu00 h) (hkp0 h)
  obtain ⟨a, ha⟩ : IsMeas nu := hmu0M.mul hkpM
  have hmu0max : ∀ h, mu0 h ≤ Mmass := by
    intro h
    obtain ⟨b, hb⟩ := hmu0M
    refine le_trans (hb.le_zero h) (le_of_eq ?_)
    simp only [hmu0, hMmass, ZMod.val_zero, Nat.cast_zero]
  -- nu at an integer
  have hnu_int : ∀ h : ℤ, nu (h : ZMod N)
      = ∏ i, (cc (ps i) (W i) (m0 i) 0 () h
          * ∏ j ∈ range (nn i), khat (ps i) (W i) (m0 i + j + 1) h) := by
    intro h
    have hcast : ∀ q : ℕ, q ∣ N → (((((h : ZMod N).val : ℕ) : ℤ)) : ZMod q) = (h : ZMod q) :=
      fun q hq => cast_down hq (by rw [val_int_cast])
    simp only [hnu, hmu0, hkp, KP]
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    congr 1
    · exact cc_per _ _ _ _ _ _ _ (hcast _ (hseedN i))
    · refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hk : m0 i + j + 1 ≤ MM R ps i X := by have := hlev i; omega
      exact khat_per _ _ _ _ _ (hcast _ (hqNk i _ hk))
  -- the triangle `F_X`
  set mF : ℕ := 2 * (N / X) with hmF
  have hNX : N / X * X = N := Nat.div_mul_cancel hXN
  have hNpos : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  have hNXpos : 0 < N / X := by
    rcases Nat.eq_zero_or_pos (N / X) with h | h
    · rw [h, zero_mul] at hNX; omega
    · exact h
  have hmF1 : 1 ≤ mF := by omega
  have hFPD : IsPD (tri (N := N) mF) (cF N X) := tri_isPD hmF1
  have hpairF : ∑ y, a y * tri mF y ≤ Mmass * V0 ps W m0 N X := by
    rw [hFPD.pair_real ha]
    unfold V0
    rw [← hkp, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr (Nat.cast_nonneg _))
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h _ => ?_
    have e : cF N X h * nu h = mu0 h * (cF N X h * kp h) := by simp only [hnu]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right (hmu0max h) (mul_nonneg (hFPD.1 h) (hkp0 h))
  have hν0 : ∑ y ∈ univ.filter (fun y : ZMod N => dist0 y < 1 / ℓ), a y
      ≤ 2 * ∑ y, a y * tri mF y := by
    rw [Finset.mul_sum]
    refine le_trans (Finset.sum_le_sum fun y hy => ?_)
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun y _ _ => mul_nonneg (by norm_num) (mul_nonneg (ha.1 y) (tri_nonneg _ _))))
    rw [Finset.mem_filter] at hy
    have h1 : 2 * y.valMinAbs.natAbs ≤ mF := by
      have h2 : dist0 y < 1 / X := by
        refine lt_of_lt_of_le hy.2 (one_div_le_one_div_of_le hXr ?_)
        exact_mod_cast (show X ≤ ℓ by omega)
      unfold dist0 at h2
      have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
      rw [div_lt_div_iff₀ hNr hXr, one_mul] at h2
      have h3 : y.valMinAbs.natAbs * X < N := by exact_mod_cast h2
      have h4 : y.valMinAbs.natAbs < N / X := by
        by_contra h5
        have h6 := Nat.mul_le_mul_right X (not_lt.mp h5)
        omega
      omega
    have h7 := tri_ge_half (N := N) hmF1 h1
    have h8 := mul_le_mul_of_nonneg_left h7 (ha.1 y)
    linarith
  have hsumnu : ∑ h ∈ Finset.Ioo (-(n:ℤ)) n, ((ℓ - h.natAbs : ℕ) : ℝ) ^ 3 * nu (h : ZMod N)
      ≤ 6 * ℓ ^ 4 * (Mmass * V0 ps W m0 N X) := by
    have h1 : ∑ h ∈ Finset.Ioo (-(n:ℤ)) n, ((ℓ - h.natAbs : ℕ) : ℝ) ^ 3 * nu (h : ZMod N)
        ≤ ∑ h ∈ Finset.Ioo (-(ℓ:ℤ)) ℓ,
            (ℓ:ℝ) ^ 2 * (((ℓ - h.natAbs : ℕ) : ℝ) * nu (h : ZMod N)) := by
      have hsub : Finset.Ioo (-(n:ℤ)) n ⊆ Finset.Ioo (-(ℓ:ℤ)) ℓ :=
        Finset.Ioo_subset_Ioo (by omega) (by omega)
      refine le_trans (Finset.sum_le_sum fun h _ => ?_)
        (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun h _ _ =>
          mul_nonneg (sq_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (hnu0 _))))
      have h2 : ((ℓ - h.natAbs : ℕ) : ℝ) ≤ ℓ := by exact_mod_cast Nat.sub_le _ _
      have h3 := pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
      have h4 := mul_le_mul_of_nonneg_right h3
        (mul_nonneg (Nat.cast_nonneg (α := ℝ) (ℓ - h.natAbs)) (hnu0 (h : ZMod N)))
      have e : ((ℓ - h.natAbs : ℕ) : ℝ) ^ 3 * nu (h : ZMod N)
          = ((ℓ - h.natAbs : ℕ) : ℝ) ^ 2 * (((ℓ - h.natAbs : ℕ) : ℝ) * nu (h : ZMod N)) := by
        ring
      rw [e]; exact h4
    rw [← Finset.mul_sum, ← sum_differences ℓ (fun h => nu (h : ZMod N))] at h1
    have h5 : ∑ x ∈ range ℓ, ∑ x' ∈ range ℓ, nu ((((x:ℤ) - x' : ℤ)) : ZMod N)
        = ∑ y, a y * ‖∑ x ∈ range ℓ, ee ((x : ZMod N) * y)‖ ^ 2 := by
      apply ofReal_injective
      push_cast
      have e : ∀ y : ZMod N, (a y : ℂ) * ((‖∑ x ∈ range ℓ, ee ((x : ZMod N) * y)‖ : ℝ) : ℂ) ^ 2
          = ∑ x ∈ range ℓ, ∑ x' ∈ range ℓ,
              (a y : ℂ) * ee (((x : ZMod N) - (x' : ZMod N)) * y) := by
        intro y
        have h := normSq_sum_ee (N := N) (range ℓ) (fun _ => (1:ℝ))
          (fun x : ℕ => (x : ZMod N) * y)
        simp only [ofReal_one, one_mul, ofReal_pow] at h
        rw [h, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [sub_mul]
      rw [Finset.sum_congr rfl fun y _ => e y]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x _ => ?_
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun x' _ => ?_
      exact ha.2 _
    rw [h5] at h1
    have h6 := fejer ha hnu0 ℓ hℓ2 h2l
    have h7 := mul_le_mul_of_nonneg_left h6 (sq_nonneg (ℓ:ℝ))
    refine le_trans h1 (le_trans h7 ?_)
    have h8 : ∑ y ∈ univ.filter (fun y : ZMod N => dist0 y < 1 / ℓ), a y
        ≤ 2 * (Mmass * V0 ps W m0 N X) := le_trans hν0 (by linarith)
    have h9 := mul_le_mul_of_nonneg_left h8 (show (0:ℝ) ≤ 3 * ℓ ^ 4 by positivity)
    have e1 : (ℓ:ℝ) ^ 2 * (3 * ℓ ^ 2 * ∑ y ∈ univ.filter (fun y : ZMod N => dist0 y < 1 / ℓ), a y)
        = 3 * ℓ ^ 4 * ∑ y ∈ univ.filter (fun y : ZMod N => dist0 y < 1 / ℓ), a y := by ring
    have e2 : 6 * (ℓ:ℝ) ^ 4 * (Mmass * V0 ps W m0 N X)
        = 3 * ℓ ^ 4 * (2 * (Mmass * V0 ps W m0 N X)) := by ring
    rw [e1, e2]; exact h9
  -- the average over the translations
  set Y : (∀ i, Th (ps i) (m0 i) (nn i)) → ℝ := fun θ =>
    ∑ h ∈ Finset.Ioo (-(n:ℤ)) n, ((ℓ - h.natAbs : ℕ) : ℝ) ^ 3
      * ∏ i, cc (ps i) (W i) (m0 i) (nn i) (θ i) h with hY
  have hZ : ∀ i j, 0 < ZZ (ps i) (W i) (m0 i) j := fun i j =>
    (mass_lower (ps i) (W i) (m0 i) (hps i) (hseed i) j (Classical.arbitrary _)).1
  have hmm : ∀ i j, 0 < mm (ps i) (W i) (m0 i) j := fun i j =>
    lt_of_lt_of_le (by norm_num) (mm_half (ps i) (W i) (m0 i) (hps i) (hseed i) j)
  have havg : ∑ θ, Y θ = (Fintype.card (∀ i, Th (ps i) (m0 i) (nn i)) : ℝ)
      * ∑ h ∈ Finset.Ioo (-(n:ℤ)) n, ((ℓ - h.natAbs : ℕ) : ℝ) ^ 3 * nu (h : ZMod N) := by
    simp only [hY]
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [← Finset.mul_sum, ← Fintype.prod_sum
      (fun i θ => cc (ps i) (W i) (m0 i) (nn i) θ h), hnu_int]
    have each : ∀ i, ∑ θ : Th (ps i) (m0 i) (nn i), cc (ps i) (W i) (m0 i) (nn i) θ h
        = (Fintype.card (Th (ps i) (m0 i) (nn i)) : ℝ)
          * (cc (ps i) (W i) (m0 i) 0 () h
              * ∏ j ∈ range (nn i), khat (ps i) (W i) (m0 i + j + 1) h) := by
      intro i
      have hav := av_cc (ps i) (W i) (m0 i) h (nn i) (fun j _ => (hZ i j).ne')
        (fun j _ => (hmm i _).ne')
      have hc : (Fintype.card (Th (ps i) (m0 i) (nn i)) : ℝ) ≠ 0 := by
        exact_mod_cast Fintype.card_ne_zero
      rw [← hav]
      unfold av
      field_simp
    rw [Finset.prod_congr rfl fun i _ => each i, Finset.prod_mul_distrib, Fintype.card_pi,
      Nat.cast_prod]
    ring
  obtain ⟨θ, hθ⟩ : ∃ θ, Y θ ≤ 6 * ℓ ^ 4 * (Mmass * V0 ps W m0 N X) := by
    by_contra hcon
    push Not at hcon
    have h1 := Finset.sum_lt_sum_of_nonempty (s := univ)
      (f := fun _ : (∀ i, Th (ps i) (m0 i) (nn i)) => 6 * (ℓ:ℝ) ^ 4 * (Mmass * V0 ps W m0 N X))
      (g := Y) univ_nonempty (fun θ _ => hcon θ)
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, havg] at h1
    exact absurd h1 (not_lt.mpr (mul_le_mul_of_nonneg_left hsumnu (Nat.cast_nonneg _)))
  -- the finite sums for these translations
  set g : Fin 3 → ℤ → ℝ := fun i => G (ps i) (W i) (m0 i) (nn i) (θ i) with hg
  have hg0 : ∀ i z, 0 ≤ g i z := fun i z => G_nonneg _ _ _ _ _ _
  set T : Fin 3 → ℝ := fun i => ∑ x ∈ range n, g i x with hT
  set q : Fin 3 → ℕ := fun i => qq (ps i) (m0 i + nn i) with hq
  have hqpos : ∀ i, (0:ℝ) < q i := fun i => by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (qq (ps i) (m0 i + nn i)))
  have hgper : ∀ i, Per (q i) (g i) := fun i => G_per _ _ _ _ _
  have hnq : ∀ i, 3 / 4 * (n:ℝ) ≤ (n:ℝ) - q i := by
    intro i
    have h1 : 4 * q i ≤ n := by
      have := hqmax i
      simp only [hq]; omega
    have h2 : (4:ℝ) * q i ≤ n := by exact_mod_cast h1
    linarith
  set S : Fin 3 → ℝ := fun i => SS (ps i) (W i) (m0 i) (nn i) (θ i) with hS
  have hSZ : ∀ i, ZZ (ps i) (W i) (m0 i) (nn i) ≤ 2 * S i := by
    intro i
    have h := (mass_lower (ps i) (W i) (m0 i) (hps i) (hseed i) (nn i) (θ i)).2
    have h0 := s_nonneg (W i 0)
    have h1 : ZZ (ps i) (W i) (m0 i) (nn i) * (1 / 2)
        ≤ ZZ (ps i) (W i) (m0 i) (nn i) * (1 / 2 + 8 * s / 2 ^ (m0 i + nn i)) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (hZ i _).le
    have h2 := le_trans h1 h
    simp only [hS]; linarith
  have hSpos : ∀ i, 0 < S i := fun i => by
    have := hSZ i
    have := hZ i (nn i)
    linarith
  have hTS : ∀ i, ((n:ℝ) - q i) / q i * S i ≤ T i := fun i => by
    haveI : NeZero (q i) := ⟨by simp only [hq]; exact NeZero.ne _⟩
    exact blocks_le_sum (hgper i) (hg0 i) n
  have hTpos : ∀ i, 0 < T i := fun i => by
    refine lt_of_lt_of_le (mul_pos (div_pos ?_ (hqpos i)) (hSpos i)) (hTS i)
    have := hnq i
    linarith
  set CI : Fin 3 → ℤ → ℝ := fun i h => ∑ x ∈ range n,
    if 0 ≤ (x:ℤ) + h ∧ (x:ℤ) + h < n then g i x * g i ((x:ℤ) + h) else 0 with hCI
  have hCI0 : ∀ i h, 0 ≤ CI i h := by
    intro i h
    refine Finset.sum_nonneg fun x _ => ?_
    split_ifs
    · exact mul_nonneg (hg0 _ _) (hg0 _ _)
    · exact le_rfl
  have hCIle : ∀ i, ∀ h ∈ Finset.Ioo (-(n:ℤ)) n,
      CI i h ≤ ((ℓ - h.natAbs : ℕ) : ℝ) * (CC (ps i) (W i) (m0 i) (nn i) (θ i) h / q i) := by
    intro i h hh
    rw [Finset.mem_Ioo] at hh
    haveI : NeZero (q i) := ⟨by simp only [hq]; exact NeZero.ne _⟩
    set lo : ℕ := (-h).toNat with hlo
    set len : ℕ := n - h.natAbs with hlen
    set f : ℤ → ℝ := fun z => g i z * g i (z + h) with hf
    have hfper : Per (q i) f := per_prod (hgper i) h
    have hf0 : ∀ z, 0 ≤ f z := fun z => mul_nonneg (hg0 _ _) (hg0 _ _)
    have e : CI i h = ∑ x ∈ range len, f ((x:ℤ) + lo) := by
      simp only [hCI]
      rw [← Finset.sum_filter]
      have hset : (range n).filter (fun x : ℕ => 0 ≤ (x:ℤ) + h ∧ (x:ℤ) + h < n)
          = (range len).image (fun x => x + lo) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
        constructor
        · rintro ⟨h1, h2, h3⟩
          exact ⟨x - lo, by omega, by omega⟩
        · rintro ⟨y, hy, rfl⟩
          omega
      rw [hset, Finset.sum_image (fun a _ b _ h => Nat.add_right_cancel h)]
      exact Finset.sum_congr rfl fun x _ => by simp only [hf]; push_cast; rfl
    rw [e]
    refine le_trans (sum_le_blocks hfper hf0 lo len) ?_
    have hC : PS (q i) f = CC (ps i) (W i) (m0 i) (nn i) (θ i) h := rfl
    rw [hC]
    have h1 : len + q i ≤ ℓ - h.natAbs := by
      have h2 := hqmax i
      have h3 : q i ≤ Qmax R ps X := h2
      omega
    have h4 : (len:ℝ) + q i ≤ ((ℓ - h.natAbs : ℕ) : ℝ) := by exact_mod_cast h1
    have e2 : ((ℓ - h.natAbs : ℕ) : ℝ) * (CC (ps i) (W i) (m0 i) (nn i) (θ i) h / q i)
        = ((ℓ - h.natAbs : ℕ) : ℝ) / q i * CC (ps i) (W i) (m0 i) (nn i) (θ i) h := by ring
    rw [e2]
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right h4 (hqpos i).le)
      (CC_nonneg _ _ _ _ _ _)
  have hCcc : ∀ i h, CC (ps i) (W i) (m0 i) (nn i) (θ i) h / q i
      ≤ 64 / 9 * cc (ps i) (W i) (m0 i) (nn i) (θ i) h * T i ^ 2 / n ^ 2 := by
    intro i h
    set Z := ZZ (ps i) (W i) (m0 i) (nn i) with hZdef
    have hZp : 0 < Z := hZ i _
    set c := cc (ps i) (W i) (m0 i) (nn i) (θ i) h with hc
    have hc0 : 0 ≤ c := cc_nonneg _ _ _ _ _ _
    have e : CC (ps i) (W i) (m0 i) (nn i) (θ i) h / q i = c * (Z ^ 2 / q i ^ 2) := by
      have h1 : c = (q i : ℝ) * CC (ps i) (W i) (m0 i) (nn i) (θ i) h / Z ^ 2 := rfl
      rw [h1]
      have := (hqpos i).ne'
      have := hZp.ne'
      field_simp
    have hSq : S i / q i ≤ 4 / 3 * T i / n := by
      have h1 := hTS i
      have h2 : 3 / 4 * (n:ℝ) / q i * S i ≤ T i :=
        le_trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (hnq i) (hqpos i).le)
          (hSpos i).le) h1
      rw [le_div_iff₀ hnr]
      have e3 : 3 / 4 * (n:ℝ) / q i * S i = 3 / 4 * (S i / q i * n) := by ring
      linarith
    have hZq : Z / q i ≤ 8 / 3 * T i / n := by
      have h1 : Z / q i ≤ 2 * (S i / q i) := by
        have h2 := div_le_div_of_nonneg_right (hSZ i) (hqpos i).le
        rwa [mul_div_assoc] at h2
      have e3 : 8 / 3 * T i / n = 2 * (4 / 3 * T i / n) := by ring
      linarith
    have hsq : Z ^ 2 / q i ^ 2 ≤ (8 / 3 * T i / n) ^ 2 := by
      rw [← div_pow]
      exact pow_le_pow_left₀ (div_nonneg hZp.le (hqpos i).le) hZq 2
    rw [e]
    refine le_trans (mul_le_mul_of_nonneg_left hsq hc0) (le_of_eq ?_)
    ring
  have hsumCI : ∑ h ∈ Finset.Ioo (-(n:ℤ)) n, ∏ i, CI i h
      ≤ (64 / 9) ^ 3 * (∏ i, T i) ^ 2 / n ^ 6 * Y θ := by
    simp only [hY]
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun h hh => ?_
    have h1 : ∏ i, CI i h ≤ ∏ i, (((ℓ - h.natAbs : ℕ) : ℝ)
        * (64 / 9 * cc (ps i) (W i) (m0 i) (nn i) (θ i) h * T i ^ 2 / n ^ 2)) :=
      Finset.prod_le_prod₀ (fun i _ => hCI0 i h) (fun i _ => le_trans (hCIle i h hh)
        (mul_le_mul_of_nonneg_left (hCcc i h) (Nat.cast_nonneg _)))
    refine le_trans h1 (le_of_eq ?_)
    simp only [Fin.prod_univ_three]
    ring
  have hcount := shifts_count n g hg0
  set P := Fintype.piFinset (fun _ : Fin 3 => range n) with hP
  set P' := P.filter (fun x => ∏ i, g i (x i) ≠ 0) with hP'
  set D : (Fin 3 → ℕ) → Fin 2 → ℤ := fun x => ![(x 0 : ℤ) - x 1, (x 0 : ℤ) - x 2] with hD
  set Vs := P'.image D with hVs
  have hTT : ∏ i, ∑ x ∈ range n, g i x = ∏ i, T i := rfl
  rw [hTT] at hcount
  have hprodT : 0 < ∏ i, T i := Finset.prod_pos fun i _ => hTpos i
  have hmain : (n:ℝ) ^ 2 ≤ K * V0 ps W m0 N X * Vs.card := by
    have h1 : (∏ i, T i) ^ 2
        ≤ Vs.card * ((64 / 9) ^ 3 * (∏ i, T i) ^ 2 / n ^ 6
            * (6 * ℓ ^ 4 * (Mmass * V0 ps W m0 N X))) := by
      refine le_trans hcount (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      refine le_trans hsumCI (mul_le_mul_of_nonneg_left hθ ?_)
      exact div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (pow_nonneg hnr.le _)
    have hV0n : 0 ≤ V0 ps W m0 N X := by
      unfold V0
      exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
        (Finset.sum_nonneg fun h _ => mul_nonneg (hFPD.1 h) (hkp0 h))
    have h2 : (n:ℝ) ^ 6 ≤ Vs.card * ((64 / 9) ^ 3 * (6 * ℓ ^ 4 * (Mmass * V0 ps W m0 N X))) := by
      have e : (Vs.card:ℝ) * ((64 / 9) ^ 3 * (∏ i, T i) ^ 2 / n ^ 6
            * (6 * ℓ ^ 4 * (Mmass * V0 ps W m0 N X)))
          = (∏ i, T i) ^ 2 * (Vs.card * ((64 / 9) ^ 3 * (6 * ℓ ^ 4 * (Mmass * V0 ps W m0 N X)))
              / n ^ 6) := by ring
      rw [e] at h1
      have h3 : (1:ℝ) ≤ Vs.card * ((64 / 9) ^ 3 * (6 * ℓ ^ 4 * (Mmass * V0 ps W m0 N X)))
          / n ^ 6 := by
        refine le_of_mul_le_mul_left ?_ (pow_pos hprodT 2)
        rwa [mul_one]
      rwa [le_div_iff₀ (pow_pos hnr 6), one_mul] at h3
    have hℓ4 : (ℓ:ℝ) ^ 4 ≤ (5 / 4) ^ 4 * n ^ 4 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hℓr.le hℓn 4
    have h4 : (n:ℝ) ^ 4 * n ^ 2 ≤ n ^ 4 * (K * V0 ps W m0 N X * Vs.card) := by
      have e : (n:ℝ) ^ 4 * n ^ 2 = n ^ 6 := by ring
      rw [e]
      refine le_trans h2 ?_
      have h5 : (Vs.card:ℝ) * ((64 / 9) ^ 3 * (6 * ℓ ^ 4 * (Mmass * V0 ps W m0 N X)))
          ≤ Vs.card * ((64 / 9) ^ 3 * (6 * ((5 / 4) ^ 4 * n ^ 4) * (Mmass * V0 ps W m0 N X))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hℓ4 (by norm_num))
            (mul_nonneg hMpos.le hV0n)) (by positivity)) (Nat.cast_nonneg _)
      refine le_trans h5 (le_of_eq ?_)
      rw [hK]; ring
    exact le_of_mul_le_mul_left h4 (pow_pos hnr 4)
  -- the shifts and the witnesses
  obtain ⟨x0, hx0⟩ : P'.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h
    have hVs0 : Vs.card = 0 := by rw [hVs, h]; simp
    rw [hVs0, Nat.cast_zero, mul_zero] at hmain
    exact absurd hmain (not_le.mpr (pow_pos hnr 2))
  set Sset := Vs.image (fun v => v - D x0) with hSset
  have hScard : Sset.card = Vs.card :=
    Finset.card_image_of_injective _ (sub_left_injective)
  have hwit : ∀ w ∈ Sset, ∃ x ∈ P', w = D x - D x0 := by
    intro w hw
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hw
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hv
    exact ⟨x, hx, rfl⟩
  choose! xw hxw hxeq using hwit
  have hin : ∀ x ∈ P', (∀ i, x i ≤ X) ∧ (∀ i, g i (x i) ≠ 0) := by
    intro x hx
    rw [hP', Finset.mem_filter, hP, Fintype.mem_piFinset] at hx
    refine ⟨fun i => ?_, fun i => Finset.prod_ne_zero_iff.mp hx.2 i (Finset.mem_univ i)⟩
    have := Finset.mem_range.mp (hx.1 i)
    omega
  have hsmall : ∀ x ∈ P', ∀ i : Fin 3,
      TwoPrimesEffective.Small (ps i) (2 * R) ((x i : ℤ) - x0 i) := by
    intro x hx i k
    have h2R : 0 < 2 * R := by linarith
    obtain ⟨hxX, hxg⟩ := hin x hx
    obtain ⟨haX, hag⟩ := hin x0 hx0
    have ecast : ((ps i : ℝ)) ^ (k ^ 2) = (qq (ps i) k : ℝ) := by
      unfold qq; push_cast; rfl
    rw [ecast]
    rcases Nat.eq_zero_or_pos k with hk0 | hkpos
    · have e1 : qq (ps i) k = 1 := by rw [hk0]; simp [qq]
      rw [e1, Nat.cast_one, div_one, round_intCast, sub_self, abs_zero]
      exact h2R
    by_cases hkM : k ≤ MM R ps i X
    · obtain ⟨c, hc⟩ := offsets (ps i) (W i) (m0 i) (nn i) (θ i)
      have hk : k ∈ Finset.Icc 1 (m0 i + nn i) := by
        rw [Finset.mem_Icc, hlev]; exact ⟨hkpos, hkM⟩
      exact window_close (W i k) (qq (ps i) k) _ _ (c k) (hc _ (hxg i) k hk) (hc _ (hag i) k hk)
    · have hbig := not_le.mp (hMmax i k (not_le.mp hkM))
      have hqk : (0:ℝ) < qq (ps i) k := by
        exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (qq (ps i) k))
      have habs : |(((x i : ℤ) - x0 i : ℤ) : ℝ)| ≤ X := by
        have h1 : |((x i : ℤ) - x0 i)| ≤ (X:ℤ) := by
          have := hxX i
          have := haX i
          rw [abs_le]; omega
        exact_mod_cast h1
      have h3 := round_le ((((x i : ℤ) - x0 i : ℤ) : ℝ) / qq (ps i) k) 0
      rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos hqk] at h3
      refine lt_of_le_of_lt h3 ?_
      rw [div_lt_iff₀ hqk]
      refine lt_of_le_of_lt habs (lt_trans hbig ?_)
      have e : 2 * R * (qq (ps i) k : ℝ) = qq (ps i) k * R + qq (ps i) k * R := by ring
      rw [e]
      have := mul_pos hqk hR
      linarith
  refine ⟨Sset, fun w => (xw w 0 : ℤ) - x0 0, ?_, ?_, ?_, ?_, ?_⟩
  · have h1 : (X:ℝ) ^ 2 ≤ (n:ℝ) ^ 2 := by
      refine pow_le_pow_left₀ (Nat.cast_nonneg _) ?_ 2
      exact_mod_cast (show X ≤ n by omega)
    rw [hScard]
    exact le_trans h1 hmain
  · intro w hw i
    have h1 := (hin (xw w) (hxw w hw)).1
    have h2 := (hin x0 hx0).1
    rw [hxeq w hw]
    have a0 := h1 0
    have a1 := h1 1
    have a2 := h1 2
    have b0 := h2 0
    have b1 := h2 1
    have b2 := h2 2
    fin_cases i
    · simp [hD]; rw [abs_le]; omega
    · simp [hD]; rw [abs_le]; omega
  · intro w hw
    have h1 := (hin (xw w) (hxw w hw)).1 0
    have h2 := (hin x0 hx0).1 0
    show |(xw w 0 : ℤ) - x0 0| ≤ _
    rw [abs_le]; omega
  · intro w hw
    exact hsmall (xw w) (hxw w hw) 0
  · intro w hw i
    have e : (xw w 0 : ℤ) - x0 0 - w i = (xw w i.succ : ℤ) - x0 i.succ := by
      have h := hxeq w hw
      have h' := congrFun h i
      fin_cases i
      · simp [hD] at h'
        show (xw w 0 : ℤ) - x0 0 - w 0 = (xw w 1 : ℤ) - x0 1
        omega
      · simp [hD] at h'
        show (xw w 0 : ℤ) - x0 0 - w 1 = (xw w 2 : ℤ) - x0 2
        omega
    show TwoPrimesEffective.Small (ps i.succ) (2 * R) ((xw w 0 : ℤ) - x0 0 - w i)
    rw [e]
    exact hsmall (xw w) (hxw w hw) i.succ

/-! ### The kernels as steps of the normalized convolution -/

/-- The kernel of a window at a modulus `q` dividing `N`, with its properties. -/
noncomputable def mkKer {N q : ℕ} [NeZero N] [NeZero q] (V : Window R s) (hq : q ∣ N)
    (hm : 1 / 2 ≤ mean V q) : Ker N (2 * s) where
  w := kerW V q N
  k := fun h => kk V q (ZMod.castHom hq (ZMod q) h)
  rep := rep_kernel V hq
  k_nonneg := fun _ => kk_nonneg _ _ _
  atom := by
    have h0 : emb q N (0 : ZMod q) = 0 := by simp [emb]
    have h1 := Finset.single_le_sum (s := (univ : Finset (ZMod q)))
      (f := fun r => if emb q N r = 0 then kap V q r else 0)
      (fun r _ => by
        split_ifs
        · exact kap_nonneg _ _ _
        · exact le_rfl) (Finset.mem_univ 0)
    simp only [h0, if_true] at h1
    rw [kap_zero V q (lt_of_lt_of_le (by norm_num : (0:ℝ) < 1 / 2) hm).ne'] at h1
    exact h1
  total := by
    have h := sum_kerW V (N := N) (q := q) (fun _ => 1)
    simp only [mul_one] at h
    have h' : ∑ z : ZMod N, kerW V q N z = ∑ r : ZMod q, kap V q r := by exact_mod_cast h
    rw [h']
    exact kap_total V q hm

/-- `V0` is the value at `0` of the convolution of `F_X` with any list of kernel steps whose
transforms multiply to `KP`.  The transform of `mkKer` is the factor `khat` of `KP`. -/
theorem V0_eq_Vf {N X : ℕ} [NeZero N] (hX : 1 ≤ 2 * (N / X)) {β : ℝ} (L : List (Ker N β))
    (hL : ∀ h, (L.map (fun K => K.k h)).prod = KP ps W m0 N X h) :
    V0 ps W m0 N X = Vf (tri (2 * (N / X))) L 0 := by
  rw [Vf_value hX L]
  unfold V0 cF
  congr 1
  exact Finset.sum_congr rfl fun h _ => by rw [hL]

end ThreePrimesSupportM24
