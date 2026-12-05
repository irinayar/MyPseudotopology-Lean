import LeanCheck.TwoPrimesReachedLower

/-!
# TwoPrimes: solutions for arbitrary targets, from above

For any targets `θ` the set of the numbers which solve the inequalities for arbitrarily large
heights has Hausdorff dimension at most `E / R`.  The subspace theorem is the **hypothesis**
`SubspaceThm`.
-/

namespace TwoPrimesFlag

open Finset Real Filter MeasureTheory TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio
open scoped ENNReal NNReal Topology

variable {s : ℕ}

lemma expAt_mono {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) {Y Y' : ℝ} (h : Y ≤ Y') (i : Fin s) :
    expAt l Y i ≤ expAt l Y' i := by
  have hlog : 0 < log (l i) := log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  exact Nat.floor_mono (div_le_div_of_nonneg_right h hlog.le)

lemma expAt_succ_le {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) {M : ℝ} (hM : 0 ≤ M) (i : Fin s) :
    expAt l (M + 1) i ≤ expAt l M i + 2 := by
  have h2 : (2 : ℝ) ≤ l i := by exact_mod_cast hl i
  have hlog : 0 < log (l i) := log_pos (by linarith)
  have h3 : 1 / log (l i) < 2 := by
    rw [div_lt_iff₀ hlog]
    have h4 : log 2 ≤ log (l i) := log_le_log two_pos h2
    have h5 := log_two_gt_d9
    linarith
  have h6 : M / log (l i) < (expAt l M i : ℝ) + 1 := Nat.lt_floor_add_one _
  have h7 : (M + 1) / log (l i) < ((expAt l M i + 3 : ℕ) : ℝ) := by
    rw [add_div]; push_cast; linarith
  have h8 := (Nat.floor_lt (div_nonneg (by linarith) hlog.le)).2 h7
  have h9 : expAt l (M + 1) i = ⌊(M + 1) / log (l i)⌋₊ := rfl
  omega

lemma expAt_pow_ge {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (M : ℝ) (i : Fin s) :
    exp M ≤ (l i : ℝ) ^ expAt l M i * l i := by
  have h2 : (2 : ℝ) ≤ l i := by exact_mod_cast hl i
  have hli : (0 : ℝ) < l i := by linarith
  have hlog : 0 < log (l i) := log_pos (by linarith)
  have h6 : M / log (l i) < (expAt l M i : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [div_lt_iff₀ hlog] at h6
  have e : (l i : ℝ) ^ expAt l M i * l i = exp (((expAt l M i : ℝ) + 1) * log (l i)) := by
    rw [add_mul, one_mul, exp_add, exp_nat_mul, exp_log hli]
  rw [e]
  exact exp_le_exp.2 h6.le

/-- Two solutions with the same exponents which are close are very close. -/
lemma cluster (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s) (hST : SubspaceThm (primes l))
    (θ : Fin s → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (R : ℝ) (hR : 1 < R) (E η : ℝ)
    (hlc : lamAll l ≤ E) (hη : 0 < η) (hEη : E + η < R)
    (hE : ∀ k, 2 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
      (∑ t, lamB l f t) - ((k : ℝ) - 1) * R ≤ E) :
    ∃ M1 : ℕ, ∀ M : ℕ, M1 ≤ M → ∀ ξ ξ' Y Y' : ℝ, (M : ℝ) ≤ Y → Y < M + 1 → (M : ℝ) ≤ Y' →
      Y' < M + 1 → (∀ i, expAt l Y' i = expAt l Y i) → Sol l θ C R Y ξ → Sol l θ C R Y' ξ' →
      |ξ - ξ'| ≤ exp (-((E + η) * (M + 1))) / 2 →
      |ξ - ξ'| ≤ 2 * C * (∑ i, (l i : ℝ)) * exp (-(R * M)) := by
  classical
  have hs0 : 0 < s := by omega
  have hR0 : 0 < R := by linarith
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  have hlc0 : 0 ≤ lamAll l := by
    rw [lamAll, dif_pos hne]; exact lam_nonneg l univ hne
  have hEη0 : 0 < E + η := by linarith
  set P : ℝ := ∑ i, (l i : ℝ) with hP
  have hPl : ∀ i, (l i : ℝ) ≤ P := fun i =>
    single_le_sum (f := fun i => (l i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ i)
  have hP0 : 0 < P := lt_of_lt_of_le
    (by exact_mod_cast (show 0 < l ⟨0, hs0⟩ by have := hl ⟨0, hs0⟩; omega)) (hPl ⟨0, hs0⟩)
  set i0 : Fin s := ⟨0, hs0⟩ with hi0
  obtain ⟨Y0, hsep⟩ := separated l hl hs hST 1 one_ne_zero R hR E η hlc hη hEη hE
    (4 * C * P * exp R) (by positivity) i0
  obtain ⟨M2, hM2⟩ : ∃ M2 : ℕ, ∀ M : ℕ, M2 ≤ M →
      4 * C * P * exp (E + η) * exp (-((R - E - η) * M)) ≤ 1 := by
    have h1 : Tendsto (fun M : ℕ => 4 * C * P * exp (E + η) * exp (-((R - E - η) * M))) atTop
        (𝓝 (4 * C * P * exp (E + η) * 0)) :=
      (tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop (by linarith))).const_mul _
    rw [mul_zero] at h1
    exact eventually_atTop.1 (h1.eventually_le_const one_pos)
  obtain ⟨M3, hM3⟩ := exists_nat_ge Y0
  refine ⟨max M2 M3, fun M hM ξ ξ' Y Y' hY1 hY2 hY1' hY2' hexp hS hS' hclose => ?_⟩
  have hM20 : M2 ≤ M := le_trans (le_max_left _ _) hM
  have hM30 : M3 ≤ M := le_trans (le_max_right _ _) hM
  have hM0 : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  set d := ξ - ξ' with hd
  choose z hz using hS
  choose z' hz' using hS'
  set γ : Fin s → ℚ := fun i => ((z i - z' i : ℤ) : ℚ) / ((l i : ℚ) ^ expAt l Y i) with hγ
  have hmono : ∀ W : ℝ, (M : ℝ) ≤ W → exp (-((R - 1) * W)) ≤ exp (-((R - 1) * M)) :=
    fun W hW => exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_left hW (by linarith)))
  have hdγ : ∀ i, |d - (γ i : ℝ)| ≤ 2 * C * P * exp (-(R * M)) := by
    intro i
    have hli : (0 : ℝ) < l i := by
      exact_mod_cast (show 0 < l i by have := hl i; omega)
    set a := (l i : ℝ) ^ expAt l Y i with ha
    have ha0 : 0 < a := pow_pos hli _
    have h1 := (hz i).trans (mul_le_mul_of_nonneg_left (hmono Y hY1) hC)
    have h2 := (hz' i).trans (mul_le_mul_of_nonneg_left (hmono Y' hY1') hC)
    rw [hexp i, ← ha] at h2
    rw [← ha] at h1
    have h3 : |a * d - ((z i - z' i : ℤ) : ℝ)| ≤ 2 * C * exp (-((R - 1) * M)) := by
      have e : a * d - ((z i - z' i : ℤ) : ℝ)
          = (a * ξ - θ i (expAt l Y i) - z i) - (a * ξ' - θ i (expAt l Y i) - z' i) := by
        rw [hd]; push_cast; ring
      rw [e]
      refine (abs_sub _ _).trans ?_
      have := add_le_add h1 h2
      linarith
    have h4 : (γ i : ℝ) = ((z i - z' i : ℤ) : ℝ) / a := by
      simp only [hγ, ha]; push_cast; rfl
    have h5 : exp M ≤ a * P := by
      have h6 := expAt_pow_ge hl (M : ℝ) i
      have h7 : (l i : ℝ) ^ expAt l (M : ℝ) i ≤ a :=
        pow_le_pow_right₀ (by linarith [show (2 : ℝ) ≤ l i by exact_mod_cast hl i])
          (expAt_mono hl hY1 i)
      exact h6.trans (mul_le_mul h7 (hPl i) hli.le ha0.le)
    have e : d - (γ i : ℝ) = (a * d - ((z i - z' i : ℤ) : ℝ)) / a := by
      rw [h4]; field_simp
    rw [e, abs_div, abs_of_pos ha0, div_le_iff₀ ha0]
    refine h3.trans ?_
    have e2 : exp (-((R - 1) * M)) = exp (-(R * M)) * exp M := by
      rw [← exp_add]; congr 1; ring
    rw [e2]
    have h8 := mul_le_mul_of_nonneg_left h5
      (show 0 ≤ 2 * C * exp (-(R * M)) by positivity)
    calc 2 * C * (exp (-(R * M)) * exp M) = 2 * C * exp (-(R * M)) * exp M := by ring
      _ ≤ 2 * C * exp (-(R * M)) * (a * P) := h8
      _ = 2 * C * P * exp (-(R * M)) * a := by ring
  have hlat : ∀ i, InLat (1 * l i ^ ⌊((M : ℝ) + 1) / log (l i)⌋₊) (γ i) := by
    intro i
    have hle : expAt l Y i ≤ expAt l ((M : ℝ) + 1) i := expAt_mono hl hY2.le i
    obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le hle
    have hli : (l i : ℚ) ≠ 0 := by
      exact_mod_cast (show l i ≠ 0 by have := hl i; omega)
    refine ⟨(z i - z' i) * (l i : ℤ) ^ e, ?_⟩
    have he' : ⌊((M : ℝ) + 1) / log (l i)⌋₊ = expAt l Y i + e := he
    rw [one_mul, he']
    simp only [hγ]
    push_cast
    rw [pow_add]
    field_simp
  have hRM : exp (-(R * M)) = exp R * exp (-(R * ((M : ℝ) + 1))) := by
    rw [← exp_add]; congr 1; ring
  have hdiff : ∀ i j, |(γ i : ℝ) - γ j| ≤ 4 * C * P * exp R * exp (-(R * ((M : ℝ) + 1))) := by
    intro i j
    have h1 := abs_sub_le (γ i : ℝ) d (γ j : ℝ)
    rw [abs_sub_comm (γ i : ℝ) d] at h1
    have e : 4 * C * P * exp R * exp (-(R * ((M : ℝ) + 1)))
        = 2 * C * P * exp (-(R * M)) + 2 * C * P * exp (-(R * M)) := by
      rw [hRM]; ring
    rw [e]
    exact h1.trans (add_le_add (hdγ i) (hdγ j))
  have hsmall : |(γ i0 : ℝ)| ≤ exp (-((E + η) * ((M : ℝ) + 1))) := by
    have h1 : |(γ i0 : ℝ)| ≤ |d| + |d - (γ i0 : ℝ)| := by
      have := abs_sub_abs_le_abs_sub (γ i0 : ℝ) d
      rw [abs_sub_comm (γ i0 : ℝ) d] at this
      linarith
    have h2 : 2 * C * P * exp (-(R * M)) ≤ exp (-((E + η) * ((M : ℝ) + 1))) / 2 := by
      have h3 := hM2 M hM20
      have e : 4 * C * P * exp (-(R * M))
          = 4 * C * P * exp (E + η) * exp (-((R - E - η) * M))
            * exp (-((E + η) * ((M : ℝ) + 1))) := by
        rw [mul_assoc (4 * C * P * exp (E + η)), ← exp_add, mul_assoc (4 * C * P), ← exp_add]
        congr 2; ring
      have h4 := mul_le_mul_of_nonneg_right h3 (exp_pos (-((E + η) * ((M : ℝ) + 1)))).le
      rw [← e, one_mul] at h4
      linarith
    have h5 := hdγ i0
    linarith
  have hY0M : Y0 ≤ (M : ℝ) + 1 := by
    have h1 : (M3 : ℝ) ≤ M := by exact_mod_cast hM30
    linarith
  have hzero := hsep ((M : ℝ) + 1) hY0M γ hlat hdiff hsmall
  have h1 := hdγ i0
  rwa [hzero, Rat.cast_zero, sub_zero] at h1

set_option maxHeartbeats 1000000 in
/-- **The upper bound** `E / R`, for all targets. -/
theorem reached_upper (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (θ : Fin s → ℕ → ℝ) (C : ℝ) (hC : 0 ≤ C) (R : ℝ) (hR : 1 < R)
    (E : ℝ) (hlc : lamAll l ≤ E) (hE1 : E ≤ 1)
    (hE : ∀ k, 2 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
      (∑ t, lamB l f t) - ((k : ℝ) - 1) * R ≤ E) :
    dimH (Wset l θ C R) ≤ ENNReal.ofReal (E / R) := by
  classical
  have hs0 : 0 < s := by omega
  have hR0 : 0 < R := by linarith
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  have hlc0 : 0 ≤ lamAll l := by
    rw [lamAll, dif_pos hne]; exact lam_nonneg l univ hne
  have hE0 : 0 ≤ E := le_trans hlc0 hlc
  have key : ∀ η : ℝ, 0 < η → E + η < R →
      dimH (Wset l θ C R) ≤ ENNReal.ofReal ((E + η) / R) := by
    intro η hη hEη
    have hEη0 : 0 < E + η := by linarith
    obtain ⟨M1, hM1⟩ := cluster l hl hs hST θ C hC R hR E η hlc hη hEη hE
    set P : ℝ := ∑ i, (l i : ℝ) with hP
    have hP0 : 0 ≤ P := sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hm : ∀ m : ℤ, dimH (Wset l θ C R ∩ Set.Icc (m : ℝ) (m + 1))
        ≤ ENNReal.ofReal ((E + η) / R) := by
      intro m
      set w : ℕ → ℝ := fun M => exp (-((E + η) * ((M : ℝ) + 1))) / 2 with hw
      have hw0 : ∀ M, 0 < w M := fun M => div_pos (exp_pos _) two_pos
      set V : ℕ → Finset (Fin s → ℕ) := fun M =>
        Fintype.piFinset fun i => Finset.Icc (expAt l M i) (expAt l M i + 2) with hV
      set S : ℕ → (Fin s → ℕ) → ℕ → Set ℝ := fun M v j =>
        {ξ | (m : ℝ) + j * w M ≤ ξ ∧ ξ ≤ (m : ℝ) + (j + 1) * w M ∧
          ∃ Y : ℝ, (M : ℝ) ≤ Y ∧ Y < M + 1 ∧ (∀ i, expAt l Y i = v i) ∧ Sol l θ C R Y ξ} with hSdef
      set pick : ℕ → (Fin s → ℕ) → ℕ → ℝ := fun M v j =>
        if h : (S M v j).Nonempty then h.choose else 0 with hpick
      set T : ℕ → Finset ℝ := fun M =>
        (V M).biUnion fun v => (Finset.range (⌊1 / w M⌋₊ + 1)).image (pick M v) with hT
      refine dimH_le_of_covers (a := E + η) (b := R) (C := 3 ^ s * (3 * exp (E + η)))
        (D := 2 * C * P) hR0 hEη0.le (by positivity) (by positivity) T 0 (fun M _ => ?_)
        (fun N x hx => ?_)
      · have h1 : (T M).card ≤ (V M).card * (⌊1 / w M⌋₊ + 1) := by
          refine card_biUnion_le_card_mul _ _ _ fun v _ => ?_
          exact card_image_le.trans_eq (card_range _)
        have h2 : (V M).card = 3 ^ s := by
          simp only [hV, Fintype.card_piFinset, Nat.card_Icc]
          have e : ∀ i : Fin s, expAt l M i + 2 + 1 - expAt l M i = 3 := fun i => by omega
          simp only [e, prod_const, card_univ, Fintype.card_fin]
        rw [h2] at h1
        have h3 : ((T M).card : ℝ) ≤ 3 ^ s * ((⌊1 / w M⌋₊ : ℝ) + 1) := by
          exact_mod_cast h1
        have h4 := Nat.floor_le (div_nonneg zero_le_one (hw0 M).le)
        have h5 : 1 / w M = 2 * (exp (E + η) * exp ((E + η) * M)) := by
          simp only [hw]
          rw [← exp_add, one_div_div, div_eq_mul_inv, ← exp_neg, neg_neg]
          congr 2; ring
        have h6 : 1 ≤ exp (E + η) * exp ((E + η) * M) := by
          rw [← exp_add]
          exact one_le_exp (add_nonneg hEη0.le (mul_nonneg hEη0.le (Nat.cast_nonneg _)))
        refine h3.trans ?_
        have h7 : (⌊1 / w M⌋₊ : ℝ) + 1 ≤ 3 * exp (E + η) * exp ((E + η) * M) := by
          rw [h5] at h4 ⊢
          linarith
        refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans (le_of_eq ?_)
        ring
      · obtain ⟨hxW, hxm1, hxm2⟩ := hx
        obtain ⟨Y, hY, hS⟩ := hxW (((max N M1 : ℕ) : ℝ) + 1)
        have hY0 : 0 ≤ Y := le_trans (by positivity) hY
        set M := ⌊Y⌋₊ with hMdef
        have hMY : (M : ℝ) ≤ Y := Nat.floor_le hY0
        have hYM : Y < (M : ℝ) + 1 := Nat.lt_floor_add_one Y
        have hNM : max N M1 ≤ M := by
          refine Nat.le_floor (le_trans ?_ hY)
          linarith
        have hv : (fun i => expAt l Y i) ∈ V M := by
          refine Fintype.mem_piFinset.2 fun i => Finset.mem_Icc.2 ⟨expAt_mono hl hMY i, ?_⟩
          exact (expAt_mono hl hYM.le i).trans (expAt_succ_le hl (Nat.cast_nonneg M) i)
        set j := ⌊(x - m) / w M⌋₊ with hj
        have hxm0 : 0 ≤ (x - m) / w M := div_nonneg (by linarith) (hw0 M).le
        have hj1 : (j : ℝ) * w M ≤ x - m := by
          have := Nat.floor_le hxm0
          rwa [le_div_iff₀ (hw0 M)] at this
        have hj2 : x - m < ((j : ℝ) + 1) * w M := by
          have := Nat.lt_floor_add_one ((x - m) / w M)
          rwa [div_lt_iff₀ (hw0 M)] at this
        have hjr : j ∈ Finset.range (⌊1 / w M⌋₊ + 1) := by
          refine Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono ?_))
          exact div_le_div_of_nonneg_right (by linarith) (hw0 M).le
        have hxS : x ∈ S M (fun i => expAt l Y i) j :=
          ⟨by linarith, by linarith, Y, hMY, hYM, fun _ => rfl, hS⟩
        have hSne : (S M (fun i => expAt l Y i) j).Nonempty := ⟨x, hxS⟩
        set p := pick M (fun i => expAt l Y i) j with hp
        have hpS : p ∈ S M (fun i => expAt l Y i) j := by
          have e : p = hSne.choose := by simp only [hp, hpick, dif_pos hSne]
          rw [e]; exact hSne.choose_spec
        obtain ⟨hp1, hp2, Y', hY1', hY2', hexp, hS'⟩ := hpS
        have hxp : |x - p| ≤ w M := by
          rw [abs_le]; constructor <;> linarith [hxS.1, hxS.2.1]
        refine ⟨M, le_trans (le_max_left _ _) hNM, p, ?_, ?_⟩
        · exact mem_biUnion.2 ⟨_, hv, mem_image.2 ⟨j, hjr, rfl⟩⟩
        · exact hM1 M (le_trans (le_max_right _ _) hNM) x p Y Y' hMY hYM hY1' hY2' hexp hS hS' hxp
    have hcover : Wset l θ C R ⊆ ⋃ m : ℤ, Wset l θ C R ∩ Set.Icc (m : ℝ) (m + 1) := fun y hy =>
      Set.mem_iUnion.2 ⟨⌊y⌋, hy, Int.floor_le y, (Int.lt_floor_add_one y).le⟩
    refine (dimH_mono hcover).trans ?_
    rw [dimH_iUnion]
    exact iSup_le hm
  have hlim : Tendsto (fun η : ℝ => ENNReal.ofReal ((E + η) / R)) (𝓝[>] 0)
      (𝓝 (ENNReal.ofReal (E / R))) := by
    have h1 : Tendsto (fun η : ℝ => (E + η) / R) (𝓝 0) (𝓝 ((E + 0) / R)) :=
      (tendsto_const_nhds.add tendsto_id).div_const R
    rw [add_zero] at h1
    exact (ENNReal.continuous_ofReal.tendsto _).comp (h1.mono_left nhdsWithin_le_nhds)
  refine ge_of_tendsto hlim ?_
  filter_upwards [self_mem_nhdsWithin,
    nhdsWithin_le_nhds (eventually_lt_nhds (show (0 : ℝ) < R - E by linarith))] with η h1 h2
  exact key η h1 (by linarith)

end TwoPrimesFlag
