import LeanCheck.TwoPrimesNoCommonMany
import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# TwoPrimes: the upper bounds for the Hausdorff dimensions

For all bases and every `R > 1`: the set of the `ξ` which have, for every `ε > 0`, arbitrarily
late windows `(Y, R Y]` with at most `ε Y` digit changes (or non-zero digits) has Hausdorff
dimension at most `E / R`, where `E` is any upper bound of the numbers
`∑ λ(blocks) - (number of blocks - 1) R` over the divisions of the bases into blocks
(`dim_few_changes`, `dim_few_nonzero`).  In particular so have the sets of the numbers with
arbitrarily late empty windows (`dim_empty_changes`, `dim_empty_nonzero`).  These are the upper
bounds in Theorems 6.11 (c), 6.15 and 6.16 (c) of the article.

The subspace theorem is the **hypothesis** `SubspaceThm`.
-/

namespace TwoPrimesFlag

open Finset Real Filter MeasureTheory TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio
open scoped ENNReal NNReal Topology

/-- Coverings by `C e^(a M)` intervals of radius `D e^(-b M)`, used for arbitrarily large `M`,
give dimension at most `a / b`. -/
theorem dimH_le_of_covers {S : Set ℝ} {a b C D : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hC : 0 ≤ C)
    (hD : 0 ≤ D) (T : ℕ → Finset ℝ) (M0 : ℕ)
    (hcard : ∀ M, M0 ≤ M → ((T M).card : ℝ) ≤ C * exp (a * M))
    (hcover : ∀ N : ℕ, ∀ x ∈ S, ∃ M, N ≤ M ∧ ∃ c ∈ T M, |x - c| ≤ D * exp (-(b * M))) :
    dimH S ≤ ENNReal.ofReal (a / b) := by
  classical
  refine dimH_le fun d hd => ?_
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (le_of_not_gt fun hlt => ?_)
  have hd0 : (0 : ℝ) < d := lt_of_le_of_lt (div_nonneg ha hb.le) hlt
  have had : a - b * d < 0 := by
    rw [div_lt_iff₀ hb, mul_comm] at hlt
    linarith
  set q : ℝ≥0∞ := ENNReal.ofReal (exp (a - b * d)) with hq
  have hq1 : q < 1 := by
    rw [hq, ← ENNReal.ofReal_one]
    exact (ENNReal.ofReal_lt_ofReal_iff one_pos).2 (exp_lt_one_iff.2 had)
  set K : ℝ≥0∞ := ENNReal.ofReal (C * (2 * D) ^ (d : ℝ)) with hK
  set r : ℕ → ℝ≥0∞ := fun N => ENNReal.ofReal (2 * (D * exp (-(b * N)))) with hr
  have hrt : Tendsto r atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => 2 * (D * exp (-(b * N)))) atTop (nhds (2 * (D * 0))) :=
      ((tendsto_exp_neg_atTop_nhds_zero.comp
        (tendsto_natCast_atTop_atTop.const_mul_atTop hb)).const_mul D).const_mul 2
    rw [mul_zero, mul_zero] at h1
    have h2 := ENNReal.tendsto_ofReal h1
    rwa [ENNReal.ofReal_zero] at h2
  set t : ∀ N : ℕ, (Σ m : ℕ, ↥(T (max N M0 + m))) → Set ℝ := fun N p =>
    Set.Icc ((p.2 : ℝ) - D * exp (-(b * (max N M0 + p.1 : ℕ))))
      ((p.2 : ℝ) + D * exp (-(b * (max N M0 + p.1 : ℕ)))) with ht
  have hdiam : ∀ N p, Metric.ediam (t N p)
      = ENNReal.ofReal (2 * (D * exp (-(b * (max N M0 + p.1 : ℕ))))) := by
    intro N p
    rw [ht]
    dsimp only
    rw [Real.ediam_Icc]
    congr 1; ring
  have hsmall : ∀ N p, Metric.ediam (t N p) ≤ r N := by
    intro N p
    rw [hdiam, hr]
    refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) hD) two_pos.le)
    refine mul_le_mul_of_nonneg_left ?_ hb.le
    exact_mod_cast le_trans (le_max_left N M0) (Nat.le_add_right _ _)
  have hcov : ∀ N, S ⊆ ⋃ p, t N p := by
    intro N x hx
    obtain ⟨M, hM, c, hc, hxc⟩ := hcover (max N M0) x hx
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hM
    refine Set.mem_iUnion.2 ⟨⟨m, ⟨c, hc⟩⟩, ?_⟩
    have h1 := abs_sub_le_iff.1 hxc
    exact ⟨by dsimp only; linarith [h1.2], by dsimp only; linarith [h1.1]⟩
  have hsum : ∀ N, ∑' p, Metric.ediam (t N p) ^ (d : ℝ) ≤ K * q ^ (max N M0) * (1 - q)⁻¹ := by
    intro N
    rw [ENNReal.tsum_sigma']
    have hm : ∀ m : ℕ, ∑' c : ↥(T (max N M0 + m)), Metric.ediam (t N ⟨m, c⟩) ^ (d : ℝ)
        ≤ K * q ^ (max N M0) * q ^ m := by
      intro m
      set M : ℕ := max N M0 + m with hM
      have h1 : ∀ c : ↥(T M), Metric.ediam (t N ⟨m, c⟩) ^ (d : ℝ)
          = ENNReal.ofReal ((2 * (D * exp (-(b * M)))) ^ (d : ℝ)) := by
        intro c
        rw [hdiam, ENNReal.ofReal_rpow_of_nonneg (mul_nonneg two_pos.le
          (mul_nonneg hD (exp_pos _).le)) hd0.le]
      rw [tsum_congr h1, tsum_fintype, sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul,
        ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc,
        ← pow_add, ← hM, hq, ← ENNReal.ofReal_pow (exp_pos _).le, hK,
        ← ENNReal.ofReal_mul (mul_nonneg hC (rpow_nonneg (mul_nonneg two_pos.le hD) _))]
      refine ENNReal.ofReal_le_ofReal ?_
      have h2 : (2 * (D * exp (-(b * M)))) ^ (d : ℝ)
          = (2 * D) ^ (d : ℝ) * exp (-(b * M) * d) := by
        rw [← mul_assoc, mul_rpow (mul_nonneg two_pos.le hD) (exp_pos _).le, ← exp_mul]
      have h3 : exp (a * M) * exp (-(b * M) * d) = exp (a - b * d) ^ M := by
        rw [← exp_add, ← exp_nat_mul]
        congr 1; ring
      rw [h2, ← h3]
      calc ((T M).card : ℝ) * ((2 * D) ^ (d : ℝ) * exp (-(b * M) * d))
          ≤ (C * exp (a * M)) * ((2 * D) ^ (d : ℝ) * exp (-(b * M) * d)) :=
            mul_le_mul_of_nonneg_right (hcard M (le_trans (le_max_right _ _)
              (Nat.le_add_right _ _))) (mul_nonneg (rpow_nonneg (mul_nonneg two_pos.le hD) _)
              (exp_pos _).le)
        _ = C * (2 * D) ^ (d : ℝ) * (exp (a * M) * exp (-(b * M) * d)) := by ring
    refine (ENNReal.tsum_le_tsum hm).trans (le_of_eq ?_)
    rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  have hmax : Tendsto (fun N : ℕ => max N M0) atTop atTop :=
    tendsto_atTop_mono (fun N => le_max_left N M0) tendsto_id
  have hbound : Tendsto (fun N => K * q ^ (max N M0) * (1 - q)⁻¹) atTop (nhds 0) := by
    have h1 := (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq1).comp hmax
    have h2 := ENNReal.Tendsto.const_mul (a := K) h1 (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h2
    have h3 := ENNReal.Tendsto.mul_const (b := (1 - q)⁻¹) h2
      (Or.inr (ENNReal.inv_ne_top.2 (tsub_pos_of_lt hq1).ne'))
    rwa [zero_mul] at h3
  have h4 : μH[(d : ℝ)] S ≤ 0 := by
    refine (Measure.hausdorffMeasure_le_liminf_tsum (d : ℝ) S r hrt t
      (Eventually.of_forall hsmall) (Eventually.of_forall hcov)).trans ?_
    refine (liminf_le_liminf (Eventually.of_forall hsum)).trans (le_of_eq hbound.liminf_eq)
  rw [nonpos_iff_eq_zero] at h4
  rw [h4] at hd
  exact ENNReal.zero_ne_top hd

variable {s : ℕ}

/-- **Separation.**  Two families of approximations which differ little among themselves have
first entries which are equal or `e^(-(E + η) Y)` apart. -/
theorem separated (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (L : ℕ) (hL : L ≠ 0) (R : ℝ) (hR : 1 < R) (E η : ℝ)
    (hlc : lamAll l ≤ E) (hη : 0 < η) (hEη : E + η < R)
    (hE : ∀ k, 2 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
      (∑ t, lamB l f t) - ((k : ℝ) - 1) * R ≤ E)
    (P : ℝ) (hP : 0 ≤ P) (i0 : Fin s) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ γ : Fin s → ℚ,
      (∀ i, InLat (L * l i ^ ⌊Y / log (l i)⌋₊) (γ i)) →
      (∀ i j, |(γ i : ℝ) - γ j| ≤ P * exp (-(R * Y))) →
      |(γ i0 : ℝ)| ≤ exp (-((E + η) * Y)) → γ i0 = 0 := by
  classical
  by_contra hcon
  push Not at hcon
  have hs0 : 0 < s := by omega
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hlc0 : 0 ≤ lamAll l := by
    rw [lamAll, dif_pos hne]; exact lam_nonneg l univ hne
  have hEη0 : 0 < E + η := by linarith
  choose Y hY γ hlat hdiff hsm hne0 using fun n : ℕ => hcon (n : ℝ)
  have hYt : Tendsto Y atTop atTop := tendsto_atTop_mono hY tendsto_natCast_atTop_atTop
  have hY0 : ∀ n, 0 ≤ Y n := fun n => le_trans (Nat.cast_nonneg n) (hY n)
  -- not all entries are equal, from some index on
  have hallne : ∀ᶠ n in atTop, ∃ i j, γ n i ≠ γ n j := by
    have h1 : ∀ᶠ n in atTop, (L : ℝ) * exp (-(η * Y n)) < 1 := by
      have h2 : Tendsto (fun n => (L : ℝ) * exp (-(η * Y n))) atTop (nhds ((L : ℝ) * 0)) :=
        (tendsto_exp_neg_atTop_nhds_zero.comp (hYt.const_mul_atTop hη)).const_mul _
      rw [mul_zero] at h2
      exact h2.eventually_lt_const one_pos
    filter_upwards [h1] with n hn
    by_contra hall
    push Not at hall
    have hcommon : InLat (L * gAll l (Y n)) (γ n i0) :=
      common_inLat hs0 L (Y n) fun i => by rw [hall i0 i]; exact hlat n i
    obtain ⟨z, hz⟩ := hcommon
    have hg0 : 0 < gAll l (Y n) := gcdA_pos hl univ hne (Y n)
    have hz0 : z ≠ 0 := by
      intro h
      rw [h, Int.cast_zero, mul_eq_zero] at hz
      rcases hz with h2 | h2
      · exact hne0 n h2
      · exact (mul_ne_zero hL hg0.ne') (by exact_mod_cast h2)
    have h3 : (1 : ℝ) ≤ |(γ n i0 : ℝ)| * ((L : ℝ) * gAll l (Y n)) := by
      have h4 : (γ n i0 : ℝ) * ((L : ℝ) * gAll l (Y n)) = (z : ℝ) := by
        have h5 : ((γ n i0 * ((L * gAll l (Y n) : ℕ) : ℚ) : ℚ) : ℝ) = ((z : ℚ) : ℝ) := by rw [hz]
        push_cast at h5 ⊢
        exact h5
      have h6 : |(γ n i0 : ℝ) * ((L : ℝ) * gAll l (Y n))| = |(z : ℝ)| := by rw [h4]
      rw [abs_mul, abs_of_nonneg (mul_nonneg hLR.le (Nat.cast_nonneg _))] at h6
      rw [h6]
      exact_mod_cast Int.one_le_abs hz0
    have h7 : |(γ n i0 : ℝ)| * ((L : ℝ) * gAll l (Y n))
        ≤ exp (-((E + η) * Y n)) * ((L : ℝ) * exp (lamAll l * Y n)) :=
      mul_le_mul (hsm n) (mul_le_mul_of_nonneg_left (gAll_le hl hs0 (hY0 n)) hLR.le)
        (mul_nonneg hLR.le (Nat.cast_nonneg _)) (exp_pos _).le
    have h8 : exp (-((E + η) * Y n)) * ((L : ℝ) * exp (lamAll l * Y n))
        ≤ (L : ℝ) * exp (-(η * Y n)) := by
      have e : exp (-((E + η) * Y n)) * ((L : ℝ) * exp (lamAll l * Y n))
          = (L : ℝ) * exp (-((E + η) * Y n) + lamAll l * Y n) := by rw [exp_add]; ring
      rw [e]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hLR.le
      have := mul_le_mul_of_nonneg_right hlc (hY0 n)
      have e2 : -((E + η) * Y n) = -(E * Y n) - η * Y n := by ring
      linarith
    linarith
  obtain ⟨N, hN⟩ := eventually_atTop.1 hallne
  -- pass to the indices from `N` on
  set Y' : ℕ → ℝ := fun n => Y (n + N) with hY'
  set γ' : ℕ → Fin s → ℚ := fun n => γ (n + N) with hγ'
  have hY't : Tendsto Y' atTop atTop := hYt.comp (tendsto_add_atTop_nat N)
  have hY'0 : ∀ n, 0 ≤ Y' n := fun n => hY0 _
  set Mm : ℕ → ℝ := fun n => P * exp (-(R * Y' n)) with hMm
  set Γ : ℕ → ℝ := fun n => (1 + P) * exp (-((E + η) * Y' n)) with hΓ
  have hexp : ∀ n, exp (-(R * Y' n)) ≤ exp (-((E + η) * Y' n)) := fun n =>
    exp_le_exp.2 (neg_le_neg (mul_le_mul_of_nonneg_right hEη.le (hY'0 n)))
  have hΓb : ∀ n i, |(γ' n i : ℝ)| ≤ Γ n := by
    intro n i
    have h1 := hdiff (n + N) i i0
    have h2 := hsm (n + N)
    have h3 := abs_sub_abs_le_abs_sub (γ (n + N) i : ℝ) (γ (n + N) i0)
    have h4 := mul_le_mul_of_nonneg_left (hexp n) hP
    have e : Γ n = exp (-((E + η) * Y' n)) + P * exp (-((E + η) * Y' n)) := by
      simp only [hΓ]; ring
    show |(γ (n + N) i : ℝ)| ≤ Γ n
    rw [e]
    simp only [hY'] at h4 ⊢
    linarith
  have hMmb : ∀ n i j, |(γ' n i : ℝ) - γ' n j| ≤ Mm n := fun n i j => hdiff (n + N) i j
  have hΓC : ∀ n, Γ n ≤ 1 + P := by
    intro n
    have h1 : exp (-((E + η) * Y' n)) ≤ 1 :=
      exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hEη0.le (hY'0 n)))
    exact le_trans (mul_le_mul_of_nonneg_left h1 (by linarith)) (le_of_eq (mul_one _))
  have hγne : ∀ n, ∃ i j, γ' n i ≠ γ' n j := fun n => hN (n + N) (Nat.le_add_left _ _)
  have hrel : ∀ c : Fin s → ℚ, (∃ᶠ n in atTop, ∑ t, c t * γ' n t = 0) → ∑ t, c t = 0 := by
    intro c hc
    by_contra hsum
    set σ : ℝ := |((∑ t, c t : ℚ) : ℝ)| with hσ
    have hσ0 : 0 < σ := abs_pos.2 (by exact_mod_cast hsum)
    set A : ℝ := ∑ t, |(c t : ℝ)| with hA
    have hA0 : 0 ≤ A := sum_nonneg fun _ _ => abs_nonneg _
    set B : ℝ := A * P / σ + P with hB
    have hB0 : 0 ≤ B := by
      have h1 : 0 ≤ A * P / σ := div_nonneg (mul_nonneg hA0 hP) hσ0.le
      rw [hB]; linarith
    have htend : Tendsto (fun n => exp (-((R - 1) * Y' n))) atTop (nhds 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (hY't.const_mul_atTop (by linarith))
    have hsmall : ∀ᶠ n in atTop, exp (-((R - 1) * Y' n)) < 1 / ((B + 1) * L) :=
      htend.eventually_lt_const (one_div_pos.2 (mul_pos (by linarith) hLR))
    obtain ⟨n, hn, hnsmall⟩ := (hc.and_eventually hsmall).exists
    have hall : ∀ t, |(γ' n t : ℝ)| ≤ B * exp (-(R * Y' n)) := by
      intro t
      have h1 : (γ' n i0 : ℝ) * ((∑ t, c t : ℚ) : ℝ)
          = ∑ t, (c t : ℝ) * ((γ' n i0 : ℝ) - γ' n t) := by
        have h2 : ∑ t, (c t : ℝ) * (γ' n t : ℝ) = 0 := by exact_mod_cast hn
        rw [Rat.cast_sum, mul_sum]
        simp only [mul_sub, sum_sub_distrib, h2, sub_zero]
        exact sum_congr rfl fun t _ => by ring
      have h3 : |(γ' n i0 : ℝ)| * σ ≤ A * Mm n := by
        rw [hσ, ← abs_mul, h1, hA, sum_mul]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hMmb n i0 t) (abs_nonneg _)
      have h4 : |(γ' n i0 : ℝ)| ≤ A * Mm n / σ := (le_div_iff₀ hσ0).2 h3
      have h5 : |(γ' n t : ℝ)| ≤ |(γ' n i0 : ℝ)| + Mm n := by
        have h6 := hMmb n t i0
        have h7 := abs_sub_abs_le_abs_sub (γ' n t : ℝ) (γ' n i0)
        linarith
      have e : B * exp (-(R * Y' n)) = A * Mm n / σ + Mm n := by
        simp only [hB, hMm]; ring
      linarith
    have hzero : ∀ t, γ' n t = 0 := by
      intro t
      by_contra h0
      have h1 := lattice_low (hl t) hL (hY'0 n) (hlat (n + N) t) h0
      have h2 := h1.trans (hall t)
      have h3 : exp (-(R * Y' n)) = exp (-Y' n) * exp (-((R - 1) * Y' n)) := by
        rw [← exp_add]; congr 1; ring
      rw [h3, div_le_iff₀ hLR] at h2
      have h4 : (1 : ℝ) ≤ B * exp (-((R - 1) * Y' n)) * L := by
        have h5 : exp (-Y' n) * 1 ≤ exp (-Y' n) * (B * exp (-((R - 1) * Y' n)) * L) := by
          rw [mul_one]
          refine h2.trans (le_of_eq ?_)
          ring
        exact le_of_mul_le_mul_left h5 (exp_pos _)
      have h6 : B * exp (-((R - 1) * Y' n)) * L < 1 := by
        have h7 : exp (-((R - 1) * Y' n)) * ((B + 1) * L) < 1 :=
          (lt_div_iff₀ (mul_pos (by linarith) hLR)).1 hnsmall
        have h8 : B * exp (-((R - 1) * Y' n)) * L ≤ exp (-((R - 1) * Y' n)) * ((B + 1) * L) := by
          have h9 : 0 ≤ exp (-((R - 1) * Y' n)) * L := mul_nonneg (exp_pos _).le hLR.le
          nlinarith
        linarith
      linarith
    obtain ⟨a, b, hab⟩ := hγne n
    exact hab (by rw [hzero a, hzero b])
  obtain ⟨M, hMi, k, hk, f, hf, hbound⟩ :=
    flag l hl hs0 hST L hL Y' hY't γ' (fun n => hlat (n + N)) Γ Mm (1 + P) hΓb hMmb hΓC hγne hrel
  have hfin : ∀ᶠ n in atTop, (1 + P) * P ^ (k - 1) * exp (-(η / 2 * Y' n)) < 1 := by
    have h2 : Tendsto (fun n => (1 + P) * P ^ (k - 1) * exp (-(η / 2 * Y' n))) atTop
        (nhds ((1 + P) * P ^ (k - 1) * 0)) :=
      (tendsto_exp_neg_atTop_nhds_zero.comp (hY't.const_mul_atTop (half_pos hη))).const_mul _
    rw [mul_zero] at h2
    exact h2.eventually_lt_const one_pos
  have hfreq : ∃ᶠ n in atTop, n ∈ M := Nat.frequently_atTop_iff_infinite.2 hMi
  obtain ⟨n, hnM, h1, h2⟩ :=
    (hfreq.and_eventually ((hbound (η / 2) (half_pos hη)).and hfin)).exists
  have h3 := h1 hnM
  have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have e : Γ n * Mm n ^ (k - 1) * exp ((∑ t, lamB l f t) * Y' n)
      = (1 + P) * P ^ (k - 1)
        * exp (((∑ t, lamB l f t) - ((k : ℝ) - 1) * R - (E + η)) * Y' n) := by
    have e2 : exp (((∑ t, lamB l f t) - ((k : ℝ) - 1) * R - (E + η)) * Y' n)
        = exp (-((E + η) * Y' n)) * exp (-(R * Y' n)) ^ (k - 1)
          * exp ((∑ t, lamB l f t) * Y' n) := by
      rw [← exp_nat_mul, ← exp_add, ← exp_add, hk1]
      congr 1; ring
    rw [e2]
    simp only [hΓ, hMm]
    rw [mul_pow]
    ring
  rw [e] at h3
  have h4 : exp (((∑ t, lamB l f t) - ((k : ℝ) - 1) * R - (E + η)) * Y' n)
      ≤ exp (-(η * Y' n)) := by
    refine exp_le_exp.2 ?_
    have h5 := hE k hk f hf
    have h6 : ((∑ t, lamB l f t) - ((k : ℝ) - 1) * R - (E + η)) * Y' n ≤ (-η) * Y' n :=
      mul_le_mul_of_nonneg_right (by linarith) (hY'0 n)
    linarith
  have h7 := h3.trans (mul_le_mul_of_nonneg_left h4
    (mul_nonneg (by linarith) (pow_nonneg hP _)))
  have h8 : exp (-(η / 2 * Y' n)) = exp (-(η / 2) * Y' n) * 1 := by rw [mul_one]; congr 1; ring
  have h9 : exp (-(η * Y' n)) = exp (-(η / 2) * Y' n) * exp (-(η / 2 * Y' n)) := by
    rw [← exp_add]; congr 1; ring
  rw [h9] at h7
  have h10 : exp (-(η / 2) * Y' n) * 1
      ≤ exp (-(η / 2) * Y' n) * ((1 + P) * P ^ (k - 1) * exp (-(η / 2 * Y' n))) := by
    rw [mul_one]
    refine h7.trans (le_of_eq ?_)
    ring
  have h11 := le_of_mul_le_mul_left h10 (exp_pos _)
  linarith

/-- A set of real numbers in an interval of length `B`, whose distinct members are more than `w`
apart, is finite and has at most `B / w + 1` members. -/
lemma card_separated {V : Set ℝ} {a B w : ℝ} (hw : 0 < w) (hB : 0 ≤ B)
    (hV : ∀ x ∈ V, a ≤ x ∧ x ≤ a + B) (hsep : ∀ x ∈ V, ∀ y ∈ V, |x - y| ≤ w → x = y) :
    ∃ F : Finset ℝ, (∀ x ∈ V, x ∈ F) ∧ (F.card : ℝ) ≤ B / w + 1 := by
  classical
  set f : ℝ → ℕ := fun x => ⌊(x - a) / w⌋₊ with hf
  have hinj : Set.InjOn f V := by
    intro x hx y hy hxy
    refine hsep x hx y hy ?_
    have hx0 : 0 ≤ (x - a) / w := div_nonneg (by linarith [(hV x hx).1]) hw.le
    have hy0 : 0 ≤ (y - a) / w := div_nonneg (by linarith [(hV y hy).1]) hw.le
    have h1 := Nat.floor_le hx0
    have h2 := Nat.lt_floor_add_one ((x - a) / w)
    have h3 := Nat.floor_le hy0
    have h4 := Nat.lt_floor_add_one ((y - a) / w)
    have e : (⌊(x - a) / w⌋₊ : ℝ) = (⌊(y - a) / w⌋₊ : ℝ) := by exact_mod_cast hxy
    have h5 : |(x - a) / w - (y - a) / w| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    have e2 : (x - a) / w - (y - a) / w = (x - y) / w := by ring
    rw [e2, abs_div, abs_of_pos hw, div_le_one hw] at h5
    exact h5
  have hmaps : ∀ x ∈ V, f x ∈ range (⌊B / w⌋₊ + 1) := by
    intro x hx
    refine mem_range.2 (Nat.lt_succ_of_le (Nat.floor_mono ?_))
    exact div_le_div_of_nonneg_right (by linarith [(hV x hx).2]) hw.le
  have hfin : V.Finite := by
    refine Set.Finite.of_finite_image (Set.Finite.subset (range (⌊B / w⌋₊ + 1)).finite_toSet ?_) hinj
    rintro _ ⟨x, hx, rfl⟩
    exact hmaps x hx
  refine ⟨hfin.toFinset, fun x hx => hfin.mem_toFinset.2 hx, ?_⟩
  have h1 : hfin.toFinset.card ≤ (range (⌊B / w⌋₊ + 1)).card :=
    card_le_card_of_injOn f (fun x hx => hmaps x (hfin.mem_toFinset.1 hx))
      (by rwa [hfin.coe_toFinset])
  rw [card_range] at h1
  have h2 : (hfin.toFinset.card : ℝ) ≤ (⌊B / w⌋₊ : ℝ) + 1 := by exact_mod_cast h1
  have h3 := Nat.floor_le (div_nonneg hB hw.le)
  linarith

/-- The number of subsets with at most `K` members of a set with `N` members. -/
lemma card_small_subsets {α : Type*} [DecidableEq α] (U : Finset α) (K : ℕ) {x : ℝ} (hx0 : 0 < x)
    (hx1 : x ≤ 1) :
    ((U.powerset.filter fun A => A.card ≤ K).card : ℝ) ≤ (x ^ K)⁻¹ * exp (x * U.card) := by
  have h1 : ((U.powerset.filter fun A => A.card ≤ K).card : ℝ) * x ^ K
      ≤ ∑ A ∈ U.powerset, x ^ A.card := by
    have h2 : ((U.powerset.filter fun A => A.card ≤ K).card : ℝ) * x ^ K
        = ∑ _A ∈ U.powerset.filter (fun A => A.card ≤ K), x ^ K := by
      rw [sum_const, nsmul_eq_mul]
    rw [h2]
    refine le_trans (sum_le_sum fun A hA => ?_) (sum_le_sum_of_subset_of_nonneg
      (filter_subset _ _) fun A _ _ => pow_nonneg hx0.le _)
    exact pow_le_pow_of_le_one hx0.le hx1 (mem_filter.1 hA).2
  have h3 : ∑ A ∈ U.powerset, x ^ A.card = (x + 1) ^ U.card := by
    have h4 := Finset.sum_pow_mul_eq_add_pow x 1 U
    simpa only [one_pow, mul_one] using h4
  have h5 : (x + 1) ^ U.card ≤ exp (x * U.card) := by
    rw [mul_comm, exp_nat_mul]
    exact pow_le_pow_left₀ (by linarith) (add_one_le_exp x) _
  rw [inv_mul_eq_div, le_div_iff₀ (pow_pos hx0 _)]
  rw [h3] at h1
  exact h1.trans h5

/-- The upper bound for systems of approximations whose steps have small numerators. -/
theorem dim_few_marks (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (R : ℝ) (hR : 1 < R) (E : ℝ)
    (hE : ∀ k, 1 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
      (∑ t, lamB l f t) - ((k : ℝ) - 1) * R ≤ E)
    (L : ℕ) (hL : L ≠ 0) (w : Fin s → ℕ)
    (α : ℝ → Fin s → ℕ → ℚ) (hApp : ∀ ξ i, Approx (l i) ξ (α ξ i))
    (hLat : ∀ ξ i n, InLat (L * l i ^ n) (α ξ i n))
    (δ : ℝ → Fin s → ℕ → ℤ) (hδ : ∀ ξ i j, 1 ≤ j → |δ ξ i j| < (l i : ℤ))
    (hstep : ∀ ξ i j, 1 ≤ j →
      α ξ i j - α ξ i (j - 1) = (δ ξ i j : ℚ) / ((w i : ℚ) * (l i : ℚ) ^ j)) :
    dimH {ξ : ℝ | ∀ ε : ℝ, 0 < ε → ∀ Y0 : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧ ∃ F : Finset (Fin s × ℕ),
        (F.card : ℝ) ≤ ε * Y ∧ ∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) →
          (j : ℝ) * log (l i) ≤ R * Y → δ ξ i j ≠ 0 → (i, j) ∈ F}
      ≤ ENNReal.ofReal (E / R) := by
  classical
  set Z : Set ℝ := {ξ : ℝ | ∀ ε : ℝ, 0 < ε → ∀ Y0 : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧
    ∃ F : Finset (Fin s × ℕ), (F.card : ℝ) ≤ ε * Y ∧ ∀ (i : Fin s) (j : ℕ),
      Y < (j : ℝ) * log (l i) → (j : ℝ) * log (l i) ≤ R * Y → δ ξ i j ≠ 0 → (i, j) ∈ F} with hZ
  have hs0 : 0 < s := by omega
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  set i0 : Fin s := ⟨0, hs0⟩ with hi0
  have hR0 : 0 < R := by linarith
  have hlog : ∀ i, 0 < log (l i) := fun i =>
    log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have hlog2 : 0 < log (2 : ℝ) := log_pos one_lt_two
  have hlogl : ∀ i, log 2 ≤ log (l i) := fun i =>
    log_le_log two_pos (by exact_mod_cast hl i)
  -- `E` may be taken at most `1`
  have hlc0 : 0 ≤ lamAll l := by
    rw [lamAll, dif_pos hne]; exact lam_nonneg l univ hne
  have hlc1 : lamAll l ≤ 1 := by
    rw [lamAll, dif_pos hne]; exact lam_le_one hl univ hne
  have hlcE : lamAll l ≤ E := by
    have h1 := hE 1 le_rfl (fun _ => 0) (fun y => ⟨i0, Subsingleton.elim _ _⟩)
    have h2 : lamB l (fun _ : Fin s => (0 : Fin 1)) 0 = lamAll l := by
      have h3 : (univ.filter fun _ : Fin s => (0 : Fin 1) = 0) = univ :=
        filter_true_of_mem fun _ _ => rfl
      rw [lamB, lamAll, dif_pos hne, dif_pos (h3.symm ▸ hne)]
      congr 1
    rw [Fin.sum_univ_one, h2, Nat.cast_one, sub_self, zero_mul, sub_zero] at h1
    exact h1
  have hlamB1 : ∀ (k : ℕ) (f : Fin s → Fin k) (t : Fin k), lamB l f t ≤ 1 := by
    intro k f t
    rw [lamB]
    split_ifs with h
    · exact lam_le_one hl _ h
    · exact zero_le_one
  set E1 : ℝ := min E 1 with hE1
  have hlcE1 : lamAll l ≤ E1 := le_min hlcE hlc1
  have hE10 : 0 ≤ E1 := le_trans hlc0 hlcE1
  have hE11 : E1 ≤ 1 := min_le_right _ _
  have hEE : ∀ k, 1 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
      (∑ t, lamB l f t) - ((k : ℝ) - 1) * R ≤ E1 := by
    intro k hk f hf
    refine le_min (hE k hk f hf) ?_
    have h1 : ∑ t, lamB l f t ≤ (k : ℝ) := by
      have h2 : ∑ t, lamB l f t ≤ ∑ _t : Fin k, (1 : ℝ) := sum_le_sum fun t _ => hlamB1 k f t
      simpa using h2
    have h3 : (1 : ℝ) ≤ k := by exact_mod_cast hk
    have h4 : ((k : ℝ) - 1) * 1 ≤ ((k : ℝ) - 1) * R :=
      mul_le_mul_of_nonneg_left hR.le (by linarith)
    linarith
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right (min_le_left E 1) hR0.le))
  rw [← hE1]
  -- the constants of the count
  set lmax : ℕ := ∑ i, l i with hlmax
  have hlm : ∀ i, l i ≤ lmax := fun i =>
    single_le_sum (f := l) (fun _ _ => Nat.zero_le _) (mem_univ i)
  set c0 : ℝ := (s : ℝ) * (2 * lmax + 1) / log 2 with hc0
  have hc00 : 0 ≤ c0 := div_nonneg (mul_nonneg (Nat.cast_nonneg _) (by positivity)) hlog2.le
  set g : ℝ → ℝ := fun t => (-(t * log t) + t * (c0 * R) + E1 + ((s : ℝ) + 1) * t) / (R - t)
    with hg
  have hglim : Tendsto g (𝓝[>] 0) (𝓝 (E1 / R)) := by
    have h1 : Tendsto (fun t : ℝ => -(t * log t) + t * (c0 * R) + E1 + ((s : ℝ) + 1) * t) (𝓝 0)
        (𝓝 (-(0 * log 0) + 0 * (c0 * R) + E1 + ((s : ℝ) + 1) * 0)) := by
      have h2 : Continuous (fun t : ℝ => -(t * log t) + t * (c0 * R) + E1 + ((s : ℝ) + 1) * t) :=
        ((continuous_mul_log.neg.add (continuous_id.mul continuous_const)).add
          continuous_const).add (continuous_const.mul continuous_id)
      exact h2.tendsto 0
    have h3 : Tendsto (fun t : ℝ => R - t) (𝓝 0) (𝓝 (R - 0)) := tendsto_const_nhds.sub tendsto_id
    have h4 := h1.div h3 (by rw [sub_zero]; exact hR0.ne')
    have e : (-(0 * log 0) + 0 * (c0 * R) + E1 + ((s : ℝ) + 1) * 0) / (R - 0) = E1 / R := by
      simp
    rw [e] at h4
    exact h4.mono_left nhdsWithin_le_nhds
  -- the bound for each `t`
  have hbound : ∀ t : ℝ, 0 < t → t < 1 → t < R - 1 → ((s : ℝ) + 2) * t < R - E1 →
      dimH Z ≤ ENNReal.ofReal (g t) := by
    intro t ht0 ht1 htR htE
    set R' : ℝ := R - t with hR'
    have hR'1 : 1 < R' := by rw [hR']; linarith
    have hR'0 : 0 < R' := by linarith
    have hR'R : R' ≤ R := by rw [hR']; linarith
    set E' : ℝ := E1 + (s : ℝ) * t with hE'
    have hs0R : (0 : ℝ) ≤ s := Nat.cast_nonneg _
    have hE'E : E1 ≤ E' := by
      rw [hE']; exact le_add_of_nonneg_right (mul_nonneg hs0R ht0.le)
    have hE'η : E' + t < R' := by
      have e : ((s : ℝ) + 2) * t = (s : ℝ) * t + 2 * t := by ring
      rw [hE', hR']; linarith
    have hEk : ∀ k, 2 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
        (∑ u, lamB l f u) - ((k : ℝ) - 1) * R' ≤ E' := by
      intro k hk f hf
      have h1 := hEE k (by omega) f hf
      have hks : k ≤ s := by
        have := Fintype.card_le_of_surjective f hf
        simpa using this
      have h2 : ((k : ℝ) - 1) * t ≤ (s : ℝ) * t := by
        refine mul_le_mul_of_nonneg_right ?_ ht0.le
        have : (k : ℝ) ≤ s := by exact_mod_cast hks
        linarith
      have e : ((k : ℝ) - 1) * R' = ((k : ℝ) - 1) * R - ((k : ℝ) - 1) * t := by rw [hR']; ring
      rw [hE']; linarith
    set P : ℝ := 4 * (lmax : ℝ) with hP
    have hP0 : 0 ≤ P := by rw [hP]; positivity
    obtain ⟨Y1, hsep⟩ := separated l hl hs hST L hL R' hR'1 E' t (le_trans hlcE1 hE'E) ht0 hE'η
      hEk P hP0 i0
    set H : ℝ := -(t * log t) + t * (c0 * R) with hH
    have hH0 : 0 ≤ H := by
      have h1 : log t ≤ 0 := log_nonpos ht0.le ht1.le
      have h2 : 0 ≤ -(t * log t) := by
        have := mul_nonpos_of_nonneg_of_nonpos ht0.le h1
        linarith
      rw [hH]
      exact add_nonneg h2 (mul_nonneg ht0.le (mul_nonneg hc00 hR0.le))
    set a : ℝ := H + (E' + t) with ha
    have ha0 : 0 ≤ a := by
      have := le_trans hE10 hE'E
      rw [ha]; linarith
    have hga : a / R' = g t := by
      simp only [hg, ha, hH, hE', hR']
      ring
    rw [← hga]
    -- one unit interval at a time
    have hZm : Z = ⋃ m : ℤ, Z ∩ Set.Icc (m : ℝ) (m + 1) := by
      ext x
      simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Icc]
      exact ⟨fun hx => ⟨⌊x⌋, hx, Int.floor_le x, (Int.lt_floor_add_one x).le⟩,
        fun ⟨_, hx, _⟩ => hx⟩
    rw [hZm, dimH_iUnion]
    refine iSup_le fun m => ?_
    -- the windows at the integer height `M`
    set nw : ℕ → Fin s → ℕ := fun M i => ⌊(M : ℝ) / log (l i)⌋₊ with hnw
    set mw : ℕ → Fin s → ℕ := fun M i => ⌊R' * M / log (l i)⌋₊ with hmw
    have hnm : ∀ M i, nw M i ≤ mw M i := fun M i =>
      Nat.floor_mono (div_le_div_of_nonneg_right
        (le_mul_of_one_le_left (Nat.cast_nonneg M) hR'1.le) (hlog i).le)
    set U : ℕ → Finset (Fin s × ℕ × ℤ) := fun M =>
      univ ×ˢ (range (⌊R' * M / log 2⌋₊ + 1) ×ˢ Finset.Icc (-(lmax : ℤ)) lmax) with hU
    set code : ℕ → ℝ → Finset (Fin s × ℕ × ℤ) := fun M ξ =>
      (U M).filter (fun p => nw M p.1 < p.2.1 ∧ p.2.1 ≤ mw M p.1 ∧ p.2.2 ≠ 0 ∧
        δ ξ p.1 p.2.1 = p.2.2) with hcode
    set K : ℕ → ℕ := fun M => ⌊t * M⌋₊ with hK
    set S : ℕ → Set ℝ := fun M =>
      {ξ | ξ ∈ Set.Icc (m : ℝ) (m + 1) ∧ (code M ξ).card ≤ K M} with hS
    set ctr : ℕ → ℝ → ℝ := fun M ξ => (α ξ i0 (mw M i0) : ℝ) with hctr
    have hl1 : ∀ i (n : ℕ), (1 : ℝ) / (l i : ℝ) ^ n ≤ 1 := by
      intro i n
      have h1 : (1 : ℝ) ≤ (l i : ℝ) ^ n :=
        one_le_pow₀ (by exact_mod_cast le_trans one_le_two (hl i))
      exact (div_le_one (lt_of_lt_of_le one_pos h1)).2 h1
    -- the window part of the approximations is read from the code
    have hwin : ∀ M ξ ξ', ξ ∈ S M → ξ' ∈ S M → code M ξ = code M ξ' → ∀ i,
        α ξ i (mw M i) - α ξ i (nw M i) = α ξ' i (mw M i) - α ξ' i (nw M i) := by
      intro M ξ ξ' _ _ hc i
      have hsame : ∀ j, nw M i < j → j ≤ mw M i → δ ξ i j = δ ξ' i j := by
        intro j hj1 hj2
        have hj : 1 ≤ j := by omega
        have hjU : j ∈ range (⌊R' * M / log 2⌋₊ + 1) := by
          refine mem_range.2 (Nat.lt_succ_of_le (le_trans hj2 (Nat.floor_mono ?_)))
          exact div_le_div_of_nonneg_left (mul_nonneg hR'0.le (Nat.cast_nonneg _)) hlog2 (hlogl i)
        have hrange : ∀ x : ℝ, δ x i j ∈ Finset.Icc (-(lmax : ℤ)) lmax := by
          intro x
          have h1 := abs_lt.1 (hδ x i j hj)
          have h2 : (l i : ℤ) ≤ lmax := by exact_mod_cast hlm i
          exact Finset.mem_Icc.2 ⟨by omega, by omega⟩
        have hmem : ∀ x : ℝ, δ x i j ≠ 0 → (i, j, δ x i j) ∈ code M x := by
          intro x hx
          refine mem_filter.2 ⟨?_, hj1, hj2, hx, rfl⟩
          exact mem_product.2 ⟨mem_univ _, mem_product.2 ⟨hjU, hrange x⟩⟩
        by_cases h0 : δ ξ i j = 0
        · by_cases h0' : δ ξ' i j = 0
          · rw [h0, h0']
          · have h1 := hmem ξ' h0'
            rw [← hc] at h1
            have h2 := (mem_filter.1 h1).2
            exact absurd (h2.2.2.2.symm.trans h0) h2.2.2.1
        · have h1 := hmem ξ h0
          rw [hc] at h1
          exact ((mem_filter.1 h1).2.2.2.2).symm
      have htel : ∀ n, nw M i ≤ n → n ≤ mw M i →
          α ξ i n - α ξ i (nw M i) = α ξ' i n - α ξ' i (nw M i) := by
        intro n hn
        induction n, hn using Nat.le_induction with
        | base => intro _; rw [sub_self, sub_self]
        | succ n hn ih =>
          intro hn2
          have h1 := ih (le_trans (Nat.le_succ n) hn2)
          have h2 := hstep ξ i (n + 1) (Nat.succ_pos _)
          have h3 := hstep ξ' i (n + 1) (Nat.succ_pos _)
          rw [Nat.add_sub_cancel] at h2 h3
          rw [hsame (n + 1) (Nat.lt_succ_of_le hn) hn2] at h2
          have h4 := h2.trans h3.symm
          linear_combination h1 + h4
      exact htel _ (hnm M i) le_rfl
    have hclose : ∀ (M : ℕ) (ξ : ℝ) (i : Fin s),
        |ξ - (α ξ i (mw M i) : ℝ)| ≤ (l i : ℝ) * exp (-(R' * M)) := fun M ξ i =>
      ((hApp ξ i).close _).trans (pow_floor_bound (hl i) (mul_nonneg hR'0.le (Nat.cast_nonneg _)))
    set M1 : ℕ := ⌈Y1⌉₊ with hM1
    -- centres with the same code are far apart or equal
    have hfar : ∀ M, M1 ≤ M → ∀ ξ ∈ S M, ∀ ξ' ∈ S M, code M ξ = code M ξ' →
        |ctr M ξ - ctr M ξ'| ≤ exp (-((E' + t) * M)) → ctr M ξ = ctr M ξ' := by
      intro M hM ξ hξ ξ' hξ' hc hclose'
      set γ : Fin s → ℚ := fun i => α ξ i (nw M i) - α ξ' i (nw M i) with hγ
      have hγm : ∀ i, γ i = α ξ i (mw M i) - α ξ' i (mw M i) := by
        intro i
        have := hwin M ξ ξ' hξ hξ' hc i
        simp only [hγ]
        linear_combination -this
      have hY1 : Y1 ≤ (M : ℝ) := le_trans (Nat.le_ceil _) (by exact_mod_cast hM)
      have h0 := hsep M hY1 γ (fun i => InLat.sub (hLat ξ i _) (hLat ξ' i _))
        (fun i j => by
          have h1 := hclose M ξ i
          have h2 := hclose M ξ j
          have h3 := hclose M ξ' i
          have h4 := hclose M ξ' j
          have hi : (l i : ℝ) ≤ lmax := by exact_mod_cast hlm i
          have hj : (l j : ℝ) ≤ lmax := by exact_mod_cast hlm j
          have h5 : (l i : ℝ) * exp (-(R' * M)) ≤ lmax * exp (-(R' * M)) :=
            mul_le_mul_of_nonneg_right hi (exp_pos _).le
          have h6 : (l j : ℝ) * exp (-(R' * M)) ≤ lmax * exp (-(R' * M)) :=
            mul_le_mul_of_nonneg_right hj (exp_pos _).le
          have e : P * exp (-(R' * M)) = 4 * (lmax * exp (-(R' * M))) := by rw [hP]; ring
          rw [hγm i, hγm j, e, Rat.cast_sub, Rat.cast_sub]
          have a1 := abs_le.1 (h1.trans h5)
          have a2 := abs_le.1 (h2.trans h6)
          have a3 := abs_le.1 (h3.trans h5)
          have a4 := abs_le.1 (h4.trans h6)
          rw [abs_le]
          constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2, a4.1, a4.2])
        (by rw [hγm i0, Rat.cast_sub]; exact hclose')
      have h1 := hγm i0
      rw [h0] at h1
      have h2 : α ξ i0 (mw M i0) = α ξ' i0 (mw M i0) := sub_eq_zero.1 h1.symm
      simp only [hctr, h2]
    -- the centres for one code
    have hone : ∀ M, M1 ≤ M → ∀ σ : Finset (Fin s × ℕ × ℤ), ∃ F : Finset ℝ,
        (∀ ξ ∈ S M, code M ξ = σ → ctr M ξ ∈ F) ∧
          (F.card : ℝ) ≤ (5 + 2 * (lmax : ℝ)) / exp (-((E' + t) * M)) + 1 := by
      intro M hM σ
      set V : Set ℝ := {x | ∃ ξ ∈ S M, code M ξ = σ ∧ x = ctr M ξ} with hV
      have hVb : ∀ x ∈ V, (m : ℝ) - 2 ≤ x ∧ x ≤ ((m : ℝ) - 2) + (5 + 2 * (lmax : ℝ)) := by
        rintro x ⟨ξ, hξ, _, rfl⟩
        have h1 := ((hApp ξ i0).close (mw M i0)).trans (hl1 i0 _)
        have h2 := abs_le.1 h1
        have h3 := hξ.1.1
        have h4 := hξ.1.2
        have h5 : (0 : ℝ) ≤ lmax := Nat.cast_nonneg _
        simp only [hctr]
        constructor <;> linarith [h2.1, h2.2]
      obtain ⟨F, hF1, hF2⟩ := card_separated (V := V) (exp_pos _)
        (by positivity : (0 : ℝ) ≤ 5 + 2 * (lmax : ℝ)) hVb (by
          rintro x ⟨ξ, hξ, hc, rfl⟩ y ⟨ξ', hξ', hc', rfl⟩ hxy
          exact hfar M hM ξ hξ ξ' hξ' (hc.trans hc'.symm) hxy)
      exact ⟨F, fun ξ hξ hc => hF1 _ ⟨ξ, hξ, hc, rfl⟩, hF2⟩
    choose! F hF1 hF2 using hone
    set Codes : ℕ → Finset (Finset (Fin s × ℕ × ℤ)) := fun M =>
      (U M).powerset.filter (fun A => A.card ≤ K M) with hCodes
    set T : ℕ → Finset ℝ := fun M => (Codes M).biUnion (F M) with hT
    set C : ℝ := exp (t * c0 * log 2 + t * ((s : ℝ) * (2 * lmax + 1))) * (6 + 2 * (lmax : ℝ)) with hC
    have hTcard : ∀ M, max M1 1 ≤ M → ((T M).card : ℝ) ≤ C * exp (a * M) := by
      intro M hM
      have hM1' : M1 ≤ M := le_trans (le_max_left _ _) hM
      set B : ℝ := (5 + 2 * (lmax : ℝ)) / exp (-((E' + t) * M)) + 1 with hB
      have hB0 : 0 ≤ B := by
        have : 0 ≤ (5 + 2 * (lmax : ℝ)) / exp (-((E' + t) * M)) :=
          div_nonneg (by positivity) (exp_pos _).le
        rw [hB]; linarith
      have h1 : ((T M).card : ℝ) ≤ ((Codes M).card : ℝ) * B := by
        have h2 : (T M).card ≤ ∑ σ ∈ Codes M, (F M σ).card := card_biUnion_le
        refine le_trans (Nat.cast_le.2 h2) ?_
        rw [Nat.cast_sum]
        refine le_trans (sum_le_sum fun σ _ => hF2 M hM1' σ) ?_
        rw [sum_const, nsmul_eq_mul]
      have hBle : B ≤ (6 + 2 * (lmax : ℝ)) * exp ((E' + t) * M) := by
        have h2 : (1 : ℝ) ≤ exp ((E' + t) * M) := one_le_exp (mul_nonneg
          (by have := le_trans hE10 hE'E; linarith) (Nat.cast_nonneg _))
        have e : (5 + 2 * (lmax : ℝ)) / exp (-((E' + t) * M))
            = (5 + 2 * (lmax : ℝ)) * exp ((E' + t) * M) := by
          rw [exp_neg, div_inv_eq_mul]
        rw [hB, e]
        have e2 : (6 + 2 * (lmax : ℝ)) * exp ((E' + t) * M)
            = (5 + 2 * (lmax : ℝ)) * exp ((E' + t) * M) + exp ((E' + t) * M) := by ring
        linarith
      have hUc : ((U M).card : ℝ) ≤ (s : ℝ) * (2 * lmax + 1) * (R' * M / log 2 + 1) := by
        have h2 : (U M).card = s * ((⌊R' * M / log 2⌋₊ + 1) * (2 * lmax + 1)) := by
          rw [hU]
          dsimp only
          rw [card_product, card_product, card_univ, Fintype.card_fin, card_range, Int.card_Icc]
          congr 2
          omega
        have h3 := Nat.floor_le (show 0 ≤ R' * M / log 2 from
          div_nonneg (mul_nonneg hR'0.le (Nat.cast_nonneg _)) hlog2.le)
        rw [h2]
        push_cast
        have e : (s : ℝ) * (((⌊R' * M / log 2⌋₊ : ℝ) + 1) * (2 * (lmax : ℝ) + 1))
            = (s : ℝ) * (2 * lmax + 1) * ((⌊R' * M / log 2⌋₊ : ℝ) + 1) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg hs0R (by positivity))
      have hCc : ((Codes M).card : ℝ)
          ≤ exp (H * M) * exp (t * c0 * log 2 + t * ((s : ℝ) * (2 * lmax + 1))) := by
        refine (card_small_subsets (U M) (K M) ht0 ht1.le).trans ?_
        have h2 : (t ^ K M)⁻¹ ≤ exp (-(t * log t) * M) := by
          have h3 : (t ^ K M)⁻¹ = exp (-(K M : ℝ) * log t) := by
            rw [neg_mul, exp_neg, exp_nat_mul, exp_log ht0]
          rw [h3]
          refine exp_le_exp.2 ?_
          have h4 : (K M : ℝ) ≤ t * M := Nat.floor_le (mul_nonneg ht0.le (Nat.cast_nonneg _))
          have h5 : 0 ≤ -log t := neg_nonneg.2 (log_nonpos ht0.le ht1.le)
          have h6 := mul_le_mul_of_nonneg_right h4 h5
          have e1 : -(K M : ℝ) * log t = (K M : ℝ) * (-log t) := by ring
          have e2 : -(t * log t) * (M : ℝ) = t * M * (-log t) := by ring
          linarith
        have h7 : t * ((U M).card : ℝ)
            ≤ t * (c0 * R) * M + t * ((s : ℝ) * (2 * lmax + 1)) := by
          have h8 : (s : ℝ) * (2 * lmax + 1) * (R' * M / log 2 + 1)
              = c0 * R' * M + (s : ℝ) * (2 * lmax + 1) := by
            rw [hc0]; ring
          have h9 : c0 * R' * M ≤ c0 * R * M :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hR'R hc00) (Nat.cast_nonneg _)
          have h10 : ((U M).card : ℝ) ≤ c0 * R * M + (s : ℝ) * (2 * lmax + 1) := by
            rw [h8] at hUc; linarith
          have h11 := mul_le_mul_of_nonneg_left h10 ht0.le
          have e : t * (c0 * R * M + (s : ℝ) * (2 * lmax + 1))
              = t * (c0 * R) * M + t * ((s : ℝ) * (2 * lmax + 1)) := by ring
          linarith
        refine le_trans (mul_le_mul h2 (exp_le_exp.2 h7) (exp_pos _).le (exp_pos _).le) ?_
        rw [← exp_add, ← exp_add]
        refine exp_le_exp.2 ?_
        have h12 : 0 ≤ t * c0 * log 2 := mul_nonneg (mul_nonneg ht0.le hc00) hlog2.le
        have e : H * (M : ℝ) = -(t * log t) * M + t * (c0 * R) * M := by rw [hH]; ring
        linarith
      refine h1.trans (le_trans (mul_le_mul hCc hBle hB0 (mul_nonneg (exp_pos _).le (exp_pos _).le))
        (le_of_eq ?_))
      have e : exp (a * M) = exp (H * M) * exp ((E' + t) * M) := by
        rw [← exp_add, ha]; congr 1; ring
      rw [hC, e]; ring
    refine dimH_le_of_covers hR'0 ha0 (by rw [hC]; positivity) (Nat.cast_nonneg lmax) T (max M1 1)
      hTcard ?_
    rintro N ξ ⟨hξZ, hξI⟩
    set N' : ℕ := max (max N M1) 1 with hN'
    obtain ⟨Y, hY, Fm, hFm, hmarks⟩ := hξZ t ht0 (max (N' : ℝ) (R' / t))
    have hYN : (N' : ℝ) ≤ Y := le_trans (le_max_left _ _) hY
    have hYt : R' ≤ t * Y := by
      have h1 := le_trans (le_max_right _ _) hY
      rwa [div_le_iff₀ ht0, mul_comm] at h1
    have hY0 : 0 ≤ Y := le_trans (Nat.cast_nonneg _) hYN
    set M : ℕ := ⌊Y⌋₊ + 1 with hM
    have hMY : Y < (M : ℝ) := by rw [hM, Nat.cast_add, Nat.cast_one]; exact Nat.lt_floor_add_one Y
    have hMY1 : (M : ℝ) ≤ Y + 1 := by
      rw [hM, Nat.cast_add, Nat.cast_one]; exact add_le_add (Nat.floor_le hY0) le_rfl
    have hNM : N' ≤ M := by
      have h1 : (N' : ℝ) < (M : ℝ) := lt_of_le_of_lt hYN hMY
      exact_mod_cast h1.le
    have hRM : R' * M ≤ R * Y := by
      have h1 := mul_le_mul_of_nonneg_left hMY1 hR'0.le
      have e : R * Y = R' * Y + t * Y := by rw [hR']; ring
      have e2 : R' * (Y + 1) = R' * Y + R' := by ring
      linarith
    have hξS : ξ ∈ S M := by
      refine ⟨hξI, ?_⟩
      have h1 : (code M ξ).card ≤ Fm.card := by
        refine card_le_card_of_injOn (fun p => (p.1, p.2.1)) (fun p hp => ?_) ?_
        · obtain ⟨_, hp1, hp2, hp3, hp4⟩ := mem_filter.1 hp
          have h2 : (M : ℝ) < (p.2.1 : ℝ) * log (l p.1) :=
            (div_lt_iff₀ (hlog p.1)).1 ((Nat.floor_lt (div_nonneg (Nat.cast_nonneg _)
              (hlog p.1).le)).1 hp1)
          have h3 : (p.2.1 : ℝ) * log (l p.1) ≤ R' * M := by
            refine (le_div_iff₀ (hlog p.1)).1 ?_
            exact le_trans (by exact_mod_cast hp2) (Nat.floor_le
              (div_nonneg (mul_nonneg hR'0.le (Nat.cast_nonneg _)) (hlog p.1).le))
          exact hmarks p.1 p.2.1 (lt_trans hMY h2) (h3.trans hRM) (hp4 ▸ hp3)
        · intro p hp q hq hpq
          have h2 := (mem_filter.1 hp).2.2.2.2
          have h3 := (mem_filter.1 hq).2.2.2.2
          obtain ⟨e1, e2⟩ := Prod.mk.inj hpq
          have e3 : p.2.2 = q.2.2 := by rw [← h2, ← h3, e1, e2]
          exact Prod.ext e1 (Prod.ext e2 e3)
      refine Nat.le_floor (le_trans (Nat.cast_le.2 h1) (le_trans hFm ?_))
      exact mul_le_mul_of_nonneg_left hMY.le ht0.le
    refine ⟨M, le_trans (le_trans (le_max_left N M1) (le_max_left _ 1)) hNM, ctr M ξ, ?_, ?_⟩
    · have hM1M : M1 ≤ M := le_trans (le_trans (le_max_right N M1) (le_max_left _ 1)) hNM
      refine mem_biUnion.2 ⟨code M ξ, mem_filter.2 ⟨mem_powerset.2 (filter_subset _ _), hξS.2⟩, ?_⟩
      exact hF1 M hM1M (code M ξ) ξ hξS rfl
    · refine (hclose M ξ i0).trans (mul_le_mul_of_nonneg_right ?_ (exp_pos _).le)
      exact_mod_cast hlm i0
  -- let `t` tend to `0`
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), dimH Z ≤ ENNReal.ofReal (g t) := by
    have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    have hsm : ∀ c : ℝ, 0 < c → ∀ᶠ t in 𝓝[>] (0 : ℝ), t < c := fun c hc =>
      nhdsWithin_le_nhds (eventually_lt_nhds hc)
    have hpos2 : (0 : ℝ) < (s : ℝ) + 2 := by positivity
    filter_upwards [hpos, hsm 1 one_pos, hsm (R - 1) (by linarith),
      hsm ((R - E1) / ((s : ℝ) + 2)) (div_pos (by linarith) hpos2)] with t h1 h2 h3 h4
    refine hbound t h1 h2 h3 ?_
    rw [lt_div_iff₀ hpos2, mul_comm] at h4
    exact h4
  exact ge_of_tendsto (ENNReal.tendsto_ofReal hglim) hev

/-- **Theorem 6.15, upper bound, digit changes**, for all bases. -/
theorem dim_few_changes (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (R : ℝ) (hR : 1 < R) (E : ℝ)
    (hE : ∀ k, 1 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
      (∑ t, lamB l f t) - ((k : ℝ) - 1) * R ≤ E) :
    dimH {ξ : ℝ | ∀ ε : ℝ, 0 < ε → ∀ Y0 : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧ ∃ F : Finset (Fin s × ℕ),
        (F.card : ℝ) ≤ ε * Y ∧ ∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) →
          (j : ℝ) * log (l i) ≤ R * Y → digit (l i) ξ j ≠ digit (l i) ξ (j + 1) → (i, j) ∈ F}
      ≤ ENNReal.ofReal (E / R) := by
  have h := dim_few_marks l hl hs hST R hR E hE (Lc l) (Lc_ne_zero l hl) (fun i => l i - 1)
    (fun ξ i => alphaDC (l i) ξ) (fun ξ i => approxDC (hl i) ξ)
    (fun ξ i n => inLat_approx l hl i (approxDC (hl i) ξ) n)
    (fun ξ i j => digit (l i) ξ (j + 1) - digit (l i) ξ j)
    (fun ξ i j hj => by
      have h1 := digit_range (hl i) ξ hj
      have h2 := digit_range (hl i) ξ (show 1 ≤ j + 1 by omega)
      rw [abs_lt]
      exact ⟨by omega, by omega⟩)
    (fun ξ i j hj => by
      rw [alphaDC_sub (hl i) ξ hj]
      congr 1
      rw [Nat.cast_sub (by have := hl i; omega), Nat.cast_one])
  refine le_trans (dimH_mono ?_) h
  intro ξ hξ ε hε Y0
  obtain ⟨Y, hY, F, hF, hm⟩ := hξ ε hε Y0
  exact ⟨Y, hY, F, hF, fun i j h1 h2 h3 => hm i j h1 h2 fun e => h3 (by rw [e, sub_self])⟩

/-- **Theorem 6.15, upper bound, non-zero digits**, for all bases. -/
theorem dim_few_nonzero (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (R : ℝ) (hR : 1 < R) (E : ℝ)
    (hE : ∀ k, 1 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
      (∑ t, lamB l f t) - ((k : ℝ) - 1) * R ≤ E) :
    dimH {ξ : ℝ | ∀ ε : ℝ, 0 < ε → ∀ Y0 : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧ ∃ F : Finset (Fin s × ℕ),
        (F.card : ℝ) ≤ ε * Y ∧ ∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) →
          (j : ℝ) * log (l i) ≤ R * Y → digit (l i) ξ j ≠ 0 → (i, j) ∈ F}
      ≤ ENNReal.ofReal (E / R) := by
  have hlat : ∀ (ξ : ℝ) (i : Fin s) (n : ℕ), InLat (1 * l i ^ n) (alphaNZ (l i) ξ n) := by
    intro ξ i n
    refine ⟨⌊ξ * (l i : ℝ) ^ n⌋, ?_⟩
    have h0 : ((l i : ℚ)) ^ n ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast (show l i ≠ 0 by have := hl i; omega))
    simp only [alphaNZ, one_mul, Nat.cast_pow]
    rw [div_mul_cancel₀ _ h0]
  exact dim_few_marks l hl hs hST R hR E hE 1 one_ne_zero (fun _ => 1)
    (fun ξ i => alphaNZ (l i) ξ) (fun ξ i => approxNZ (hl i) ξ) hlat
    (fun ξ i j => digit (l i) ξ j)
    (fun ξ i j hj => by
      have h1 := digit_range (hl i) ξ hj
      rw [abs_lt]
      exact ⟨by omega, by omega⟩)
    (fun ξ i j hj => by rw [alphaNZ_sub (hl i) ξ hj, Nat.cast_one, one_mul])

/-- **Theorems 6.11 (c) and 6.16 (c), upper bound, digit changes**: arbitrarily late empty
windows. -/
theorem dim_empty_changes (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (R : ℝ) (hR : 1 < R) (E : ℝ)
    (hE : ∀ k, 1 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
      (∑ t, lamB l f t) - ((k : ℝ) - 1) * R ≤ E) :
    dimH {ξ : ℝ | ∀ Y0 : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧ ∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) →
        (j : ℝ) * log (l i) ≤ R * Y → digit (l i) ξ j = digit (l i) ξ (j + 1)}
      ≤ ENNReal.ofReal (E / R) := by
  refine le_trans (dimH_mono ?_) (dim_few_changes l hl hs hST R hR E hE)
  intro ξ hξ ε hε Y0
  obtain ⟨Y, hY, h⟩ := hξ (max Y0 0)
  refine ⟨Y, le_trans (le_max_left _ _) hY, ∅, ?_, fun i j h1 h2 h3 => absurd (h i j h1 h2) h3⟩
  rw [card_empty, Nat.cast_zero]
  exact mul_nonneg hε.le (le_trans (le_max_right _ _) hY)

/-- **Theorems 6.11 (c) and 6.16 (c), upper bound, non-zero digits.** -/
theorem dim_empty_nonzero (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (R : ℝ) (hR : 1 < R) (E : ℝ)
    (hE : ∀ k, 1 ≤ k → ∀ f : Fin s → Fin k, Function.Surjective f →
      (∑ t, lamB l f t) - ((k : ℝ) - 1) * R ≤ E) :
    dimH {ξ : ℝ | ∀ Y0 : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧ ∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) →
        (j : ℝ) * log (l i) ≤ R * Y → digit (l i) ξ j = 0}
      ≤ ENNReal.ofReal (E / R) := by
  refine le_trans (dimH_mono ?_) (dim_few_nonzero l hl hs hST R hR E hE)
  intro ξ hξ ε hε Y0
  obtain ⟨Y, hY, h⟩ := hξ (max Y0 0)
  refine ⟨Y, le_trans (le_max_left _ _) hY, ∅, ?_, fun i j h1 h2 h3 => absurd (h i j h1 h2) h3⟩
  rw [card_empty, Nat.cast_zero]
  exact mul_nonneg hε.le (le_trans (le_max_right _ _) hY)

end TwoPrimesFlag
