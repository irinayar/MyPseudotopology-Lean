import LeanCheck.ThreePrimesKernelsM22
import LeanCheck.ThreePrimesSupportM24

/-!
# The windows (diagonal density for three bases, Section 6.2)

* `w R` is the limit of the iterated moving averages with half widths `c_w / j²`;
  `wW R W` is one further moving average with half width `1/(2W)`;
* Lemma 6.3 (shape, support, supremum, mass) and the Fourier bounds;
* both windows are inhabitants of `ThreePrimesKernelsM22.Window` (`toWindow`);
* Lemma 6.4 (c) and (e) by aliasing (`kernel_lemma`), and the tail on the large group
  (`kerW_tail`);
* Theorem 6.9 with these windows in place of the assumed ones (`support_theorem_windows`).
-/

namespace ThreePrimesWindowsM25

open MeasureTheory Set Filter Topology
open scoped Real
open ThreePrimesKernelsM22

/-! ### Moving averages -/

/-- The uniform density on `[-a, a]`. -/
noncomputable def box (a x : ℝ) : ℝ := if |x| ≤ a then 1 / (2 * a) else 0

/-- The moving average with half width `a` (convolution with `box a`). -/
noncomputable def av (a : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := (∫ t in (x - a)..(x + a), f t) / (2 * a)

/-- The cosine transform; for even `f` this is the Fourier transform. -/
noncomputable def ft (f : ℝ → ℝ) (ξ : ℝ) : ℝ := ∫ x, f x * Real.cos (2 * π * ξ * x)

/-- Bounded, non-negative, even and non-increasing in `|x|`, zero outside `[-S, S]`. -/
structure Good (f : ℝ → ℝ) (S M : ℝ) : Prop where
  meas : Measurable f
  nonneg : ∀ x, 0 ≤ f x
  anti : ∀ x y, |x| ≤ |y| → f y ≤ f x
  le : ∀ x, f x ≤ M
  supp : ∀ x, S < |x| → f x = 0

variable {f : ℝ → ℝ} {S M a : ℝ}

lemma Good.even (h : Good f S M) (x : ℝ) : f (-x) = f x :=
  le_antisymm (h.anti x (-x) (by rw [abs_neg])) (h.anti (-x) x (by rw [abs_neg]))

lemma Good.abs (h : Good f S M) (x : ℝ) : f |x| = f x :=
  le_antisymm (h.anti x |x| (by rw [abs_abs])) (h.anti |x| x (by rw [abs_abs]))

lemma Good.mono (h : Good f S M) {S' : ℝ} (hS : S ≤ S') : Good f S' M :=
  ⟨h.meas, h.nonneg, h.anti, h.le, fun x hx => h.supp x (lt_of_le_of_lt hS hx)⟩

lemma Good.integrable (h : Good f S M) : Integrable f := by
  have hb : Integrable ((Icc (-S) S).indicator fun _ => M) :=
    (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (measure_Icc_lt_top.ne))
  refine hb.mono' h.meas.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg x)]
  by_cases hx : x ∈ Icc (-S) S
  · rw [indicator_of_mem hx]; exact h.le x
  · rw [indicator_of_notMem hx, h.supp x]
    by_contra hc
    apply hx
    rw [mem_Icc, ← abs_le]
    exact not_lt.1 hc

lemma Good.integrable_mul (h : Good f S M) {g : ℝ → ℝ} (hg : Measurable g) (hg1 : ∀ x, |g x| ≤ 1) :
    Integrable (fun x => f x * g x) := by
  refine h.integrable.mono' (h.meas.mul hg).aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg x)]
  exact mul_le_of_le_one_right (h.nonneg x) (hg1 x)

lemma box_good (ha : 0 < a) : Good (box a) a (1 / (2 * a)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact Measurable.ite (measurableSet_le continuous_abs.measurable measurable_const)
      measurable_const measurable_const
  · intro x; unfold box; split_ifs <;> positivity
  · intro x y hxy
    unfold box
    split_ifs with h1 h2 h2
    · exact le_rfl
    · exact absurd (le_trans hxy h1) h2
    · positivity
    · exact le_rfl
  · intro x; unfold box; split_ifs
    · exact le_rfl
    · positivity
  · intro x hx; unfold box; rw [if_neg (not_le.2 hx)]

lemma cos_int (a ξ : ℝ) :
    ∫ t in (-a)..a, Real.cos (2 * π * ξ * t) = 2 * a * Real.sinc (2 * π * ξ * a) := by
  by_cases h : 2 * π * ξ = 0
  · rw [h]; simp [Real.sinc_zero]; ring
  by_cases ha : a = 0
  · subst ha; simp
  rw [intervalIntegral.integral_comp_mul_left (fun t => Real.cos t) h, integral_cos,
    Real.sinc_of_ne_zero (mul_ne_zero h ha), mul_neg, Real.sin_neg, smul_eq_mul]
  have h1 : ξ ≠ 0 := fun h0 => h (by rw [h0, mul_zero])
  field_simp
  ring

lemma sin_int (a c : ℝ) : ∫ t in (-a)..a, Real.sin (c * t) = 0 := by
  have h := intervalIntegral.integral_comp_neg (a := -a) (b := a) (fun t => Real.sin (c * t))
  simp only [mul_neg, Real.sin_neg, intervalIntegral.integral_neg, neg_neg] at h
  linarith

lemma ft_box (ha : 0 < a) (ξ : ℝ) : ft (box a) ξ = Real.sinc (2 * π * ξ * a) := by
  have e : ∀ x, box a x * Real.cos (2 * π * ξ * x)
      = (Icc (-a) a).indicator (fun x => 1 / (2 * a) * Real.cos (2 * π * ξ * x)) x := by
    intro x
    unfold box
    by_cases hx : |x| ≤ a
    · rw [if_pos hx, indicator_of_mem (show x ∈ Icc (-a) a from abs_le.1 hx)]
    · rw [if_neg hx, indicator_of_notMem (show x ∉ Icc (-a) a from fun h => hx (abs_le.2 h)),
        zero_mul]
  unfold ft
  simp_rw [e]
  rw [integral_indicator measurableSet_Icc, integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_const_mul, cos_int]
  field_simp

lemma av_even (h : Good f S M) (x : ℝ) : av a f (-x) = av a f x := by
  unfold av
  congr 1
  have h1 := intervalIntegral.integral_comp_neg (a := x - a) (b := x + a) f
  simp only [h.even] at h1
  rw [h1]
  congr 1 <;> ring

lemma av_sub (h : Good f S M) (x y : ℝ) :
    (∫ t in (y - a)..(y + a), f t) - (∫ t in (x - a)..(x + a), f t)
      = (∫ t in (x + a)..(y + a), f t) - ∫ t in (x - a)..(y - a), f t := by
  have hi : ∀ u v : ℝ, IntervalIntegrable f volume u v := fun u v => h.integrable.intervalIntegrable
  have h1 := intervalIntegral.integral_add_adjacent_intervals (hi (x - a) (y - a))
    (hi (y - a) (y + a))
  have h2 := intervalIntegral.integral_add_adjacent_intervals (hi (x - a) (x + a))
    (hi (x + a) (y + a))
  linarith

lemma av_anti_pos (h : Good f S M) (ha : 0 < a) {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    av a f y ≤ av a f x := by
  unfold av
  refine div_le_div_of_nonneg_right ?_ (by linarith)
  have h1 := av_sub (a := a) h x y
  rw [← intervalIntegral.integral_comp_add_right f a,
    ← intervalIntegral.integral_comp_sub_right f a] at h1
  have h2 : ∫ t in x..y, f (t + a) ≤ ∫ t in x..y, f (t - a) := by
    refine intervalIntegral.integral_mono_on hxy (h.integrable.comp_add_right a).intervalIntegrable
      (h.integrable.comp_sub_right a).intervalIntegrable fun t ht => ?_
    have ht0 : 0 ≤ t := le_trans hx ht.1
    refine h.anti (t - a) (t + a) ?_
    rw [abs_of_nonneg (show 0 ≤ t + a by linarith), abs_le]
    constructor <;> linarith
  linarith

lemma av_continuous (h : Good f S M) : Continuous (av a f) := by
  have hF : Continuous fun b => ∫ t in (0:ℝ)..b, f t :=
    intervalIntegral.continuous_primitive (fun _ _ => h.integrable.intervalIntegrable) 0
  have e : av a f = fun x => ((∫ t in (0:ℝ)..(x + a), f t) - ∫ t in (0:ℝ)..(x - a), f t)
      / (2 * a) := by
    funext x
    unfold av
    rw [intervalIntegral.integral_interval_sub_left h.integrable.intervalIntegrable
      h.integrable.intervalIntegrable]
  rw [e]
  exact ((hF.comp (continuous_add_const a)).sub
    (hF.comp (continuous_id.sub continuous_const))).div_const _

lemma av_good (h : Good f S M) (ha : 0 < a) : Good (av a f) (S + a) M := by
  have ha2 : (0:ℝ) < 2 * a := by linarith
  refine ⟨(av_continuous h).measurable, fun x => ?_, fun x y hxy => ?_, fun x => ?_,
    fun x hx => ?_⟩
  · exact div_nonneg (intervalIntegral.integral_nonneg (by linarith) fun t _ => h.nonneg t) ha2.le
  · have e : ∀ z, av a f z = av a f |z| := by
      intro z
      rcases abs_choice z with hz | hz <;> rw [hz]
      rw [av_even h]
    rw [e x, e y]
    exact av_anti_pos h ha (abs_nonneg x) hxy
  · unfold av
    rw [div_le_iff₀ ha2]
    have h1 : ∫ t in (x - a)..(x + a), f t ≤ ∫ _t in (x - a)..(x + a), M :=
      intervalIntegral.integral_mono_on (by linarith) h.integrable.intervalIntegrable
        intervalIntegrable_const fun t _ => h.le t
    rw [intervalIntegral.integral_const, smul_eq_mul] at h1
    have e : (x + a - (x - a)) * M = M * (2 * a) := by ring
    linarith
  · unfold av
    have h0 : ∫ t in (x - a)..(x + a), f t = ∫ _t in (x - a)..(x + a), (0:ℝ) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [uIcc_of_le (by linarith)] at ht
      refine h.supp t ?_
      have h1 := abs_sub_abs_le_abs_sub x t
      have h2 : |x - t| ≤ a := by
        rw [abs_le]; constructor <;> linarith [ht.1, ht.2]
      linarith
    rw [h0, intervalIntegral.integral_zero, zero_div]

lemma av_shift (a x : ℝ) (f : ℝ → ℝ) :
    ∫ t in (x - a)..(x + a), f t = ∫ t in (-a)..a, f (x + t) := by
  rw [intervalIntegral.integral_comp_add_left, ← sub_eq_add_neg]

/-- The transform of a moving average. -/
lemma ft_av (h : Good f S M) (ha : 0 < a) (ξ : ℝ) :
    ft (av a f) ξ = Real.sinc (2 * π * ξ * a) * ft f ξ := by
  set F : ℝ → ℝ → ℝ := fun x t => f (x + t) * Real.cos (2 * π * ξ * x) with hF
  have e1 : ∀ x, av a f x * Real.cos (2 * π * ξ * x) = (∫ t in Ioc (-a) a, F x t) / (2 * a) := by
    intro x
    unfold av
    rw [av_shift, intervalIntegral.integral_of_le (by linarith), div_mul_eq_mul_div,
      ← integral_mul_const]
  have hint : Integrable (Function.uncurry F) (volume.prod (volume.restrict (Ioc (-a) a))) := by
    haveI : IsFiniteMeasure (volume.restrict (Ioc (-a) a)) :=
      ⟨by rw [Measure.restrict_apply_univ]; exact measure_Ioc_lt_top⟩
    have hb : Integrable ((Icc (-(S + a)) (S + a)).indicator fun _ => M) :=
      (integrable_indicator_iff measurableSet_Icc).2 (integrableOn_const (measure_Icc_lt_top.ne))
    have hm : Measurable (Function.uncurry F) :=
      (h.meas.comp (measurable_fst.add measurable_snd)).mul
        (Real.continuous_cos.measurable.comp (measurable_fst.const_mul _))
    refine (hb.comp_fst (volume.restrict (Ioc (-a) a))).mono' hm.aestronglyMeasurable ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(volume.prod (volume.restrict (Ioc (-a) a))), p.2 ∈ Ioc (-a) a :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hae] with p hp
    obtain ⟨x, t⟩ := p
    simp only [Function.uncurry_apply_pair, hF] at hp ⊢
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (h.nonneg _)]
    refine le_trans (mul_le_of_le_one_right (h.nonneg _) (Real.abs_cos_le_one _)) ?_
    by_cases hx : x ∈ Icc (-(S + a)) (S + a)
    · rw [indicator_of_mem hx]; exact h.le _
    · rw [indicator_of_notMem hx, h.supp]
      by_contra hc
      apply hx
      rw [mem_Icc]
      have h1 := abs_le.1 (not_lt.1 hc)
      constructor <;> linarith [h1.1, h1.2, hp.1, hp.2]
  have hs1 : ∀ x : ℝ, |Real.sin x| ≤ 1 := Real.abs_sin_le_one
  have hmc : Measurable fun u : ℝ => Real.cos (2 * π * ξ * u) :=
    Real.continuous_cos.measurable.comp (measurable_id.const_mul _)
  have hms : Measurable fun u : ℝ => Real.sin (2 * π * ξ * u) :=
    Real.continuous_sin.measurable.comp (measurable_id.const_mul _)
  have inner : ∀ t, ∫ x, F x t = Real.cos (2 * π * ξ * t) * ft f ξ
      + Real.sin (2 * π * ξ * t) * ∫ u, f u * Real.sin (2 * π * ξ * u) := by
    intro t
    have e2 : ∫ x, F x t = ∫ u, f u * Real.cos (2 * π * ξ * (u - t)) := by
      rw [← integral_add_right_eq_self (fun u => f u * Real.cos (2 * π * ξ * (u - t))) t]
      refine integral_congr_ae (Eventually.of_forall fun x => ?_)
      simp only [hF, add_sub_cancel_right]
    have e3 : ∀ u, f u * Real.cos (2 * π * ξ * (u - t))
        = Real.cos (2 * π * ξ * t) * (f u * Real.cos (2 * π * ξ * u))
          + Real.sin (2 * π * ξ * t) * (f u * Real.sin (2 * π * ξ * u)) := by
      intro u
      rw [mul_sub, Real.cos_sub]
      ring
    rw [e2]
    simp_rw [e3]
    rw [integral_add ((h.integrable_mul hmc fun _ => Real.abs_cos_le_one _).const_mul _)
      ((h.integrable_mul hms fun _ => hs1 _).const_mul _), integral_const_mul, integral_const_mul]
    rfl
  unfold ft
  simp_rw [e1]
  rw [integral_div, integral_integral_swap hint]
  simp_rw [inner]
  rw [← intervalIntegral.integral_of_le (by linarith), intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _),
    intervalIntegral.integral_mul_const, intervalIntegral.integral_mul_const, cos_int, sin_int]
  unfold ft
  field_simp
  ring

lemma ft_zero (f : ℝ → ℝ) : ft f 0 = ∫ x, f x := by
  unfold ft
  simp

/-! ### The window `w` -/

noncomputable def cw (R : ℝ) : ℝ := 2 * R / π ^ 2

/-- `ell R n` is the `ℓ_{n+1}` of the article. -/
noncomputable def ell (R : ℝ) (n : ℕ) : ℝ := cw R / ((n:ℝ) + 1) ^ 2

noncomputable def sstar (R : ℝ) : ℝ := π ^ 2 / (4 * R)

noncomputable def c1 (R : ℝ) : ℝ := Real.sqrt (2 * cw R) * Real.log π

noncomputable def wn (R : ℝ) : ℕ → ℝ → ℝ
  | 0 => box (ell R 0)
  | n + 1 => av (ell R (n + 1)) (wn R n)

noncomputable def Sn (R : ℝ) (n : ℕ) : ℝ := ∑ j ∈ Finset.range (n + 1), ell R j

variable {R : ℝ}

lemma cw_pos (hR : 0 < R) : 0 < cw R := by
  unfold cw
  have := Real.pi_pos
  positivity

lemma ell_pos (hR : 0 < R) (n : ℕ) : 0 < ell R n := by
  unfold ell
  have := cw_pos hR
  positivity

lemma sstar_eq (hR : 0 < R) : sstar R = 1 / (2 * ell R 0) := by
  have := Real.pi_pos
  unfold sstar ell cw
  rw [Nat.cast_zero, zero_add, one_pow, div_one]
  field_simp
  ring

lemma sstar_nonneg (hR : 0 < R) : 0 ≤ sstar R := by
  unfold sstar
  positivity

lemma hasSum_ell (R : ℝ) : HasSum (ell R) (R / 3) := by
  have h := (hasSum_nat_add_iff' 1).2 hasSum_zeta_two
  rw [Finset.sum_range_one, Nat.cast_zero, zero_pow two_ne_zero, div_zero, sub_zero] at h
  have h' := h.mul_left (cw R)
  have e : cw R * (π ^ 2 / 6) = R / 3 := by
    have := Real.pi_pos
    unfold cw
    field_simp
    ring
  rw [e] at h'
  refine h'.congr_fun fun n => ?_
  unfold ell
  rw [Nat.cast_add, Nat.cast_one, mul_one_div]

lemma Sn_le (hR : 0 < R) (n : ℕ) : Sn R n ≤ R / 3 :=
  sum_le_hasSum _ (fun j _ => (ell_pos hR j).le) (hasSum_ell R)

lemma wn_good (hR : 0 < R) (n : ℕ) : Good (wn R n) (Sn R n) (sstar R) := by
  induction n with
  | zero =>
    have e : Sn R 0 = ell R 0 := by unfold Sn; simp
    rw [e, sstar_eq hR]
    exact box_good (ell_pos hR 0)
  | succ n ih =>
    have e : Sn R (n + 1) = Sn R n + ell R (n + 1) := by
      unfold Sn; rw [Finset.sum_range_succ _ (n + 1)]
    rw [e]
    exact av_good ih (ell_pos hR _)

lemma ft_wn (hR : 0 < R) (n : ℕ) (ξ : ℝ) :
    ft (wn R n) ξ = ∏ j ∈ Finset.range (n + 1), Real.sinc (2 * π * ξ * ell R j) := by
  induction n with
  | zero => rw [Finset.prod_range_one]; exact ft_box (ell_pos hR 0) ξ
  | succ n ih =>
    rw [Finset.prod_range_succ _ (n + 1), ← ih, mul_comm]
    exact ft_av (wn_good hR n) (ell_pos hR _) ξ

lemma cont_of_lip {g : ℝ → ℝ} {L : ℝ} (h : ∀ x y, |g x - g y| ≤ L * |x - y|) : Continuous g :=
  (LipschitzWith.of_dist_le' (K := L) fun x y => by
    simpa [Real.dist_eq] using h x y).continuous

lemma av_lip_of_bound (h : Good f S M) (ha : 0 < a) (x y : ℝ) :
    |av a f x - av a f y| ≤ M / a * |x - y| := by
  have ha2 : (0:ℝ) < 2 * a := by linarith
  have hb : ∀ u v : ℝ, ‖∫ t in u..v, f t‖ ≤ M * |v - u| := fun u v =>
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
      rw [Real.norm_eq_abs, abs_of_nonneg (h.nonneg t)]; exact h.le t
  have h1 := av_sub (a := a) h y x
  have h2 := hb (y + a) (x + a)
  have h3 := hb (y - a) (x - a)
  rw [Real.norm_eq_abs, add_sub_add_right_eq_sub] at h2
  rw [Real.norm_eq_abs, sub_sub_sub_cancel_right] at h3
  unfold av
  rw [← sub_div, abs_div, abs_of_pos ha2, div_le_iff₀ ha2, h1]
  have e : M / a * |x - y| * (2 * a) = M * |x - y| + M * |x - y| := by
    field_simp
    ring
  rw [e]
  exact le_trans (abs_sub _ _) (add_le_add h2 h3)

lemma av_lip_preserve (h : Good f S M) (ha : 0 < a) {L : ℝ}
    (hf : ∀ x y, |f x - f y| ≤ L * |x - y|) (x y : ℝ) :
    |av a f x - av a f y| ≤ L * |x - y| := by
  have ha2 : (0:ℝ) < 2 * a := by linarith
  have hi : ∀ z : ℝ, IntervalIntegrable (fun t => f (z + t)) volume (-a) a := fun z =>
    (h.integrable.comp_add_left z).intervalIntegrable
  unfold av
  rw [← sub_div, abs_div, abs_of_pos ha2, div_le_iff₀ ha2, av_shift, av_shift,
    ← intervalIntegral.integral_sub (hi x) (hi y)]
  have hb : ‖∫ t in (-a)..a, (f (x + t) - f (y + t))‖ ≤ L * |x - y| * |a - (-a)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t _ => by
      rw [Real.norm_eq_abs]
      have := hf (x + t) (y + t)
      rwa [add_sub_add_right_eq_sub] at this
  rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, abs_of_pos ha2] at hb
  exact hb

lemma av_close (h : Good f S M) (ha : 0 < a) {L : ℝ} (hL : 0 ≤ L)
    (hf : ∀ x y, |f x - f y| ≤ L * |x - y|) (x : ℝ) : |av a f x - f x| ≤ L * a := by
  have ha2 : (0:ℝ) < 2 * a := by linarith
  have e : av a f x - f x = (∫ t in (-a)..a, (f (x + t) - f x)) / (2 * a) := by
    unfold av
    rw [av_shift, intervalIntegral.integral_sub (h.integrable.comp_add_left x).intervalIntegrable
      intervalIntegrable_const, intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add]
    field_simp
    ring
  rw [e, abs_div, abs_of_pos ha2, div_le_iff₀ ha2]
  have hb : ‖∫ t in (-a)..a, (f (x + t) - f x)‖ ≤ L * a * |a - (-a)| :=
    intervalIntegral.norm_integral_le_of_norm_le_const fun t ht => by
      rw [uIoc_of_le (by linarith)] at ht
      rw [Real.norm_eq_abs]
      refine le_trans (hf _ _) (mul_le_mul_of_nonneg_left ?_ hL)
      rw [add_sub_cancel_left, abs_le]
      exact ⟨ht.1.le, ht.2⟩
  rw [Real.norm_eq_abs, sub_neg_eq_add, ← two_mul, abs_of_pos ha2] at hb
  exact hb

noncomputable def Lw (R : ℝ) : ℝ := sstar R / ell R 1

lemma Lw_nonneg (hR : 0 < R) : 0 ≤ Lw R := div_nonneg (sstar_nonneg hR) (ell_pos hR 1).le

lemma wn_lip (hR : 0 < R) (n : ℕ) (x y : ℝ) :
    |wn R (n + 1) x - wn R (n + 1) y| ≤ Lw R * |x - y| := by
  induction n generalizing x y with
  | zero => exact av_lip_of_bound (wn_good hR 0) (ell_pos hR 1) x y
  | succ n ih => exact av_lip_preserve (wn_good hR (n + 1)) (ell_pos hR _) ih x y

noncomputable def dn (R : ℝ) (x : ℝ) (n : ℕ) : ℝ := wn R (n + 2) x - wn R (n + 1) x

/-- The window `w`. -/
noncomputable def w (R x : ℝ) : ℝ := wn R 1 x + ∑' n, dn R x n

lemma summable_dn (hR : 0 < R) (x : ℝ) : Summable (dn R x) := by
  have hs : Summable fun n => Lw R * ell R (n + 2) :=
    ((summable_nat_add_iff 2).2 (hasSum_ell R).summable).mul_left _
  refine Summable.of_norm_bounded hs fun n => ?_
  rw [Real.norm_eq_abs]
  exact av_close (wn_good hR (n + 1)) (ell_pos hR _) (Lw_nonneg hR) (wn_lip hR n) x

lemma tendsto_wn (hR : 0 < R) (x : ℝ) : Tendsto (fun n => wn R n x) atTop (𝓝 (w R x)) := by
  rw [← tendsto_add_atTop_iff_nat 1]
  have h := (summable_dn hR x).hasSum.tendsto_sum_nat
  have e : ∀ N, wn R (N + 1) x = wn R 1 x + ∑ i ∈ Finset.range N, dn R x i := by
    intro N
    have := Finset.sum_range_sub (fun i => wn R (i + 1) x) N
    unfold dn
    rw [this]
    ring
  rw [show (fun n => wn R (n + 1) x) = fun N => wn R 1 x + ∑ i ∈ Finset.range N, dn R x i
    from funext e]
  exact h.const_add _

lemma w_lip (hR : 0 < R) (x y : ℝ) : |w R x - w R y| ≤ Lw R * |x - y| := by
  have h := (((tendsto_wn hR x).comp (tendsto_add_atTop_nat 1)).sub
    ((tendsto_wn hR y).comp (tendsto_add_atTop_nat 1))).abs
  exact le_of_tendsto' h fun n => wn_lip hR n x y

lemma w_continuous (hR : 0 < R) : Continuous (w R) := cont_of_lip (w_lip hR)

lemma w_good (hR : 0 < R) : Good (w R) (R / 3) (sstar R) := by
  refine ⟨(w_continuous hR).measurable, fun x => ?_, fun x y hxy => ?_, fun x => ?_,
    fun x hx => ?_⟩
  · exact ge_of_tendsto' (tendsto_wn hR x) fun n => (wn_good hR n).nonneg x
  · exact le_of_tendsto_of_tendsto' (tendsto_wn hR y) (tendsto_wn hR x)
      fun n => (wn_good hR n).anti x y hxy
  · exact le_of_tendsto' (tendsto_wn hR x) fun n => (wn_good hR n).le x
  · have h0 : Tendsto (fun n => wn R n x) atTop (𝓝 0) := by
      have e : (fun n => wn R n x) = fun _ => (0:ℝ) :=
        funext fun n => (wn_good hR n).supp x (lt_of_le_of_lt (Sn_le hR n) hx)
      rw [e]; exact tendsto_const_nhds
    exact tendsto_nhds_unique (tendsto_wn hR x) h0

lemma tendsto_ft_wn (hR : 0 < R) (ξ : ℝ) :
    Tendsto (fun n => ft (wn R n) ξ) atTop (𝓝 (ft (w R) ξ)) := by
  unfold ft
  refine tendsto_integral_of_dominated_convergence
    ((Icc (-(R / 3)) (R / 3)).indicator fun _ => sstar R) (fun n => ?_) ?_ (fun n => ?_) ?_
  · exact ((wn_good hR n).meas.mul (Real.continuous_cos.measurable.comp
      (measurable_id.const_mul _))).aestronglyMeasurable
  · exact (integrable_indicator_iff measurableSet_Icc).2
      (integrableOn_const (measure_Icc_lt_top.ne))
  · refine Eventually.of_forall fun x => ?_
    have hg := (wn_good hR n).mono (Sn_le hR n)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hg.nonneg _)]
    refine le_trans (mul_le_of_le_one_right (hg.nonneg _) (Real.abs_cos_le_one _)) ?_
    by_cases hx : x ∈ Icc (-(R / 3)) (R / 3)
    · rw [indicator_of_mem hx]; exact hg.le _
    · rw [indicator_of_notMem hx, hg.supp]
      by_contra hc
      exact hx (abs_le.1 (not_lt.1 hc))
  · exact Eventually.of_forall fun x => (tendsto_wn hR x).mul_const _

lemma ft_w_zero (hR : 0 < R) : ft (w R) 0 = 1 := by
  refine tendsto_nhds_unique (tendsto_ft_wn hR 0) ?_
  have e : (fun n => ft (wn R n) 0) = fun _ => (1:ℝ) := by
    funext n
    rw [ft_wn hR]
    exact Finset.prod_eq_one fun j _ => by rw [mul_zero, zero_mul, Real.sinc_zero]
  rw [e]
  exact tendsto_const_nhds

lemma ft_w_le_prod (hR : 0 < R) (ξ : ℝ) (J : ℕ) :
    |ft (w R) ξ| ≤ ∏ j ∈ Finset.range J, |Real.sinc (2 * π * ξ * ell R j)| := by
  refine le_of_tendsto (tendsto_ft_wn hR ξ).abs ?_
  filter_upwards [eventually_ge_atTop J] with n hn
  rw [ft_wn hR, Finset.abs_prod,
    ← Finset.prod_range_mul_prod_Ico _ (show J ≤ n + 1 by omega)]
  exact mul_le_of_le_one_right (Finset.prod_nonneg fun _ _ => abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => abs_nonneg _) fun _ _ => Real.abs_sinc_le_one _)

/-- The second Fourier bound. -/
lemma ft_w_decay (hR : 0 < R) (ξ : ℝ) :
    |ft (w R) ξ| ≤ π * Real.exp (-(c1 R * Real.sqrt |ξ|)) := by
  have hc := cw_pos hR
  have hpi := Real.pi_pos
  set u := Real.sqrt (2 * cw R * |ξ|) with hu
  set J := ⌊u⌋₊ with hJ
  have hu0 : 0 ≤ u := Real.sqrt_nonneg _
  have hfac : ∀ j ∈ Finset.range J, |Real.sinc (2 * π * ξ * ell R j)| ≤ 1 / π := by
    intro j hj
    rw [Finset.mem_range] at hj
    have h1 : ((j:ℝ) + 1) ≤ u := by
      have : ((j + 1 : ℕ) : ℝ) ≤ (J:ℝ) := by exact_mod_cast hj
      push_cast at this
      exact le_trans this (Nat.floor_le hu0)
    have h2 : ((j:ℝ) + 1) ^ 2 ≤ 2 * cw R * |ξ| := by
      have h3 := pow_le_pow_left₀ (by positivity) h1 2
      rwa [hu, Real.sq_sqrt (by positivity)] at h3
    have h4 : π ≤ |2 * π * ξ * ell R j| := by
      rw [abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 2 * π by positivity),
        abs_of_pos (ell_pos hR j)]
      unfold ell
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)]
      have h5 := mul_le_mul_of_nonneg_left h2 hpi.le
      have e : π * (2 * cw R * |ξ|) = 2 * π * |ξ| * cw R := by ring
      linarith
    have h6 : 2 * π * ξ * ell R j ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at h4
      linarith
    rw [Real.sinc_of_ne_zero h6, abs_div]
    exact div_le_div₀ zero_le_one (Real.abs_sin_le_one _) hpi h4
  have h1 : |ft (w R) ξ| ≤ (1 / π) ^ J := by
    refine le_trans (ft_w_le_prod hR ξ J) ?_
    have := Finset.prod_le_prod₀ (s := Finset.range J) (fun _ _ => abs_nonneg _) hfac
    rwa [Finset.prod_const, Finset.card_range] at this
  refine le_trans h1 ?_
  have hlog : 0 ≤ Real.log π := Real.log_nonneg (by linarith [Real.pi_gt_three])
  have h2 : (1 / π) ^ J = Real.exp (-((J:ℝ) * Real.log π)) := by
    rw [Real.exp_neg, Real.exp_nat_mul, Real.exp_log hpi, one_div, inv_pow]
  have h3 : π * Real.exp (-(c1 R * Real.sqrt |ξ|))
      = Real.exp (Real.log π - c1 R * Real.sqrt |ξ|) := by
    rw [sub_eq_add_neg, Real.exp_add, Real.exp_log hpi]
  rw [h2, h3, Real.exp_le_exp]
  have h4 : c1 R * Real.sqrt |ξ| = u * Real.log π := by
    unfold c1
    rw [hu, Real.sqrt_mul (show 0 ≤ 2 * cw R by positivity)]
    ring
  have h5 : u ≤ (J:ℝ) + 1 := (Nat.lt_floor_add_one u).le
  have h6 := mul_le_mul_of_nonneg_right h5 hlog
  rw [add_mul, one_mul] at h6
  linarith

/-! ### The class of windows -/

/-- What is proved about `w` and `w_W`. -/
structure Adm (R : ℝ) (f : ℝ → ℝ) : Prop where
  good : Good f R (sstar R)
  cont : Continuous f
  edge : ∀ t, R ≤ |t| → f t = 0
  mass : ft f 0 = 1
  decay : ∀ ξ, |ft f ξ| ≤ π * Real.exp (-(c1 R * Real.sqrt |ξ|))

/-- A continuous good function vanishes at the ends of its support. -/
lemma edge_of_cont {g : ℝ → ℝ} (hg : Good g S M) (hc : Continuous g) {t : ℝ} (ht : S ≤ |t|)
    (hS : 0 ≤ S) : g t = 0 := by
  rw [← hg.abs t]
  have h1 : Tendsto (fun n : ℕ => |t| + 1 / ((n:ℝ) + 1)) atTop (𝓝 |t|) := by
    have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_add |t|
    rwa [add_zero] at this
  have h2 := (hc.tendsto |t|).comp h1
  have h3 : (g ∘ fun n : ℕ => |t| + 1 / ((n:ℝ) + 1)) = fun _ => (0:ℝ) := by
    funext n
    refine hg.supp _ ?_
    have h4 : (0:ℝ) < 1 / ((n:ℝ) + 1) := by positivity
    have h5 := abs_nonneg t
    rw [abs_of_pos (show 0 < |t| + 1 / ((n:ℝ) + 1) by linarith)]
    linarith
  rw [h3] at h2
  exact tendsto_nhds_unique h2 tendsto_const_nhds

lemma adm_w (hR : 0 < R) : Adm R (w R) :=
  ⟨(w_good hR).mono (by linarith), w_continuous hR,
    fun t ht => (w_good hR).supp t (by linarith), ft_w_zero hR, ft_w_decay hR⟩

/-- The window `w_W`. -/
noncomputable def wW (R : ℝ) (W : ℕ) : ℝ → ℝ := av (1 / (2 * (W:ℝ))) (w R)

lemma W_pos (hR : 0 < R) {W : ℕ} (hW : 3 / (4 * R) ≤ W) : (0:ℝ) < W :=
  lt_of_lt_of_le (by positivity) hW

lemma ft_wW (hR : 0 < R) {W : ℕ} (hW : 3 / (4 * R) ≤ W) (ξ : ℝ) :
    ft (wW R W) ξ = Real.sinc (π * ξ / W) * ft (w R) ξ := by
  have hW0 := W_pos hR hW
  unfold wW
  rw [ft_av (w_good hR) (by positivity)]
  congr 2
  field_simp

lemma ft_wW_zero (hR : 0 < R) {W : ℕ} (hW : 3 / (4 * R) ≤ W) {k : ℤ} (hk : k ≠ 0) :
    ft (wW R W) ((k:ℝ) * W) = 0 := by
  have hW0 := W_pos hR hW
  have e : π * ((k:ℝ) * W) / W = k * π := by field_simp
  have hk0 : (k:ℝ) * π ≠ 0 := mul_ne_zero (by exact_mod_cast hk) Real.pi_ne_zero
  rw [ft_wW hR hW, e, Real.sinc_of_ne_zero hk0, Real.sin_int_mul_pi, zero_div, zero_mul]

lemma adm_wW (hR : 0 < R) {W : ℕ} (hW : 3 / (4 * R) ≤ W) : Adm R (wW R W) := by
  have hW0 := W_pos hR hW
  have ha : (0:ℝ) < 1 / (2 * (W:ℝ)) := by positivity
  have haR : 1 / (2 * (W:ℝ)) ≤ 2 * R / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_le_iff₀ (show (0:ℝ) < 4 * R by positivity)).1 hW
    have e : 2 * R / 3 * (2 * (W:ℝ)) = ((W:ℝ) * (4 * R)) / 3 := by ring
    linarith
  have hg : Good (wW R W) R (sstar R) :=
    (av_good (w_good hR) ha).mono (by linarith)
  have hc : Continuous (wW R W) := av_continuous (w_good hR)
  refine ⟨hg, hc, fun t ht => edge_of_cont hg hc ht hR.le, ?_, fun ξ => ?_⟩
  · rw [ft_wW hR hW, mul_zero, zero_div, Real.sinc_zero, one_mul, ft_w_zero hR]
  · rw [ft_wW hR hW, abs_mul]
    exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sinc_le_one _))
      (ft_w_decay hR ξ)

/-! ### Riemann sums, and the windows as inhabitants of `Window` -/

lemma riemann_good {g : ℝ → ℝ} (hg : Good g S M) (hS : S < 1 / 2) (hmass : ∫ x, g x = 1)
    (q : ℕ) [NeZero q] :
    |(∑ x : ZMod q, g (x.valMinAbs.natAbs / q)) / q - 1| ≤ g 0 / q := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  set G : ℤ → ℝ := fun v => g ((v:ℝ) / q) with hG
  have hGe : Function.Even G := by
    intro v
    simp only [hG, Int.cast_neg, neg_div, hg.even]
  have e1 : ∀ x : ZMod q, g (x.valMinAbs.natAbs / q) = G x.valMinAbs := by
    intro x
    have h1 : ((x.valMinAbs.natAbs : ℕ) : ℝ) = |(x.valMinAbs : ℝ)| := by
      rw [Nat.cast_natAbs, Int.cast_abs]
    have h2 : |(x.valMinAbs : ℝ)| / q = |(x.valMinAbs : ℝ) / q| := by
      rw [abs_div, abs_of_pos hq0]
    simp only [hG]
    rw [h1, h2, hg.abs]
  have inj : Function.Injective (fun x : ZMod q => x.valMinAbs) := fun x y h => by
    have := congrArg (fun v : ℤ => (v : ZMod q)) h
    simpa only [ZMod.coe_valMinAbs] using this
  have e2 : ∑ x : ZMod q, g (x.valMinAbs.natAbs / q) = ∑ v ∈ Finset.Icc (-(q:ℤ)) q, G v := by
    simp_rw [e1]
    rw [← Finset.sum_image (f := G) (g := fun x : ZMod q => x.valMinAbs) inj.injOn]
    refine Finset.sum_subset (fun v hv => ?_) (fun v _ hv => ?_)
    · obtain ⟨x, _, rfl⟩ := Finset.mem_image.1 hv
      have h := x.valMinAbs_mem_Ioc
      rw [mem_Ioc] at h
      rw [Finset.mem_Icc]
      omega
    · by_contra h0
      apply hv
      have h1 : |(v:ℝ) / q| ≤ S := not_lt.1 fun h => h0 (hg.supp _ h)
      rw [abs_div, abs_of_pos hq0, div_le_iff₀ hq0] at h1
      have h2 : |(v:ℝ)| * 2 < q := by
        have := mul_lt_mul_of_pos_right hS hq0
        linarith
      have h3 : |v| * 2 < (q:ℤ) := by exact_mod_cast h2
      have h4 : ((v : ZMod q)).valMinAbs = v := by
        rw [ZMod.valMinAbs_spec]
        refine ⟨rfl, ?_⟩
        rw [mem_Ioc]
        have h5 := le_abs_self v
        have h6 := neg_abs_le v
        constructor <;> omega
      exact Finset.mem_image.2 ⟨(v : ZMod q), Finset.mem_univ _, h4⟩
  rw [e2, Finset.sum_Icc_of_even_eq_range hGe, nsmul_eq_mul, Nat.cast_ofNat]
  set T := ∑ m ∈ Finset.range (q + 1), G (m:ℤ) with hT
  have hG0 : G 0 = g 0 := by simp [hG]
  set F : ℝ → ℝ := fun t => g (t / q) with hF
  have hFanti : AntitoneOn F (Ici 0) := by
    intro s hs t ht hst
    simp only [hF]
    refine hg.anti _ _ ?_
    rw [abs_of_nonneg (div_nonneg hs hq0.le), abs_of_nonneg (div_nonneg ht hq0.le)]
    exact div_le_div_of_nonneg_right hst hq0.le
  have hhalf : ∀ b : ℝ, 1 ≤ b → ∫ t in (0:ℝ)..b, g t = 1 / 2 := by
    intro b hb
    have h1 : ∫ x in Ioi (0:ℝ), g x = 1 / 2 := by
      have h2 := integral_comp_abs (f := g)
      simp only [hg.abs] at h2
      rw [hmass] at h2
      linarith
    have h3 : ∫ x in Ioi b, g x = 0 := by
      refine setIntegral_eq_zero_of_forall_eq_zero fun x hx => hg.supp x ?_
      rw [mem_Ioi] at hx
      rw [abs_of_pos (by linarith)]
      linarith
    have h4 := intervalIntegral.integral_interval_add_Ioi (a := (0:ℝ)) (b := b)
      hg.integrable.integrableOn hg.integrable.integrableOn
    linarith
  have hFint : ∀ b : ℝ, (q:ℝ) ≤ b → ∫ t in (0:ℝ)..b, F t = q / 2 := by
    intro b hb
    simp only [hF]
    rw [intervalIntegral.integral_comp_div (f := g) hq0.ne', zero_div, smul_eq_mul,
      hhalf (b / q) (by rw [le_div_iff₀ hq0]; linarith)]
    ring
  have hlow : (q:ℝ) / 2 ≤ T := by
    have h1 := AntitoneOn.integral_le_sum (x₀ := 0) (a := q + 1) (f := F)
      (hFanti.mono fun t ht => ht.1)
    rw [zero_add, hFint _ (by push_cast; linarith)] at h1
    refine le_trans h1 (le_of_eq (Finset.sum_congr rfl fun i _ => ?_))
    simp only [hF, hG, zero_add, Int.cast_natCast]
  have hup : T - g 0 ≤ (q:ℝ) / 2 := by
    have h1 := AntitoneOn.sum_le_integral (x₀ := 0) (a := q) (f := F)
      (hFanti.mono fun t ht => ht.1)
    rw [zero_add, hFint _ le_rfl] at h1
    have h2 : T = (∑ i ∈ Finset.range q, F (0 + ((i + 1 : ℕ) : ℝ))) + g 0 := by
      rw [hT, Finset.sum_range_succ', Nat.cast_zero, hG0]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hF, hG, zero_add, Int.cast_natCast]
    linarith
  rw [hG0]
  have e3 : (2 * T - g 0) / q - 1 = (2 * T - g 0 - q) / q := by field_simp
  rw [e3, abs_div, abs_of_pos hq0]
  refine div_le_div_of_nonneg_right ?_ hq0.le
  rw [abs_le]
  have := hg.nonneg 0
  constructor <;> linarith

/-- The windows `w` and `w_W` satisfy what Section 6.3 assumes. -/
noncomputable def toWindow (h : Adm R f) (hR : R < 1 / 2) : Window R (sstar R) where
  φ := f
  nonneg := h.good.nonneg
  anti := h.good.anti
  supp t ht := not_le.1 fun hc => ht (h.edge t hc)
  le := h.good.le
  riemann q _ := by
    have h1 := riemann_good h.good hR (by rw [← ft_zero]; exact h.mass) q
    have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
    have h2 : f 0 / q ≤ 2 * sstar R / q := by
      refine div_le_div_of_nonneg_right ?_ hq0
      have h3 := h.good.le 0
      have h4 := h.good.nonneg 0
      linarith
    exact le_trans h1 h2

/-! ### Aliasing -/

/-- `∑_j e^{-c √|j|}`. -/
noncomputable def Sx (c : ℝ) : ℝ := ∑' j : ℤ, Real.exp (-(c * Real.sqrt |(j:ℝ)|))

lemma summable_exp_sqrt_nat {c : ℝ} (hc : 0 < c) :
    Summable fun n : ℕ => Real.exp (-(c * Real.sqrt n)) := by
  have hs : Summable fun n : ℕ => (1 + 96 / c ^ 4) * (1 / (((n + 1 : ℕ)) : ℝ) ^ 2) :=
    ((summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)).mul_left _
  refine Summable.of_nonneg_of_le (fun _ => (Real.exp_pos _).le) (fun n => ?_) hs
  have h96 : 0 ≤ 96 / c ^ 4 := by positivity
  rcases Nat.eq_zero_or_pos n with h0 | h0
  · subst h0
    simp [h96]
  · have hn : (1:ℝ) ≤ n := by exact_mod_cast h0
    have hn0 : (0:ℝ) < n := by linarith
    have hx : 0 ≤ c * Real.sqrt n := mul_nonneg hc.le (Real.sqrt_nonneg _)
    have h1 := Real.pow_div_factorial_le_exp (c * Real.sqrt n) hx 4
    have e : (c * Real.sqrt n) ^ 4 = c ^ 4 * (n:ℝ) ^ 2 := by
      rw [mul_pow, show Real.sqrt n ^ 4 = (Real.sqrt n ^ 2) ^ 2 by ring, Real.sq_sqrt hn0.le]
    rw [e, show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]] at h1
    have h2 : Real.exp (-(c * Real.sqrt n)) ≤ 24 / (c ^ 4 * (n:ℝ) ^ 2) := by
      rw [Real.exp_neg]
      have h3 : 0 < c ^ 4 * (n:ℝ) ^ 2 / 24 := by positivity
      have h4 := inv_anti₀ h3 h1
      rwa [inv_div] at h4
    have h5 : 24 / (c ^ 4 * (n:ℝ) ^ 2) ≤ 96 / c ^ 4 * (1 / (((n + 1 : ℕ)) : ℝ) ^ 2) := by
      rw [div_mul_div_comm, mul_one, div_le_div_iff₀ (by positivity) (by positivity)]
      have h6 : (((n + 1 : ℕ)) : ℝ) ^ 2 ≤ 4 * (n:ℝ) ^ 2 := by
        push_cast
        nlinarith
      have h7 := mul_le_mul_of_nonneg_left h6 (show 0 ≤ 24 * c ^ 4 by positivity)
      have e1 : 24 * c ^ 4 * (4 * (n:ℝ) ^ 2) = 96 * (c ^ 4 * (n:ℝ) ^ 2) := by ring
      linarith
    refine le_trans h2 (le_trans h5 (mul_le_mul_of_nonneg_right ?_ (by positivity)))
    linarith

lemma summable_exp_sqrt {c : ℝ} (hc : 0 < c) :
    Summable fun j : ℤ => Real.exp (-(c * Real.sqrt |(j:ℝ)|)) := by
  refine Summable.of_nat_of_neg ?_ ?_
  · refine (summable_exp_sqrt_nat hc).congr fun n => ?_
    rw [Int.cast_natCast, Nat.abs_cast]
  · refine (summable_exp_sqrt_nat hc).congr fun n => ?_
    rw [Int.cast_neg, Int.cast_natCast, abs_neg, Nat.abs_cast]

lemma one_le_Sx {c : ℝ} (hc : 0 < c) : 1 ≤ Sx c := by
  have h := (summable_exp_sqrt hc).le_tsum 0 (fun _ _ => (Real.exp_pos _).le)
  simpa [Sx] using h

lemma ft_neg (f : ℝ → ℝ) (ξ : ℝ) : ft f (-ξ) = ft f ξ := by
  unfold ft
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  rw [show 2 * π * -ξ * x = -(2 * π * ξ * x) by ring, Real.cos_neg]

/-- The Poisson summation step: the character sum of a window is the aliased transform. -/
lemma aliasing (hR0 : 0 < R) (h : Adm R f) (hR : R < 1 / 2) (q : ℕ) [NeZero q] (r : ZMod q) :
    HasSum (fun j : ℤ => (q:ℂ) * (ft f (r.valMinAbs + j * q) : ℂ))
      (∑ x : ZMod q, (wt (toWindow h hR) q x : ℂ) * ee (r * x)) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  haveI : Fact ((0:ℝ) < 1) := ⟨one_pos⟩
  set Fc : ℝ → ℂ := fun x => (f x : ℂ) with hFc
  have hedge : ∀ x : ℝ, 1 / 2 ≤ |x| → f x = 0 := fun x hx => h.edge x (le_trans hR.le hx)
  have h2a : f (-(1 / 2)) = 0 := hedge _ (by rw [abs_neg, abs_of_pos (by norm_num : (0:ℝ) < 1/2)])
  have h2b : f (1 / 2) = 0 := hedge _ (by rw [abs_of_pos (by norm_num : (0:ℝ) < 1/2)])
  have hper : Fc (-(1 / 2)) = Fc (-(1 / 2) + 1) := by
    simp only [hFc]
    rw [h2a, show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num, h2b]
  set Φ : C(UnitAddCircle, ℂ) := ⟨AddCircle.liftIco 1 (-(1 / 2)) Fc,
    AddCircle.liftIco_continuous hper (Complex.continuous_ofReal.comp h.cont).continuousOn⟩ with hΦ
  have hval : ∀ x : ℝ, x ∈ Icc (-(1 / 2) : ℝ) (1 / 2) → Φ (x : UnitAddCircle) = (f x : ℂ) := by
    intro x hx
    change AddCircle.liftIco 1 (-(1 / 2)) Fc (x : UnitAddCircle) = (f x : ℂ)
    rcases lt_or_eq_of_le hx.2 with h1 | h1
    · rw [AddCircle.liftIco_coe_apply ⟨hx.1, by linarith⟩]
    · have e : ((x : ℝ) : UnitAddCircle) = (((-(1 / 2) : ℝ)) : UnitAddCircle) := by
        have h3 := AddCircle.coe_add_period (1:ℝ) (-(1 / 2))
        rw [show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num] at h3
        rw [h1]
        exact h3
      rw [e, AddCircle.liftIco_coe_apply ⟨le_rfl, by linarith⟩, h1]
      simp only [hFc]
      rw [h2a, h2b]
  have hcoef : ∀ n : ℤ, fourierCoeff Φ n = (ft f n : ℂ) := by
    intro n
    rw [fourierCoeff_eq_intervalIntegral Φ n (-(1 / 2)),
      show (-(1 / 2) + 1 : ℝ) = 1 / 2 by norm_num, div_one, one_smul]
    set G : ℝ → ℂ := fun x => ((f x * Real.cos (2 * π * n * x) : ℝ) : ℂ)
      - Complex.I * ((f x * Real.sin (2 * π * n * x) : ℝ) : ℂ) with hGdef
    have e1 : ∫ x in (-(1 / 2) : ℝ)..(1 / 2), fourier (-n) (x : UnitAddCircle) • Φ (x : UnitAddCircle)
        = ∫ x in (-(1 / 2) : ℝ)..(1 / 2), G x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [uIcc_of_le (by norm_num)] at hx
      rw [hval x hx, fourier_coe_apply, smul_eq_mul]
      have e2 : 2 * (π:ℂ) * Complex.I * ((-n : ℤ) : ℂ) * (x:ℂ) / ((1:ℝ):ℂ)
          = ((-(2 * π * n * x) : ℝ) : ℂ) * Complex.I := by
        push_cast
        ring
      rw [e2, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg,
        Real.sin_neg]
      simp only [hGdef]
      push_cast
      ring
    have hsupp : Function.support G ⊆ Ioc (-(1 / 2) : ℝ) (1 / 2) := by
      intro x hx
      have h0 : f x ≠ 0 := by
        intro h0
        apply hx
        simp [hGdef, h0]
      have h1 : |x| < 1 / 2 := not_le.1 fun hc => h0 (hedge x hc)
      rw [abs_lt] at h1
      exact ⟨h1.1, h1.2.le⟩
    rw [e1, intervalIntegral.integral_eq_integral_of_support_subset hsupp]
    have hmc : Measurable fun u : ℝ => Real.cos (2 * π * n * u) :=
      Real.continuous_cos.measurable.comp (measurable_id.const_mul _)
    have hms : Measurable fun u : ℝ => Real.sin (2 * π * n * u) :=
      Real.continuous_sin.measurable.comp (measurable_id.const_mul _)
    have i1 := h.good.integrable_mul hmc fun _ => Real.abs_cos_le_one _
    have i2 := h.good.integrable_mul hms fun _ => Real.abs_sin_le_one _
    have hodd : ∫ x, f x * Real.sin (2 * π * n * x) = 0 := by
      have h3 := integral_neg_eq_self (fun x => f x * Real.sin (2 * π * n * x)) volume
      simp only [h.good.even, mul_neg, Real.sin_neg] at h3
      rw [integral_neg] at h3
      linarith
    simp only [hGdef]
    rw [integral_sub i1.ofReal (i2.ofReal.const_mul _), integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal, hodd, Complex.ofReal_zero, mul_zero, sub_zero]
    rfl
  have hsum : Summable (fourierCoeff Φ) := by
    have hc1 : 0 < c1 R := by
      unfold c1
      have := cw_pos hR0
      exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.log_pos (by linarith [Real.pi_gt_three]))
    refine Summable.of_norm_bounded ((summable_exp_sqrt hc1).mul_left π) fun n => ?_
    rw [hcoef, Complex.norm_real, Real.norm_eq_abs]
    exact h.decay _
  have key : ∀ x : ZMod q,
      HasSum (fun n : ℤ => (ft f n : ℂ) * ee ((n : ZMod q) * x))
        (wt (toWindow h hR) q x : ℂ) := by
    intro x
    have h1 := has_pointwise_sum_fourier_series_of_summable hsum (ZMod.toAddCircle x)
    have hv := x.valMinAbs_mem_Ioc
    rw [mem_Ioc] at hv
    have e1 : ZMod.toAddCircle x = (((x.valMinAbs : ℝ) / q : ℝ) : UnitAddCircle) := by
      conv_lhs => rw [← ZMod.coe_valMinAbs x]
      exact ZMod.toAddCircle_intCast _
    have hmem : (x.valMinAbs : ℝ) / q ∈ Icc (-(1 / 2) : ℝ) (1 / 2) := by
      have h3 : -(q:ℝ) < (x.valMinAbs : ℝ) * 2 := by exact_mod_cast hv.1
      have h4 : (x.valMinAbs : ℝ) * 2 ≤ q := by exact_mod_cast hv.2
      constructor
      · rw [le_div_iff₀ hq0]; linarith
      · rw [div_le_iff₀ hq0]; linarith
    have e2 : Φ (ZMod.toAddCircle x) = (wt (toWindow h hR) q x : ℂ) := by
      rw [e1, hval _ hmem]
      congr 1
      change f ((x.valMinAbs : ℝ) / q) = f ((x.valMinAbs.natAbs : ℝ) / q)
      rw [Nat.cast_natAbs, Int.cast_abs, ← h.good.abs ((x.valMinAbs : ℝ) / q), abs_div,
        abs_of_pos hq0]
    rw [e2] at h1
    refine h1.congr_fun fun n => ?_
    rw [hcoef, smul_eq_mul]
    congr 1
    have e3 : n • ZMod.toAddCircle x = ZMod.toAddCircle ((n : ZMod q) * x) := by
      rw [← map_zsmul, zsmul_eq_mul]
    rw [fourier_apply, e3]
    rfl
  have h2 : HasSum (fun n : ℤ => ∑ x : ZMod q, (ft f n : ℂ) * ee ((n : ZMod q) * x) * ee (r * x))
      (∑ x : ZMod q, (wt (toWindow h hR) q x : ℂ) * ee (r * x)) :=
    hasSum_sum fun x _ => (key x).mul_right _
  have h3 : HasSum (fun n : ℤ => if (n : ZMod q) + r = 0 then (q:ℂ) * (ft f n : ℂ) else 0)
      (∑ x : ZMod q, (wt (toWindow h hR) q x : ℂ) * ee (r * x)) := by
    refine h2.congr_fun fun n => ?_
    have e : ∀ x : ZMod q, (ft f n : ℂ) * ee ((n : ZMod q) * x) * ee (r * x)
        = (ft f n : ℂ) * ee (x * ((n : ZMod q) + r)) := by
      intro x
      rw [mul_assoc, ← ee_add]
      congr 2
      ring
    rw [Finset.sum_congr rfl fun x _ => e x, ← Finset.mul_sum, sum_ee]
    split_ifs
    · rw [mul_comm]
    · rw [mul_zero]
  set e : ℤ → ℤ := fun j => -(r.valMinAbs + j * q) with he
  have hinj : Function.Injective e := by
    intro i j hij
    simp only [he, neg_inj, add_right_inj] at hij
    exact mul_right_cancel₀ (by exact_mod_cast (NeZero.ne q)) hij
  have hzero : ∀ n ∉ Set.range e,
      (if (n : ZMod q) + r = 0 then (q:ℂ) * (ft f n : ℂ) else 0) = 0 := by
    intro n hn
    rw [if_neg]
    intro h0
    apply hn
    have h1 : ((n + r.valMinAbs : ℤ) : ZMod q) = 0 := by
      rw [Int.cast_add, ZMod.coe_valMinAbs]
      exact h0
    obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 h1
    refine ⟨-k, ?_⟩
    simp only [he]
    linear_combination -hk
  have h4 := (hinj.hasSum_iff hzero).2 h3
  refine h4.congr_fun fun j => ?_
  have h5 : ((e j : ℤ) : ZMod q) + r = 0 := by
    simp only [he, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
      mul_zero, add_zero, ZMod.coe_valMinAbs, neg_add_cancel]
  simp only [Function.comp_apply, if_pos h5]
  congr 2
  simp only [he, Int.cast_neg, Int.cast_add, Int.cast_mul, Int.cast_natCast, ft_neg]

/-! ### Lemma 6.4 -/

lemma c1_pos (hR : 0 < R) : 0 < c1 R := by
  unfold c1
  have := cw_pos hR
  exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.log_pos (by linarith [Real.pi_gt_three]))

/-- From a bound for each aliased term to a bound for the kernel. -/
lemma kap_le (hR0 : 0 < R) (h : Adm R f) (hR : R < 1 / 2) (q : ℕ) [NeZero q] (r : ZMod q)
    (hm : 1 / 2 ≤ mean (toWindow h hR) q) {K E : ℝ} (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hb : ∀ j : ℤ, |ft f (r.valMinAbs + j * q)|
      ≤ K * E * Real.exp (-(c1 R / 2 * Real.sqrt |(j:ℝ)|))) :
    kap (toWindow h hR) q r ≤ 4 * (K * Sx (c1 R / 2)) ^ 2 * E ^ 2 := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hm0 : 0 < mean (toWindow h hR) q := lt_of_lt_of_le (by norm_num) hm
  have hc : 0 < c1 R / 2 := by have := c1_pos hR0; linarith
  have hS0 : 0 ≤ Sx (c1 R / 2) := le_trans zero_le_one (one_le_Sx hc)
  have hB : HasSum (fun j : ℤ => (q:ℝ) * (K * E * Real.exp (-(c1 R / 2 * Real.sqrt |(j:ℝ)|))))
      ((q:ℝ) * (K * E * Sx (c1 R / 2))) :=
    ((summable_exp_sqrt hc).hasSum.mul_left (K * E)).mul_left (q:ℝ)
  have hn : ‖∑ x : ZMod q, (wt (toWindow h hR) q x : ℂ) * ee (r * x)‖
      ≤ (q:ℝ) * (K * E * Sx (c1 R / 2)) := by
    refine (aliasing hR0 h hR q r).norm_le_of_bounded hB fun j => ?_
    rw [norm_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb j) hq0.le
  unfold kap
  rw [div_le_iff₀ (by positivity)]
  have h1 := pow_le_pow_left₀ (norm_nonneg _) hn 2
  refine le_trans h1 ?_
  have e : 4 * (K * Sx (c1 R / 2)) ^ 2 * E ^ 2 * ((q:ℝ) * mean (toWindow h hR) q) ^ 2
      = ((q:ℝ) * (K * E * Sx (c1 R / 2))) ^ 2 * (2 * mean (toWindow h hR) q) ^ 2 := by ring
  rw [e]
  refine le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ (by linarith))

lemma exp_split {c a b x : ℝ} (hc : 0 ≤ c) (h : b + x / 2 - 1 ≤ a) :
    Real.exp (-(c * a)) ≤ Real.exp c * Real.exp (-(c * b)) * Real.exp (-(c / 2 * x)) := by
  rw [← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  have h1 := mul_le_mul_of_nonneg_left h hc
  have e : c * (b + x / 2 - 1) = c * b + c / 2 * x - c := by ring
  linarith

/-- The square-root inequality behind both aliasing bounds. -/
lemma sqrt_shift {a t j : ℝ} (ht : 1 / 4 ≤ t) (hj : 1 ≤ j) (ha : j * t ≤ a) {b : ℝ}
    (hb : b ≤ Real.sqrt t) : b + Real.sqrt j / 2 - 1 ≤ Real.sqrt a := by
  have h1 : Real.sqrt j * Real.sqrt t ≤ Real.sqrt a := by
    rw [← Real.sqrt_mul (by linarith)]
    exact Real.sqrt_le_sqrt ha
  have h2 : (1:ℝ) / 2 ≤ Real.sqrt t := by
    have : Real.sqrt (1 / 4) = 1 / 2 := by
      rw [show (1:ℝ) / 4 = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [← this]
    exact Real.sqrt_le_sqrt ht
  have h3 : 1 ≤ Real.sqrt j := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt hj
  have h4 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ Real.sqrt j - 1 by linarith)
  have e : (Real.sqrt j - 1) * Real.sqrt t = Real.sqrt j * Real.sqrt t - Real.sqrt t := by ring
  linarith

lemma abs_alias {v q j : ℝ} (hq : 0 ≤ q) : |j| * q - |v| ≤ |v + j * q| := by
  have h := abs_sub_abs_le_abs_add (j * q) v
  rw [abs_mul, abs_of_nonneg hq, add_comm] at h
  exact h

lemma kernel_c (hR0 : 0 < R) (h : Adm R f) (hR : R < 1 / 2) (q : ℕ) [NeZero q] (r : ZMod q)
    (hm : 1 / 2 ≤ mean (toWindow h hR) q) :
    kap (toWindow h hR) q r ≤ 4 * (π * Real.exp (c1 R) * Sx (c1 R / 2)) ^ 2
      * Real.exp (-(2 * c1 R * Real.sqrt |(r.valMinAbs : ℝ)|)) := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hc := c1_pos hR0
  have hv := r.valMinAbs_mem_Ioc
  rw [mem_Ioc] at hv
  have hv2 : |(r.valMinAbs : ℝ)| * 2 ≤ q := by
    have h1 : |r.valMinAbs| * 2 ≤ (q:ℤ) := by
      have h2 := abs_choice r.valMinAbs
      omega
    exact_mod_cast h1
  set v : ℝ := (r.valMinAbs : ℝ) with hvdef
  set E := Real.exp (-(c1 R * Real.sqrt |v|)) with hE
  have e : Real.exp (-(2 * c1 R * Real.sqrt |v|)) = E ^ 2 := by
    rw [hE, sq, ← Real.exp_add]
    congr 1
    ring
  rw [e]
  refine kap_le hR0 h hR q r hm (by positivity) (Real.exp_pos _).le fun j => ?_
  rw [← hvdef]
  have hs : Real.sqrt |v| + Real.sqrt |(j:ℝ)| / 2 - 1 ≤ Real.sqrt |v + j * q| := by
    by_cases hj : j = 0
    · subst hj
      simp
    · have hj1 : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
      refine sqrt_shift (t := (q:ℝ) / 2) (by linarith) hj1 ?_
        (Real.sqrt_le_sqrt (by linarith))
      have h1 := abs_alias (v := v) (j := (j:ℝ)) (q := (q:ℝ)) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right hj1 (show (0:ℝ) ≤ q by linarith)
      have e1 : |(j:ℝ)| * ((q:ℝ) / 2) = |(j:ℝ)| * q / 2 := by ring
      linarith
  refine le_trans (h.decay _) ?_
  have h1 := mul_le_mul_of_nonneg_left (exp_split hc.le hs) Real.pi_pos.le
  refine le_trans h1 (le_of_eq ?_)
  rw [hE]
  ring

lemma kernel_e (hR0 : 0 < R) (hR : R < 1 / 2) {W : ℕ} (hW : 3 / (4 * R) ≤ W) (q : ℕ) [NeZero q]
    (r : ZMod q) (hm : 1 / 2 ≤ mean (toWindow (adm_wW hR0 hW) hR) q)
    (hdvd : (W:ℤ) ∣ r.valMinAbs) (hr : r ≠ 0) (h4 : 4 * |r.valMinAbs| ≤ (q:ℤ)) :
    kap (toWindow (adm_wW hR0 hW) hR) q r ≤ 4 * (π * Real.exp (c1 R) * Sx (c1 R / 2)) ^ 2
      * Real.exp (-(c1 R * Real.sqrt q)) := by
  have hq1 : (1:ℝ) ≤ q := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne q)
  have hc := c1_pos hR0
  have hv4 : 4 * |(r.valMinAbs : ℝ)| ≤ q := by exact_mod_cast h4
  set E := Real.exp (-(c1 R * Real.sqrt (3 * (q:ℝ) / 4))) with hE
  have hE2 : E ^ 2 ≤ Real.exp (-(c1 R * Real.sqrt q)) := by
    rw [hE, sq, ← Real.exp_add, Real.exp_le_exp]
    have h1 : Real.sqrt q ≤ 2 * Real.sqrt (3 * (q:ℝ) / 4) := by
      have h2 : 2 * Real.sqrt (3 * (q:ℝ) / 4) = Real.sqrt (3 * q) := by
        have e0 : Real.sqrt (2 ^ 2 * (3 * (q:ℝ) / 4)) = 2 * Real.sqrt (3 * (q:ℝ) / 4) := by
          rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
        rw [← e0]
        congr 1
        ring
      rw [h2]
      exact Real.sqrt_le_sqrt (by linarith)
    have h3 := mul_le_mul_of_nonneg_left h1 hc.le
    have e : c1 R * (2 * Real.sqrt (3 * (q:ℝ) / 4))
        = c1 R * Real.sqrt (3 * (q:ℝ) / 4) + c1 R * Real.sqrt (3 * (q:ℝ) / 4) := by ring
    linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hE2 (by positivity))
  refine kap_le hR0 (adm_wW hR0 hW) hR q r hm (by positivity) (Real.exp_pos _).le fun j => ?_
  by_cases hj : j = 0
  · subst hj
    obtain ⟨k, hk⟩ := hdvd
    have hk0 : k ≠ 0 := by
      intro h0
      apply hr
      rw [h0, mul_zero] at hk
      have := ZMod.coe_valMinAbs r
      rw [hk, Int.cast_zero] at this
      exact this.symm
    have e : ((r.valMinAbs : ℝ) + ((0:ℤ):ℝ) * q) = (k:ℝ) * W := by
      rw [Int.cast_zero, zero_mul, add_zero, hk]
      push_cast
      ring
    rw [e, ft_wW_zero hR0 hW hk0, abs_zero]
    positivity
  · have hj1 : (1:ℝ) ≤ |(j:ℝ)| := by exact_mod_cast Int.one_le_abs hj
    have hs : Real.sqrt (3 * (q:ℝ) / 4) + Real.sqrt |(j:ℝ)| / 2 - 1
        ≤ Real.sqrt |(r.valMinAbs : ℝ) + j * q| := by
      refine sqrt_shift (t := 3 * (q:ℝ) / 4) (by linarith) hj1 ?_ le_rfl
      have h1 := abs_alias (v := (r.valMinAbs : ℝ)) (j := (j:ℝ)) (q := (q:ℝ)) (by linarith)
      have h2 := mul_le_mul_of_nonneg_right hj1 (show (0:ℝ) ≤ q by linarith)
      have e1 : |(j:ℝ)| * (3 * (q:ℝ) / 4) = |(j:ℝ)| * q - |(j:ℝ)| * q / 4 := by ring
      linarith
    refine le_trans ((adm_wW hR0 hW).decay _) ?_
    have h1 := mul_le_mul_of_nonneg_left (exp_split hc.le hs) Real.pi_pos.le
    refine le_trans h1 (le_of_eq ?_)
    rw [hE]
    ring

/-- The constant `A_κ`. -/
noncomputable def Ak (R : ℝ) : ℝ := 4 * (π * Real.exp (c1 R) * Sx (c1 R / 2)) ^ 2 * Sx (c1 R)

lemma Ak_pos (hR : 0 < R) : 0 < Ak R := by
  have hc := c1_pos hR
  have h1 := one_le_Sx hc
  have h2 := one_le_Sx (show 0 < c1 R / 2 by linarith)
  have := Real.pi_pos
  unfold Ak
  positivity

/-- Lemma 6.4 (a), (c) with the tail bound, and (e). -/
theorem kernel_lemma (hR0 : 0 < R) (hR : R < 1 / 2) {f : ℝ → ℝ} (h : Adm R f)
    (q : ℕ) [NeZero q] (hq : 4 * sstar R ≤ q) :
    1 / 2 ≤ mean (toWindow h hR) q
    ∧ (∀ r : ZMod q, kap (toWindow h hR) q r
        ≤ Ak R * Real.exp (-(2 * c1 R * Real.sqrt |(r.valMinAbs : ℝ)|)))
    ∧ (∀ v : ℝ, 0 ≤ v →
        ∑ r ∈ Finset.univ.filter (fun r : ZMod q => v < |(r.valMinAbs : ℝ)|),
          kap (toWindow h hR) q r ≤ Ak R * Real.exp (-(c1 R * Real.sqrt v)))
    ∧ (∀ W : ℕ, 3 / (4 * R) ≤ W → f = wW R W → ∀ r : ZMod q, (W:ℤ) ∣ r.valMinAbs → r ≠ 0 →
        4 * |r.valMinAbs| ≤ (q:ℤ) →
        kap (toWindow h hR) q r ≤ Ak R * Real.exp (-(c1 R * Real.sqrt q))) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hc := c1_pos hR0
  have hm : 1 / 2 ≤ mean (toWindow h hR) q := by
    have h1 := (abs_le.mp (mean_near (toWindow h hR) q)).1
    have h2 : 2 * sstar R / q ≤ 1 / 2 := by
      rw [div_le_iff₀ hq0]
      linarith
    linarith
  set A0 := 4 * (π * Real.exp (c1 R) * Sx (c1 R / 2)) ^ 2 with hA0
  have hA00 : 0 ≤ A0 := by positivity
  have hS1 := one_le_Sx hc
  have hA : A0 ≤ Ak R := by
    unfold Ak
    rw [← hA0]
    exact le_mul_of_one_le_right hA00 hS1
  have hc' : ∀ r : ZMod q, kap (toWindow h hR) q r
      ≤ A0 * Real.exp (-(2 * c1 R * Real.sqrt |(r.valMinAbs : ℝ)|)) :=
    fun r => kernel_c hR0 h hR q r hm
  refine ⟨hm, fun r => le_trans (hc' r) (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le),
    fun v hv => ?_, fun W hW hf r hdvd hr h4 => ?_⟩
  · have h1 : ∀ r ∈ Finset.univ.filter (fun r : ZMod q => v < |(r.valMinAbs : ℝ)|),
        kap (toWindow h hR) q r ≤ A0 * Real.exp (-(c1 R * Real.sqrt v))
          * Real.exp (-(c1 R * Real.sqrt |(r.valMinAbs : ℝ)|)) := by
      intro r hr
      rw [Finset.mem_filter] at hr
      refine le_trans (hc' r) ?_
      rw [mul_assoc A0, ← Real.exp_add]
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hA00
      have h2 := mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hr.2.le) hc.le
      have e : 2 * c1 R * Real.sqrt |(r.valMinAbs : ℝ)|
          = c1 R * Real.sqrt |(r.valMinAbs : ℝ)| + c1 R * Real.sqrt |(r.valMinAbs : ℝ)| := by ring
      linarith
    refine le_trans (Finset.sum_le_sum h1) ?_
    rw [← Finset.mul_sum]
    have h3 : ∑ r ∈ Finset.univ.filter (fun r : ZMod q => v < |(r.valMinAbs : ℝ)|),
        Real.exp (-(c1 R * Real.sqrt |(r.valMinAbs : ℝ)|)) ≤ Sx (c1 R) := by
      have inj : Function.Injective (fun x : ZMod q => x.valMinAbs) := fun x y hxy => by
        have := congrArg (fun v : ℤ => (v : ZMod q)) hxy
        simpa only [ZMod.coe_valMinAbs] using this
      rw [← Finset.sum_image (f := fun j : ℤ => Real.exp (-(c1 R * Real.sqrt |(j:ℝ)|)))
        (g := fun x : ZMod q => x.valMinAbs) inj.injOn]
      exact (summable_exp_sqrt hc).sum_le_tsum _ fun _ _ => (Real.exp_pos _).le
    refine le_trans (mul_le_mul_of_nonneg_left h3 (mul_nonneg hA00 (Real.exp_pos _).le))
      (le_of_eq ?_)
    unfold Ak
    rw [← hA0]
    ring
  · subst hf
    exact le_trans (kernel_e hR0 hR hW q r hm hdvd hr h4)
      (mul_le_mul_of_nonneg_right hA (Real.exp_pos _).le)

/-! ### Smoothness (the remaining claim of Lemma 6.3) -/

lemma integrable_pow_exp_sqrt {c : ℝ} (hc : 0 < c) (n : ℕ) :
    Integrable fun v : ℝ => |v| ^ n * Real.exp (-(c * Real.sqrt |v|)) := by
  set g : ℝ → ℝ := fun v => |v| ^ n * Real.exp (-(c * Real.sqrt |v|)) with hg
  have h1 : IntegrableOn g (Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1 / 2) (s := (n:ℝ)) (b := c)
      (lt_of_lt_of_le (by norm_num) (Nat.cast_nonneg n)) (by norm_num) hc
    refine h.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [mem_Ioi] at hx
    simp only [hg]
    rw [abs_of_pos hx, Real.rpow_natCast, Real.sqrt_eq_rpow, neg_mul]
  have h2 : IntegrableOn g (Iio 0) := by
    have h := h1.comp_neg
    rw [neg_Ioi, neg_zero] at h
    refine h.congr_fun (fun x _ => ?_) measurableSet_Iio
    simp only [hg, abs_neg]
  have h3 : IntegrableOn g (Iic 0) := h2.congr_set_ae Iio_ae_eq_Iic.symm
  have h4 := h3.union h1
  rwa [Iic_union_Ioi, integrableOn_univ] at h4

open scoped FourierTransform in
/-- Every window of the class is smooth. -/
theorem adm_contDiff (hR : 0 < R) (h : Adm R f) : ContDiff ℝ (⊤ : ℕ∞) f := by
  set F : ℝ → ℂ := fun x => (f x : ℂ) with hF
  have hFi : Integrable F := h.good.integrable.ofReal
  have hFc : Continuous F := Complex.continuous_ofReal.comp h.cont
  have hFT : 𝓕 F = fun ξ => (ft f ξ : ℂ) := by
    funext ξ
    rw [Real.fourier_real_eq_integral_exp_smul]
    have hmc : Measurable fun u : ℝ => Real.cos (2 * π * ξ * u) :=
      Real.continuous_cos.measurable.comp (measurable_id.const_mul _)
    have hms : Measurable fun u : ℝ => Real.sin (2 * π * ξ * u) :=
      Real.continuous_sin.measurable.comp (measurable_id.const_mul _)
    have i1 := h.good.integrable_mul hmc fun _ => Real.abs_cos_le_one _
    have i2 := h.good.integrable_mul hms fun _ => Real.abs_sin_le_one _
    have hodd : ∫ x, f x * Real.sin (2 * π * ξ * x) = 0 := by
      have h3 := integral_neg_eq_self (fun x => f x * Real.sin (2 * π * ξ * x)) volume
      simp only [h.good.even, mul_neg, Real.sin_neg] at h3
      rw [integral_neg] at h3
      linarith
    have e : ∀ v : ℝ, Complex.exp (((-2 * π * v * ξ : ℝ) : ℂ) * Complex.I) • F v
        = ((f v * Real.cos (2 * π * ξ * v) : ℝ) : ℂ)
          - Complex.I * ((f v * Real.sin (2 * π * ξ * v) : ℝ) : ℂ) := by
      intro v
      rw [show (-2 * π * v * ξ : ℝ) = -(2 * π * ξ * v) by ring, smul_eq_mul, Complex.exp_mul_I,
        ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
      simp only [hF]
      push_cast
      ring
    simp_rw [e]
    rw [integral_sub i1.ofReal (i2.ofReal.const_mul _), integral_const_mul, integral_complex_ofReal,
      integral_complex_ofReal, hodd, Complex.ofReal_zero, mul_zero, sub_zero]
    rfl
  have hc := c1_pos hR
  have hmeas : AEStronglyMeasurable (𝓕 F) volume := by
    have hcont : Continuous (𝓕 F) :=
      VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
        (by exact continuous_inner) hFi
    exact hcont.aestronglyMeasurable
  have hdec : ∀ n : ℕ, Integrable fun v : ℝ => ‖v‖ ^ n * ‖𝓕 F v‖ := by
    intro n
    refine ((integrable_pow_exp_sqrt hc n).const_mul π).mono'
      ((continuous_norm.pow n).aestronglyMeasurable.mul hmeas.norm)
      (Eventually.of_forall fun v => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), Real.norm_eq_abs, hFT]
    simp only [Complex.norm_real, Real.norm_eq_abs]
    have h1 := mul_le_mul_of_nonneg_left (h.decay v) (show 0 ≤ |v| ^ n by positivity)
    refine le_trans h1 (le_of_eq (by ring))
  have hint : Integrable (𝓕 F) := by
    refine (integrable_norm_iff hmeas).1 ?_
    simpa using hdec 0
  have hinv := Continuous.fourierInv_fourier_eq hFc hFi hint
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (𝓕 (𝓕 F)) := Real.contDiff_fourier fun n _ => hdec n
  have hFs : ContDiff ℝ (⊤ : ℕ∞) F := by
    have e : F = fun y => 𝓕 (𝓕 F) (-y) := by
      funext y
      conv_lhs => rw [← hinv]
      exact Real.fourierInv_eq_fourier_neg _ _
    rw [e]
    exact hsm.comp contDiff_neg
  have e : f = fun x => Complex.reCLM (F x) := by
    funext x
    simp [hF]
  rw [e]
  exact Complex.reCLM.contDiff.comp hFs

/-! ### The tail on the large group -/

lemma dist0_emb {q N : ℕ} [NeZero q] [NeZero N] (hq : q ∣ N) (r : ZMod q) :
    dist0 (emb q N r) = |(r.valMinAbs : ℝ)| / q := by
  obtain ⟨m, hm⟩ := hq
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hm0 : 0 < m := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact absurd (by rw [hm, h, mul_zero]) (NeZero.ne N)
    · exact h
  have hdiv : N / q = m := by rw [hm, Nat.mul_div_cancel_left m hq0]
  have hv := r.valMinAbs_mem_Ioc
  rw [mem_Ioc] at hv
  have hs : (emb q N r).valMinAbs = (m:ℤ) * r.valMinAbs := by
    rw [ZMod.valMinAbs_spec]
    constructor
    · unfold emb
      rw [hdiv]
      have h1 : (q:ℤ) ∣ (r.val : ℤ) - r.valMinAbs := by
        refine (ZMod.intCast_eq_intCast_iff_dvd_sub r.valMinAbs r.val q).1 ?_
        rw [ZMod.coe_valMinAbs, Int.cast_natCast, ZMod.natCast_zmod_val]
      have h2 : (((m:ℤ) * r.valMinAbs : ℤ) : ZMod N) = (((m * r.val : ℕ) : ℤ) : ZMod N) := by
        rw [ZMod.intCast_eq_intCast_iff_dvd_sub]
        obtain ⟨k, hk⟩ := h1
        refine ⟨k, ?_⟩
        have hN : (N:ℤ) = q * m := by exact_mod_cast hm
        rw [hN]
        push_cast
        linear_combination (m:ℤ) * hk
      rw [h2, Int.cast_natCast]
    · have hN : (N:ℤ) = m * q := by rw [hm]; push_cast; ring
      have hmz : (0:ℤ) < m := by exact_mod_cast hm0
      rw [hN, mem_Ioc, mul_assoc]
      constructor
      · have := mul_lt_mul_of_pos_left hv.1 hmz
        rwa [mul_neg] at this
      · exact mul_le_mul_of_nonneg_left hv.2 hmz.le
  have hqr : (0:ℝ) < q := by exact_mod_cast hq0
  have hmr : (0:ℝ) < m := by exact_mod_cast hm0
  unfold dist0
  rw [hs, Nat.cast_natAbs, Int.cast_abs, Int.cast_mul, Int.cast_natCast, abs_mul,
    abs_of_pos hmr, hm, Nat.cast_mul]
  field_simp

/-- The tail of the kernel measure on `ZMod N`, in the form Lemma 6.5 (b) uses. -/
theorem kerW_tail (hR0 : 0 < R) (hR : R < 1 / 2) {f : ℝ → ℝ} (h : Adm R f)
    {q N : ℕ} [NeZero q] [NeZero N] (hqN : q ∣ N) (hq : 4 * sstar R ≤ q) (d : ℝ) (hd : 0 ≤ d) :
    ∑ z ∈ Finset.univ.filter (fun z : ZMod N => d < dist0 z), kerW (toWindow h hR) q N z
      ≤ Ak R * Real.exp (-(c1 R * Real.sqrt (d * q))) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have e : ∑ z ∈ Finset.univ.filter (fun z : ZMod N => d < dist0 z), kerW (toWindow h hR) q N z
      = ∑ r ∈ Finset.univ.filter (fun r : ZMod q => d * q < |(r.valMinAbs : ℝ)|),
          kap (toWindow h hR) q r := by
    unfold kerW
    rw [Finset.sum_comm, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Finset.sum_ite_eq]
    have iff : d < dist0 (emb q N r) ↔ d * q < |(r.valMinAbs : ℝ)| := by
      rw [dist0_emb hqN, lt_div_iff₀ hq0]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff]
  rw [e]
  exact (kernel_lemma hR0 hR h q hq).2.2.1 (d * q) (mul_nonneg hd hq0.le)

/-! ### Theorem 6.9 with the actual windows -/

open ThreePrimesShiftsM23 ThreePrimesSupportM24 in
/-- `support_theorem` with windows of the class `Adm` at all levels: no window is assumed. -/
theorem support_theorem_windows (ps : Fin 3 → ℕ) [∀ i, NeZero (ps i)] (hps : ∀ i, 2 ≤ ps i)
    (hR0 : 0 < R) (hR : R ≤ 1 / 16) (φ : Fin 3 → ℕ → ℝ → ℝ) (h : ∀ i m, Adm R (φ i m))
    (m0 : Fin 3 → ℕ) (hseed : ∀ i, 16 * sstar R ≤ 2 ^ m0 i) :
    ∃ K : ℝ, 0 < K ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X → Buffered R ps X →
      ∀ (N : ℕ) [NeZero N], X ∣ N → 2 * (X + 1 + Qmax R ps X) ∣ N →
        (∀ i, qq (ps i) (MM R ps i X) ∣ N) →
        ∃ (S : Finset (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℤ),
          (X:ℝ) ^ 2 ≤ K * V0 ps (fun i m => toWindow (h i m) (by linarith)) m0 N X * S.card ∧
          (∀ w ∈ S, ∀ i, |w i| ≤ 2 * (X:ℤ)) ∧ (∀ w ∈ S, |u w| ≤ (X:ℤ)) ∧
          (∀ w ∈ S, TwoPrimesEffective.Small (ps 0) (2 * R) (u w)) ∧
          (∀ w ∈ S, ∀ i : Fin 2, TwoPrimesEffective.Small (ps i.succ) (2 * R) (u w - w i)) :=
  support_theorem ps (fun i m => toWindow (h i m) (by linarith)) m0 hps hR0 hR hseed

end ThreePrimesWindowsM25
