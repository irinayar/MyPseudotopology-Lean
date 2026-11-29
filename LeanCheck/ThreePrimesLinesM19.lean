import LeanCheck.ThreePrimesCountsM18

/-!
# Counting small triples, second part (diagonal density for three bases, Section 6.4)

Contents: Lemma 6.13 (`line_bound`), an elementary planar lattice count replacing the use of
Pick's theorem (`planar_count`), the cross product bounds (`cross_bounds`), and
Proposition 6.15 (`block_bound`, `prefix_bound`).
-/

namespace ThreePrimesLinesM19

open Real Filter Topology ThreePrimesCountsM18

/-! ### Counting points separated by a finite set -/

lemma card_le_of_between (S E : Finset ℝ)
    (h : ∀ x ∈ S, ∀ y ∈ S, x < y → ∃ e ∈ E, x ≤ e ∧ e ≤ y) : S.card ≤ 2 * E.card + 1 := by
  have h1 : (S.filter (fun x => x ∈ E)).card ≤ E.card :=
    Finset.card_le_card (fun x hx => (Finset.mem_filter.mp hx).2)
  set T := S.filter (fun x => x ∉ E) with hT
  have h2 : T.card ≤ E.card + 1 := by
    have hmono : ∀ x ∈ T, ∀ y ∈ T, x < y →
        (E.filter (fun e => e < x)).card < (E.filter (fun e => e < y)).card := by
      intro x hx y hy hxy
      rw [hT, Finset.mem_filter] at hx hy
      obtain ⟨e, he, hxe, hey⟩ := h x hx.1 y hy.1 hxy
      have hxe' : x < e := lt_of_le_of_ne hxe (fun hc => hx.2 (hc ▸ he))
      have hey' : e < y := lt_of_le_of_ne hey (fun hc => hy.2 (hc ▸ he))
      apply Finset.card_lt_card
      refine (Finset.ssubset_iff_of_subset ?_).mpr ⟨e, ?_, ?_⟩
      · intro w hw
        rw [Finset.mem_filter] at hw ⊢
        exact ⟨hw.1, lt_trans hw.2 hxy⟩
      · exact Finset.mem_filter.mpr ⟨he, hey'⟩
      · rw [Finset.mem_filter]
        intro hc
        exact absurd hc.2 (not_lt.mpr hxe'.le)
    have hinj : Set.InjOn (fun x => (E.filter (fun e => e < x)).card) T := by
      intro x hx y hy hxy
      rcases lt_trichotomy x y with hlt | heq | hgt
      · exact absurd hxy (ne_of_lt (hmono x hx y hy hlt))
      · exact heq
      · exact absurd hxy.symm (ne_of_lt (hmono y hy x hx hgt))
    have himg : T.image (fun x => (E.filter (fun e => e < x)).card) ⊆ Finset.range (E.card + 1) := by
      intro m hm
      obtain ⟨x, -, rfl⟩ := Finset.mem_image.mp hm
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Finset.card_filter_le _ _)
    have h3 := Finset.card_le_card himg
    rwa [Finset.card_image_of_injOn hinj, Finset.card_range] at h3
  have h4 := Finset.card_filter_add_card_filter_not (s := S) (fun x => x ∈ E)
  rw [← hT] at h4
  omega

/-! ### Two elementary Taylor estimates -/

section Taylor

variable {F F1 F2 F3 : ℝ → ℝ} (h1 : ∀ x, HasDerivAt F (F1 x) x) (h2 : ∀ x, HasDerivAt F1 (F2 x) x)
  (h3 : ∀ x, HasDerivAt F2 (F3 x) x)

include h1 h2 in
lemma first_deriv_small {κ h δ M2 : ℝ} (hh : 0 < h)
    (hF : ∀ x ∈ Set.Icc (κ - h) (κ + h), |F x| ≤ δ)
    (hM : ∀ x ∈ Set.Icc (κ - h) (κ + h), |F2 x| ≤ M2) : |F1 κ| ≤ 2 * δ / h + M2 * h := by
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (h1 x).continuousAt
  have hc1 : Continuous F1 := continuous_iff_continuousAt.mpr fun x => (h2 x).continuousAt
  obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_slope F F1 (show κ < κ + h by linarith)
    hc.continuousOn (fun x _ => h1 x)
  rw [add_sub_cancel_left] at e
  obtain ⟨η, hη, e'⟩ := exists_hasDerivAt_eq_slope F1 F2 hξ.1 hc1.continuousOn (fun x _ => h2 x)
  have hηm : η ∈ Set.Icc (κ - h) (κ + h) :=
    ⟨by linarith [hη.1], by linarith [hη.2, hξ.2]⟩
  have hF2 := hM η hηm
  have hM2 : 0 ≤ M2 := le_trans (abs_nonneg _) hF2
  have hξκ : 0 < ξ - κ := by linarith [hξ.1]
  have e2 : F1 ξ - F1 κ = F2 η * (ξ - κ) := by
    rw [e']; field_simp
  have b1 : |F1 ξ - F1 κ| ≤ M2 * h := by
    rw [e2, abs_mul, abs_of_pos hξκ]
    exact mul_le_mul hF2 (by linarith [hξ.2]) hξκ.le hM2
  have b2 : |F1 ξ| ≤ 2 * δ / h := by
    rw [e, abs_div, abs_of_pos hh]
    refine div_le_div_of_nonneg_right ?_ hh.le
    have a1 := hF (κ + h) ⟨by linarith, le_rfl⟩
    have a2 := hF κ ⟨by linarith, by linarith⟩
    have := abs_sub (F (κ + h)) (F κ)
    linarith
  have := abs_sub_abs_le_abs_sub (F1 κ) (F1 ξ)
  rw [abs_sub_comm] at this
  linarith

include h1 h2 h3 in
lemma second_deriv_small {κ h δ M3 : ℝ} (hh : 0 < h)
    (hF : ∀ x ∈ Set.Icc (κ - h) (κ + h), |F x| ≤ δ)
    (hM : ∀ x ∈ Set.Icc (κ - h) (κ + h), |F3 x| ≤ M3) : |F2 κ| ≤ 4 * δ / h ^ 2 + M3 * h := by
  have hc1 : Continuous F1 := continuous_iff_continuousAt.mpr fun x => (h2 x).continuousAt
  have hc2 : Continuous F2 := continuous_iff_continuousAt.mpr fun x => (h3 x).continuousAt
  set φ : ℝ → ℝ := fun s => F (κ + s) + F (κ - s) with hφ
  have hφd : ∀ s, HasDerivAt φ (F1 (κ + s) - F1 (κ - s)) s := by
    intro s
    have a := (h1 (κ + s)).comp_const_add κ s
    have b := (h1 (κ - s)).comp_const_sub κ s
    exact (a.add b).congr_deriv (by ring)
  have hq : ∀ s : ℝ, HasDerivAt (fun s => s ^ 2) (2 * s) s := by
    intro s
    exact (hasDerivAt_pow 2 s).congr_deriv (by simp)
  have hφc : Continuous φ := continuous_iff_continuousAt.mpr fun x => (hφd x).continuousAt
  obtain ⟨s, hs, e⟩ := exists_ratio_hasDerivAt_eq_ratio_slope φ
    (fun s => F1 (κ + s) - F1 (κ - s)) hh hφc.continuousOn (fun x _ => hφd x)
    (fun s => s ^ 2) (fun s => 2 * s) (by fun_prop) (fun x _ => hq x)
  have hs0 : 0 < s := hs.1
  obtain ⟨η, hη, e'⟩ := exists_hasDerivAt_eq_slope F1 F2 (show κ - s < κ + s by linarith)
    hc1.continuousOn (fun x _ => h2 x)
  have e3 : F1 (κ + s) - F1 (κ - s) = F2 η * (2 * s) := by
    have e2 : κ + s - (κ - s) = 2 * s := by ring
    rw [e', e2, div_mul_cancel₀ _ (by positivity)]
  have key : φ h - φ 0 = F2 η * h ^ 2 := by
    have e4 : (h ^ 2 - 0 ^ 2) * (F1 (κ + s) - F1 (κ - s)) = (φ h - φ 0) * (2 * s) := e
    rw [e3] at e4
    have h2s : (2 * s) ≠ 0 := by positivity
    apply mul_right_cancel₀ h2s
    rw [← e4]; ring
  have hηm : η ∈ Set.Icc (κ - h) (κ + h) :=
    ⟨by linarith [hη.1, hs.2], by linarith [hη.2, hs.2]⟩
  have hM3 : 0 ≤ M3 := le_trans (abs_nonneg _) (hM η hηm)
  have hκm : κ ∈ Set.Icc (κ - h) (κ + h) := ⟨by linarith, by linarith⟩
  have b1 : |F2 η - F2 κ| ≤ M3 * h := by
    have h4 := (convex_Icc (κ - h) (κ + h)).norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := F2) (f' := F3) (C := M3) (fun x _ => (h3 x).hasDerivWithinAt)
      (fun x hx => by simpa [Real.norm_eq_abs] using hM x hx) hκm hηm
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at h4
    refine le_trans h4 (mul_le_mul_of_nonneg_left ?_ hM3)
    rw [abs_le]
    exact ⟨by linarith [hηm.1], by linarith [hηm.2]⟩
  have b2 : |F2 η| ≤ 4 * δ / h ^ 2 := by
    have hh2 : 0 < h ^ 2 := by positivity
    rw [le_div_iff₀ hh2]
    have e5 : |F2 η| * h ^ 2 = |φ h - φ 0| := by
      rw [key, abs_mul, abs_of_pos hh2]
    rw [e5]
    have a1 := hF (κ + h) ⟨by linarith, le_rfl⟩
    have a2 := hF (κ - h) ⟨le_rfl, by linarith⟩
    have a3 := hF κ hκm
    have e6 : φ h - φ 0 = (F (κ + h) + F (κ - h)) - (F κ + F κ) := by
      simp [hφ]
    rw [e6]
    refine le_trans (abs_sub _ _) ?_
    have := abs_add_le (F (κ + h)) (F (κ - h))
    have := abs_add_le (F κ) (F κ)
    linarith
  have := abs_sub_abs_le_abs_sub (F2 κ) (F2 η)
  rw [abs_sub_comm] at this
  linarith

end Taylor

/-! ### The three-term exponential with quadratic exponents -/

section Quad

variable (a b c A B1 C D E G : ℝ)

/-- First exponent. -/
def Xq (k : ℝ) : ℝ := A * k ^ 2 + B1 * k + C

/-- Its derivative. -/
def Xd (k : ℝ) : ℝ := 2 * A * k + B1

/-- The three-term function. -/
noncomputable def Fq (k : ℝ) : ℝ := a + b * exp (-(Xq A B1 C k)) + c * exp (-(Xq D E G k))

noncomputable def Fq1 (k : ℝ) : ℝ :=
  b * (-(Xd A B1 k) * exp (-(Xq A B1 C k))) + c * (-(Xd D E k) * exp (-(Xq D E G k)))

noncomputable def Fq2 (k : ℝ) : ℝ :=
  b * ((Xd A B1 k ^ 2 - 2 * A) * exp (-(Xq A B1 C k)))
    + c * ((Xd D E k ^ 2 - 2 * D) * exp (-(Xq D E G k)))

noncomputable def Fq3 (k : ℝ) : ℝ :=
  b * ((-(Xd A B1 k ^ 3) + 6 * A * Xd A B1 k) * exp (-(Xq A B1 C k)))
    + c * ((-(Xd D E k ^ 3) + 6 * D * Xd D E k) * exp (-(Xq D E G k)))

/-- The cubic in the Wronskian. -/
def Pq (k : ℝ) : ℝ :=
  Xd A B1 k * Xd D E k * (Xd A B1 k - Xd D E k) + Xd A B1 k * (2 * D) - 2 * A * Xd D E k

lemma hasDerivAt_Xq (k : ℝ) : HasDerivAt (Xq A B1 C) (Xd A B1 k) k := by
  have h := (((hasDerivAt_pow 2 k).const_mul A).add ((hasDerivAt_id k).const_mul B1)).add_const C
  exact h.congr_deriv (by unfold Xd; simp; ring)

lemma hasDerivAt_Xd (k : ℝ) : HasDerivAt (Xd A B1) (2 * A) k := by
  have h := ((hasDerivAt_id k).const_mul (2 * A)).add_const B1
  exact h.congr_deriv (by simp)

lemma hasDerivAt_E (k : ℝ) : HasDerivAt (fun k => exp (-(Xq A B1 C k)))
    (-(Xd A B1 k) * exp (-(Xq A B1 C k))) k := by
  exact (hasDerivAt_Xq A B1 C k).neg.exp.congr_deriv (by simp only [Pi.neg_apply]; ring)

lemma hasDerivAt_E1 (k : ℝ) : HasDerivAt (fun k => -(Xd A B1 k) * exp (-(Xq A B1 C k)))
    ((Xd A B1 k ^ 2 - 2 * A) * exp (-(Xq A B1 C k))) k := by
  have h := (hasDerivAt_Xd A B1 k).neg.mul (hasDerivAt_E A B1 C k)
  exact h.congr_deriv (by simp only [Pi.neg_apply]; ring)

lemma hasDerivAt_E2 (k : ℝ) : HasDerivAt (fun k => (Xd A B1 k ^ 2 - 2 * A) * exp (-(Xq A B1 C k)))
    ((-(Xd A B1 k ^ 3) + 6 * A * Xd A B1 k) * exp (-(Xq A B1 C k))) k := by
  have h := (((hasDerivAt_Xd A B1 k).pow 2).sub_const (2 * A)).mul (hasDerivAt_E A B1 C k)
  exact h.congr_deriv (by simp only [Pi.pow_apply]; push_cast; ring)

lemma hasDerivAt_Fq (k : ℝ) : HasDerivAt (Fq a b c A B1 C D E G) (Fq1 b c A B1 C D E G k) k :=
  (((hasDerivAt_E A B1 C k).const_mul b).const_add a).add ((hasDerivAt_E D E G k).const_mul c)

lemma hasDerivAt_Fq1 (k : ℝ) :
    HasDerivAt (Fq1 b c A B1 C D E G) (Fq2 b c A B1 C D E G k) k :=
  ((hasDerivAt_E1 A B1 C k).const_mul b).add ((hasDerivAt_E1 D E G k).const_mul c)

lemma hasDerivAt_Fq2 (k : ℝ) :
    HasDerivAt (Fq2 b c A B1 C D E G) (Fq3 b c A B1 C D E G k) k :=
  ((hasDerivAt_E2 A B1 C k).const_mul b).add ((hasDerivAt_E2 D E G k).const_mul c)

open Polynomial in
/-- The zeros of the cubic. -/
lemma Pq_zeros (hA : A ≠ 0) (hD : D ≠ 0) (hAD : A ≠ D) :
    ∃ R : Finset ℝ, R.card ≤ 3 ∧ ∀ k, Pq A B1 D E k = 0 → k ∈ R := by
  set p : ℝ[X] := (Polynomial.C (2 * A) * X + Polynomial.C B1)
      * (Polynomial.C (2 * D) * X + Polynomial.C E)
      * ((Polynomial.C (2 * A) * X + Polynomial.C B1) - (Polynomial.C (2 * D) * X + Polynomial.C E))
    + (Polynomial.C (2 * A) * X + Polynomial.C B1) * Polynomial.C (2 * D)
    - Polynomial.C (2 * A) * (Polynomial.C (2 * D) * X + Polynomial.C E) with hp
  have heval : ∀ k, p.eval k = Pq A B1 D E k := by
    intro k
    simp only [hp, Pq, Xd, eval_add, eval_sub, eval_mul, eval_C, eval_X]
  have hdeg : p.natDegree ≤ 3 := by
    rw [hp]; compute_degree
  have hne : p ≠ 0 := by
    intro h0
    -- the third difference of a zero polynomial vanishes
    have e : Pq A B1 D E 3 - 3 * Pq A B1 D E 2 + 3 * Pq A B1 D E 1 - Pq A B1 D E 0
        = 6 * (8 * A * D * (A - D)) := by
      unfold Pq Xd; ring
    have hz : ∀ k, Pq A B1 D E k = 0 := fun k => by rw [← heval, h0, eval_zero]
    rw [hz, hz, hz, hz] at e
    have : 8 * A * D * (A - D) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hA) hD) (sub_ne_zero.mpr hAD)
    apply this
    linarith
  refine ⟨p.roots.toFinset, ?_, fun k hk => ?_⟩
  · exact le_trans (Multiset.toFinset_card_le _) (le_trans (card_roots' p) hdeg)
  · rw [Multiset.mem_toFinset, mem_roots hne]
    show p.eval k = 0
    rw [heval]; exact hk

/-- The derivative of the three-term function has at most nine zeros. -/
lemma Fq1_zeros (hb : b ≠ 0) (hA : A ≠ 0) (hD : D ≠ 0) (hAD : A ≠ D) :
    ∃ W : Finset ℝ, W.card ≤ 9 ∧ ∀ k, Fq1 b c A B1 C D E G k = 0 → k ∈ W := by
  obtain ⟨R, hR, hRz⟩ := Pq_zeros A B1 D E hA hD hAD
  set E0 : Finset ℝ := insert (-E / (2 * D)) R with hE0
  have hE0card : E0.card ≤ 4 := le_trans (Finset.card_insert_le _ _) (by omega)
  set h : ℝ → ℝ := fun k =>
    b * (Xd A B1 k / Xd D E k) * exp (Xq D E G k - Xq A B1 C k) + c with hh
  have hYd : ∀ k, k ∉ E0 → Xd D E k ≠ 0 := by
    intro k hk hz
    apply hk
    rw [hE0, Finset.mem_insert]
    left
    unfold Xd at hz
    rw [eq_div_iff (mul_ne_zero two_ne_zero hD)]
    linarith
  have hfac : ∀ k, Xd D E k ≠ 0 →
      Fq1 b c A B1 C D E G k = -(Xd D E k) * exp (-(Xq D E G k)) * h k := by
    intro k hk
    have e : exp (-(Xq A B1 C k)) = exp (-(Xq D E G k)) * exp (Xq D E G k - Xq A B1 C k) := by
      rw [← exp_add]; ring_nf
    unfold Fq1
    rw [hh, e]
    field_simp
    ring
  have hder : ∀ k, Xd D E k ≠ 0 → HasDerivAt h
      (-(b * exp (Xq D E G k - Xq A B1 C k) * Pq A B1 D E k / Xd D E k ^ 2)) k := by
    intro k hk
    have q := (hasDerivAt_Xd A B1 k).div (hasDerivAt_Xd D E k) hk
    have ex := ((hasDerivAt_Xq D E G k).sub (hasDerivAt_Xq A B1 C k)).exp
    have t := ((q.const_mul b).mul ex).add_const c
    refine t.congr_deriv ?_
    simp only [Pi.sub_apply, Pi.div_apply]
    unfold Pq
    field_simp
    ring
  have hbound : ∀ S : Finset ℝ, (∀ k ∈ S, Fq1 b c A B1 C D E G k = 0) → S.card ≤ 9 := by
    intro S hS
    have h1 := card_le_of_between S E0 (by
      intro x hx y hy hxy
      by_contra hcon
      push Not at hcon
      have hout : ∀ w ∈ Set.Icc x y, w ∉ E0 := by
        intro w hw hwE
        exact absurd hw.2 (not_le.mpr (hcon w hwE hw.1))
      have hzero : ∀ w ∈ S, w ∈ Set.Icc x y → h w = 0 := by
        intro w hw hwI
        have hnz := hYd w (hout w hwI)
        have h2 := hfac w hnz
        rw [hS w hw] at h2
        have h3 : -(Xd D E w) * exp (-(Xq D E G w)) ≠ 0 :=
          mul_ne_zero (neg_ne_zero.mpr hnz) (exp_pos _).ne'
        exact (mul_eq_zero.mp h2.symm).resolve_left h3
      have hx0 := hzero x hx ⟨le_rfl, hxy.le⟩
      have hy0 := hzero y hy ⟨hxy.le, le_rfl⟩
      have hcont : ContinuousOn h (Set.Icc x y) := fun w hw =>
        (hder w (hYd w (hout w hw))).continuousAt.continuousWithinAt
      obtain ⟨ξ, hξ, e⟩ := exists_hasDerivAt_eq_zero hxy hcont (hx0.trans hy0.symm)
        (fun w hw => hder w (hYd w (hout w (Set.Ioo_subset_Icc_self hw))))
      have hξI := Set.Ioo_subset_Icc_self hξ
      have hnz := hYd ξ (hout ξ hξI)
      rw [neg_eq_zero, div_eq_zero_iff] at e
      rcases e with e | e
      · have hP : Pq A B1 D E ξ = 0 :=
          (mul_eq_zero.mp e).resolve_left (mul_ne_zero hb (exp_pos _).ne')
        exact hout ξ hξI (Finset.mem_insert_of_mem (hRz ξ hP))
      · exact pow_ne_zero 2 hnz e)
    omega
  have hfin : {k | Fq1 b c A B1 C D E G k = 0}.Finite := by
    by_contra hinf
    obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf 10
    have := hbound S (fun k hk => hS hk)
    omega
  refine ⟨hfin.toFinset, hbound _ (fun k hk => ?_), fun k hk => ?_⟩
  · exact (Set.Finite.mem_toFinset hfin).mp hk
  · exact (Set.Finite.mem_toFinset hfin).mpr hk

/-- Between two points with no critical point in between, the function stays below the end values. -/
lemma Fq_small_between {k k' δ : ℝ} (hkk : k ≤ k')
    (hno : ∀ w ∈ Set.Icc k k', Fq1 b c A B1 C D E G w ≠ 0)
    (h1 : |Fq a b c A B1 C D E G k| ≤ δ) (h2 : |Fq a b c A B1 C D E G k'| ≤ δ) :
    ∀ x ∈ Set.Icc k k', |Fq a b c A B1 C D E G x| ≤ δ := by
  set F := Fq a b c A B1 C D E G with hF
  set F1 := Fq1 b c A B1 C D E G with hF1
  have hd : ∀ x, HasDerivAt F (F1 x) x := hasDerivAt_Fq a b c A B1 C D E G
  have hc1 : Continuous F1 := continuous_iff_continuousAt.mpr fun x =>
    (hasDerivAt_Fq1 b c A B1 C D E G x).continuousAt
  have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hsign : (∀ w ∈ Set.Icc k k', 0 < F1 w) ∨ (∀ w ∈ Set.Icc k k', F1 w < 0) := by
    by_contra hcon
    rw [not_or] at hcon
    push Not at hcon
    obtain ⟨⟨u, hu, hu0⟩, ⟨v, hv, hv0⟩⟩ := hcon
    have hmem : (0 : ℝ) ∈ Set.uIcc (F1 u) (F1 v) := by
      rw [Set.mem_uIcc]; exact Or.inl ⟨hu0, hv0⟩
    obtain ⟨w, hw, hw0⟩ := intermediate_value_uIcc hc1.continuousOn hmem
    exact hno w (Set.uIcc_subset_Icc hu hv hw) hw0
  intro x hx
  have hk : k ∈ Set.Icc k k' := ⟨le_rfl, hkk⟩
  have hk' : k' ∈ Set.Icc k k' := ⟨hkk, le_rfl⟩
  have a1 := abs_le.mp h1
  have a2 := abs_le.mp h2
  rw [abs_le]
  rcases hsign with hs | hs
  · have hm : MonotoneOn F (Set.Icc k k') :=
      monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _) hc.continuousOn
        (fun w _ => (hd w).hasDerivWithinAt)
        (fun w hw => (hs w (interior_subset hw)).le)
    exact ⟨le_trans a1.1 (hm hk hx hx.1), le_trans (hm hx hk' hx.2) a2.2⟩
  · have hm : AntitoneOn F (Set.Icc k k') :=
      antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _) hc.continuousOn
        (fun w _ => (hd w).hasDerivWithinAt)
        (fun w hw => (hs w (interior_subset hw)).le)
    exact ⟨le_trans a2.1 (hm hx hk' hx.2), le_trans (hm hk hx hx.1) a1.2⟩

/-- A cubic with leading coefficient `8 A D (A - D)` is not small at all of four points. -/
lemma Pq_large (k : ℝ) :
    ∃ κ ∈ Set.Icc (k + 1/4) (k + 3/4), |8 * A * D * (A - D)| / 288 ≤ |Pq A B1 D E κ| := by
  have e : Pq A B1 D E (k + 1/4 + 3 * (1/6)) - 3 * Pq A B1 D E (k + 1/4 + 2 * (1/6))
      + 3 * Pq A B1 D E (k + 1/4 + 1/6) - Pq A B1 D E (k + 1/4)
      = (8 * A * D * (A - D)) / 36 := by
    unfold Pq Xd; ring
  by_contra hcon
  push Not at hcon
  have h0 := abs_lt.mp (hcon (k + 1/4) ⟨le_rfl, by linarith⟩)
  have h1 := abs_lt.mp (hcon (k + 1/4 + 1/6) ⟨by linarith, by linarith⟩)
  have h2 := abs_lt.mp (hcon (k + 1/4 + 2 * (1/6)) ⟨by linarith, by linarith⟩)
  have h3 := abs_lt.mp (hcon (k + 1/4 + 3 * (1/6)) ⟨by linarith, by linarith⟩)
  have : |(8 * A * D * (A - D)) / 36| < |8 * A * D * (A - D)| / 36 := by
    rw [← e, abs_lt]
    constructor <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]
  rw [abs_div, abs_of_pos (show (0:ℝ) < 36 by norm_num)] at this
  exact lt_irrefl _ this

/-- The Wronskian estimate: the function cannot be very small on a whole unit interval. -/
lemma not_small_on_unit {k δ M0 M1 m0 Bc : ℝ}
    (ha : 1 ≤ |a|) (hb : |b| ≤ Bc) (hc : |c| ≤ Bc) (hM0 : 1 ≤ M0) (hM1 : 1 ≤ M1) (hm0 : 0 ≤ m0)
    (hA2 : |2 * A| ≤ M1) (hD2 : |2 * D| ≤ M1)
    (hXd : ∀ x ∈ Set.Icc k (k + 1), |Xd A B1 x| ≤ M1 ∧ |Xd D E x| ≤ M1)
    (hE : ∀ x ∈ Set.Icc k (k + 1), exp (-(Xq A B1 C x)) ≤ M0 ∧ exp (-(Xq D E G x)) ≤ M0)
    (hm : ∀ x ∈ Set.Icc k (k + 1), m0 ≤ exp (-(Xq A B1 C x)) * exp (-(Xq D E G x)))
    (hδ0 : 0 < δ) (hδ : δ ^ ((1:ℝ)/3) ≤ 1/4)
    (hF : ∀ x ∈ Set.Icc k (k + 1), |Fq a b c A B1 C D E G x| ≤ δ)
    (hbig : 108 * (1 + Bc) * M1 ^ 6 * M0 ^ 3 * δ ^ ((1:ℝ)/3)
      < |8 * A * D * (A - D)| / 288 * m0) : False := by
  set h : ℝ := δ ^ ((1:ℝ)/3) with hh
  have hh0 : 0 < h := rpow_pos_of_pos hδ0 _
  have hh3 : h ^ 3 = δ := by
    rw [hh, ← rpow_natCast, ← rpow_mul hδ0.le]
    norm_num
  obtain ⟨κ, hκ, hP⟩ := Pq_large A B1 D E k
  have hsub : ∀ x ∈ Set.Icc (κ - h) (κ + h), x ∈ Set.Icc k (k + 1) := by
    intro x hx
    exact ⟨by linarith [hx.1, hκ.1], by linarith [hx.2, hκ.2]⟩
  have hκI : κ ∈ Set.Icc k (k + 1) := hsub κ ⟨by linarith, by linarith⟩
  have hM10 : (0:ℝ) ≤ M1 := le_trans zero_le_one hM1
  have hM00 : (0:ℝ) ≤ M0 := le_trans zero_le_one hM0
  have hBc : 0 ≤ Bc := le_trans (abs_nonneg _) hb
  have hM12 : M1 ≤ M1 ^ 2 := le_self_pow₀ hM1 two_ne_zero
  have hM13 : M1 ^ 2 ≤ M1 ^ 3 := pow_le_pow_right₀ hM1 (by norm_num)
  -- bounds for the two exponentials and their derivatives
  have bnd : ∀ (A' B' C' : ℝ), |2 * A'| ≤ M1 → ∀ x, |Xd A' B' x| ≤ M1 →
      exp (-(Xq A' B' C' x)) ≤ M0 →
      |-(Xd A' B' x) * exp (-(Xq A' B' C' x))| ≤ M1 * M0 ∧
      |(Xd A' B' x ^ 2 - 2 * A') * exp (-(Xq A' B' C' x))| ≤ 2 * M1 ^ 2 * M0 ∧
      |(-(Xd A' B' x ^ 3) + 6 * A' * Xd A' B' x) * exp (-(Xq A' B' C' x))| ≤ 4 * M1 ^ 3 * M0 := by
    intro A' B' C' h2A x hx hex
    have he := (exp_pos (-(Xq A' B' C' x))).le
    have p2 : |Xd A' B' x ^ 2| ≤ M1 ^ 2 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 2
    have p3 : |Xd A' B' x ^ 3| ≤ M1 ^ 3 := by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) hx 3
    refine ⟨?_, ?_, ?_⟩
    · rw [abs_mul, abs_neg, abs_of_nonneg he]
      exact mul_le_mul hx hex he hM10
    · rw [abs_mul, abs_of_nonneg he]
      refine mul_le_mul ?_ hex he (by positivity)
      refine le_trans (abs_sub _ _) ?_
      linarith
    · rw [abs_mul, abs_of_nonneg he]
      refine mul_le_mul ?_ hex he (by positivity)
      refine le_trans (abs_add_le _ _) ?_
      rw [abs_neg]
      have e : 6 * A' * Xd A' B' x = 3 * ((2 * A') * Xd A' B' x) := by ring
      rw [e, abs_mul, abs_mul (2 * A'), abs_of_pos (show (0:ℝ) < 3 by norm_num)]
      have h4 : |2 * A'| * |Xd A' B' x| ≤ M1 * M1 := mul_le_mul h2A hx (abs_nonneg _) hM10
      have h5 : M1 * M1 ≤ M1 ^ 3 := by rw [← sq]; exact hM13
      linarith
  have two : ∀ (u v : ℝ) (K : ℝ), |u| ≤ K → |v| ≤ K → |b * u + c * v| ≤ 2 * Bc * K := by
    intro u v K hu hv
    have h1 : |b * u| ≤ Bc * K := by
      rw [abs_mul]; exact mul_le_mul hb hu (abs_nonneg _) hBc
    have h2 : |c * v| ≤ Bc * K := by
      rw [abs_mul]; exact mul_le_mul hc hv (abs_nonneg _) hBc
    refine le_trans (abs_add_le _ _) ?_
    linarith
  have hF2b : ∀ x ∈ Set.Icc (κ - h) (κ + h),
      |Fq2 b c A B1 C D E G x| ≤ 4 * Bc * M1 ^ 2 * M0 := by
    intro x hx
    have hxI := hsub x hx
    have h1 := (bnd A B1 C hA2 x (hXd x hxI).1 (hE x hxI).1).2.1
    have h2 := (bnd D E G hD2 x (hXd x hxI).2 (hE x hxI).2).2.1
    refine le_trans (two _ _ _ h1 h2) (le_of_eq ?_)
    ring
  have hF3b : ∀ x ∈ Set.Icc (κ - h) (κ + h),
      |Fq3 b c A B1 C D E G x| ≤ 8 * Bc * M1 ^ 3 * M0 := by
    intro x hx
    have hxI := hsub x hx
    have h1 := (bnd A B1 C hA2 x (hXd x hxI).1 (hE x hxI).1).2.2
    have h2 := (bnd D E G hD2 x (hXd x hxI).2 (hE x hxI).2).2.2
    refine le_trans (two _ _ _ h1 h2) (le_of_eq ?_)
    ring
  have hF0 : ∀ x ∈ Set.Icc (κ - h) (κ + h), |Fq a b c A B1 C D E G x| ≤ δ :=
    fun x hx => hF x (hsub x hx)
  have d1 := first_deriv_small (hasDerivAt_Fq a b c A B1 C D E G)
    (hasDerivAt_Fq1 b c A B1 C D E G) hh0 hF0 hF2b
  have d2 := second_deriv_small (hasDerivAt_Fq a b c A B1 C D E G)
    (hasDerivAt_Fq1 b c A B1 C D E G) (hasDerivAt_Fq2 b c A B1 C D E G) hh0 hF0 hF3b
  have hh1 : h ≤ 1 := le_trans hδ (by norm_num)
  have e1 : 2 * δ / h = 2 * h ^ 2 := by
    rw [← hh3]; field_simp
  have e2 : 4 * δ / h ^ 2 = 4 * h := by
    rw [← hh3]; field_simp
  rw [e1] at d1
  rw [e2] at d2
  set M : ℝ := (1 + Bc) * M1 ^ 3 * M0 with hM
  have hX3 : 1 ≤ M1 ^ 3 * M0 := one_le_mul_of_one_le_of_one_le (one_le_pow₀ hM1) hM0
  have hMB : Bc * (M1 ^ 3 * M0) + M1 ^ 3 * M0 = M := by rw [hM]; ring
  have hBX : 0 ≤ Bc * (M1 ^ 3 * M0) := mul_nonneg hBc (by positivity)
  have hBM2 : Bc * M1 ^ 2 * M0 ≤ Bc * (M1 ^ 3 * M0) := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hM13 hM00) hBc
  have hM1' : 1 ≤ M := by linarith
  have hhsq : h ^ 2 ≤ h := by
    rw [sq]; exact mul_le_of_le_one_left hh0.le hh1
  have f0 : |Fq a b c A B1 C D E G κ| ≤ M * h := by
    have h1 := hF0 κ ⟨by linarith, by linarith⟩
    have h2 : δ ≤ h := by
      rw [← hh3]; exact pow_le_of_le_one hh0.le hh1 (by norm_num)
    exact le_trans h1 (le_trans h2 (le_mul_of_one_le_left hh0.le hM1'))
  have f1 : |Fq1 b c A B1 C D E G κ| ≤ 6 * M * h := by
    have h1 : 4 * Bc * M1 ^ 2 * M0 * h ≤ 4 * M * h := by
      refine mul_le_mul_of_nonneg_right ?_ hh0.le
      have e : 4 * Bc * M1 ^ 2 * M0 = 4 * (Bc * M1 ^ 2 * M0) := by ring
      rw [e]; linarith [show (0:ℝ) ≤ M1 ^ 3 * M0 by positivity]
    have h2 : 2 * h ^ 2 ≤ 2 * M * h := by
      have h3 : h ≤ M * h := le_mul_of_one_le_left hh0.le hM1'
      have e : 2 * M * h = 2 * (M * h) := by ring
      rw [e]; linarith
    have e : 6 * M * h = 2 * M * h + 4 * M * h := by ring
    rw [e]; linarith
  have f2 : |Fq2 b c A B1 C D E G κ| ≤ 20 * M * h := by
    have h1 : 8 * Bc * M1 ^ 3 * M0 * h ≤ 8 * M * h := by
      refine mul_le_mul_of_nonneg_right ?_ hh0.le
      have e : 8 * Bc * M1 ^ 3 * M0 = 8 * (Bc * (M1 ^ 3 * M0)) := by ring
      rw [e]; linarith [show (0:ℝ) ≤ M1 ^ 3 * M0 by positivity]
    have h2 : 4 * h ≤ 12 * M * h := by
      have h3 : h ≤ M * h := le_mul_of_one_le_left hh0.le hM1'
      have e : 12 * M * h = 12 * (M * h) := by ring
      rw [e]; linarith
    have e : 20 * M * h = 12 * M * h + 8 * M * h := by ring
    rw [e]; linarith
  -- Cramer's rule
  set f : ℝ := exp (-(Xq A B1 C κ)) with hf
  set g : ℝ := exp (-(Xq D E G κ)) with hg
  set fd : ℝ := -(Xd A B1 κ) * f with hfd
  set gd : ℝ := -(Xd D E κ) * g with hgd
  set fdd : ℝ := (Xd A B1 κ ^ 2 - 2 * A) * f with hfdd
  set gdd : ℝ := (Xd D E κ ^ 2 - 2 * D) * g with hgdd
  have hW : fd * gdd - gd * fdd = f * g * Pq A B1 D E κ := by
    rw [hfd, hgd, hfdd, hgdd]; unfold Pq; ring
  have cramer : a * (fd * gdd - gd * fdd)
      = Fq a b c A B1 C D E G κ * (fd * gdd - gd * fdd)
        - Fq1 b c A B1 C D E G κ * (f * gdd - g * fdd)
        + Fq2 b c A B1 C D E G κ * (f * gd - g * fd) := by
    unfold Fq Fq1 Fq2
    rw [← hf, ← hg, ← hfd, ← hgd, ← hfdd, ← hgdd]
    ring
  have hf0 : 0 < f := by rw [hf]; exact exp_pos _
  have hg0 : 0 < g := by rw [hg]; exact exp_pos _
  have hfa : |f| ≤ M0 := by rw [abs_of_pos hf0]; exact (hE κ hκI).1
  have hga : |g| ≤ M0 := by rw [abs_of_pos hg0]; exact (hE κ hκI).2
  have bf := bnd A B1 C hA2 κ (hXd κ hκI).1 (hE κ hκI).1
  have bg := bnd D E G hD2 κ (hXd κ hκI).2 (hE κ hκI).2
  have hfda : |fd| ≤ M1 * M0 := bf.1
  have hgda : |gd| ≤ M1 * M0 := bg.1
  have hfdda : |fdd| ≤ 2 * M1 ^ 2 * M0 := bf.2.1
  have hgdda : |gdd| ≤ 2 * M1 ^ 2 * M0 := bg.2.1
  have cof : ∀ u v w z K L : ℝ, |u| ≤ K → |v| ≤ K → |w| ≤ L → |z| ≤ L → |u * z - v * w| ≤ 2 * K * L := by
    intro u v w z K L hu hv hw hz
    have hK : 0 ≤ K := le_trans (abs_nonneg _) hu
    have h1 : |u * z| ≤ K * L := by rw [abs_mul]; exact mul_le_mul hu hz (abs_nonneg _) hK
    have h2 : |v * w| ≤ K * L := by rw [abs_mul]; exact mul_le_mul hv hw (abs_nonneg _) hK
    refine le_trans (abs_sub _ _) ?_
    linarith
  set Q : ℝ := 4 * M1 ^ 3 * M0 ^ 2 with hQ
  have hM02 : M0 ^ 2 = M0 * M0 := sq M0
  have c1 : |fd * gdd - gd * fdd| ≤ Q := by
    refine le_trans (cof _ _ _ _ _ _ hfda hgda hfdda hgdda) (le_of_eq ?_)
    rw [hQ]; ring
  have c2 : |f * gdd - g * fdd| ≤ Q := by
    refine le_trans (cof _ _ _ _ _ _ hfa hga hfdda hgdda) ?_
    have e : 2 * M0 * (2 * M1 ^ 2 * M0) = 4 * M1 ^ 2 * M0 ^ 2 := by ring
    rw [e, hQ]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have c3 : |f * gd - g * fd| ≤ Q := by
    refine le_trans (cof _ _ _ _ _ _ hfa hga hfda hgda) ?_
    have e : 2 * M0 * (M1 * M0) = 2 * M1 * M0 ^ 2 := by ring
    rw [e, hQ]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    linarith [show (0:ℝ) ≤ M1 ^ 3 by positivity]
  have hMh : 0 ≤ M * h := mul_nonneg (le_trans zero_le_one hM1') hh0.le
  have prod : ∀ u v K : ℝ, |u| ≤ K → |v| ≤ Q → |u * v| ≤ K * Q := by
    intro u v K hu hv
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) (le_trans (abs_nonneg _) hu)
  have total : |a * (fd * gdd - gd * fdd)| ≤ 27 * M * h * Q := by
    rw [cramer]
    have t1 := prod _ _ _ f0 c1
    have t2 := prod _ _ _ f1 c2
    have t3 := prod _ _ _ f2 c3
    refine le_trans (abs_add_le _ _) ?_
    have t4 := abs_sub (Fq a b c A B1 C D E G κ * (fd * gdd - gd * fdd))
      (Fq1 b c A B1 C D E G κ * (f * gdd - g * fdd))
    have e : 27 * M * h * Q = M * h * Q + 6 * M * h * Q + 20 * M * h * Q := by ring
    rw [e]; linarith
  have lower : |8 * A * D * (A - D)| / 288 * m0 ≤ |a * (fd * gdd - gd * fdd)| := by
    have h1 : |8 * A * D * (A - D)| / 288 * m0 ≤ |fd * gdd - gd * fdd| := by
      rw [hW, abs_mul (f * g), abs_of_pos (mul_pos hf0 hg0), mul_comm (f * g)]
      exact mul_le_mul hP (hm κ hκI) hm0 (abs_nonneg _)
    rw [abs_mul a]
    exact le_trans h1 (le_mul_of_one_le_left (abs_nonneg _) ha)
  have e : 27 * M * h * Q = 108 * (1 + Bc) * M1 ^ 6 * M0 ^ 3 * h := by
    rw [hM, hQ]; ring
  linarith

end Quad

/-! ### Lemma 6.13: small triples on one affine line -/

variable (P : Logs)

lemma two_le_l (i : Fin 3) : P.l i ≤ P.l 2 := by
  have h1 := P.h01
  have h2 := P.h12
  fin_cases i
  · exact (lt_trans h1 h2).le
  · exact h2.le
  · exact le_rfl

lemma alpha_two_le (i : Fin 3) : alpha P 2 ≤ alpha P i := by
  unfold alpha
  exact div_le_div_of_nonneg_left (sqrt_nonneg _) (sqrt_pos.mpr (l_pos P i))
    (sqrt_le_sqrt (two_le_l P i))

lemma l_alpha_sq (i : Fin 3) : P.l i * alpha P i ^ 2 = P.l 0 := by
  unfold alpha
  rw [div_pow, sq_sqrt (l_pos P 0).le, sq_sqrt (l_pos P i).le]
  have := l_pos P i
  field_simp

/-- `log (2 x) ^ m` is small compared with `x`. -/
lemma log_pow_small (m : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop, log (2 * x) ^ m ≤ ε * x := by
  have h := Real.tendsto_pow_log_div_mul_add_atTop 1 0 m one_ne_zero
  have h' := h.eventually (gt_mem_nhds (show (0:ℝ) < ε / 2 by positivity))
  have h2 : Tendsto (fun x : ℝ => 2 * x) atTop atTop :=
    Tendsto.const_mul_atTop (by norm_num) tendsto_id
  filter_upwards [h2.eventually h', eventually_gt_atTop (0:ℝ)] with x hx hx0
  rw [one_mul, add_zero, div_lt_iff₀ (by positivity)] at hx
  have e : ε / 2 * (2 * x) = ε * x := by ring
  rw [e] at hx
  exact hx.le

/-- The deviations of a late small triple whose first level is in `[N, 2N)`. -/
lemma block_levels (B : ℕ) : ∃ T : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ N : ℕ, T ≤ N → ∀ (z : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) (a b c : ℤ), Late T z →
      Res P B z σ a b c → N ≤ z 0 → z 0 < 2 * N →
      (∀ i, |(z i : ℝ) - alpha P i * z 0| ≤ C * log (2 * N) / N) ∧
      (0.8 : ℝ) * N ≤ tt P z σ ∧ (∀ i, z i ≤ 2 * N) ∧ XX P z σ ≤ log (4 * B) := by
  obtain ⟨T1, C, hC, hlev⟩ := levels P B
  obtain ⟨T2, K, htight⟩ := tight P B
  refine ⟨max T1 (max T2 1), C, hC, fun N hN z σ a b c hlate h hN1 hN2 => ?_⟩
  have hl1 : Late T1 z := fun i => le_trans (le_max_left _ _) (hlate i)
  have hl2 : Late T2 z := fun i =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hlate i)
  have hNpos : 0 < N := lt_of_lt_of_le Nat.one_pos
    (le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN)
  obtain ⟨hdev, hlow, -, hz⟩ := hlev z σ a b c hl1 h
  obtain ⟨hX, -, -, -⟩ := htight z σ a b c hl2 h
  have hNr : (0:ℝ) < N := by exact_mod_cast hNpos
  have hn1 : (N:ℝ) ≤ (z 0 : ℝ) := by exact_mod_cast hN1
  have hn2 : (z 0 : ℝ) ≤ 2 * N := by exact_mod_cast hN2.le
  have hnpos : (0:ℝ) < (z 0 : ℝ) := lt_of_lt_of_le hNr hn1
  refine ⟨fun i => le_trans (hdev i) ?_, le_trans (mul_le_mul_of_nonneg_left hn1 (by norm_num)) hlow,
    fun i => le_trans (hz i) (by omega), hX⟩
  have h1 : log (z 0 : ℝ) ≤ log (2 * N) := log_le_log hnpos hn2
  have h2 : 0 ≤ log (z 0 : ℝ) := log_nonneg (by exact_mod_cast (show 1 ≤ z 0 by omega))
  exact div_le_div₀ (mul_nonneg hC (le_trans h2 h1)) (mul_le_mul_of_nonneg_left h1 hC) hNr hn1

set_option maxHeartbeats 2000000 in
theorem line_bound (B : ℕ) : ∃ T M : ℕ, ∀ N : ℕ, T ≤ N → ∀ (σ : Equiv.Perm (Fin 3))
    (z0 g : Fin 3 → ℤ), (∃ i, g i ≠ 0) → ∀ S : Finset ℤ,
    (∀ k ∈ S, ∃ z : Fin 3 → ℕ, (∀ i, (z i : ℤ) = z0 i + k * g i) ∧ Late T z ∧ N ≤ z 0 ∧
      z 0 < 2 * N ∧ ∃ a b c, Res P B z σ a b c) → S.card ≤ M := by
  obtain ⟨T1, C, hC, hbl⟩ := block_levels P B
  obtain ⟨T2, K2, htight⟩ := tight P B
  obtain ⟨c0, hc0, K, htwo⟩ := P.twoLog
  set L : ℝ := P.l 2 with hL
  have hLpos : 0 < L := l_pos P 2
  have hL1 : (0.69 : ℝ) ≤ L := l_ge P 2
  set q : ℕ := ⌈10 * L * C⌉₊ with hq
  set c4 : ℝ := c0 / 4 ^ K with hc4
  have hc4pos : 0 < c4 := by rw [hc4]; positivity
  set m : ℕ := 6 * K + 5 * q + 12 with hm
  set rhs : ℝ := c4 ^ 3 / 36 / (108 * (1 + B) * (24 * L) ^ 6 * 2 ^ (5 * q)) with hrhs
  have hrhspos : 0 < rhs := by rw [hrhs]; positivity
  have ha2 : 0 < alpha P 2 := alpha_pos P 2
  have hev : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ x ^ m * exp (-(0.4/3) * x) < rhs ∧
      exp (-(0.4/3) * x) ≤ 1/4 ∧ C * log (2 * x) / x < alpha P 2 / 2 ∧ C * log (2 * x) / x ≤ 1/4 ∧
      0 ≤ log (2 * x) := by
    have h1 := pow_exp_small m (b := 0.4/3) (ε := rhs) (by norm_num) hrhspos
    have h2 := pow_exp_small 0 (b := 0.4/3) (ε := 1/4) (by norm_num) (by norm_num)
    have hmin : 0 < min (alpha P 2 / 2) (1/4) := lt_min (by positivity) (by norm_num)
    have h3 := log_pow_small 1 (ε := min (alpha P 2 / 2) (1/4) / (C + 1)) (div_pos hmin (by linarith))
    filter_upwards [h1, h2, h3, eventually_ge_atTop (1:ℝ)] with x a1 a2 a3 a4
    have hx0 : 0 < x := lt_of_lt_of_le one_pos a4
    have hlog : 0 ≤ log (2 * x) := log_nonneg (by linarith)
    rw [pow_one] at a3
    have key : C * log (2 * x) / x < min (alpha P 2 / 2) (1/4) := by
      rw [div_lt_iff₀ hx0]
      have h4 : (C + 1) * log (2 * x) ≤ min (alpha P 2 / 2) (1/4) * x := by
        have h5 := mul_le_mul_of_nonneg_left a3 (show 0 ≤ C + 1 by linarith)
        have e : (C + 1) * (min (alpha P 2 / 2) (1/4) / (C + 1) * x)
            = min (alpha P 2 / 2) (1/4) * x := by
          have : C + 1 ≠ 0 := by linarith
          field_simp
        rwa [e] at h5
      rcases eq_or_lt_of_le hlog with h0 | h0
      · rw [← h0, mul_zero]; exact mul_pos hmin hx0
      · linarith
    refine ⟨a4, a1, ?_, lt_of_lt_of_le key (min_le_left _ _), (lt_of_lt_of_le key (min_le_right _ _)).le,
      hlog⟩
    simpa using a2.le
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  set T : ℕ := max T1 (max T2 (⌈x0⌉₊ + 1)) with hT
  refine ⟨T, 2 * B * (2 * B + 1) ^ 2 * 19 + 1, fun N hN σ z0 g hg S hS => ?_⟩
  by_cases hS1 : S.card ≤ 1
  · omega
  obtain ⟨k1, hk1, k2, hk2, hk12⟩ := Finset.one_lt_card.mp (not_le.mp hS1)
  -- the data of N
  have hNx : x0 ≤ (N:ℝ) := by
    have h1 : x0 ≤ (⌈x0⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈x0⌉₊ + 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    have h3 : (⌈x0⌉₊ : ℝ) + 1 ≤ (N:ℝ) := by exact_mod_cast h2
    linarith
  obtain ⟨f1, f2, f3, f4, f5, f6⟩ := hx0 _ hNx
  have hNpos : (0:ℝ) < N := lt_of_lt_of_le one_pos f1
  set δN : ℝ := C * log (2 * N) / N with hδN
  have hδN0 : 0 ≤ δN := div_nonneg (mul_nonneg hC f6) hNpos.le
  have hNT1 : T1 ≤ N := le_trans (le_max_left _ _) hN
  -- facts about each member
  have hmem : ∀ k ∈ S, ∃ z : Fin 3 → ℕ, (∀ i, (z i : ℝ) = (z0 i : ℝ) + k * g i) ∧
      (∀ i, |(z i : ℝ) - alpha P i * z 0| ≤ δN) ∧ N ≤ z 0 ∧ z 0 < 2 * N ∧
      (0.8 : ℝ) * N ≤ tt P z σ ∧ (∀ i, z i ≤ 2 * N) ∧ (∀ i, (z i : ℤ) = z0 i + k * g i) ∧
      Late T2 z ∧ ∃ a b c, Res P B z σ a b c := by
    intro k hk
    obtain ⟨z, hz, hlate, h1, h2, a, b, c, h⟩ := hS k hk
    have hl1 : Late T1 z := fun i => le_trans (le_max_left _ _) (hlate i)
    have hl2 : Late T2 z := fun i =>
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hlate i)
    obtain ⟨d1, d2, d3, -⟩ := hbl N hNT1 z σ a b c hl1 h h1 h2
    refine ⟨z, fun i => ?_, d1, h1, h2, d2, d3, hz, hl2, a, b, c, h⟩
    have := hz i
    exact_mod_cast this
  obtain ⟨y1, r1, v1, n1, m1, -, b1, i1, -, -⟩ := hmem k1 hk1
  obtain ⟨y2, r2, v2, n2, m2, -, b2, i2, -, -⟩ := hmem k2 hk2
  have hk21 : (1:ℝ) ≤ |(k2:ℝ) - k1| := by
    have : (1:ℤ) ≤ |k2 - k1| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hk12))
    exact_mod_cast this
  have hgdiff : ∀ i, (y2 i : ℝ) - y1 i = ((k2:ℝ) - k1) * g i := by
    intro i; rw [r1 i, r2 i]; ring
  have hgbound : ∀ i, |(g i : ℝ)| ≤ 2 * N := by
    intro i
    have h1 : |(g i : ℝ)| ≤ |(y2 i : ℝ) - y1 i| := by
      rw [hgdiff, abs_mul]
      exact le_mul_of_one_le_left (abs_nonneg _) hk21
    refine le_trans h1 ?_
    have e1 : (y1 i : ℝ) ≤ 2 * N := by exact_mod_cast b1 i
    have e2 : (y2 i : ℝ) ≤ 2 * N := by exact_mod_cast b2 i
    have z1 : (0:ℝ) ≤ y1 i := Nat.cast_nonneg _
    have z2 : (0:ℝ) ≤ y2 i := Nat.cast_nonneg _
    rw [abs_le]
    constructor <;> linarith
  have hslope : ∀ i, |(g i : ℝ) - alpha P i * g 0| ≤ 2 * δN := by
    intro i
    have h1 : |((k2:ℝ) - k1) * ((g i : ℝ) - alpha P i * g 0)| ≤ 2 * δN := by
      have e : ((k2:ℝ) - k1) * ((g i : ℝ) - alpha P i * g 0)
          = ((y2 i : ℝ) - alpha P i * y2 0) - ((y1 i : ℝ) - alpha P i * y1 0) := by
        have a1 := hgdiff i
        have a2 := hgdiff 0
        linear_combination (-1 : ℝ) * a1 + (alpha P i) * a2
      rw [e]
      refine le_trans (abs_sub _ _) ?_
      linarith [v1 i, v2 i]
    rw [abs_mul] at h1
    exact le_trans (le_mul_of_one_le_left (abs_nonneg _) hk21) h1
  have hg0 : g 0 ≠ 0 := by
    intro h0
    obtain ⟨i, hi⟩ := hg
    apply hi
    have h1 := hslope i
    rw [h0, Int.cast_zero, mul_zero, sub_zero] at h1
    have h2 : |(g i : ℝ)| < 1 := lt_of_le_of_lt h1 (by linarith)
    have h3 : |g i| < 1 := by exact_mod_cast h2
    exact Int.abs_lt_one_iff.mp h3
  have hgne : ∀ i, g i ≠ 0 := by
    intro i h0
    have h1 := hslope i
    rw [h0, Int.cast_zero, zero_sub, abs_neg, abs_mul, abs_of_pos (alpha_pos P i)] at h1
    have h2 : (1:ℝ) ≤ |(g 0 : ℝ)| := by exact_mod_cast Int.one_le_abs hg0
    have h3 : alpha P i ≤ alpha P i * |(g 0 : ℝ)| := le_mul_of_one_le_right (alpha_pos P i).le h2
    have h4 := alpha_two_le P i
    linarith
  -- the two quadratic exponents
  have hσne : ∀ i j : Fin 3, i ≠ j → σ i ≠ σ j := fun i j h hc => h (σ.injective hc)
  set p := σ 0 with hp
  set s1 := σ 1 with hs1
  set s2 := σ 2 with hs2
  set A : ℝ := P.l s1 * (g s1 : ℝ) ^ 2 - P.l p * (g p : ℝ) ^ 2 with hA
  set B1 : ℝ := 2 * (P.l s1 * z0 s1 * g s1 - P.l p * z0 p * g p) with hB1
  set C0 : ℝ := P.l s1 * (z0 s1 : ℝ) ^ 2 - P.l p * (z0 p : ℝ) ^ 2 with hC0
  set D : ℝ := P.l s2 * (g s2 : ℝ) ^ 2 - P.l p * (g p : ℝ) ^ 2 with hD
  set E : ℝ := 2 * (P.l s2 * z0 s2 * g s2 - P.l p * z0 p * g p) with hE
  set G : ℝ := P.l s2 * (z0 s2 : ℝ) ^ 2 - P.l p * (z0 p : ℝ) ^ 2 with hG
  have hsqb : ∀ i, |(((g i) ^ 2 : ℤ) : ℝ)| ≤ 4 * (N:ℝ) ^ 2 := by
    intro i
    push_cast
    rw [abs_of_nonneg (sq_nonneg _), ← sq_abs]
    have := pow_le_pow_left₀ (abs_nonneg _) (hgbound i) 2
    nlinarith
  have hpair : ∀ i j : Fin 3, i ≠ j →
      c4 / (N:ℝ) ^ (2 * K) ≤ |P.l i * (g i : ℝ) ^ 2 - P.l j * (g j : ℝ) ^ 2| := by
    intro i j hij
    have h := htwo i j hij _ _ (Or.inl (pow_ne_zero 2 (hgne i))) (4 * (N:ℝ) ^ 2) (hsqb i) (hsqb j)
    have e : c4 / (N:ℝ) ^ (2 * K) = c0 / (4 * (N:ℝ) ^ 2) ^ K := by
      rw [hc4, mul_pow, ← pow_mul, div_div]
    rw [e, mul_comm (P.l i), mul_comm (P.l j)]
    push_cast at h
    exact h
  have hAl : c4 / (N:ℝ) ^ (2 * K) ≤ |A| := hpair s1 p (hσne 1 0 (by decide))
  have hDl : c4 / (N:ℝ) ^ (2 * K) ≤ |D| := hpair s2 p (hσne 2 0 (by decide))
  have hADl : c4 / (N:ℝ) ^ (2 * K) ≤ |A - D| := by
    have e : A - D = P.l s1 * (g s1 : ℝ) ^ 2 - P.l s2 * (g s2 : ℝ) ^ 2 := by rw [hA, hD]; ring
    rw [e]; exact hpair s1 s2 (hσne 1 2 (by decide))
  have hposc : 0 < c4 / (N:ℝ) ^ (2 * K) := div_pos hc4pos (pow_pos hNpos _)
  have hA0 : A ≠ 0 := fun h => by rw [h, abs_zero] at hAl; linarith
  have hD0 : D ≠ 0 := fun h => by rw [h, abs_zero] at hDl; linarith
  have hAD : A ≠ D := fun h => by rw [h, sub_self, abs_zero] at hADl; linarith
  -- the value of the exponents along the line
  have hXq : ∀ (k : ℝ), Xq A B1 C0 k
      = P.l s1 * (z0 s1 + k * g s1) ^ 2 - P.l p * (z0 p + k * g p) ^ 2 := by
    intro k; unfold Xq; rw [hA, hB1, hC0]; ring
  have hYq : ∀ (k : ℝ), Xq D E G k
      = P.l s2 * (z0 s2 + k * g s2) ^ 2 - P.l p * (z0 p + k * g p) ^ 2 := by
    intro k; unfold Xq; rw [hD, hE, hG]; ring
  have hXd : ∀ (k : ℝ), Xd A B1 k
      = 2 * (P.l s1 * (z0 s1 + k * g s1) * g s1 - P.l p * (z0 p + k * g p) * g p) := by
    intro k; unfold Xd; rw [hA, hB1]; ring
  have hYd : ∀ (k : ℝ), Xd D E k
      = 2 * (P.l s2 * (z0 s2 + k * g s2) * g s2 - P.l p * (z0 p + k * g p) * g p) := by
    intro k; unfold Xd; rw [hD, hE]; ring
  -- one vector at a time
  have hfib : ∀ (a b c : ℤ), a ≠ 0 → |a| ≤ B → |b| ≤ B → |c| ≤ B → ∀ M : Finset ℤ, M ⊆ S →
      (∀ k ∈ M, ∀ z : Fin 3 → ℕ, (∀ i, (z i : ℤ) = z0 i + k * g i) → Res P B z σ a b c) →
      M.card ≤ 19 := by
    intro a b c ha haB hbB hcB M hMS hM
    rcases Finset.eq_empty_or_nonempty M with h0 | ⟨k0, hk0⟩
    · rw [h0]; simp
    have hb0 : b ≠ 0 := by
      obtain ⟨z, -, -, -, -, -, -, iz, lz, -⟩ := hmem k0 (hMS hk0)
      exact (htight z σ a b c lz (hM k0 hk0 z iz)).2.1
    set F := Fq (a:ℝ) b c A B1 C0 D E G with hF
    obtain ⟨W, hW, hWz⟩ := Fq1_zeros (b:ℝ) (c:ℝ) A B1 C0 D E G (by exact_mod_cast hb0) hA0 hD0 hAD
    have hsmall : ∀ k ∈ M, |F k| ≤ exp (-(0.4) * N) := by
      intro k hk
      obtain ⟨z, rz, -, -, -, tz, -, iz, -, -⟩ := hmem k (hMS hk)
      have h := hM k hk z iz
      have eX : XX P z σ = Xq A B1 C0 k := by
        rw [hXq, ← rz, ← rz]; unfold XX Lam; rw [← hp, ← hs1]; ring
      have eY : YY P z σ = Xq D E G k := by
        rw [hYq, ← rz, ← rz]; unfold YY Lam; rw [← hp, ← hs2]; ring
      have hn := h.near
      rw [eX, eY] at hn
      refine le_trans hn.le (exp_le_exp.mpr ?_)
      linarith
    have himg : (M.image (fun k : ℤ => (k:ℝ))).card ≤ 2 * W.card + 1 := by
      refine card_le_of_between _ W (fun x hx y hy hxy => ?_)
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨k', hk', rfl⟩ := Finset.mem_image.mp hy
      by_contra hcon
      push Not at hcon
      have hkk : k < k' := by exact_mod_cast hxy
      have hkk1 : (k:ℝ) + 1 ≤ (k':ℝ) := by exact_mod_cast Int.add_one_le_of_lt hkk
      have hno : ∀ w ∈ Set.Icc (k:ℝ) k', Fq1 (b:ℝ) c A B1 C0 D E G w ≠ 0 := by
        intro w hw h0
        exact absurd hw.2 (not_le.mpr (hcon w (hWz w h0) hw.1))
      have hbetween := Fq_small_between (a:ℝ) b c A B1 C0 D E G hxy.le hno (hsmall k hk) (hsmall k' hk')
      obtain ⟨z, rz, vz, nz, mz, -, -, -, -, -⟩ := hmem k (hMS hk)
      obtain ⟨z', rz', vz', nz', mz', -, -, -, -, -⟩ := hmem k' (hMS hk')
      -- bounds on the segment
      have hseg : ∀ x ∈ Set.Icc (k:ℝ) (k + 1),
          (∀ i, |((z0 i : ℝ) + x * g i) - alpha P i * ((z0 0 : ℝ) + x * g 0)| ≤ δN) ∧
          (N:ℝ) ≤ (z0 0 : ℝ) + x * g 0 ∧ (z0 0 : ℝ) + x * g 0 ≤ 2 * N := by
        intro x hx
        set d : ℝ := (k':ℝ) - k with hd
        have hdpos : 0 < d := by rw [hd]; linarith
        set θ : ℝ := (x - k) / d with hθ
        have hθ0 : 0 ≤ θ := div_nonneg (by linarith [hx.1]) hdpos.le
        have hθ1 : θ ≤ 1 := by
          rw [hθ, div_le_one hdpos, hd]; linarith [hx.2]
        have hθ1' : 0 ≤ 1 - θ := by linarith
        have hx' : x = (1 - θ) * k + θ * k' := by
          have h1 : θ * d = x - k := by rw [hθ]; exact div_mul_cancel₀ _ hdpos.ne'
          rw [hd] at h1
          linear_combination (-1 : ℝ) * h1
        have haff : ∀ i, (z0 i : ℝ) + x * g i = (1 - θ) * (z i : ℝ) + θ * (z' i : ℝ) := by
          intro i
          rw [rz i, rz' i]
          linear_combination (g i : ℝ) * hx'
        refine ⟨fun i => ?_, ?_, ?_⟩
        · rw [haff i, haff 0]
          have e : (1 - θ) * (z i : ℝ) + θ * (z' i : ℝ)
                - alpha P i * ((1 - θ) * (z 0 : ℝ) + θ * (z' 0 : ℝ))
              = (1 - θ) * ((z i : ℝ) - alpha P i * z 0) + θ * ((z' i : ℝ) - alpha P i * z' 0) := by
            ring
          rw [e]
          refine le_trans (abs_add_le _ _) ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hθ1', abs_of_nonneg hθ0]
          have h1 := mul_le_mul_of_nonneg_left (vz i) hθ1'
          have h2 := mul_le_mul_of_nonneg_left (vz' i) hθ0
          have e2 : (1 - θ) * δN + θ * δN = δN := by ring
          linarith
        · rw [haff 0]
          have a1 : (N:ℝ) ≤ z 0 := by exact_mod_cast nz
          have a2 : (N:ℝ) ≤ z' 0 := by exact_mod_cast nz'
          have h1 := mul_le_mul_of_nonneg_left a1 hθ1'
          have h2 := mul_le_mul_of_nonneg_left a2 hθ0
          have e2 : (1 - θ) * (N:ℝ) + θ * N = N := by ring
          linarith
        · rw [haff 0]
          have a1 : (z 0 : ℝ) ≤ 2 * N := by exact_mod_cast mz.le
          have a2 : (z' 0 : ℝ) ≤ 2 * N := by exact_mod_cast mz'.le
          have h1 := mul_le_mul_of_nonneg_left a1 hθ1'
          have h2 := mul_le_mul_of_nonneg_left a2 hθ0
          have e2 : (1 - θ) * (2 * (N:ℝ)) + θ * (2 * N) = 2 * N := by ring
          linarith
      have hδ14 : δN ≤ 1/4 := f5
      have hw : ∀ x ∈ Set.Icc (k:ℝ) (k + 1), ∀ i,
          0 ≤ (z0 i : ℝ) + x * g i ∧ (z0 i : ℝ) + x * g i ≤ 3 * N := by
        intro x hx i
        obtain ⟨u1, u2, u3⟩ := hseg x hx
        have h1 := abs_le.mp (u1 i)
        have h2 : alpha P 2 * (N:ℝ) ≤ alpha P i * ((z0 0 : ℝ) + x * g 0) :=
          mul_le_mul (alpha_two_le P i) u2 hNpos.le (alpha_pos P i).le
        have h3 : alpha P i * ((z0 0 : ℝ) + x * g 0) ≤ 1 * (2 * N) :=
          mul_le_mul (alpha_le_one P i) u3 (le_trans hNpos.le u2) zero_le_one
        have h4 : alpha P 2 / 2 ≤ alpha P 2 * N := by
          have h5 : alpha P 2 * 1 ≤ alpha P 2 * N := mul_le_mul_of_nonneg_left f1 ha2.le
          linarith
        have h6 : δN ≤ alpha P 2 * N := le_trans f4.le h4
        constructor
        · linarith [h1.1]
        · linarith [h1.2]
      have hXb : ∀ x ∈ Set.Icc (k:ℝ) (k + 1), ∀ i j : Fin 3,
          |P.l i * ((z0 i : ℝ) + x * g i) ^ 2 - P.l j * ((z0 j : ℝ) + x * g j) ^ 2|
            ≤ q * log (2 * N) := by
        intro x hx i j
        obtain ⟨u1, u2, u3⟩ := hseg x hx
        set n : ℝ := (z0 0 : ℝ) + x * g 0 with hn
        have hn0 : 0 ≤ n := le_trans hNpos.le u2
        have one : ∀ i, ∃ u : ℝ, |u| ≤ δN ∧ P.l i * ((z0 i : ℝ) + x * g i) ^ 2
            = P.l 0 * n ^ 2 + 2 * n * (P.l i * alpha P i * u) + P.l i * u ^ 2 := by
          intro i
          refine ⟨((z0 i : ℝ) + x * g i) - alpha P i * n, u1 i, ?_⟩
          have e := l_alpha_sq P i
          linear_combination (n ^ 2) * e
        obtain ⟨ui, bi, ei⟩ := one i
        obtain ⟨uj, bj, ej⟩ := one j
        rw [ei, ej]
        have hδ1 : δN ≤ 1 := le_trans hδ14 (by norm_num)
        have term : ∀ (i : Fin 3) (u : ℝ), |u| ≤ δN →
            |2 * n * (P.l i * alpha P i * u) + P.l i * u ^ 2| ≤ 5 * L * (N * δN) := by
          intro i u hu
          have hli : P.l i ≤ L := two_le_l P i
          have hli0 : 0 ≤ P.l i := (l_pos P i).le
          have h1 : |2 * n * (P.l i * alpha P i * u)| ≤ 2 * (2 * N) * (L * δN) := by
            have b1 : |2 * n| ≤ 2 * (2 * N) := by
              rw [abs_of_nonneg (by positivity)]
              linarith
            have b2 : |P.l i * alpha P i * u| ≤ L * δN := by
              rw [abs_mul, abs_of_nonneg (mul_nonneg hli0 (alpha_pos P i).le)]
              have b3 : P.l i * alpha P i ≤ L :=
                le_trans (mul_le_of_le_one_right hli0 (alpha_le_one P i)) hli
              exact mul_le_mul b3 hu (abs_nonneg _) hLpos.le
            rw [abs_mul]
            exact mul_le_mul b1 b2 (abs_nonneg _) (by positivity)
          have h2 : |P.l i * u ^ 2| ≤ L * (N * δN) := by
            rw [abs_mul, abs_of_nonneg hli0, abs_pow]
            refine mul_le_mul hli ?_ (by positivity) hLpos.le
            have h3 : |u| ^ 2 ≤ δN * δN := by
              rw [sq]; exact mul_le_mul hu hu (abs_nonneg _) hδN0
            exact le_trans h3 (mul_le_mul_of_nonneg_right (le_trans hδ1 f1) hδN0)
          refine le_trans (abs_add_le _ _) ?_
          have e : 2 * (2 * (N:ℝ)) * (L * δN) = 4 * L * (N * δN) := by ring
          rw [e] at h1
          linarith
        have ti := term i ui bi
        have tj := term j uj bj
        have e : P.l 0 * n ^ 2 + 2 * n * (P.l i * alpha P i * ui) + P.l i * ui ^ 2
              - (P.l 0 * n ^ 2 + 2 * n * (P.l j * alpha P j * uj) + P.l j * uj ^ 2)
            = (2 * n * (P.l i * alpha P i * ui) + P.l i * ui ^ 2)
              - (2 * n * (P.l j * alpha P j * uj) + P.l j * uj ^ 2) := by ring
        rw [e]
        refine le_trans (abs_sub _ _) ?_
        have hND : (N:ℝ) * δN = C * log (2 * N) := by rw [hδN]; field_simp
        have hq' : 10 * L * C ≤ (q:ℝ) := by rw [hq]; exact Nat.le_ceil _
        have h1 := mul_le_mul_of_nonneg_right hq' f6
        have e2 : 10 * L * C * log (2 * N) = 10 * L * (N * δN) := by rw [hND]; ring
        linarith
      have h2N : (0:ℝ) < 2 * N := by linarith
      have hexpq : exp ((q:ℝ) * log (2 * N)) = (2 * N) ^ q := by
        rw [exp_nat_mul, exp_log h2N]
      set M0 : ℝ := (2 * (N:ℝ)) ^ q with hM0def
      have hM01 : 1 ≤ M0 := one_le_pow₀ (by linarith)
      set M1 : ℝ := 24 * L * (N:ℝ) ^ 2 with hM1def
      have hN2 : (1:ℝ) ≤ (N:ℝ) ^ 2 := one_le_pow₀ f1
      have hM11 : 1 ≤ M1 := by
        have h1 : 1 ≤ 24 * L := by linarith
        exact one_le_mul_of_one_le_of_one_le h1 hN2
      have hsec : ∀ i j : Fin 3,
          |2 * (P.l i * (g i : ℝ) ^ 2 - P.l j * (g j : ℝ) ^ 2)| ≤ M1 := by
        intro i j
        have one : ∀ i, |P.l i * (g i : ℝ) ^ 2| ≤ L * (4 * (N:ℝ) ^ 2) := by
          intro i
          rw [abs_mul, abs_of_pos (l_pos P i), abs_pow]
          refine mul_le_mul (two_le_l P i) ?_ (by positivity) hLpos.le
          have := pow_le_pow_left₀ (abs_nonneg _) (hgbound i) 2
          nlinarith
        rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num), hM1def]
        have h1 := abs_sub (P.l i * (g i : ℝ) ^ 2) (P.l j * (g j : ℝ) ^ 2)
        have h2 : 0 ≤ L * (N:ℝ) ^ 2 := mul_nonneg hLpos.le (sq_nonneg _)
        linarith [one i, one j]
      have hfirst : ∀ x ∈ Set.Icc (k:ℝ) (k + 1), ∀ i j : Fin 3,
          |2 * (P.l i * ((z0 i : ℝ) + x * g i) * g i - P.l j * ((z0 j : ℝ) + x * g j) * g j)|
            ≤ M1 := by
        intro x hx i j
        have one : ∀ i, |P.l i * ((z0 i : ℝ) + x * g i) * g i| ≤ L * (3 * N) * (2 * N) := by
          intro i
          obtain ⟨w0, w3⟩ := hw x hx i
          rw [abs_mul, abs_mul, abs_of_pos (l_pos P i), abs_of_nonneg w0]
          exact mul_le_mul (mul_le_mul (two_le_l P i) w3 w0 hLpos.le) (hgbound i) (abs_nonneg _)
            (by positivity)
        rw [abs_mul, abs_of_pos (show (0:ℝ) < 2 by norm_num), hM1def]
        have h1 := abs_sub (P.l i * ((z0 i : ℝ) + x * g i) * g i)
          (P.l j * ((z0 j : ℝ) + x * g j) * g j)
        have e : L * (3 * (N:ℝ)) * (2 * N) = 6 * (L * (N:ℝ) ^ 2) := by ring
        linarith [one i, one j]
      have hExp : ∀ x ∈ Set.Icc (k:ℝ) (k + 1),
          exp (-(Xq A B1 C0 x)) ≤ M0 ∧ exp (-(Xq D E G x)) ≤ M0 ∧
          (M0 ^ 2)⁻¹ ≤ exp (-(Xq A B1 C0 x)) * exp (-(Xq D E G x)) := by
        intro x hx
        have hX := abs_le.mp (hXb x hx s1 p)
        have hY := abs_le.mp (hXb x hx s2 p)
        rw [← hXq x] at hX
        rw [← hYq x] at hY
        refine ⟨?_, ?_, ?_⟩
        · rw [← hexpq]; exact exp_le_exp.mpr (by linarith [hX.1])
        · rw [← hexpq]; exact exp_le_exp.mpr (by linarith [hY.1])
        · have e : (M0 ^ 2)⁻¹ = exp (-((q:ℝ) * log (2 * N))) * exp (-((q:ℝ) * log (2 * N))) := by
            rw [exp_neg, hexpq, sq, mul_inv]
          rw [e]
          exact mul_le_mul (exp_le_exp.mpr (by linarith [hX.2])) (exp_le_exp.mpr (by linarith [hY.2]))
            (exp_pos _).le (exp_pos _).le
      set δ : ℝ := exp (-(0.4) * N) with hδ
      have hδ13 : δ ^ ((1:ℝ)/3) = exp (-(0.4/3) * N) := by
        rw [hδ, ← exp_mul]; ring_nf
      refine not_small_on_unit (a:ℝ) b c A B1 C0 D E G (k := (k:ℝ)) (δ := δ) (M0 := M0) (M1 := M1)
        (m0 := (M0 ^ 2)⁻¹) (Bc := (B:ℝ)) ?_ ?_ ?_ hM01 hM11 (inv_nonneg.mpr (sq_nonneg _))
        ?_ ?_ ?_ (fun x hx => ⟨(hExp x hx).1, (hExp x hx).2.1⟩) (fun x hx => (hExp x hx).2.2)
        (exp_pos _) ?_ ?_ ?_
      · exact_mod_cast Int.one_le_abs ha
      · exact_mod_cast hbB
      · exact_mod_cast hcB
      · exact hsec s1 p
      · exact hsec s2 p
      · intro x hx
        rw [hXd x, hYd x]
        exact ⟨hfirst x hx s1 p, hfirst x hx s2 p⟩
      · rw [hδ13]; exact f3
      · intro x hx
        exact hbetween x ⟨hx.1, le_trans hx.2 hkk1⟩
      · rw [hδ13]
        have hlc : 8 * (c4 / (N:ℝ) ^ (2 * K)) ^ 3 ≤ |8 * A * D * (A - D)| := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_pos (show (0:ℝ) < 8 by norm_num)]
          have h1 : (c4 / (N:ℝ) ^ (2 * K)) ^ 3
              = c4 / (N:ℝ) ^ (2 * K) * (c4 / (N:ℝ) ^ (2 * K)) * (c4 / (N:ℝ) ^ (2 * K)) := by ring
          have h2 : (c4 / (N:ℝ) ^ (2 * K)) ^ 3 ≤ |A| * |D| * |A - D| := by
            rw [h1]
            exact mul_le_mul (mul_le_mul hAl hDl hposc.le (abs_nonneg _)) hADl hposc.le
              (mul_nonneg (abs_nonneg _) (abs_nonneg _))
          have e : 8 * |A| * |D| * |A - D| = 8 * (|A| * |D| * |A - D|) := by ring
          rw [e]; linarith
        have hlow : (c4 / (N:ℝ) ^ (2 * K)) ^ 3 / 36 * (M0 ^ 2)⁻¹
            ≤ |8 * A * D * (A - D)| / 288 * (M0 ^ 2)⁻¹ := by
          refine mul_le_mul_of_nonneg_right ?_ (inv_nonneg.mpr (sq_nonneg _))
          linarith
        refine lt_of_lt_of_le ?_ hlow
        set ex : ℝ := exp (-(0.4/3) * N) with hex
        set Z : ℝ := 108 * (1 + (B:ℝ)) * (24 * L) ^ 6 * 2 ^ (5 * q) with hZ
        have hZpos : 0 < Z := by rw [hZ]; positivity
        set Y : ℝ := (N:ℝ) ^ (6 * K + 2 * q) * 2 ^ (2 * q) with hY
        have hYpos : 0 < Y := by rw [hY]; positivity
        have e1 : (c4 / (N:ℝ) ^ (2 * K)) ^ 3 / 36 * (M0 ^ 2)⁻¹ = c4 ^ 3 / 36 / Y := by
          have p5 : (M0 ^ 2) = 2 ^ (2 * q) * (N:ℝ) ^ (2 * q) := by
            rw [hM0def, ← pow_mul, mul_pow, mul_comm q 2]
          have p6 : (c4 / (N:ℝ) ^ (2 * K)) ^ 3 = c4 ^ 3 / (N:ℝ) ^ (6 * K) := by
            rw [div_pow, ← pow_mul, show 2 * K * 3 = 6 * K by ring]
          rw [p5, p6, hY, pow_add]
          field_simp
        have e2 : 108 * (1 + (B:ℝ)) * M1 ^ 6 * M0 ^ 3 * ex * Y = Z * ((N:ℝ) ^ m * ex) := by
          have p1 : M1 ^ 6 = (24 * L) ^ 6 * (N:ℝ) ^ 12 := by
            rw [hM1def, mul_pow, ← pow_mul]
          have p2 : M0 ^ 3 = 2 ^ (3 * q) * (N:ℝ) ^ (3 * q) := by
            rw [hM0def, ← pow_mul, mul_pow, mul_comm q 3]
          have p3 : (N:ℝ) ^ m = (N:ℝ) ^ 12 * (N:ℝ) ^ (3 * q) * (N:ℝ) ^ (6 * K + 2 * q) := by
            rw [← pow_add, ← pow_add, hm]; congr 1; omega
          have p4 : (2:ℝ) ^ (5 * q) = 2 ^ (3 * q) * 2 ^ (2 * q) := by
            rw [← pow_add]; congr 1; omega
          rw [p1, p2, hY, hZ, p3, p4]; ring
        rw [e1, lt_div_iff₀ hYpos, e2]
        have h1 := mul_lt_mul_of_pos_left f2 hZpos
        have e3 : Z * rhs = c4 ^ 3 / 36 := by
          exact mul_div_cancel₀ _ hZpos.ne'
        rwa [e3] at h1
    have hcard : (M.image (fun k : ℤ => (k:ℝ))).card = M.card :=
      Finset.card_image_of_injective _ (fun a b h => by exact_mod_cast h)
    omega
  -- sum over the vectors
  have hsub : ∀ k ∈ S, ∃ v : ℤ × ℤ × ℤ, ∀ z : Fin 3 → ℕ, (∀ i, (z i : ℤ) = z0 i + k * g i) →
      Res P B z σ v.1 v.2.1 v.2.2 := by
    intro k hk
    obtain ⟨z, -, -, -, -, -, -, iz, -, a, b, c, h⟩ := hmem k hk
    refine ⟨(a, b, c), fun z' hz' => ?_⟩
    have e : z' = z := by
      funext i
      have := (hz' i).trans (iz i).symm
      exact_mod_cast this
    rw [e]; exact h
  choose! v hv using hsub
  set V : Finset (ℤ × ℤ × ℤ) :=
    ((Finset.Icc (-(B:ℤ)) B).erase 0) ×ˢ (Finset.Icc (-(B:ℤ)) B ×ˢ Finset.Icc (-(B:ℤ)) B) with hV
  have hVcard : V.card = 2 * B * (2 * B + 1) ^ 2 := by
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(B:ℤ)) B := by simp
    have h1 : (Finset.Icc (-(B:ℤ)) B).card = 2 * B + 1 := by rw [Int.card_Icc]; omega
    rw [hV, Finset.card_product, Finset.card_product, Finset.card_erase_of_mem h0, h1]
    rw [Nat.add_sub_cancel]; ring
  have hmaps : ∀ k ∈ S, v k ∈ V := by
    intro k hk
    obtain ⟨z, -, -, -, -, -, -, iz, -, -⟩ := hmem k hk
    have h := hv k hk z iz
    simp only [hV, Finset.mem_product, Finset.mem_erase, Finset.mem_Icc]
    exact ⟨⟨h.ha, abs_le.mp h.hA⟩, abs_le.mp h.hB, abs_le.mp h.hC⟩
  have h19 : ∀ w ∈ V, (S.filter (fun k => v k = w)).card ≤ 19 := by
    intro w hw
    simp only [hV, Finset.mem_product, Finset.mem_erase, Finset.mem_Icc] at hw
    obtain ⟨⟨wa, wA⟩, wB, wC⟩ := hw
    refine hfib w.1 w.2.1 w.2.2 wa (abs_le.mpr wA) (abs_le.mpr wB) (abs_le.mpr wC) _
      (Finset.filter_subset _ _) (fun k hk z hz => ?_)
    rw [Finset.mem_filter] at hk
    rw [← hk.2]
    exact hv k hk.1 z hz
  have h := Finset.card_le_mul_card_image_of_maps_to hmaps 19 h19
  rw [hVcard] at h
  omega

/-! ### An elementary planar lattice count (in place of Pick's theorem) -/

/-- Integer points whose triangles all have doubled area at most `D`, not all on one line. -/
theorem planar_count (S : Finset (ℤ × ℤ)) (D : ℕ)
    (hdet : ∀ P ∈ S, ∀ Q ∈ S, ∀ R ∈ S,
      |(Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1)| ≤ D)
    (hnc : ∃ P ∈ S, ∃ Q ∈ S, ∃ R ∈ S,
      (Q.1 - P.1) * (R.2 - P.2) - (Q.2 - P.2) * (R.1 - P.1) ≠ 0) :
    S.card ≤ (D + 1) * (2 * D + 1) := by
  obtain ⟨P0, hP0, Q0, hQ0, R0, hR0, hne⟩ := hnc
  set v1 : ℤ := Q0.1 - P0.1 with hv1
  set v2 : ℤ := Q0.2 - P0.2 with hv2
  set f : ℤ × ℤ → ℤ := fun X => v1 * (X.2 - P0.2) - v2 * (X.1 - P0.1) with hf
  have hmaps : ∀ X ∈ S, f X ∈ Finset.Icc (-(D:ℤ)) D := by
    intro X hX
    rw [Finset.mem_Icc, ← abs_le]
    exact hdet P0 hP0 Q0 hQ0 X hX
  have hcard : (Finset.Icc (-(D:ℤ)) D).card = 2 * D + 1 := by rw [Int.card_Icc]; omega
  have hfib : ∀ y ∈ Finset.Icc (-(D:ℤ)) D, (S.filter (fun X => f X = y)).card ≤ D + 1 := by
    intro y _
    set F := S.filter (fun X => f X = y) with hF
    rcases Finset.eq_empty_or_nonempty F with h0 | ⟨X0, hX0⟩
    · rw [h0]; simp
    have hg : Int.gcd v1 v2 ≠ 0 := by
      intro h
      rw [Int.gcd_eq_zero_iff] at h
      apply hne
      rw [h.1, h.2]; ring
    obtain ⟨w1, hw1⟩ := Int.gcd_dvd_left v1 v2
    obtain ⟨w2, hw2⟩ := Int.gcd_dvd_right v1 v2
    have hbez0 := Int.gcd_eq_gcd_ab v1 v2
    set g : ℤ := (Int.gcd v1 v2 : ℤ) with hgdef
    have hg0 : g ≠ 0 := by rw [hgdef]; exact_mod_cast hg
    obtain ⟨x, y', hbez⟩ : ∃ x y' : ℤ, x * w1 + y' * w2 = 1 := by
      refine ⟨Int.gcdA v1 v2, Int.gcdB v1 v2, ?_⟩
      apply mul_left_cancel₀ hg0
      rw [mul_one]
      linear_combination (-1 : ℤ) * hbez0 - (Int.gcdA v1 v2) * hw1 - (Int.gcdB v1 v2) * hw2
    set m : ℤ × ℤ → ℤ := fun X => x * (X.1 - X0.1) + y' * (X.2 - X0.2) with hm
    have hX0f : f X0 = y := (Finset.mem_filter.mp hX0).2
    have hpar : ∀ X ∈ F, X.1 - X0.1 = m X * w1 ∧ X.2 - X0.2 = m X * w2 := by
      intro X hX
      have h1 : f X = f X0 := by rw [(Finset.mem_filter.mp hX).2, hX0f]
      have h2 : g * (w1 * (X.2 - X0.2) - w2 * (X.1 - X0.1)) = 0 := by
        have e : g * (w1 * (X.2 - X0.2) - w2 * (X.1 - X0.1)) = f X - f X0 := by
          simp only [hf]; rw [hw1, hw2]; ring
        rw [e, h1, sub_self]
      have h3 : w1 * (X.2 - X0.2) = w2 * (X.1 - X0.1) :=
        sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_left hg0)
      constructor
      · simp only [hm]
        linear_combination (-(X.1 - X0.1)) * hbez - y' * h3
      · simp only [hm]
        linear_combination (-(X.2 - X0.2)) * hbez + x * h3
    -- a point of the original triple off this line
    have hoff : ∃ W ∈ S, w1 * (W.2 - X0.2) - w2 * (W.1 - X0.1) ≠ 0 := by
      by_contra hcon
      push Not at hcon
      have a := hcon P0 hP0
      have b := hcon Q0 hQ0
      have c := hcon R0 hR0
      apply hne
      have hq : w1 * v2 - w2 * v1 = 0 := by rw [hw1, hw2]; ring
      have hb' : w1 * (R0.2 - P0.2) - w2 * (R0.1 - P0.1) = 0 := by linear_combination c - a
      have e : v1 * (R0.2 - P0.2) - v2 * (R0.1 - P0.1)
          = g * (w1 * (R0.2 - P0.2) - w2 * (R0.1 - P0.1)) := by rw [hw1, hw2]; ring
      rw [e, hb', mul_zero]
    obtain ⟨W, hW, he⟩ := hoff
    set e : ℤ := w1 * (W.2 - X0.2) - w2 * (W.1 - X0.1) with hedef
    have hinj : Set.InjOn m F := by
      intro X hX Y hY hXY
      have a := hpar X hX
      have b := hpar Y hY
      rw [hXY] at a
      exact Prod.ext (by omega) (by omega)
    have hdiff : ∀ X ∈ F, ∀ Y ∈ F, m Y - m X ≤ D := by
      intro X hX Y hY
      have a := hpar X hX
      have b := hpar Y hY
      have h := hdet X (Finset.mem_filter.mp hX).1 Y (Finset.mem_filter.mp hY).1 W hW
      have e1 : Y.1 - X.1 = (m Y - m X) * w1 := by linear_combination b.1 - a.1
      have e2 : Y.2 - X.2 = (m Y - m X) * w2 := by linear_combination b.2 - a.2
      have e3 : (Y.1 - X.1) * (W.2 - X.2) - (Y.2 - X.2) * (W.1 - X.1) = (m Y - m X) * e := by
        have f1 : W.2 - X.2 = (W.2 - X0.2) - m X * w2 := by linear_combination (-1 : ℤ) * a.2
        have f2 : W.1 - X.1 = (W.1 - X0.1) - m X * w1 := by linear_combination (-1 : ℤ) * a.1
        rw [e1, e2, f1, f2, hedef]; ring
      rw [e3, abs_mul] at h
      have h1 : |m Y - m X| ≤ |m Y - m X| * |e| :=
        le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs he)
      exact le_trans (le_abs_self _) (le_trans h1 h)
    have hne' : (F.image m).Nonempty := ⟨m X0, Finset.mem_image_of_mem _ hX0⟩
    have himg : F.image m ⊆ Finset.Icc ((F.image m).min' hne') ((F.image m).min' hne' + D) := by
      intro k hk
      rw [Finset.mem_Icc]
      refine ⟨Finset.min'_le _ _ hk, ?_⟩
      obtain ⟨Y, hY, rfl⟩ := Finset.mem_image.mp hk
      obtain ⟨X, hX, hXm⟩ := Finset.mem_image.mp ((F.image m).min'_mem hne')
      have := hdiff X hX Y hY
      omega
    have h1 := Finset.card_le_card himg
    rw [Finset.card_image_of_injOn hinj, Int.card_Icc] at h1
    omega
  have h := Finset.card_le_mul_card_image_of_maps_to hmaps (D + 1) hfib
  rwa [hcard] at h

/-! ### Cross products -/

/-- The cross product of two level vectors and its pairing with `ω = (1, α₁, α₂)`. -/
theorem cross_bounds {α1 α2 n n' u1 u2 u1' u2' δ δ' : ℝ} (hα1 : 0 ≤ α1) (hα1' : α1 ≤ 1)
    (hα2 : 0 ≤ α2) (hα2' : α2 ≤ 1) (hn : 1 ≤ n) (hn' : 1 ≤ n') (hu1 : |u1| ≤ δ) (hu2 : |u2| ≤ δ)
    (hu1' : |u1'| ≤ δ') (hu2' : |u2'| ≤ δ') (hδ : δ ≤ 1) :
    |(α1 * n + u1) * (α2 * n' + u2') - (α2 * n + u2) * (α1 * n' + u1')| ≤ 4 * (n' * δ + n * δ') ∧
    |(α2 * n + u2) * n' - n * (α2 * n' + u2')| ≤ 4 * (n' * δ + n * δ') ∧
    |n * (α1 * n' + u1') - (α1 * n + u1) * n'| ≤ 4 * (n' * δ + n * δ') ∧
    |((α1 * n + u1) * (α2 * n' + u2') - (α2 * n + u2) * (α1 * n' + u1'))
        + α1 * ((α2 * n + u2) * n' - n * (α2 * n' + u2'))
        + α2 * (n * (α1 * n' + u1') - (α1 * n + u1) * n')| ≤ 2 * (δ * δ') := by
  have hδ0 : 0 ≤ δ := le_trans (abs_nonneg _) hu1
  have hδ'0 : 0 ≤ δ' := le_trans (abs_nonneg _) hu1'
  have hn0 : 0 ≤ n := le_trans zero_le_one hn
  have hn'0 : 0 ≤ n' := le_trans zero_le_one hn'
  have prod : ∀ α m u d : ℝ, 0 ≤ α → α ≤ 1 → 0 ≤ m → |u| ≤ d → |α * m * u| ≤ m * d := by
    intro α m u d h0 h1 hm hu
    rw [abs_mul, abs_mul, abs_of_nonneg h0, abs_of_nonneg hm]
    exact mul_le_mul (mul_le_of_le_one_left hm h1) hu (abs_nonneg _) hm
  have pm : ∀ m u d : ℝ, 0 ≤ m → |u| ≤ d → |m * u| ≤ m * d := by
    intro m u d hm hu
    rw [abs_mul, abs_of_nonneg hm]
    exact mul_le_mul_of_nonneg_left hu hm
  have uu : ∀ u v : ℝ, |u| ≤ δ → |v| ≤ δ' → |u * v| ≤ δ * δ' := by
    intro u v hu hv
    rw [abs_mul]
    exact mul_le_mul hu hv (abs_nonneg _) hδ0
  have hdd : δ * δ' ≤ n * δ' := mul_le_mul_of_nonneg_right (le_trans hδ hn) hδ'0
  have hT0 : 0 ≤ n' * δ := mul_nonneg hn'0 hδ0
  have hT1 : 0 ≤ n * δ' := mul_nonneg hn0 hδ'0
  have add4 : ∀ a b c d : ℝ, |a - b + c - d| ≤ |a| + |b| + |c| + |d| := by
    intro a b c d
    have h1 := abs_sub (a - b + c) d
    have h2 := abs_add_le (a - b) c
    have h3 := abs_sub a b
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : (α1 * n + u1) * (α2 * n' + u2') - (α2 * n + u2) * (α1 * n' + u1')
        = (α1 * n * u2' - α2 * n * u1' + α2 * n' * u1 - α1 * n' * u2) + (u1 * u2' - u2 * u1') := by
      ring
    rw [e]
    have a1 := prod α1 n u2' δ' hα1 hα1' hn0 hu2'
    have a2 := prod α2 n u1' δ' hα2 hα2' hn0 hu1'
    have a3 := prod α2 n' u1 δ hα2 hα2' hn'0 hu1
    have a4 := prod α1 n' u2 δ hα1 hα1' hn'0 hu2
    have a5 := uu u1 u2' hu1 hu2'
    have a6 := uu u2 u1' hu2 hu1'
    have b1 := add4 (α1 * n * u2') (α2 * n * u1') (α2 * n' * u1) (α1 * n' * u2)
    have b2 := abs_sub (u1 * u2') (u2 * u1')
    refine le_trans (abs_add_le _ _) ?_
    linarith
  · have e : (α2 * n + u2) * n' - n * (α2 * n' + u2') = n' * u2 - n * u2' := by ring
    rw [e]
    have a1 := pm n' u2 δ hn'0 hu2
    have a2 := pm n u2' δ' hn0 hu2'
    have := abs_sub (n' * u2) (n * u2')
    linarith
  · have e : n * (α1 * n' + u1') - (α1 * n + u1) * n' = n * u1' - n' * u1 := by ring
    rw [e]
    have a1 := pm n u1' δ' hn0 hu1'
    have a2 := pm n' u1 δ hn'0 hu1
    have := abs_sub (n * u1') (n' * u1)
    linarith
  · have e : ((α1 * n + u1) * (α2 * n' + u2') - (α2 * n + u2) * (α1 * n' + u1'))
        + α1 * ((α2 * n + u2) * n' - n * (α2 * n' + u2'))
        + α2 * (n * (α1 * n' + u1') - (α1 * n + u1) * n') = u1 * u2' - u2 * u1' := by ring
    rw [e]
    have a5 := uu u1 u2' hu1 hu2'
    have a6 := uu u2 u1' hu2 hu1'
    have := abs_sub (u1 * u2') (u2 * u1')
    linarith

end ThreePrimesLinesM19
