import LeanCheck.ThreePrimesPackingM8

/-!
# ThreePrimesEnergyM41: the energy criterion for the witness lattice

`energy_generates`: if the collision energy `E_k` of the witness lattice satisfies
`E_k < T / (k m)^c`, then the lattice points of the box generate the whole lattice.  The lattice is
written in the integer coordinates `(s, j)`, standing for `(s, D s - j_i q_i)`.
`energy_core`: consequently for every integer `r` which is not a unit there is `s` with `0 < s < T`,
`r ∤ s`, in the box.  `energy_gcd`: an integer which divides `D s` for all such `s` divides `D`.

This is the statement `prop:nrenergy` of the article, in the lattice coordinates of
`ThreePrimesPackingM8`: the identification of the `q_i` with the retained prime squares, the omitted
coordinates and the passage to ball elements are not formalised.
-/
open MeasureTheory Pointwise Metric
open scoped ENNReal

namespace ThreePrimesEnergyM41

section Abstract

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [μ.IsAddLeftInvariant]

omit [NormedSpace ℝ E] in
/-- Cauchy–Schwarz on the quotient: the square of the volume of a ball is at most the volume of its
image times the sum of the overlaps with its lattice translates. -/
theorem sq_ball_le (L : AddSubgroup E) [Countable L] (F : Set E)
    (hF : IsAddFundamentalDomain L F μ) (ρ : ℝ) :
    μ (ball (0 : E) ρ) ^ 2 ≤ μ ((⋃ v : L, ball (v : E) ρ) ∩ F)
      * ∑' h : L, μ (ball (0 : E) ρ ∩ ball (h : E) ρ) := by
  classical
  set A : Set E := ⋃ v : L, ball (v : E) ρ with hA
  have hAm : MeasurableSet A := MeasurableSet.iUnion fun _ => measurableSet_ball
  set f : E → ℝ≥0∞ := fun x => ∑' g : L, (ball (g : E) ρ).indicator 1 x with hf
  have hfm : Measurable f :=
    Measurable.ennreal_tsum fun _ => measurable_one.indicator measurableSet_ball
  have hshift : ∀ (g : L) (x : E) (v : L),
      (ball (v : E) ρ).indicator (1 : E → ℝ≥0∞) ((g : E) + x)
        = (ball (((v - g : L)) : E) ρ).indicator 1 x := by
    intro g x v
    have : ((g : E) + x ∈ ball (v : E) ρ) ↔ (x ∈ ball (((v - g : L)) : E) ρ) := by
      rw [mem_ball, mem_ball, dist_eq_norm, dist_eq_norm, AddSubgroup.coe_sub]
      have e : (g : E) + x - v = x - ((v : E) - g) := by abel
      rw [e]
    by_cases hx : (g : E) + x ∈ ball (v : E) ρ
    · rw [Set.indicator_of_mem hx, Set.indicator_of_mem (this.mp hx)]
      rfl
    · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem (fun h => hx (this.mpr h))]
  have hper : ∀ (g : L) (x : E), f ((g : E) + x) = f x := by
    intro g x
    simp only [hf]
    rw [tsum_congr (fun v => hshift g x v)]
    exact (Equiv.subRight g).tsum_eq (fun w : L => (ball (w : E) ρ).indicator (1 : E → ℝ≥0∞) x)
  -- the integral of `f` over the fundamental domain
  have h1 : ∫⁻ x in F, f x ∂μ = μ (ball (0 : E) ρ) := by
    have h2 := hF.lintegral_eq_tsum'' ((ball (0 : E) ρ).indicator (1 : E → ℝ≥0∞))
    rw [lintegral_indicator_one measurableSet_ball] at h2
    rw [h2]
    simp only [hf]
    rw [lintegral_tsum (fun _ => (measurable_one.indicator measurableSet_ball).aemeasurable)]
    have e : ∀ g : L, ∫⁻ x in F, (ball (0 : E) ρ).indicator (1 : E → ℝ≥0∞) (g +ᵥ x) ∂μ
        = ∫⁻ x in F, (ball (((-g : L)) : E) ρ).indicator 1 x ∂μ := by
      intro g
      refine lintegral_congr (fun x => ?_)
      have := hshift g x 0
      rw [ZeroMemClass.coe_zero, zero_sub] at this
      exact this
    rw [tsum_congr e]
    exact ((Equiv.neg L).tsum_eq
      (fun w : L => ∫⁻ x in F, (ball (w : E) ρ).indicator (1 : E → ℝ≥0∞) x ∂μ)).symm
  -- the integral of `f ^ 2`
  have h3 : ∫⁻ x in F, f x ^ 2 ∂μ = ∑' h : L, μ (ball (0 : E) ρ ∩ ball (h : E) ρ) := by
    have h4 := hF.lintegral_eq_tsum'' ((ball (0 : E) ρ).indicator f)
    have h5 : ∫⁻ x, (ball (0 : E) ρ).indicator f x ∂μ
        = ∑' h : L, μ (ball (0 : E) ρ ∩ ball (h : E) ρ) := by
      rw [lintegral_indicator measurableSet_ball]
      simp only [hf]
      rw [lintegral_tsum (fun _ => (measurable_one.indicator measurableSet_ball).aemeasurable)]
      refine tsum_congr (fun h => ?_)
      rw [lintegral_indicator_one measurableSet_ball, Measure.restrict_apply measurableSet_ball,
        Set.inter_comm]
    rw [← h5, h4]
    have e : ∀ g : L, ∫⁻ x in F, (ball (0 : E) ρ).indicator f (g +ᵥ x) ∂μ
        = ∫⁻ x in F, (ball (((-g : L)) : E) ρ).indicator (1 : E → ℝ≥0∞) x * f x ∂μ := by
      intro g
      refine lintegral_congr (fun x => ?_)
      have h6 := hshift g x 0
      rw [ZeroMemClass.coe_zero, zero_sub] at h6
      change (ball (0 : E) ρ).indicator f ((g : E) + x) = _
      by_cases hx : (g : E) + x ∈ ball (0 : E) ρ
      · rw [Set.indicator_of_mem hx, hper]
        rw [Set.indicator_of_mem hx] at h6
        rw [← h6, Pi.one_apply, one_mul]
      · rw [Set.indicator_of_notMem hx]
        rw [Set.indicator_of_notMem hx] at h6
        rw [← h6, zero_mul]
    rw [tsum_congr e]
    refine Eq.trans ?_ ((Equiv.neg L).tsum_eq
      (fun w : L => ∫⁻ x in F, (ball (w : E) ρ).indicator (1 : E → ℝ≥0∞) x * f x ∂μ)).symm
    have h9 := lintegral_tsum (μ := μ.restrict F)
      (f := fun (w : L) x => (ball (w : E) ρ).indicator (1 : E → ℝ≥0∞) x * f x)
      (fun _ => ((measurable_one.indicator measurableSet_ball).mul hfm).aemeasurable)
    rw [← h9]
    refine lintegral_congr (fun x => ?_)
    rw [ENNReal.tsum_mul_right, sq]
  -- `f` vanishes outside the union
  have h7 : ∫⁻ x in F, f x ∂μ = ∫⁻ x in A ∩ F, f x ∂μ := by
    have e : A.indicator f = f := by
      funext x
      by_cases hx : x ∈ A
      · rw [Set.indicator_of_mem hx]
      · rw [Set.indicator_of_notMem hx]
        symm
        simp only [hf]
        refine ENNReal.tsum_eq_zero.mpr (fun g => Set.indicator_of_notMem (fun h => hx ?_) _)
        exact Set.mem_iUnion.mpr ⟨g, h⟩
    rw [← Measure.restrict_restrict hAm, ← lintegral_indicator hAm, e]
  -- Cauchy–Schwarz
  have h8 : (∫⁻ x in A ∩ F, f x ∂μ) ^ 2 ≤ μ (A ∩ F) * ∫⁻ x in A ∩ F, f x ^ 2 ∂μ := by
    have hpq : (2 : ℝ).HolderConjugate 2 := Real.HolderConjugate.two_two
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq (μ.restrict (A ∩ F)) hpq
      (f := f) (g := fun _ => 1) hfm.aemeasurable aemeasurable_const
    simp only [Pi.mul_apply, mul_one, lintegral_const,
      Measure.restrict_apply_univ, one_mul, ENNReal.rpow_two] at h
    have e : ∀ y : ℝ≥0∞, (y ^ ((1 : ℝ) / 2)) ^ 2 = y := by
      intro y
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have h' := pow_le_pow_left' h 2
    rw [mul_pow, e, e] at h'
    refine le_trans h' (le_of_eq ?_)
    simp [mul_comm]
  calc μ (ball (0 : E) ρ) ^ 2 = (∫⁻ x in A ∩ F, f x ∂μ) ^ 2 := by rw [← h7, h1]
    _ ≤ μ (A ∩ F) * ∫⁻ x in A ∩ F, f x ^ 2 ∂μ := h8
    _ ≤ μ (A ∩ F) * ∫⁻ x in F, f x ^ 2 ∂μ := by
        have hmono : ∫⁻ x in A ∩ F, f x ^ 2 ∂μ ≤ ∫⁻ x in F, f x ^ 2 ∂μ :=
          lintegral_mono_set Set.inter_subset_right
        exact mul_le_mul_right hmono _
    _ = _ := by rw [h3]

end Abstract

/-- The volume of the intersection of a sup-norm ball with a translate. -/
lemma volume_ball_inter {n : ℕ} (v : Fin n → ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    volume (ball (0 : Fin n → ℝ) ρ ∩ ball v ρ) = ∏ i, ENNReal.ofReal (2 * ρ - |v i|) := by
  have e : ball (0 : Fin n → ℝ) ρ ∩ ball v ρ
      = Set.univ.pi (fun i => Set.Ioo (max (-ρ) (v i - ρ)) (min ρ (v i + ρ))) := by
    rw [ball_pi _ hρ, ball_pi _ hρ, ← Set.pi_inter_distrib]
    refine Set.pi_congr rfl (fun i _ => ?_)
    rw [Real.ball_eq_Ioo, Real.ball_eq_Ioo, Pi.zero_apply, zero_sub, zero_add, Set.Ioo_inter_Ioo]
  rw [e, Real.volume_pi_Ioo]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  congr 1
  rcases le_total 0 (v i) with h | h
  · rw [abs_of_nonneg h, max_eq_right (by linarith), min_eq_left (by linarith)]; ring
  · rw [abs_of_nonpos h, max_eq_left (by linarith), min_eq_right (by linarith)]; ring


variable (c : ℕ) (q : Fin c → ℤ) (D : ℤ) (m T : ℝ)

/-- The collision energy `E_k`, a finite sum over `|s| ≤ ⌈T⌉`. -/
noncomputable def energy (k : ℕ) : ℝ :=
  ∑ s ∈ Finset.Icc (-(⌈T⌉₊ : ℤ)) (⌈T⌉₊ : ℤ),
    max 0 (1 - k * |(s : ℝ)| / T)
      * ∏ i, max 0 (1 - k * m * |(D : ℝ) * s / q i - round ((D : ℝ) * s / q i)|)

/-- **The energy criterion**: the lattice points of the box generate the lattice. -/
theorem energy_generates (hm : 1 ≤ m) (hT : 0 < T) (hq : ∀ i, 0 < q i)
    (k : ℕ) (hk : 2 ≤ k) (hE : energy c q D m T k < T / (k * m) ^ c) :
    AddSubgroup.closure {p : ℤ × (Fin c → ℤ) |
      |(p.1 : ℝ)| < T ∧ ∀ i, m * |(D : ℝ) * p.1 - p.2 i * q i| < q i} = ⊤ := by
  classical
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm
  have hkr : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  set H : AddSubgroup (ℤ × (Fin c → ℤ)) := AddSubgroup.closure {p : ℤ × (Fin c → ℤ) |
    |(p.1 : ℝ)| < T ∧ ∀ i, m * |(D : ℝ) * p.1 - p.2 i * q i| < q i} with hH
  by_contra hne
  obtain ⟨p0, hp0⟩ : ∃ p : ℤ × (Fin c → ℤ), p ∉ H := by
    by_contra h
    push Not at h
    exact hne ((AddSubgroup.eq_top_iff' H).mpr h)
  have hdet : (witnessMatrix c q D m T).det = m ^ c / T := witnessMatrix_det c q D m T
  have hdetpos : 0 < m ^ c / T := div_pos (pow_pos hm0 c) hT
  have hli : LinearIndependent ℝ (witnessMatrix c q D m T).row :=
    Matrix.linearIndependent_rows_of_det_ne_zero (A := witnessMatrix c q D m T)
      (by rw [hdet]; exact hdetpos.ne')
  set b : Module.Basis (Fin (c + 1)) ℝ (Fin (c + 1) → ℝ) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by simp) with hb
  have hbrow : ⇑b = (witnessMatrix c q D m T).row := by
    rw [hb]; exact coe_basisOfLinearIndependentOfCardEqFinrank _ _
  set L : AddSubgroup (Fin (c + 1) → ℝ) := (Submodule.span ℤ (Set.range b)).toAddSubgroup
    with hLdef
  have : Countable L := inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))
  have hF : IsAddFundamentalDomain L (ZSpan.fundamentalDomain b) volume :=
    ZSpan.isAddFundamentalDomain b volume
  have hFvol : volume (ZSpan.fundamentalDomain b) = ENNReal.ofReal (m ^ c / T) := by
    rw [ZSpan.volume_fundamentalDomain]
    have : Matrix.of ⇑b = witnessMatrix c q D m T := by rw [hbrow]; rfl
    rw [this, hdet, abs_of_pos hdetpos]
  set vec : ℤ × (Fin c → ℤ) → Fin (c + 1) → ℝ := fun p =>
    Fin.cons ((p.1 : ℝ) / T) (fun i => m * ((D : ℝ) * p.1 - p.2 i * q i) / q i) with hvec
  have hcoord : ∀ v ∈ L, ∃ p : ℤ × (Fin c → ℤ), v = vec p := by
    intro v hv
    have hv' : v ∈ Submodule.span ℤ (Set.range b) := hv
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ).mp hv'
    have hcomp : ∀ t : Fin (c + 1), v t = ∑ x, (a x : ℝ) * witnessMatrix c q D m T x t := by
      intro t
      rw [← ha, Finset.sum_apply]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Pi.smul_apply, hbrow, zsmul_eq_mul]
      rfl
    refine ⟨(a 0, fun i => -a i.succ), funext (fun t => ?_)⟩
    refine Fin.cases ?_ (fun i => ?_) t
    · simp only [hvec, Fin.cons_zero]
      rw [hcomp 0, Fin.sum_univ_succ]
      have : ∀ x : Fin c, witnessMatrix c q D m T x.succ 0 = 0 := fun x => by
        simp [witnessMatrix, (Fin.succ_ne_zero x).symm]
      simp only [this, mul_zero, Finset.sum_const_zero, add_zero]
      simp [witnessMatrix, div_eq_mul_inv]
    · simp only [hvec, Fin.cons_succ]
      have hqi : (q i : ℝ) ≠ 0 := by exact_mod_cast (hq i).ne'
      rw [hcomp i.succ, Fin.sum_univ_succ]
      have h0 : witnessMatrix c q D m T 0 i.succ = m * D / q i := by simp [witnessMatrix]
      have hs : ∀ x : Fin c,
          witnessMatrix c q D m T x.succ i.succ = if x = i then m else 0 := by
        intro x
        simp [witnessMatrix, Pi.single_apply, eq_comm]
      simp only [h0, hs, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      push_cast
      field_simp
      ring
  have hqne : ∀ i, (q i : ℝ) ≠ 0 := fun i => by exact_mod_cast (hq i).ne'
  -- the coordinate map is additive, injective, and maps into the lattice
  let φ : ℤ × (Fin c → ℤ) →+ (Fin (c + 1) → ℝ) :=
    AddMonoidHom.mk' vec (by
      intro x y
      funext t
      refine Fin.cases ?_ (fun i => ?_) t
      · simp only [hvec, Pi.add_apply, Fin.cons_zero, Prod.fst_add]
        push_cast; ring
      · simp only [hvec, Pi.add_apply, Fin.cons_succ, Prod.fst_add, Prod.snd_add]
        have := hqne i
        push_cast; field_simp; ring)
  have hφ : ∀ p, φ p = vec p := fun _ => rfl
  have hinj : Function.Injective vec := by
    intro x y h
    have h0 := congrFun h 0
    simp only [hvec, Fin.cons_zero] at h0
    have hx : (x.1 : ℝ) = y.1 := (div_left_inj' hT.ne').mp h0
    have hx1 : x.1 = y.1 := by exact_mod_cast hx
    refine Prod.ext hx1 (funext fun i => ?_)
    have hi := congrFun h i.succ
    simp only [hvec, Fin.cons_succ] at hi
    have h1 := mul_left_cancel₀ hm0.ne' ((div_left_inj' (hqne i)).mp hi)
    rw [hx] at h1
    have h2 : (x.2 i : ℝ) * q i = (y.2 i : ℝ) * q i := by linarith
    exact_mod_cast mul_right_cancel₀ (hqne i) h2
  have hrow : ∀ x : Fin (c + 1), b x ∈ L := fun x => Submodule.subset_span ⟨x, rfl⟩
  have hb0 : b 0 = vec (1, 0) := by
    funext t
    rw [hbrow]
    refine Fin.cases ?_ (fun i => ?_) t
    · simp [hvec, Matrix.row, witnessMatrix]
    · simp [hvec, Matrix.row, witnessMatrix]
  have hbs : ∀ a : Fin c, b a.succ = vec (0, Pi.single a (-1)) := by
    intro a
    funext t
    rw [hbrow]
    refine Fin.cases ?_ (fun i => ?_) t
    · simp [hvec, Matrix.row, witnessMatrix, (Fin.succ_ne_zero a).symm]
    · have := hqne i
      simp only [hvec, Matrix.row, witnessMatrix, Matrix.of_apply, Fin.cons_succ,
        Pi.single_apply, Fin.succ_inj]
      split_ifs with h
      · push_cast; field_simp; ring
      · push_cast; simp
  have hmemL : ∀ p, vec p ∈ L := by
    intro p
    have e : p = p.1 • ((1 : ℤ), (0 : Fin c → ℤ))
        + ∑ a : Fin c, (-p.2 a) • ((0 : ℤ), (Pi.single a (-1) : Fin c → ℤ)) := by
      refine Prod.ext ?_ ?_
      · simp [Prod.fst_sum]
      · funext i
        simp [Prod.snd_sum, Finset.sum_apply, Pi.single_apply, mul_ite]
    have h1 : vec p = p.1 • b 0 + ∑ a : Fin c, (-p.2 a) • b a.succ := by
      rw [← hφ]
      conv_lhs => rw [e]
      rw [map_add, map_zsmul, map_sum]
      congr 1
      · rw [hφ, ← hb0]
      · refine Finset.sum_congr rfl (fun a _ => ?_)
        rw [map_zsmul, hφ, ← hbs]
    rw [h1]
    exact L.add_mem (L.zsmul_mem (hrow 0) _)
      (L.sum_mem fun a _ => L.zsmul_mem (hrow a.succ) _)
  set L' : AddSubgroup (Fin (c + 1) → ℝ) := H.map φ with hL'
  have hmemL' : ∀ p, vec p ∈ L' ↔ p ∈ H := by
    intro p
    constructor
    · rintro ⟨x, hx, hxe⟩
      rw [← hinj hxe]; exact hx
    · exact fun h => ⟨p, h, rfl⟩
  have hz0 : vec p0 ∉ L' := fun h => hp0 ((hmemL' p0).mp h)
  set Sset : Set (Fin (c + 1) → ℝ) := {v | v ∈ L ∧ v ∉ L' ∧ ‖v‖ ≤ ‖vec p0‖} with hSset
  have hfin : Sset.Finite := by
    refine Set.Finite.subset (ZSpan.setFinite_inter b
      (isBounded_closedBall (x := (0 : Fin (c + 1) → ℝ)) (r := ‖vec p0‖))) ?_
    rintro v ⟨hv, _, hn⟩
    exact ⟨by simpa using hn, hv⟩
  obtain ⟨z, hzS, hzmin⟩ := Set.exists_min_image Sset (fun v => ‖v‖) hfin
    ⟨vec p0, hmemL p0, hz0, le_rfl⟩
  have hmin' : ∀ v ∈ L, v ∉ L' → ‖z‖ ≤ ‖v‖ := by
    intro v hv hv'
    by_cases h : ‖v‖ ≤ ‖vec p0‖
    · exact hzmin v ⟨hv, hv', h⟩
    · exact le_trans hzS.2.2 (le_of_lt (not_le.mp h))
  have hz1 : 1 ≤ ‖z‖ := by
    by_contra hlt
    push Not at hlt
    obtain ⟨p, hp⟩ := hcoord z hzS.1
    have h0 : z 0 = (p.1 : ℝ) / T := by rw [hp]; simp [hvec]
    have hi : ∀ i : Fin c, z i.succ = m * ((D : ℝ) * p.1 - p.2 i * q i) / q i := by
      intro i; rw [hp]; simp [hvec]
    have hsT : |(p.1 : ℝ)| < T := by
      have := lt_of_le_of_lt (norm_le_pi_norm z 0) hlt
      rw [h0, Real.norm_eq_abs, abs_div, abs_of_pos hT, div_lt_one hT] at this
      exact this
    have hbox : ∀ i, m * |(D : ℝ) * p.1 - p.2 i * q i| < q i := by
      intro i
      have hqi : (0 : ℝ) < q i := by exact_mod_cast hq i
      have := lt_of_le_of_lt (norm_le_pi_norm z i.succ) hlt
      rwa [hi i, Real.norm_eq_abs, abs_div, abs_mul, abs_of_pos hm0, abs_of_pos hqi,
        div_lt_one hqi] at this
    have hpH : p ∈ H := AddSubgroup.subset_closure ⟨hsT, hbox⟩
    exact hzS.2.1 (hp ▸ (hmemL' p).mpr hpH)
  set lam : ℝ := 1 / k with hlam
  have hlam0 : 0 < lam := by positivity
  have hN : (k : ℝ) * lam ≤ ‖z‖ := by
    rw [hlam]
    have : (k : ℝ) * (1 / k) = 1 := by field_simp
    rw [this]; exact hz1
  set A : ℝ≥0∞ := volume ((⋃ v : L, ball (v : Fin (c + 1) → ℝ) (lam / 2))
    ∩ ZSpan.fundamentalDomain b) with hA
  have hpack : (k : ℝ≥0∞) * A ≤ ENNReal.ofReal (m ^ c / T) := by
    rw [← hFvol]
    exact packing_image volume L L' _ hF z hzS.1 hzS.2.1 hmin' lam hlam0 k hN
  have hcs := sq_ball_le volume L _ hF (lam / 2)
  have hball : volume (ball (0 : Fin (c + 1) → ℝ) (lam / 2))
      = ENNReal.ofReal (lam ^ (c + 1)) := by
    rw [Real.volume_pi_ball _ (by linarith : (0 : ℝ) < lam / 2), Fintype.card_fin]
    congr 2
    ring
  -- the sum of the overlaps is the energy
  set G : ℤ × (Fin c → ℤ) → ℝ≥0∞ := fun p => ∏ t, ENNReal.ofReal (lam - |vec p t|) with hG
  have hover : (∑' h : L, volume (ball (0 : Fin (c + 1) → ℝ) (lam / 2)
        ∩ ball (h : Fin (c + 1) → ℝ) (lam / 2)))
      ≤ ∑' p, G p := by
    choose g hg using fun h : L => hcoord h h.2
    have hinj : Function.Injective g := by
      intro x y hxy
      apply Subtype.ext
      rw [hg x, hg y, hxy]
    have e : ∀ h : L, volume (ball (0 : Fin (c + 1) → ℝ) (lam / 2)
        ∩ ball (h : Fin (c + 1) → ℝ) (lam / 2)) = G (g h) := by
      intro h
      rw [volume_ball_inter _ (by linarith)]
      simp only [hG]
      refine Finset.prod_congr rfl (fun t _ => ?_)
      rw [← hg h]
      congr 1; ring
    rw [tsum_congr e]
    exact ENNReal.tsum_comp_le_tsum_of_injective hinj G
  set Es : ℤ → ℝ := fun s => max 0 (1 - k * |(s : ℝ)| / T)
    * ∏ i, max 0 (1 - k * m * |(D : ℝ) * s / q i - round ((D : ℝ) * s / q i)|) with hEs
  have hof : ∀ y : ℝ, ENNReal.ofReal (lam - y)
      = ENNReal.ofReal lam * ENNReal.ofReal (max 0 (1 - k * y)) := by
    intro y
    rw [← ENNReal.ofReal_mul hlam0.le]
    have e : lam * max 0 (1 - k * y) = max 0 (lam - y) := by
      rw [mul_max_of_nonneg _ _ hlam0.le, mul_zero, hlam]
      congr 1
      field_simp
    rw [e]
    rcases le_total (lam - y) 0 with h | h
    · rw [ENNReal.ofReal_of_nonpos h, max_eq_left h, ENNReal.ofReal_zero]
    · rw [max_eq_right h]
  have hinner : ∀ s : ℤ, ∑' j : Fin c → ℤ, G (s, j)
      = ENNReal.ofReal (lam ^ (c + 1) * Es s) := by
    intro s
    set j0 : Fin c → ℤ := fun i => round ((D : ℝ) * s / q i) with hj0
    have hfac : ∀ (j : Fin c → ℤ) (i : Fin c),
        |vec (s, j) i.succ| = m * |(D : ℝ) * s / q i - j i| := by
      intro j i
      have hqi : (0 : ℝ) < q i := by exact_mod_cast hq i
      simp only [hvec, Fin.cons_succ]
      have e : m * ((D : ℝ) * s - j i * q i) / q i = m * ((D : ℝ) * s / q i - j i) := by
        field_simp
      rw [e, abs_mul, abs_of_pos hm0]
    have hzero : ∀ j, j ≠ j0 → G (s, j) = 0 := by
      intro j hj
      obtain ⟨i, hi⟩ := Function.ne_iff.mp hj
      simp only [hG]
      refine Finset.prod_eq_zero (Finset.mem_univ i.succ) (ENNReal.ofReal_of_nonpos ?_)
      rw [hfac j i]
      have hhalf : 1 / 2 ≤ |(D : ℝ) * s / q i - j i| := by
        by_contra hc
        apply hi
        set y : ℝ := (D : ℝ) * s / q i with hy
        have h1 : |y - round y| ≤ 1 / 2 := abs_sub_round y
        have h2 : |((round y - j i : ℤ) : ℝ)| < 1 := by
          have e : ((round y - j i : ℤ) : ℝ) = (y - j i) - (y - round y) := by push_cast; ring
          rw [e]
          exact lt_of_le_of_lt (abs_sub _ _) (by linarith [not_le.mp hc])
        have h3 : |round y - j i| < 1 := by exact_mod_cast h2
        have h4 := Int.abs_lt_one_iff.mp h3
        simp only [hj0, ← hy]
        omega
      have hlm : lam ≤ m * (1 / 2) := by
        have h1 : lam ≤ 1 / 2 := by
          rw [hlam]; exact one_div_le_one_div_of_le two_pos hkr
        linarith
      have := mul_le_mul_of_nonneg_left hhalf hm0.le
      linarith
    rw [tsum_eq_single j0 hzero]
    simp only [hG]
    rw [Fin.prod_univ_succ]
    have h0 : |vec (s, j0) 0| = |(s : ℝ)| / T := by
      simp only [hvec, Fin.cons_zero]
      rw [abs_div, abs_of_pos hT]
    have hi : ∀ i : Fin c, ENNReal.ofReal (lam - |vec (s, j0) i.succ|)
        = ENNReal.ofReal lam * ENNReal.ofReal
            (max 0 (1 - k * m * |(D : ℝ) * s / q i - round ((D : ℝ) * s / q i)|)) := by
      intro i
      rw [hfac j0 i, hof, mul_assoc]
    rw [h0, hof, Finset.prod_congr rfl (fun i _ => hi i), Finset.prod_mul_distrib,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← ENNReal.ofReal_prod_of_nonneg
        (fun i _ => le_max_left _ _), mul_div_assoc']
    have hP : 0 ≤ ∏ i, max 0 (1 - k * m * |(D : ℝ) * s / q i - round ((D : ℝ) * s / q i)|) :=
      Finset.prod_nonneg (fun i _ => le_max_left _ _)
    have e1 : lam ^ (c + 1) * Es s
        = (lam * max 0 (1 - k * |(s : ℝ)| / T))
          * (lam ^ c * ∏ i, max 0 (1 - k * m * |(D : ℝ) * s / q i
            - round ((D : ℝ) * s / q i)|)) := by
      simp only [hEs]; ring
    rw [e1, ENNReal.ofReal_mul (mul_nonneg hlam0.le (le_max_left _ _)),
      ENNReal.ofReal_mul hlam0.le, ENNReal.ofReal_mul (pow_nonneg hlam0.le _),
      ENNReal.ofReal_pow hlam0.le]
  have hsum : ∑' p, G p = ENNReal.ofReal (lam ^ (c + 1) * energy c q D m T k) := by
    rw [ENNReal.tsum_prod', tsum_congr hinner]
    have hsupp : ∀ s ∉ Finset.Icc (-(⌈T⌉₊ : ℤ)) (⌈T⌉₊ : ℤ),
        ENNReal.ofReal (lam ^ (c + 1) * Es s) = 0 := by
      intro s hs
      have hsT : T ≤ |(s : ℝ)| := by
        rw [Finset.mem_Icc, ← abs_le] at hs
        have h1 : (⌈T⌉₊ : ℤ) < |s| := not_le.mp hs
        have h2 : ((⌈T⌉₊ : ℤ) : ℝ) < ((|s| : ℤ) : ℝ) := by exact_mod_cast h1
        rw [Int.cast_abs] at h2
        push_cast at h2
        exact le_trans (Nat.le_ceil T) h2.le
      have h3 : max 0 (1 - k * |(s : ℝ)| / T) = 0 := by
        refine max_eq_left ?_
        have : 1 ≤ k * |(s : ℝ)| / T := by
          rw [le_div_iff₀ hT]
          nlinarith [abs_nonneg (s : ℝ)]
        linarith
      simp only [hEs, h3, zero_mul, mul_zero, ENNReal.ofReal_zero]
    rw [tsum_eq_sum hsupp, ← ENNReal.ofReal_sum_of_nonneg]
    · rw [← Finset.mul_sum]
      rfl
    · intro s _
      exact mul_nonneg (pow_nonneg hlam0.le _)
        (mul_nonneg (le_max_left _ _) (Finset.prod_nonneg fun i _ => le_max_left _ _))
  -- put the pieces together
  have hE0 : 0 ≤ energy c q D m T k :=
    Finset.sum_nonneg fun s _ =>
      mul_nonneg (le_max_left _ _) (Finset.prod_nonneg fun i _ => le_max_left _ _)
  set V : ℝ := lam ^ (c + 1) with hV
  have hV0 : 0 < V := pow_pos hlam0 _
  have hfinal : (k : ℝ≥0∞) * ENNReal.ofReal V ^ 2
      ≤ ENNReal.ofReal (m ^ c / T) * ENNReal.ofReal (V * energy c q D m T k) := by
    have h1 : ENNReal.ofReal V ^ 2 ≤ A * ENNReal.ofReal (V * energy c q D m T k) := by
      rw [← hball]
      refine le_trans hcs (mul_le_mul_right ?_ _)
      rw [← hsum]
      exact hover
    calc (k : ℝ≥0∞) * ENNReal.ofReal V ^ 2
        ≤ (k : ℝ≥0∞) * (A * ENNReal.ofReal (V * energy c q D m T k)) := mul_le_mul_right h1 _
      _ = ((k : ℝ≥0∞) * A) * ENNReal.ofReal (V * energy c q D m T k) := by rw [mul_assoc]
      _ ≤ _ := mul_le_mul_left hpack _
  rw [← ENNReal.ofReal_pow hV0.le, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul hk0.le,
    ← ENNReal.ofReal_mul hdetpos.le,
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg hdetpos.le (mul_nonneg hV0.le hE0))] at hfinal
  have h2 : (k : ℝ) * V ≤ m ^ c / T * energy c q D m T k := by
    have e1 : (k : ℝ) * V ^ 2 = ((k : ℝ) * V) * V := by ring
    have e2 : m ^ c / T * (V * energy c q D m T k)
        = (m ^ c / T * energy c q D m T k) * V := by ring
    rw [e1, e2] at hfinal
    exact le_of_mul_le_mul_right hfinal hV0
  have h3 : (k : ℝ) * V = 1 / (k : ℝ) ^ c := by
    rw [hV, hlam, div_pow, one_pow, pow_succ]
    field_simp
  rw [h3] at h2
  have h4 : T / (k * m) ^ c ≤ energy c q D m T k := by
    have hkc : (0 : ℝ) < (k : ℝ) ^ c := pow_pos hk0 _
    have hmc : (0 : ℝ) < m ^ c := pow_pos hm0 _
    rw [mul_pow, div_le_iff₀ (mul_pos hkc hmc)]
    have h5 := mul_le_mul_of_nonneg_right h2 (mul_pos hkc hT).le
    have e1 : 1 / (k : ℝ) ^ c * ((k : ℝ) ^ c * T) = T := by field_simp
    have e2 : m ^ c / T * energy c q D m T k * ((k : ℝ) ^ c * T)
        = energy c q D m T k * ((k : ℝ) ^ c * m ^ c) := by field_simp
    rwa [e1, e2] at h5
  exact absurd hE (not_lt.mpr h4)

/-- **Non-divisibility**: for every non-unit `r` the box has a point with `r ∤ s`. -/
theorem energy_core (hm : 1 ≤ m) (hT : 0 < T) (hq : ∀ i, 0 < q i) (r : ℤ) (hr : ¬ r ∣ 1)
    (k : ℕ) (hk : 2 ≤ k) (hE : energy c q D m T k < T / (k * m) ^ c) :
    ∃ s : ℤ, 0 < s ∧ (s : ℝ) < T ∧ ¬ r ∣ s ∧
      ∀ i, ∃ j : ℤ, m * |(D : ℝ) * s - j * q i| < q i := by
  classical
  have hsym : ∃ s : ℤ, ¬ r ∣ s ∧ |(s : ℝ)| < T ∧ ∀ i, ∃ j : ℤ, m * |(D : ℝ) * s - j * q i| < q i := by
    by_contra hno
    push Not at hno
    let M : AddSubgroup (ℤ × (Fin c → ℤ)) :=
      (AddSubgroup.zmultiples r).comap (AddMonoidHom.fst ℤ (Fin c → ℤ))
    have hM : ∀ p : ℤ × (Fin c → ℤ), p ∈ M ↔ r ∣ p.1 := fun p => Int.mem_zmultiples_iff
    have hle : AddSubgroup.closure {p : ℤ × (Fin c → ℤ) |
        |(p.1 : ℝ)| < T ∧ ∀ i, m * |(D : ℝ) * p.1 - p.2 i * q i| < q i} ≤ M := by
      rw [AddSubgroup.closure_le]
      rintro p ⟨hpT, hpbox⟩
      rw [SetLike.mem_coe, hM]
      by_contra hr'
      obtain ⟨i, hi⟩ := hno p.1 hr' hpT
      exact absurd (hpbox i) (not_lt.mpr (hi (p.2 i)))
    rw [energy_generates c q D m T hm hT hq k hk hE] at hle
    exact hr ((hM (1, 0)).mp (hle (AddSubgroup.mem_top _)))
  obtain ⟨s, hrs, hsT, hbox⟩ := hsym
  have hs0 : s ≠ 0 := fun h => hrs (h ▸ dvd_zero r)
  rcases lt_or_gt_of_ne hs0 with h | h
  · have hneg : (((-s : ℤ)) : ℝ) = |(s : ℝ)| := by
      have h' : (s : ℝ) < 0 := by exact_mod_cast h
      rw [abs_of_neg h']; push_cast; ring
    refine ⟨-s, by omega, by rw [hneg]; exact hsT, fun hc => hrs (dvd_neg.mp hc), fun i => ?_⟩
    obtain ⟨j, hj⟩ := hbox i
    refine ⟨-j, ?_⟩
    have e : (D : ℝ) * ((-s : ℤ) : ℝ) - ((-j : ℤ) : ℝ) * q i = -((D : ℝ) * s - j * q i) := by
      push_cast; ring
    rw [e, abs_neg]
    exact hj
  · refine ⟨s, h, ?_, hrs, hbox⟩
    have h' : (0 : ℝ) < s := by exact_mod_cast h
    rwa [abs_of_pos h'] at hsT

/-- The greatest common divisor form: an integer dividing all the `D s` of the box divides `D`. -/
theorem energy_gcd (hm : 1 ≤ m) (hT : 0 < T) (hq : ∀ i, 0 < q i)
    (k : ℕ) (hk : 2 ≤ k) (hE : energy c q D m T k < T / (k * m) ^ c) (d : ℤ)
    (h : ∀ s : ℤ, 0 < s → (s : ℝ) < T → (∀ i, ∃ j : ℤ, m * |(D : ℝ) * s - j * q i| < q i) →
      d ∣ D * s) : d ∣ D := by
  classical
  rcases eq_or_ne d 0 with hd0 | hd0
  · have h1 : ¬ (2 : ℤ) ∣ 1 := by decide
    obtain ⟨s, hs0, hsT, _, hbox⟩ := energy_core c q D m T hm hT hq 2 h1 k hk hE
    have h2 := h s hs0 hsT hbox
    rw [hd0, zero_dvd_iff, mul_eq_zero] at h2
    rw [hd0, zero_dvd_iff]
    exact h2.resolve_right hs0.ne'
  set g : ℤ := (Int.gcd d D : ℤ) with hg
  have hg0 : g ≠ 0 := by
    rw [hg]
    exact_mod_cast (Int.gcd_pos_of_ne_zero_left D hd0).ne'
  set e : ℤ := d / g with he
  have hde : d = e * g := (Int.ediv_mul_cancel (Int.gcd_dvd_left d D)).symm
  by_cases he1 : e ∣ 1
  · have h1 : e * g ∣ 1 * g := mul_dvd_mul_right he1 g
    rw [one_mul, ← hde] at h1
    exact dvd_trans h1 (Int.gcd_dvd_right d D)
  · exfalso
    obtain ⟨s, hs0, hsT, hnd, hbox⟩ := energy_core c q D m T hm hT hq e he1 k hk hE
    have h2 := h s hs0 hsT hbox
    have hDg : D = (D / g) * g := (Int.ediv_mul_cancel (Int.gcd_dvd_right d D)).symm
    have h3 : e * g ∣ (D / g) * s * g := by
      rw [← hde]
      have : (D / g) * s * g = D * s := by
        rw [mul_right_comm, ← hDg]
      rw [this]; exact h2
    have h4 : e ∣ (D / g) * s := (mul_dvd_mul_iff_right hg0).mp h3
    have hcop : IsCoprime e (D / g) := by
      rw [Int.isCoprime_iff_gcd_eq_one, he, hg]
      exact Int.gcd_div_gcd_div_gcd (Int.gcd_pos_of_ne_zero_left D hd0)
    exact hnd (hcop.dvd_of_dvd_mul_left h4)

end ThreePrimesEnergyM41
