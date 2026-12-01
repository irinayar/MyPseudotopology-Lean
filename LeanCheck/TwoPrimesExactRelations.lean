import Mathlib

/-!
# TwoPrimes: exact relations among the digit weights

Three statements of the appendix "Further results for the second article" of TwoPrimesIV.

* `exact_phase` (`prop:exactphase`): if `h - 1` independent integer rows annihilate the weights `w`,
  and all `w j * θ` are close to integers, then `θ` is close to an integer.
* `bridge` (`prop:bridge`): a non-singular matrix of congruences modulo `u` carries over to all real
  phases, at the price of the weight `u`.
* `exact_range` (`prop:exactrange`): short exact relations among prime-square digit weights give
  witnesses.
-/

namespace TwoPrimesExactRelations

theorem exact_phase {h : ℕ} (hh : 2 ≤ h) (w : Fin h → ℤ)
    (hw : ∀ d : ℤ, (∀ j, d ∣ w j) → IsUnit d)
    (J : Fin h → ℝ) (hJ : ∀ j, 0 < J j) (R : Matrix (Fin (h - 1)) (Fin h) ℤ)
    (hR : LinearIndependent ℚ (fun i => fun j => (R i j : ℚ)))
    (hRw : ∀ i, ∑ j, R i j * w j = 0) (c : ℝ) (_hc : 0 < c)
    (hη : ∀ i, c * ∑ j, |(R i j : ℝ)| / J j < 1) (θ : ℝ)
    (hθ : ∀ j, J j * |(w j : ℝ) * θ - round ((w j : ℝ) * θ)| < c) :
    ∃ z : ℤ, ∀ j, J j * |(w j : ℝ)| * |θ - z| < c := by
  set k : Fin h → ℤ := fun j => round ((w j : ℝ) * θ) with hk
  have hRk : ∀ i, ∑ j, R i j * k j = 0 := by
    intro i
    have hsum0 : ∑ j, (R i j : ℝ) * ((w j : ℝ) * θ) = 0 := by
      have h0 : ∑ j, (R i j : ℝ) * (w j : ℝ) = 0 := by exact_mod_cast hRw i
      have e : ∑ j, (R i j : ℝ) * ((w j : ℝ) * θ) = (∑ j, (R i j : ℝ) * (w j : ℝ)) * θ := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun j _ => by ring
      rw [e, h0, zero_mul]
    have e2 : ((∑ j, R i j * k j : ℤ) : ℝ)
        = -∑ j, (R i j : ℝ) * ((w j : ℝ) * θ - (k j : ℝ)) := by
      push_cast
      simp only [mul_sub, Finset.sum_sub_distrib, hsum0, zero_sub, neg_neg]
    have hlt : |((∑ j, R i j * k j : ℤ) : ℝ)| < 1 := by
      rw [e2, abs_neg]
      refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) (lt_of_le_of_lt ?_ (hη i))
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [abs_mul]
      have h1 : |(w j : ℝ) * θ - (k j : ℝ)| ≤ c / J j := by
        rw [le_div_iff₀ (hJ j), mul_comm]
        exact (hθ j).le
      calc |(R i j : ℝ)| * |(w j : ℝ) * θ - (k j : ℝ)| ≤ |(R i j : ℝ)| * (c / J j) :=
            mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
        _ = c * (|(R i j : ℝ)| / J j) := by ring
    have : |∑ j, R i j * k j| < 1 := by exact_mod_cast hlt
    exact Int.abs_lt_one_iff.mp this
  -- the kernel of the rows is the line through `w`
  set A : Matrix (Fin (h - 1)) (Fin h) ℚ := fun i j => (R i j : ℚ) with hA
  have hrank : A.rank = h - 1 := by
    have h1 : LinearIndependent ℚ A.row := hR
    rw [h1.rank_matrix, Fintype.card_fin]
  have hker : Module.finrank ℚ (LinearMap.ker A.mulVecLin) = 1 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h2 : Module.finrank ℚ (LinearMap.range A.mulVecLin) = h - 1 := hrank
    rw [h2, Module.finrank_fin_fun] at h1
    omega
  have hmem : ∀ v : Fin h → ℤ, (∀ i, ∑ j, R i j * v j = 0) →
      (fun j => (v j : ℚ)) ∈ LinearMap.ker A.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    show ∑ j, (R i j : ℚ) * (v j : ℚ) = 0
    exact_mod_cast hv i
  set W : LinearMap.ker A.mulVecLin := ⟨fun j => (w j : ℚ), hmem w hRw⟩ with hW
  set K : LinearMap.ker A.mulVecLin := ⟨fun j => (k j : ℚ), hmem k hRk⟩ with hK
  have hWne : W ≠ 0 := by
    intro h0
    have hz : ∀ j, w j = 0 := by
      intro j
      have := congrFun (congrArg Subtype.val h0) j
      simpa [hW] using this
    have := hw 0 (fun j => by rw [hz j])
    exact not_isUnit_zero this
  obtain ⟨q, hq⟩ := (finrank_eq_one_iff_of_nonzero' W hWne).mp hker K
  have hqj : ∀ j, q * (w j : ℚ) = (k j : ℚ) := by
    intro j
    have := congrFun (congrArg Subtype.val hq) j
    simpa [hW, hK] using this
  have hden : IsUnit (q.den : ℤ) := by
    refine hw _ fun j => ?_
    have h1 : q.num * w j = k j * (q.den : ℤ) := by
      have h2 : (q.num : ℚ) * (w j : ℚ) = (k j : ℚ) * (q.den : ℚ) := by
        rw [← hqj j, ← Rat.mul_den_eq_num q]
        ring
      exact_mod_cast h2
    have h3 : (q.den : ℤ) ∣ q.num * w j := by
      rw [h1]; exact dvd_mul_left _ _
    have hcop : IsCoprime (q.den : ℤ) q.num := by
      rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_comm]
      exact q.reduced
    exact hcop.dvd_of_dvd_mul_left h3
  have hden1 : q.den = 1 := by
    have h1 := Int.isUnit_iff.mp hden
    omega
  have hqz : q = (q.num : ℚ) := (Rat.coe_int_num_of_den_eq_one hden1).symm
  refine ⟨q.num, fun j => ?_⟩
  have hkj : k j = q.num * w j := by
    have h1 : (k j : ℚ) = (q.num : ℚ) * (w j : ℚ) := by rw [← hqj j, ← hqz]
    exact_mod_cast h1
  have e : |(w j : ℝ)| * |θ - (q.num : ℝ)| = |(w j : ℝ) * θ - (k j : ℝ)| := by
    rw [← abs_mul, hkj]
    congr 1
    push_cast
    ring
  rw [mul_assoc, e]
  exact hθ j

theorem bridge {h : ℕ} (w : Fin h → ℤ) (u : ℤ) (hu : 0 < u) (hw : ∀ j, 0 < w j)
    (hcop : ∀ d : ℤ, d ∣ u → (∀ j, d ∣ w j) → IsUnit d)
    (B : Matrix (Fin h) (Fin h) ℤ) (hB : B.det ≠ 0) (hlat : ∀ i, u ∣ ∑ j, B i j * w j)
    (J : Fin h → ℝ) (hJ : ∀ j, 0 < J j) (Js : ℝ) (hJs : 0 < Js) (c : ℝ) (_hc : 0 < c)
    (hA : c * (∑ j, (∑ i, |(B i j : ℝ)|) / J j
        + ∑ j, (∑ i, |(B i j : ℝ)|) * (w j : ℝ) / ((u : ℝ) * Js)) ≤ 1)
    (hc10 : c / ((u : ℝ) * Js) ≤ 1 / 10) (θ : ℝ) (hθ : 1 / 10 < |θ - round θ|) :
    (∃ j, c ≤ J j * |(w j : ℝ) * θ - round ((w j : ℝ) * θ)|) ∨
      c ≤ Js * |(u : ℝ) * θ - round ((u : ℝ) * θ)| := by
  by_contra hcon
  rw [not_or, not_exists] at hcon
  obtain ⟨h1, h2⟩ := hcon
  have h1' : ∀ j, J j * |(w j : ℝ) * θ - round ((w j : ℝ) * θ)| < c := fun j => not_le.mp (h1 j)
  have h2' : Js * |(u : ℝ) * θ - round ((u : ℝ) * θ)| < c := not_le.mp h2
  have huR : (0 : ℝ) < u := by exact_mod_cast hu
  set b : ℤ := round ((u : ℝ) * θ) with hb
  have hdist : |θ - (b : ℝ) / u| < c / ((u : ℝ) * Js) := by
    have e : θ - (b : ℝ) / u = ((u : ℝ) * θ - b) / u := by field_simp
    rw [e, abs_div, abs_of_pos huR, div_lt_div_iff₀ huR (mul_pos huR hJs)]
    have := mul_lt_mul_of_pos_right h2' huR
    nlinarith
  have hub : ¬ u ∣ b := by
    rintro ⟨m, hm⟩
    have e : (b : ℝ) / u = (m : ℝ) := by
      rw [hm]; push_cast; field_simp
    have h3 := round_le θ m
    rw [e] at hdist
    linarith
  set m : Fin h → ℤ := fun j => round (((b : ℝ) * (w j : ℝ)) / u) with hm
  set y : Fin h → ℝ := fun j => ((b : ℝ) * (w j : ℝ)) / u - (m j : ℝ) with hy
  have hyne : y ≠ 0 := by
    intro h0
    apply hub
    have hdvd : ∀ j, u ∣ b * w j := by
      intro j
      have h3 : y j = 0 := congrFun h0 j
      have h4 : (b : ℝ) * (w j : ℝ) = (u : ℝ) * (m j : ℝ) := by
        have h5 : ((b : ℝ) * (w j : ℝ)) / u = (m j : ℝ) := sub_eq_zero.mp h3
        rw [div_eq_iff huR.ne'] at h5
        rw [h5]; ring
      exact ⟨m j, by exact_mod_cast h4⟩
    set g : ℤ := (Int.gcd u b : ℤ) with hg
    have hgu : g ∣ u := Int.gcd_dvd_left _ _
    have hgb : g ∣ b := Int.gcd_dvd_right _ _
    have hgpos : 0 < g := by
      have : Int.gcd u b ≠ 0 := by
        rw [Ne, Int.gcd_eq_zero_iff]
        intro hh
        omega
      rw [hg]; exact_mod_cast Nat.pos_of_ne_zero this
    obtain ⟨u', hu'⟩ := hgu
    obtain ⟨b', hb'⟩ := hgb
    have hco : IsCoprime u' b' := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have h3 : Int.gcd u b = g.natAbs * Int.gcd u' b' := by
        conv_lhs => rw [hu', hb']
        exact Int.gcd_mul_left _ _ _
      have h4 : g.natAbs = Int.gcd u b := by rw [hg]; simp
      rw [h4] at h3
      have h5 : 0 < Int.gcd u b := by
        rw [← h4]; exact Int.natAbs_pos.mpr hgpos.ne'
      exact (Nat.mul_left_cancel h5 (by rw [mul_one]; exact h3)).symm
    have hu'w : ∀ j, u' ∣ w j := by
      intro j
      have h3 : g * u' ∣ g * (b' * w j) := by
        rw [← hu', ← mul_assoc, ← hb']; exact hdvd j
      have h4 : u' ∣ b' * w j := (mul_dvd_mul_iff_left hgpos.ne').mp h3
      exact hco.dvd_of_dvd_mul_left h4
    have hu'u : u' ∣ u := ⟨g, by rw [hu', mul_comm]⟩
    have hunit := Int.isUnit_iff.mp (hcop u' hu'u hu'w)
    have hu'pos : 0 < u' := by
      rcases lt_trichotomy u' 0 with h6 | h6 | h6
      · nlinarith
      · rw [h6, mul_zero] at hu'; omega
      · exact h6
    have hu'1 : u' = 1 := by omega
    have : u = g := by rw [hu', hu'1, mul_one]
    rw [this]
    exact ⟨b', hb'⟩
  set Bℝ : Matrix (Fin h) (Fin h) ℝ := B.map (Int.castRingHom ℝ) with hBℝ
  have hdet : Bℝ.det ≠ 0 := by
    have e : Bℝ.det = ((B.det : ℤ) : ℝ) := by
      rw [hBℝ]
      exact ((Int.castRingHom ℝ).map_det B).symm
    rw [e]
    exact_mod_cast hB
  have hBy : Bℝ.mulVec y ≠ 0 := fun h0 => hyne (Matrix.eq_zero_of_mulVec_eq_zero hdet h0)
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hBy
  have hBi : Bℝ.mulVec y i = ∑ j, (B i j : ℝ) * y j := by
    simp [hBℝ, Matrix.mulVec, dotProduct]
  have hi' : (∑ j, (B i j : ℝ) * y j) ≠ 0 := by
    rw [← hBi]; exact hi
  obtain ⟨e, he⟩ := hlat i
  have hint : (∑ j, (B i j : ℝ) * y j) = ((b * e - ∑ j, B i j * m j : ℤ) : ℝ) := by
    have heR : ∑ j, (B i j : ℝ) * (w j : ℝ) = (u : ℝ) * (e : ℝ) := by exact_mod_cast he
    have e1 : ∀ j, (B i j : ℝ) * y j
        = ((b : ℝ) / u) * ((B i j : ℝ) * (w j : ℝ)) - (B i j : ℝ) * (m j : ℝ) := by
      intro j
      simp only [hy]
      ring
    rw [Finset.sum_congr rfl fun j _ => e1 j, Finset.sum_sub_distrib, ← Finset.mul_sum, heR]
    push_cast
    field_simp
  have hge1 : (1 : ℝ) ≤ |∑ j, (B i j : ℝ) * y j| := by
    rw [hint]
    have hne : (b * e - ∑ j, B i j * m j : ℤ) ≠ 0 := by
      intro h0
      apply hi'
      rw [hint, h0, Int.cast_zero]
    exact_mod_cast Int.one_le_abs hne
  set r : Fin h → ℝ := fun j => ∑ i, |(B i j : ℝ)| with hr
  have hBr : ∀ j, |(B i j : ℝ)| ≤ r j := fun j =>
    Finset.single_le_sum (f := fun i => |(B i j : ℝ)|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)
  have hy_lt : ∀ j, |y j| < c / J j + (w j : ℝ) * (c / ((u : ℝ) * Js)) := by
    intro j
    have hwj : (0 : ℝ) < w j := by exact_mod_cast hw j
    set t : ℤ := round ((w j : ℝ) * θ) with ht
    have h3 : |y j| ≤ |((b : ℝ) * (w j : ℝ)) / u - (t : ℝ)| :=
      round_le (((b : ℝ) * (w j : ℝ)) / u) t
    have h4 : ((b : ℝ) * (w j : ℝ)) / u - (t : ℝ)
        = ((w j : ℝ) * θ - t) - (w j : ℝ) * (θ - (b : ℝ) / u) := by
      ring
    have h5 : |((w j : ℝ) * θ - t) - (w j : ℝ) * (θ - (b : ℝ) / u)|
        ≤ |(w j : ℝ) * θ - t| + (w j : ℝ) * |θ - (b : ℝ) / u| := by
      refine le_trans (abs_sub _ _) ?_
      rw [abs_mul, abs_of_pos hwj]
    have h6 : |(w j : ℝ) * θ - t| < c / J j := by
      rw [lt_div_iff₀ (hJ j), mul_comm]
      exact h1' j
    have h7 : (w j : ℝ) * |θ - (b : ℝ) / u| < (w j : ℝ) * (c / ((u : ℝ) * Js)) :=
      mul_lt_mul_of_pos_left hdist hwj
    rw [h4] at h3
    linarith
  have hsum : |∑ j, (B i j : ℝ) * y j|
      < ∑ j, r j * (c / J j + (w j : ℝ) * (c / ((u : ℝ) * Js))) := by
    refine lt_of_le_of_lt (Finset.abs_sum_le_sum_abs _ _) ?_
    refine Finset.sum_lt_sum (fun j _ => ?_) ?_
    · rw [abs_mul]
      exact mul_le_mul (hBr j) (hy_lt j).le (abs_nonneg _) (le_trans (abs_nonneg _) (hBr j))
    · have : ∃ j, B i j ≠ 0 := by
        by_contra h0
        push Not at h0
        exact hi' (Finset.sum_eq_zero fun j _ => by rw [h0 j, Int.cast_zero, zero_mul])
      obtain ⟨j, hj⟩ := this
      refine ⟨j, Finset.mem_univ j, ?_⟩
      rw [abs_mul]
      have hpos : 0 < |(B i j : ℝ)| := abs_pos.mpr (by exact_mod_cast hj)
      calc |(B i j : ℝ)| * |y j|
          < |(B i j : ℝ)| * (c / J j + (w j : ℝ) * (c / ((u : ℝ) * Js))) :=
            mul_lt_mul_of_pos_left (hy_lt j) hpos
        _ ≤ r j * (c / J j + (w j : ℝ) * (c / ((u : ℝ) * Js))) :=
            mul_le_mul_of_nonneg_right (hBr j) (le_trans (abs_nonneg _) (hy_lt j).le)
  have hfinal : ∑ j, r j * (c / J j + (w j : ℝ) * (c / ((u : ℝ) * Js)))
      = c * (∑ j, r j / J j + ∑ j, r j * (w j : ℝ) / ((u : ℝ) * Js)) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [hfinal] at hsum
  exact absurd (lt_of_lt_of_le hsum hA) (not_lt.mpr hge1)

/-- `∑_{1 ≤ n ≤ m} ℓ^(n^2) ≤ (3/2) ℓ^(m^2)` for `ℓ ≥ 2`. -/
lemma sum_sq_pow_le {l : ℕ} (hl : 2 ≤ l) :
    ∀ m : ℕ, 1 ≤ m → ∑ n ∈ Finset.Icc 1 m, (l : ℝ) ^ (n ^ 2) ≤ (3 / 2) * (l : ℝ) ^ (m ^ 2) := by
  have hlR : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  intro m hm
  induction m, hm using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton]
    have : (0 : ℝ) ≤ (l : ℝ) ^ (1 ^ 2) := by positivity
    linarith
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have h8 : (8 : ℝ) ≤ (l : ℝ) ^ (2 * m + 1) := by
      have h1 : (2 : ℝ) ^ 3 ≤ (l : ℝ) ^ 3 := pow_le_pow_left₀ (by norm_num) hlR 3
      have h2 : (l : ℝ) ^ 3 ≤ (l : ℝ) ^ (2 * m + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      norm_num at h1
      linarith
    have e : (l : ℝ) ^ ((m + 1) ^ 2) = (l : ℝ) ^ (m ^ 2) * (l : ℝ) ^ (2 * m + 1) := by
      rw [← pow_add]; congr 1; ring
    have hpos : (0 : ℝ) < (l : ℝ) ^ (m ^ 2) := pow_pos hl0 _
    rw [e]
    nlinarith [mul_le_mul_of_nonneg_left h8 hpos.le]

/-- The bound at every level for the sum over the digits of one prime. -/
lemma level_bound {h : ℕ} {l D : ℕ} (hl : 2 ≤ l) (hD : 0 < D) (T : Finset (Fin h))
    (nn : Fin h → ℕ) (hnn : ∀ j ∈ T, 1 ≤ nn j) (hinj : Set.InjOn nn T) (z : Fin h → ℤ)
    {S : ℝ} (hS : 0 ≤ S)
    (hz : ∀ j ∈ T, |(z j : ℝ)| ≤ 2 * S * ((l ^ (2 * nn j - 1) / D : ℕ) : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    |∑ j ∈ T.filter (fun j => nn j ≤ m), (l : ℝ) ^ ((nn j - 1) ^ 2) * (z j : ℝ)|
      ≤ (3 * S / D) * (l : ℝ) ^ (m ^ 2) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hl0 : (0 : ℝ) ≤ l := by positivity
  set F := T.filter (fun j => nn j ≤ m) with hF
  have hterm : ∀ j ∈ F, |(l : ℝ) ^ ((nn j - 1) ^ 2) * (z j : ℝ)|
      ≤ (2 * S / D) * (l : ℝ) ^ (nn j ^ 2) := by
    intro j hj
    have hjT : j ∈ T := (Finset.mem_filter.mp hj).1
    have h1n : 1 ≤ nn j := hnn j hjT
    rw [abs_mul, abs_of_nonneg (pow_nonneg hl0 _)]
    have h2 : ((l ^ (2 * nn j - 1) / D : ℕ) : ℝ) ≤ (l : ℝ) ^ (2 * nn j - 1) / D := by
      have := Nat.cast_div_le (α := ℝ) (m := l ^ (2 * nn j - 1)) (n := D)
      push_cast at this ⊢
      exact this
    have h3 : |(z j : ℝ)| ≤ 2 * S * ((l : ℝ) ^ (2 * nn j - 1) / D) :=
      le_trans (hz j hjT) (mul_le_mul_of_nonneg_left h2 (by linarith))
    have e : (l : ℝ) ^ (nn j ^ 2) = (l : ℝ) ^ ((nn j - 1) ^ 2) * (l : ℝ) ^ (2 * nn j - 1) := by
      rw [← pow_add]
      congr 1
      obtain ⟨t, ht⟩ : ∃ t, nn j = t + 1 := ⟨nn j - 1, by omega⟩
      rw [ht]
      have e1 : t + 1 - 1 = t := by omega
      have e2 : 2 * (t + 1) - 1 = 2 * t + 1 := by omega
      rw [e1, e2]; ring
    rw [e]
    calc (l : ℝ) ^ ((nn j - 1) ^ 2) * |(z j : ℝ)|
        ≤ (l : ℝ) ^ ((nn j - 1) ^ 2) * (2 * S * ((l : ℝ) ^ (2 * nn j - 1) / D)) :=
          mul_le_mul_of_nonneg_left h3 (pow_nonneg hl0 _)
      _ = (2 * S / D) * ((l : ℝ) ^ ((nn j - 1) ^ 2) * (l : ℝ) ^ (2 * nn j - 1)) := by ring
  have h1 : |∑ j ∈ F, (l : ℝ) ^ ((nn j - 1) ^ 2) * (z j : ℝ)|
      ≤ (2 * S / D) * ∑ j ∈ F, (l : ℝ) ^ (nn j ^ 2) := by
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum hterm
  have h2 : ∑ j ∈ F, (l : ℝ) ^ (nn j ^ 2) ≤ ∑ n ∈ Finset.Icc 1 m, (l : ℝ) ^ (n ^ 2) := by
    have hinjF : Set.InjOn nn F := hinj.mono (by
      intro j hj
      exact (Finset.mem_filter.mp hj).1)
    rw [← Finset.sum_image (f := fun n => (l : ℝ) ^ (n ^ 2)) hinjF]
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => pow_nonneg hl0 _)
    intro n hn
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hn
    have hj' := Finset.mem_filter.mp hj
    exact Finset.mem_Icc.mpr ⟨hnn j hj'.1, hj'.2⟩
  have h3 := sum_sq_pow_le hl m hm
  have h4 : 0 ≤ 2 * S / D := by positivity
  calc |∑ j ∈ F, (l : ℝ) ^ ((nn j - 1) ^ 2) * (z j : ℝ)|
      ≤ (2 * S / D) * ∑ j ∈ F, (l : ℝ) ^ (nn j ^ 2) := h1
    _ ≤ (2 * S / D) * ((3 / 2) * (l : ℝ) ^ (m ^ 2)) :=
        mul_le_mul_of_nonneg_left (le_trans h2 h3) h4
    _ = (3 * S / D) * (l : ℝ) ^ (m ^ 2) := by ring

/-- The distance to the nearest integer of the whole sum, at every level. -/
lemma level_dist {h : ℕ} {l D : ℕ} (hl : 2 ≤ l) (hD : 0 < D) (T : Finset (Fin h))
    (nn : Fin h → ℕ) (hnn : ∀ j ∈ T, 1 ≤ nn j) (hinj : Set.InjOn nn T) (z : Fin h → ℤ)
    {S : ℝ} (hS : 0 ≤ S)
    (hz : ∀ j ∈ T, |(z j : ℝ)| ≤ 2 * S * ((l ^ (2 * nn j - 1) / D : ℕ) : ℝ))
    (m : ℕ) (hm : 1 ≤ m) :
    |((∑ j ∈ T, (l : ℤ) ^ ((nn j - 1) ^ 2) * z j : ℤ) : ℝ) / (l : ℝ) ^ (m ^ 2)
        - round (((∑ j ∈ T, (l : ℤ) ^ ((nn j - 1) ^ 2) * z j : ℤ) : ℝ) / (l : ℝ) ^ (m ^ 2))|
      ≤ 3 * S / D := by
  have hlpos : (0 : ℝ) < (l : ℝ) := by exact_mod_cast (show 0 < l by omega)
  have hpow : (0 : ℝ) < (l : ℝ) ^ (m ^ 2) := pow_pos hlpos _
  -- the digits above level `m` vanish modulo `l ^ (m ^ 2)`
  have hhigh : (l : ℤ) ^ (m ^ 2) ∣
      ∑ j ∈ T.filter (fun j => ¬ nn j ≤ m), (l : ℤ) ^ ((nn j - 1) ^ 2) * z j := by
    refine Finset.dvd_sum fun j hj => dvd_mul_of_dvd_left (pow_dvd_pow _ ?_) _
    have := (Finset.mem_filter.mp hj).2
    exact Nat.pow_le_pow_left (by omega) 2
  obtain ⟨e, he⟩ := hhigh
  set low : ℤ := ∑ j ∈ T.filter (fun j => nn j ≤ m), (l : ℤ) ^ ((nn j - 1) ^ 2) * z j with hlow
  have hsplit : ∑ j ∈ T, (l : ℤ) ^ ((nn j - 1) ^ 2) * z j = low + (l : ℤ) ^ (m ^ 2) * e := by
    rw [← he, hlow, Finset.sum_filter_add_sum_filter_not]
  have hx : ((∑ j ∈ T, (l : ℤ) ^ ((nn j - 1) ^ 2) * z j : ℤ) : ℝ) / (l : ℝ) ^ (m ^ 2)
      = (low : ℝ) / (l : ℝ) ^ (m ^ 2) + (e : ℝ) := by
    rw [hsplit]
    push_cast
    field_simp
  rw [hx]
  have h1 := round_le ((low : ℝ) / (l : ℝ) ^ (m ^ 2) + (e : ℝ)) e
  rw [add_sub_cancel_right] at h1
  refine le_trans h1 ?_
  rw [abs_div, abs_of_pos hpow, div_le_iff₀ hpow]
  have h2 := level_bound hl hD T nn hnn hinj z hS hz m hm
  have h3 : (low : ℝ) = ∑ j ∈ T.filter (fun j => nn j ≤ m), (l : ℝ) ^ ((nn j - 1) ^ 2) * (z j : ℝ) := by
    rw [hlow]; push_cast; rfl
  rw [h3]
  exact h2

theorem exact_range {h : ℕ} (hh : 2 ≤ h) {p q D : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (hD : 0 < D) (isq : Fin h → Bool) (nn : Fin h → ℕ) (hnn : ∀ j, 1 ≤ nn j)
    (hinj : Function.Injective (fun j => (isq j, nn j)))
    (hP : ∃ j, isq j = false) (hQ : ∃ j, isq j = true)
    (J : Fin h → ℕ) (hJdef : ∀ j, J j = (if isq j then q else p) ^ (2 * nn j - 1) / D)
    (hJ1 : ∀ j, 1 ≤ J j)
    (w : Fin h → ℤ) (hwdef : ∀ j, w j = ((if isq j then q else p : ℕ) : ℤ) ^ ((nn j - 1) ^ 2))
    (Astar : ℕ) (hAle : ∀ j, (if isq j then q else p) ^ (nn j ^ 2) ≤ Astar)
    (hAeq : ∃ j, (if isq j then q else p) ^ (nn j ^ 2) = Astar)
    (R : Matrix (Fin (h - 1)) (Fin h) ℤ)
    (hR : LinearIndependent ℚ (fun i => fun j => (R i j : ℚ)))
    (hRw : ∀ i, ∑ j, R i j * w j = 0)
    (S : ℝ) (hS : ∀ j, (∑ i, |(R i j : ℝ)|) / (2 * (J j : ℝ)) ≤ S)
    (H : ℝ) (hH : H = 4 * S * Astar / D) (hH2 : 2 ≤ H) (t : ℤ) (ht : 12 * |t| ≤ (⌈H⌉₊ : ℤ)) :
    ∃ k : ℤ, |k| < (⌈H⌉₊ : ℤ) ∧
      (∃ δ : ℝ, δ < 4 * S / D ∧ ∀ m : ℕ, 1 ≤ m →
        |(k : ℝ) / (q : ℝ) ^ (m ^ 2) - round ((k : ℝ) / (q : ℝ) ^ (m ^ 2))| ≤ δ) ∧
      (∃ δ : ℝ, δ < 4 * S / D ∧ ∀ m : ℕ, 1 ≤ m →
        |((k - t : ℤ) : ℝ) / (p : ℝ) ^ (m ^ 2)
          - round (((k - t : ℤ) : ℝ) / (p : ℝ) ^ (m ^ 2))| ≤ δ) := by
  have hDR : (0 : ℝ) < D := by exact_mod_cast hD
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  have hApos : 0 < Astar := by
    obtain ⟨j, hj⟩ := hAeq
    rw [← hj]
    exact pow_pos (by split_ifs <;> omega) _
  have hAR : (0 : ℝ) < Astar := by exact_mod_cast hApos
  have hSpos : 0 < S := by
    by_contra h0
    have h1 : H ≤ 0 := by
      rw [hH]
      refine div_nonpos_of_nonpos_of_nonneg ?_ hDR.le
      have := not_lt.mp h0
      nlinarith
    linarith
  have hJR : ∀ j, (0 : ℝ) < J j := fun j => by exact_mod_cast hJ1 j
  -- a first solution of `∑ w z = t`
  obtain ⟨a, ha⟩ := hP
  obtain ⟨b, hb⟩ := hQ
  have hab : a ≠ b := by
    intro h0
    rw [h0, hb] at ha
    exact Bool.noConfusion ha
  have hcop : IsCoprime (w a) (w b) := by
    have h1 : Nat.Coprime p q := (Nat.coprime_primes hp hq).mpr hpq
    have h2 : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr h1
    rw [hwdef a, hwdef b, ha, hb]
    simpa using h2.pow
  obtain ⟨x, y, hxy⟩ := hcop
  set z0 : Fin h → ℤ := fun j => (if j = a then t * x else 0) + (if j = b then t * y else 0)
    with hz0
  have hz0sum : ∑ j, w j * z0 j = t := by
    have e : ∑ j, w j * z0 j = w a * (t * x) + w b * (t * y) := by
      simp only [hz0, mul_add, Finset.sum_add_distrib, mul_ite, mul_zero,
        Finset.sum_ite_eq', Finset.mem_univ, ite_true]
    rw [e]
    linear_combination t * hxy
  set v : Fin h → ℝ := fun j => (J j : ℝ) * (w j : ℝ) with hv
  have hwpos : ∀ j, (0 : ℝ) < (w j : ℝ) := by
    intro j
    have : 0 < w j := by
      rw [hwdef j]
      exact pow_pos (by exact_mod_cast (show 0 < (if isq j then q else p) by split_ifs <;> omega)) _
    exact_mod_cast this
  have hvpos : ∀ j, 0 < v j := fun j => mul_pos (hJR j) (hwpos j)
  set M2 : ℝ := ∑ j, v j ^ 2 with hM2
  have hM2pos : 0 < M2 := Finset.sum_pos (fun j _ => pow_pos (hvpos j) 2) ⟨a, Finset.mem_univ a⟩
  set M : ℝ := Real.sqrt M2 with hM
  have hMpos : 0 < M := Real.sqrt_pos.mpr hM2pos
  have hMsq : M ^ 2 = M2 := Real.sq_sqrt hM2pos.le
  have hvM : ∀ j, v j ≤ M := by
    intro j
    have h1 : v j ^ 2 ≤ M2 :=
      Finset.single_le_sum (f := fun j => v j ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    rw [← hMsq] at h1
    exact (pow_le_pow_iff_left₀ (hvpos j).le hMpos.le two_ne_zero).mp h1
  -- the rows, scaled, span the orthogonal complement of `v`
  set y0 : Fin h → ℝ := fun j => (z0 j : ℝ) / J j - (t : ℝ) * v j / M2 with hy0
  set ρ : Fin (h - 1) → (Fin h → ℝ) := fun i j => (R i j : ℝ) / J j with hρ
  let φ : (Fin h → ℝ) →ₗ[ℝ] ℝ := ∑ j, v j • LinearMap.proj j
  have hφ : ∀ u : Fin h → ℝ, φ u = ∑ j, v j * u j := by
    intro u
    simp only [φ, LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, LinearMap.proj_apply,
      smul_eq_mul]
  have hρker : ∀ i, ρ i ∈ LinearMap.ker φ := by
    intro i
    rw [LinearMap.mem_ker, hφ]
    have e : ∀ j, v j * ρ i j = (R i j : ℝ) * (w j : ℝ) := by
      intro j
      simp only [hv, hρ]
      have := (hJR j).ne'
      field_simp
    rw [Finset.sum_congr rfl fun j _ => e j]
    exact_mod_cast hRw i
  have hy0ker : y0 ∈ LinearMap.ker φ := by
    rw [LinearMap.mem_ker, hφ]
    have e : ∀ j, v j * y0 j = (w j : ℝ) * (z0 j : ℝ) - (t : ℝ) / M2 * v j ^ 2 := by
      intro j
      have h1 := (hJR j).ne'
      simp only [hy0, hv]
      field_simp
    rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_sub_distrib, ← Finset.mul_sum, ← hM2]
    have h2 : ∑ j, (w j : ℝ) * (z0 j : ℝ) = (t : ℝ) := by exact_mod_cast hz0sum
    rw [h2]
    have h3 := hM2pos.ne'
    field_simp
    ring
  have hρli : LinearIndependent ℝ ρ := by
    have h1 : LinearIndependent ℝ (fun i => fun j => (R i j : ℝ)) := by
      set A : Matrix (Fin (h - 1)) (Fin h) ℚ := fun i j => (R i j : ℚ) with hA
      have hrowA : LinearIndependent ℚ A.row := hR
      have hdetQ : (A * A.transpose).det ≠ 0 := by
        have h2 : (A * A.transpose).rank = h - 1 := by
          rw [Matrix.rank_self_mul_transpose, hrowA.rank_matrix, Fintype.card_fin]
        intro h3
        have h4 : (A * A.transpose).rank < Fintype.card (Fin (h - 1)) := by
          obtain ⟨u, hu0, hu⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h3
          have h5 := LinearMap.finrank_range_add_finrank_ker (A * A.transpose).mulVecLin
          have h6 : 0 < Module.finrank ℚ (LinearMap.ker (A * A.transpose).mulVecLin) := by
            rw [Module.finrank_pos_iff_exists_ne_zero]
            refine ⟨⟨u, ?_⟩, ?_⟩
            · rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]; exact hu
            · intro h7
              exact hu0 (congrArg Subtype.val h7)
          rw [Module.finrank_fin_fun] at h5
          rw [Fintype.card_fin]
          unfold Matrix.rank
          omega
        rw [h2, Fintype.card_fin] at h4
        exact lt_irrefl _ h4
      set Ar : Matrix (Fin (h - 1)) (Fin h) ℝ := fun i j => (R i j : ℝ) with hAr
      have hmap : Ar * Ar.transpose = (A * A.transpose).map (Rat.castHom ℝ) := by
        have hArA : Ar = A.map (Rat.castHom ℝ) := by
          ext i j
          show (R i j : ℝ) = (((R i j : ℚ)) : ℝ)
          push_cast
          rfl
        rw [hArA, ← Matrix.transpose_map, ← Matrix.map_mul]
      have hdetR : (Ar * Ar.transpose).det ≠ 0 := by
        rw [hmap]
        have e : ((A * A.transpose).map (Rat.castHom ℝ)).det
            = (Rat.castHom ℝ) (A * A.transpose).det :=
          ((Rat.castHom ℝ).map_det (A * A.transpose)).symm
        rw [e]
        simpa using hdetQ
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have h2 : Matrix.vecMul g Ar = 0 := by
        funext j
        have := congrFun hg j
        simpa [Matrix.vecMul, dotProduct, hAr, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          using this
      have h3 : Matrix.vecMul g (Ar * Ar.transpose) = 0 := by
        rw [← Matrix.vecMul_vecMul, h2, Matrix.zero_vecMul]
      have h4 : g = 0 := Matrix.eq_zero_of_vecMul_eq_zero hdetR h3
      rw [h4]; rfl
    rw [Fintype.linearIndependent_iff] at h1 ⊢
    intro g hg i
    refine h1 g ?_ i
    funext j
    have h2 := congrFun hg j
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, hρ] at h2 ⊢
    have h3 : ∑ i, g i * ((R i j : ℝ) / J j) = (∑ i, g i * (R i j : ℝ)) / J j := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [h3, div_eq_zero_iff] at h2
    exact h2.resolve_right (hJR j).ne'
  have hspan : y0 ∈ Submodule.span ℝ (Set.range ρ) := by
    have hle : Submodule.span ℝ (Set.range ρ) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact hρker i
    have hdim1 : Module.finrank ℝ (Submodule.span ℝ (Set.range ρ)) = h - 1 := by
      rw [finrank_span_eq_card hρli, Fintype.card_fin]
    have hφne : φ ≠ 0 := by
      intro h0
      have h1 : φ (Pi.single a 1) = 0 := by rw [h0]; rfl
      rw [hφ] at h1
      have h2 : ∑ j, v j * (Pi.single a (1 : ℝ) : Fin h → ℝ) j = v a := by
        simp [Pi.single_apply]
      rw [h2] at h1
      exact (hvpos a).ne' h1
    have hdim2 : Module.finrank ℝ (LinearMap.ker φ) = h - 1 := by
      have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero hφne
      rw [Module.finrank_fin_fun] at h1
      omega
    have heq : Submodule.span ℝ (Set.range ρ) = LinearMap.ker φ :=
      Submodule.eq_of_le_of_finrank_eq hle (by rw [hdim1, hdim2])
    rw [heq]
    exact hy0ker
  obtain ⟨α, hα⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hspan
  set z : Fin h → ℤ := fun j => z0 j - ∑ i, round (α i) * R i j with hz
  have hzsum : ∑ j, w j * z j = t := by
    have e : ∑ j, w j * z j = ∑ j, w j * z0 j - ∑ i, round (α i) * ∑ j, R i j * w j := by
      have e1 : ∑ i, round (α i) * ∑ j, R i j * w j = ∑ j, w j * ∑ i, round (α i) * R i j := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring
      rw [e1, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ => by simp only [hz]; ring
    rw [e, hz0sum]
    simp [hRw]
  have htM : |(t : ℝ)| ≤ S * M := by
    have hceil : (⌈H⌉₊ : ℝ) < H + 1 := Nat.ceil_lt_add_one (by linarith)
    have h1 : 12 * |(t : ℝ)| ≤ (⌈H⌉₊ : ℝ) := by exact_mod_cast ht
    have h2 : |(t : ℝ)| ≤ H / 8 := by nlinarith
    have h3 : (Astar : ℝ) / (2 * D) ≤ M := by
      obtain ⟨j, hj⟩ := hAeq
      refine le_trans ?_ (hvM j)
      set l : ℕ := if isq j then q else p with hl
      have hJj : J j = l ^ (2 * nn j - 1) / D := hJdef j
      have h4 : l ^ (2 * nn j - 1) ≤ 2 * D * J j := by
        have h5 := Nat.lt_mul_div_succ (l ^ (2 * nn j - 1)) hD
        rw [← hJj] at h5
        have h6 := hJ1 j
        nlinarith
      have h7 : l ^ (nn j ^ 2) = l ^ (2 * nn j - 1) * l ^ ((nn j - 1) ^ 2) := by
        rw [← pow_add]
        congr 1
        obtain ⟨s, hs⟩ : ∃ s, nn j = s + 1 := ⟨nn j - 1, by have := hnn j; omega⟩
        rw [hs]
        have e1 : s + 1 - 1 = s := by omega
        have e2 : 2 * (s + 1) - 1 = 2 * s + 1 := by omega
        rw [e1, e2]; ring
      have h8 : Astar ≤ 2 * D * (J j * l ^ ((nn j - 1) ^ 2)) := by
        calc Astar = l ^ (2 * nn j - 1) * l ^ ((nn j - 1) ^ 2) := by rw [← h7]; exact hj.symm
          _ ≤ (2 * D * J j) * l ^ ((nn j - 1) ^ 2) := Nat.mul_le_mul_right _ h4
          _ = 2 * D * (J j * l ^ ((nn j - 1) ^ 2)) := by ring
      have h9 : (Astar : ℝ) ≤ 2 * D * v j := by
        have e : v j = (J j : ℝ) * (l : ℝ) ^ ((nn j - 1) ^ 2) := by
          simp only [hv]
          rw [hwdef j, ← hl]
          push_cast
          rfl
        rw [e]
        exact_mod_cast h8
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h10 : H / 8 = S * ((Astar : ℝ) / (2 * D)) := by
      rw [hH]; field_simp; ring
    rw [h10] at h2
    exact le_trans h2 (mul_le_mul_of_nonneg_left h3 hSpos.le)
  have hzJ : ∀ j, |(z j : ℝ)| ≤ 2 * S * (J j : ℝ) := by
    intro j
    have e : (z j : ℝ) / J j = (t : ℝ) * v j / M2 + ∑ i, (α i - round (α i)) * ρ i j := by
      have h1 : ∑ i, α i * ρ i j = y0 j := by
        have := congrFun hα j
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this
      have h2 : (z j : ℝ) = (z0 j : ℝ) - ∑ i, (round (α i) : ℝ) * (R i j : ℝ) := by
        simp only [hz]; push_cast; rfl
      have h3 : ∑ i, (α i - round (α i)) * ρ i j
          = y0 j - (∑ i, (round (α i) : ℝ) * (R i j : ℝ)) / J j := by
        rw [← h1, Finset.sum_div, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ => by simp only [hρ]; ring
      rw [h3, h2]
      simp only [hy0]
      ring
    have h4 : |(t : ℝ) * v j / M2| ≤ S := by
      rw [abs_div, abs_mul, abs_of_pos (hvpos j), abs_of_pos hM2pos, div_le_iff₀ hM2pos, ← hMsq]
      calc |(t : ℝ)| * v j ≤ (S * M) * M :=
            mul_le_mul htM (hvM j) (hvpos j).le (mul_nonneg hSpos.le hMpos.le)
        _ = S * M ^ 2 := by ring
    have h5 : |∑ i, (α i - round (α i)) * ρ i j| ≤ S := by
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans ?_ (hS j))
      have h6 : (∑ i, |(R i j : ℝ)|) / (2 * (J j : ℝ))
          = ∑ i, (1 / 2) * (|(R i j : ℝ)| / J j) := by
        rw [Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [h6]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [abs_mul]
      have h7 : |ρ i j| = |(R i j : ℝ)| / J j := by
        simp only [hρ]
        rw [abs_div, abs_of_pos (hJR j)]
      rw [h7]
      exact mul_le_mul_of_nonneg_right (abs_sub_round (α i)) (div_nonneg (abs_nonneg _) (hJR j).le)
    have h8 : |(z j : ℝ) / J j| ≤ 2 * S := by
      rw [e]
      refine le_trans (abs_add_le _ _) ?_
      linarith
    rw [abs_div, abs_of_pos (hJR j), div_le_iff₀ (hJR j)] at h8
    exact h8
  set TQ : Finset (Fin h) := Finset.univ.filter (fun j => isq j = true) with hTQ
  set TP : Finset (Fin h) := Finset.univ.filter (fun j => ¬ isq j = true) with hTP
  set k : ℤ := ∑ j ∈ TQ, (q : ℤ) ^ ((nn j - 1) ^ 2) * z j with hk
  have hkP : k - t = -∑ j ∈ TP, (p : ℤ) ^ ((nn j - 1) ^ 2) * z j := by
    have h1 : ∑ j ∈ TQ, w j * z j + ∑ j ∈ TP, w j * z j = t := by
      rw [hTQ, hTP, Finset.sum_filter_add_sum_filter_not]
      exact hzsum
    have h2 : ∑ j ∈ TQ, w j * z j = k := by
      rw [hk]
      refine Finset.sum_congr rfl fun j hj => ?_
      have : isq j = true := (Finset.mem_filter.mp hj).2
      rw [hwdef j, this]; rfl
    have h3 : ∑ j ∈ TP, w j * z j = ∑ j ∈ TP, (p : ℤ) ^ ((nn j - 1) ^ 2) * z j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hf : isq j = false := by simpa using (Finset.mem_filter.mp hj).2
      rw [hwdef j, hf]; rfl
    omega
  have hQnn : ∀ j ∈ TQ, 1 ≤ nn j := fun j _ => hnn j
  have hPnn : ∀ j ∈ TP, 1 ≤ nn j := fun j _ => hnn j
  have hQinj : Set.InjOn nn TQ := by
    intro i hi j hj hij
    have h1 : isq i = true := (Finset.mem_filter.mp hi).2
    have h2 : isq j = true := (Finset.mem_filter.mp hj).2
    exact hinj (by simp only [h1, h2, hij])
  have hPinj : Set.InjOn nn TP := by
    intro i hi j hj hij
    have h1 : isq i = false := by simpa using (Finset.mem_filter.mp hi).2
    have h2 : isq j = false := by simpa using (Finset.mem_filter.mp hj).2
    exact hinj (by simp only [h1, h2, hij])
  have hQz : ∀ j ∈ TQ, |(z j : ℝ)| ≤ 2 * S * ((q ^ (2 * nn j - 1) / D : ℕ) : ℝ) := by
    intro j hj
    have h1 : isq j = true := (Finset.mem_filter.mp hj).2
    have h2 : J j = q ^ (2 * nn j - 1) / D := by rw [hJdef j, h1]; rfl
    rw [← h2]; exact hzJ j
  have hPz : ∀ j ∈ TP, |(z j : ℝ)| ≤ 2 * S * ((p ^ (2 * nn j - 1) / D : ℕ) : ℝ) := by
    intro j hj
    have h1 : isq j = false := by simpa using (Finset.mem_filter.mp hj).2
    have h2 : J j = p ^ (2 * nn j - 1) / D := by rw [hJdef j, h1]; rfl
    rw [← h2]; exact hzJ j
  have hδ : 3 * S / D < 4 * S / D := by
    rw [div_lt_div_iff_of_pos_right hDR]; linarith
  refine ⟨k, ?_, ⟨3 * S / D, hδ, ?_⟩, ⟨3 * S / D, hδ, ?_⟩⟩
  · -- the size of `k`
    have hbQ : b ∈ TQ := Finset.mem_filter.mpr ⟨Finset.mem_univ b, hb⟩
    obtain ⟨c, hc, hmax⟩ := Finset.exists_max_image TQ nn ⟨b, hbQ⟩
    have h1 := level_bound hq2 hD TQ nn hQnn hQinj z hSpos.le hQz (nn c) (hnn c)
    have h2 : TQ.filter (fun j => nn j ≤ nn c) = TQ := Finset.filter_true_of_mem hmax
    rw [h2] at h1
    have h3 : (k : ℝ) = ∑ j ∈ TQ, (q : ℝ) ^ ((nn j - 1) ^ 2) * (z j : ℝ) := by
      rw [hk]; push_cast; rfl
    rw [← h3] at h1
    have h4 : (q : ℝ) ^ (nn c ^ 2) ≤ Astar := by
      have h5 := hAle c
      have h6 : isq c = true := (Finset.mem_filter.mp hc).2
      rw [h6] at h5
      exact_mod_cast h5
    have h7 : |(k : ℝ)| < H := by
      have h8 : (3 * S / D) * (q : ℝ) ^ (nn c ^ 2) ≤ (3 * S / D) * Astar :=
        mul_le_mul_of_nonneg_left h4 (by positivity)
      have h9 : (3 * S / D) * (Astar : ℝ) < H := by
        have h10 : (3 * S / D) * (Astar : ℝ) = (3 / 4) * H := by rw [hH]; field_simp
        rw [h10]; linarith
      exact lt_of_le_of_lt (le_trans h1 h8) h9
    have h11 : |(k : ℝ)| < (⌈H⌉₊ : ℝ) := lt_of_lt_of_le h7 (Nat.le_ceil H)
    exact_mod_cast h11
  · intro m hm
    have h1 := level_dist hq2 hD TQ nn hQnn hQinj z hSpos.le hQz m hm
    rw [← hk] at h1
    exact h1
  · intro m hm
    have h1 := level_dist hp2 hD TP nn hPnn hPinj (fun j => -z j) hSpos.le
      (fun j hj => by rw [Int.cast_neg, abs_neg]; exact hPz j hj) m hm
    have h2 : ∑ j ∈ TP, (p : ℤ) ^ ((nn j - 1) ^ 2) * -z j = k - t := by
      rw [hkP, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [h2] at h1
    exact h1

end TwoPrimesExactRelations
