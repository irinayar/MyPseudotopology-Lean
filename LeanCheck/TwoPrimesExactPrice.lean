import Mathlib

/-!
# TwoPrimes: the determinant bound for exact relations

For weights `w` without a common divisor, positive `J`, and `h - 1` independent integer rows `R`
annihilating `w`, with every `∑ j, |R i j| / J j ≤ η`:
`√(∑ j, (J j * w j)^2) / ∏ j, J j ≤ η ^ (h - 1)`.

This is the inequality of the proposition `prop:exactprice` of TwoPrimesIV.  The statement there that
the lattice of the vectors `(z j / J j)` with `∑ w j z j = 0` has determinant `|Jw| / ∏ J j` is not
formalized here; the proof goes through the determinant of the rows completed by the unit normal.
-/

namespace TwoPrimesExactPrice

open scoped RealInnerProductSpace

theorem exact_price {h : ℕ} (hh : 2 ≤ h) (w : Fin h → ℤ)
    (hw : ∀ d : ℤ, (∀ j, d ∣ w j) → IsUnit d)
    (J : Fin h → ℝ) (hJ : ∀ j, 0 < J j) (R : Matrix (Fin (h - 1)) (Fin h) ℤ)
    (hR : LinearIndependent ℚ (fun i => fun j => (R i j : ℚ)))
    (hRw : ∀ i, ∑ j, R i j * w j = 0) (η : ℝ) (hη : ∀ i, ∑ j, |(R i j : ℝ)| / J j ≤ η) :
    Real.sqrt (∑ j, (J j * (w j : ℝ)) ^ 2) / ∏ j, J j ≤ η ^ (h - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, h = m + 1 := ⟨h - 1, by omega⟩
  change Matrix (Fin m) (Fin (m + 1)) ℤ at R
  change LinearIndependent ℚ (fun i : Fin m => fun j => (R i j : ℚ)) at hR
  change ∀ i : Fin m, ∑ j, R i j * w j = 0 at hRw
  change ∀ i : Fin m, ∑ j, |(R i j : ℝ)| / J j ≤ η at hη
  show _ ≤ η ^ m
  have hm : 1 ≤ m := by omega
  -- the signed maximal minors
  set C : Fin (m + 1) → ℤ := fun j => (-1) ^ (j : ℕ) * (R.submatrix id j.succAbove).det with hC
  have laplace : ∀ {S : Type} [CommRing S] (φ : ℤ →+* S) (u : Fin (m + 1) → S),
      (Matrix.of (Fin.cons u (fun i j => φ (R i j)) : Fin (m + 1) → Fin (m + 1) → S)).det
        = ∑ j, u j * φ (C j) := by
    intro S _ φ u
    rw [Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (Matrix.of (Fin.cons u (fun i j => φ (R i j)) :
        Fin (m + 1) → Fin (m + 1) → S)).submatrix Fin.succ j.succAbove
        = (R.submatrix id j.succAbove).map φ := by
      ext a b
      simp
    have h2 : (Matrix.of (Fin.cons u (fun i j => φ (R i j)) :
        Fin (m + 1) → Fin (m + 1) → S)) 0 j = u j := by simp
    rw [h1, h2]
    have h3 : ((R.submatrix id j.succAbove).map φ).det = φ ((R.submatrix id j.succAbove).det) :=
      (φ.map_det _).symm
    rw [h3, hC]
    simp only [map_mul, map_pow, map_neg, map_one]
    ring
  have hCker : ∀ i, ∑ j, R i j * C j = 0 := by
    intro i
    have h1 := laplace (S := ℤ) (RingHom.id ℤ) (fun j => R i j)
    simp only [RingHom.id_apply] at h1
    rw [← h1]
    refine Matrix.det_zero_of_row_eq (i := 0) (j := i.succ) (Fin.succ_ne_zero i).symm ?_
    funext b
    simp
  -- the kernel of the rows is the line through `w`
  set A : Matrix (Fin m) (Fin (m + 1)) ℚ := fun i j => (R i j : ℚ) with hA
  have hker : Module.finrank ℚ (LinearMap.ker A.mulVecLin) = 1 := by
    have hrank : A.rank = m := by
      have h1 : LinearIndependent ℚ A.row := hR
      rw [h1.rank_matrix, Fintype.card_fin]
    have h1 := LinearMap.finrank_range_add_finrank_ker A.mulVecLin
    have h2 : Module.finrank ℚ (LinearMap.range A.mulVecLin) = m := hrank
    rw [h2, Module.finrank_fin_fun] at h1
    omega
  have hmem : ∀ v : Fin (m + 1) → ℤ, (∀ i, ∑ j, R i j * v j = 0) →
      (fun j => (v j : ℚ)) ∈ LinearMap.ker A.mulVecLin := by
    intro v hv
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply]
    funext i
    show ∑ j, (R i j : ℚ) * (v j : ℚ) = 0
    exact_mod_cast hv i
  have hwne : ∃ j, w j ≠ 0 := by
    by_contra h0
    push Not at h0
    exact not_isUnit_zero (hw 0 (fun j => by rw [h0 j]))
  set W : LinearMap.ker A.mulVecLin := ⟨fun j => (w j : ℚ), hmem w hRw⟩ with hW
  set K : LinearMap.ker A.mulVecLin := ⟨fun j => (C j : ℚ), hmem C hCker⟩ with hK
  have hWne : W ≠ 0 := by
    intro h0
    obtain ⟨j, hj⟩ := hwne
    have := congrFun (congrArg Subtype.val h0) j
    exact hj (by simpa [hW] using this)
  obtain ⟨q, hq⟩ := (finrank_eq_one_iff_of_nonzero' W hWne).mp hker K
  have hqj : ∀ j, q * (w j : ℚ) = (C j : ℚ) := by
    intro j
    have := congrFun (congrArg Subtype.val hq) j
    simpa [hW, hK] using this
  have hden : IsUnit (q.den : ℤ) := by
    refine hw _ fun j => ?_
    have h1 : q.num * w j = C j * (q.den : ℤ) := by
      have h2 : (q.num : ℚ) * (w j : ℚ) = (C j : ℚ) * (q.den : ℚ) := by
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
  set κ : ℤ := q.num with hκ
  have hCw : ∀ j, C j = κ * w j := by
    intro j
    have h1 : (C j : ℚ) = (κ : ℚ) * (w j : ℚ) := by
      rw [← hqj j]
      congr 1
      exact (Rat.coe_int_num_of_den_eq_one hden1).symm
    exact_mod_cast h1
  have hκ0 : κ ≠ 0 := by
    intro h0
    have hnot : (fun j => (w j : ℚ)) ∉ Submodule.span ℚ (Set.range fun i : Fin m =>
        fun j => (R i j : ℚ)) := by
      intro hin
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hin
      have h1 : ∑ j, (w j : ℚ) * (w j : ℚ) = 0 := by
        have e : ∀ j, (w j : ℚ) * (w j : ℚ) = ∑ i, a i * ((R i j : ℚ) * (w j : ℚ)) := by
          intro j
          have h2 := congrFun ha j
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h2
          conv_lhs => arg 1; rw [← h2]
          rw [Finset.sum_mul]
          exact Finset.sum_congr rfl fun i _ => by ring
        rw [Finset.sum_congr rfl fun j _ => e j, Finset.sum_comm]
        refine Finset.sum_eq_zero fun i _ => ?_
        rw [← Finset.mul_sum]
        have h3 : ∑ j, (R i j : ℚ) * (w j : ℚ) = 0 := by exact_mod_cast hRw i
        rw [h3, mul_zero]
      obtain ⟨j, hj⟩ := hwne
      have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => mul_self_nonneg (w j : ℚ)).mp h1 j
        (Finset.mem_univ j)
      exact hj (by exact_mod_cast mul_self_eq_zero.mp h4)
    have hli : LinearIndependent ℚ (Fin.cons (fun j => (w j : ℚ))
        (fun i : Fin m => fun j => (R i j : ℚ)) : Fin (m + 1) → Fin (m + 1) → ℚ) :=
      linearIndependent_finCons.mpr ⟨hR, hnot⟩
    have hdet : (Matrix.of (Fin.cons (fun j => (w j : ℚ))
        (fun i : Fin m => fun j => (R i j : ℚ)) : Fin (m + 1) → Fin (m + 1) → ℚ)).det ≠ 0 := by
      have h1 : IsUnit (Matrix.of (Fin.cons (fun j => (w j : ℚ))
          (fun i : Fin m => fun j => (R i j : ℚ)) : Fin (m + 1) → Fin (m + 1) → ℚ)) :=
        Matrix.linearIndependent_row_iff_isUnit.mp hli
      exact ((Matrix.isUnit_iff_isUnit_det _).mp h1).ne_zero
    apply hdet
    have h5 := laplace (S := ℚ) (Int.castRingHom ℚ) (fun j => (w j : ℚ))
    simp only [eq_intCast] at h5
    rw [h5]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [hCw j, h0, zero_mul, Int.cast_zero, mul_zero]
  -- the completed matrix of the scaled rows
  set v : Fin (m + 1) → ℝ := fun j => J j * (w j : ℝ) with hv
  set V : ℝ := Real.sqrt (∑ j, v j ^ 2) with hV
  have hv2 : 0 < ∑ j, v j ^ 2 := by
    obtain ⟨j, hj⟩ := hwne
    refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ j, ?_⟩
    have : v j ≠ 0 := mul_ne_zero (hJ j).ne' (by exact_mod_cast hj)
    positivity
  have hVpos : 0 < V := Real.sqrt_pos.mpr hv2
  have hVsq : V ^ 2 = ∑ j, v j ^ 2 := Real.sq_sqrt hv2.le
  have hP : 0 < ∏ j, J j := Finset.prod_pos fun j _ => hJ j
  set rows : Fin (m + 1) → Fin (m + 1) → ℝ :=
    Fin.cons (fun j => v j / V) (fun i j => (R i j : ℝ) / J j) with hrows
  set u : Fin (m + 1) → ℝ := fun j => J j ^ 2 * (w j : ℝ) with hu
  set N : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ :=
    Matrix.of (Fin.cons u (fun i j => (R i j : ℝ)) : Fin (m + 1) → Fin (m + 1) → ℝ) with hN
  have hNdet : N.det = (κ : ℝ) * V ^ 2 := by
    have h1 := laplace (S := ℝ) (Int.castRingHom ℝ) u
    simp only [eq_intCast] at h1
    rw [hN, h1, hVsq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hCw j]
    simp only [hu, hv]
    push_cast
    ring
  have hM : Matrix.of rows
      = Matrix.diagonal (Fin.cons (1 / V) (fun _ => 1) : Fin (m + 1) → ℝ) * N
          * Matrix.diagonal (fun j => 1 / J j) := by
    ext a b
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    refine Fin.cases ?_ (fun i => ?_) a
    · simp only [hrows, hN, Matrix.of_apply, Fin.cons_zero, hu, hv]
      have := (hJ b).ne'
      field_simp
    · simp only [hrows, hN, Matrix.of_apply, Fin.cons_succ]
      ring
  have hMdet : (Matrix.of rows).det = (κ : ℝ) * V / ∏ j, J j := by
    rw [hM, Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal, hNdet]
    have h1 : ∏ i, (Fin.cons (1 / V) (fun _ => 1) : Fin (m + 1) → ℝ) i = 1 / V := by
      rw [Fin.prod_univ_succ]
      simp
    have h2 : ∏ j, (1 / J j) = 1 / ∏ j, J j := by
      rw [Finset.prod_div_distrib, Finset.prod_const_one]
    rw [h1, h2]
    have := hVpos.ne'
    field_simp
  -- Hadamard
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin (m + 1))) = m + 1) :=
    ⟨finrank_euclideanSpace_fin⟩
  set b := EuclideanSpace.basisFun (Fin (m + 1)) ℝ with hb
  set o := b.toBasis.orientation with ho
  set vecs : Fin (m + 1) → EuclideanSpace ℝ (Fin (m + 1)) := fun i => WithLp.toLp 2 (rows i)
    with hvecs
  have had : |(Matrix.of rows).det| ≤ ∏ i, ‖vecs i‖ := by
    have h1 := o.abs_volumeForm_apply_le vecs
    have h2 : o.volumeForm = b.toBasis.det := o.volumeForm_robust b rfl
    have h3 : b.toBasis.det vecs = (Matrix.of rows).det := by
      rw [Module.Basis.det_apply]
      have h4 : b.toBasis.toMatrix vecs = (Matrix.of rows).transpose := by
        ext i j
        simp [Module.Basis.toMatrix_apply, hb, hvecs]
      rw [h4, Matrix.det_transpose]
    rw [h2, h3] at h1
    exact h1
  have hnorm0 : ‖vecs 0‖ = 1 := by
    have h1 : ‖vecs 0‖ ^ 2 = 1 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have e : ∀ j, (vecs 0) j ^ 2 = v j ^ 2 / V ^ 2 := by
        intro j
        simp only [hvecs, hrows, Fin.cons_zero, div_pow]
      rw [Finset.sum_congr rfl fun j _ => e j, ← Finset.sum_div, ← hVsq]
      exact div_self (pow_ne_zero 2 hVpos.ne')
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp h1
  have hη0 : 0 ≤ η :=
    le_trans (Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (hJ j).le) (hη ⟨0, by omega⟩)
  have hnorm : ∀ i : Fin m, ‖vecs i.succ‖ ≤ η := by
    intro i
    refine le_trans ?_ (hη i)
    have hs : 0 ≤ ∑ j, |(R i j : ℝ)| / J j :=
      Finset.sum_nonneg fun j _ => div_nonneg (abs_nonneg _) (hJ j).le
    have h1 : ‖vecs i.succ‖ ^ 2 ≤ (∑ j, |(R i j : ℝ)| / J j) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      have e : ∀ j, (vecs i.succ) j ^ 2 = (|(R i j : ℝ)| / J j) ^ 2 := by
        intro j
        simp only [hvecs, hrows, Fin.cons_succ, div_pow, sq_abs]
      rw [Finset.sum_congr rfl fun j _ => e j]
      exact Finset.sum_sq_le_sq_sum_of_nonneg fun j _ => div_nonneg (abs_nonneg _) (hJ j).le
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) hs two_ne_zero).mp h1
  have hprod : ∏ i, ‖vecs i‖ ≤ η ^ m := by
    rw [Fin.prod_univ_succ, hnorm0, one_mul]
    calc ∏ i : Fin m, ‖vecs i.succ‖ ≤ ∏ _i : Fin m, η := by
          gcongr with i
          exact hnorm i
      _ = η ^ m := by rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hlow : V / ∏ j, J j ≤ |(Matrix.of rows).det| := by
    rw [hMdet, abs_div, abs_mul, abs_of_pos hVpos, abs_of_pos hP]
    refine div_le_div_of_nonneg_right ?_ hP.le
    have h1 : (1 : ℝ) ≤ |(κ : ℝ)| := by exact_mod_cast Int.one_le_abs hκ0
    exact le_mul_of_one_le_left hVpos.le h1
  exact le_trans hlow (le_trans had hprod)

end TwoPrimesExactPrice
