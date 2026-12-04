import Mathlib.Algebra.Module.ZLattice.Basic
import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Group.GeometryOfNumbers
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# TwoPrimes: a lattice without short vectors covers

If every non-zero vector of the lattice `T ℤ^m` has maximum norm at least `lam`, then every point of
`ℝ^m` is within `C |det T| / lam^(m-1)` of the lattice, where `C` depends only on `m`
(`covering`).  This is what the article takes from Minkowski's second theorem; here it is proved
from the first theorem: successive minima in the Euclidean norm and the convex body theorem applied
to an ellipsoid.
-/

namespace TwoPrimesFlag

open Finset Real MeasureTheory Module Submodule
open scoped ENNReal RealInnerProductSpace

set_option maxHeartbeats 1000000 in
theorem covering (m : ℕ) (hm : 0 < m) : ∃ C : ℝ, 0 < C ∧
    ∀ T : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ), LinearMap.det T ≠ 0 → ∀ lam : ℝ, 0 < lam →
      (∀ z : Fin m → ℤ, z ≠ 0 → lam ≤ ‖T (fun i => (z i : ℝ))‖) → ∀ x : Fin m → ℝ,
        ∃ z : Fin m → ℤ, ‖x - T (fun i => (z i : ℝ))‖ ≤ C * |LinearMap.det T| / lam ^ (m - 1) := by
  classical
  set Q : (Fin m → ℝ) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin m) := (WithLp.linearEquiv 2 ℝ (Fin m → ℝ)).symm
    with hQ
  have hQa : ∀ (y : Fin m → ℝ) i, Q y i = y i := fun _ _ => rfl
  have hsup : ∀ y : Fin m → ℝ, ‖y‖ ≤ ‖Q y‖ := by
    intro y
    refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
    have h := PiLp.norm_apply_le (Q y) i
    rwa [hQa] at h
  set B : Set (Fin m → ℝ) := Q ⁻¹' Metric.ball 0 1 with hB
  have hQc : Continuous Q := (Q.toLinearMap).continuous_of_finiteDimensional
  have hBopen : IsOpen B := Metric.isOpen_ball.preimage hQc
  have hB0 : (0 : Fin m → ℝ) ∈ B := by
    show Q 0 ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1
    rw [map_zero]; exact Metric.mem_ball_self one_pos
  have hBpos : 0 < volume B := hBopen.measure_pos volume ⟨0, hB0⟩
  have hBfin : volume B < ⊤ := by
    have h : B ⊆ Metric.closedBall 0 1 := by
      intro y hy
      have h1 : ‖Q y‖ < 1 := mem_ball_zero_iff.1 hy
      exact mem_closedBall_zero_iff.2 (le_trans (hsup y) h1.le)
    exact lt_of_le_of_lt (measure_mono h) measure_closedBall_lt_top
  set κ : ℝ := (volume B).toReal with hκ
  have hκ0 : 0 < κ := ENNReal.toReal_pos hBpos.ne' hBfin.ne
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  refine ⟨(m : ℝ) / 2 * (2 ^ m / κ), mul_pos (by positivity) (div_pos (by positivity) hκ0),
    fun T hT lam hlam hshort x => ?_⟩
  set cast : (Fin m → ℤ) → (Fin m → ℝ) := fun z i => (z i : ℝ) with hcast
  set P : (Fin m → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Fin m) := Q.toLinearMap.comp T with hP
  set Nm : (Fin m → ℤ) → ℝ := fun z => ‖P (cast z)‖ with hNm
  set Te : (Fin m → ℝ) ≃ₗ[ℝ] (Fin m → ℝ) := T.equivOfDetNeZero hT with hTe
  have hTe' : ∀ y, Te y = T y := fun _ => rfl
  -- finitely many lattice points in a ball
  have hfin : ∀ b : ℝ, {z : Fin m → ℤ | Nm z ≤ b}.Finite := by
    intro b
    set S : (Fin m → ℝ) →L[ℝ] (Fin m → ℝ) :=
      LinearMap.toContinuousLinearMap Te.symm.toLinearMap with hS
    set K : ℤ := ⌈‖S‖ * max b 0⌉ with hK
    refine Set.Finite.subset (Fintype.piFinset fun _ : Fin m => Finset.Icc (-K) K).finite_toSet
      fun z hz => ?_
    have h1 : ‖cast z‖ ≤ ‖S‖ * max b 0 := by
      have h2 : S (T (cast z)) = cast z := by
        show Te.symm (T (cast z)) = cast z
        rw [← hTe', LinearEquiv.symm_apply_apply]
      have h3 : ‖T (cast z)‖ ≤ max b 0 := le_trans (hsup _) (le_trans hz (le_max_left _ _))
      calc ‖cast z‖ = ‖S (T (cast z))‖ := by rw [h2]
        _ ≤ ‖S‖ * ‖T (cast z)‖ := S.le_opNorm _
        _ ≤ ‖S‖ * max b 0 := mul_le_mul_of_nonneg_left h3 (norm_nonneg _)
    rw [Finset.mem_coe, Fintype.mem_piFinset]
    intro i
    have h4 : |(z i : ℝ)| ≤ (K : ℝ) :=
      le_trans (le_trans (norm_le_pi_norm (cast z) i) h1) (Int.le_ceil _)
    have h5 : |z i| ≤ K := by exact_mod_cast h4
    exact Finset.mem_Icc.2 (abs_le.1 h5)
  -- a shortest lattice point outside a proper subspace
  have hmin : ∀ W : Submodule ℝ (EuclideanSpace ℝ (Fin m)), W ≠ ⊤ →
      ∃ z : Fin m → ℤ, P (cast z) ∉ W ∧ ∀ z', P (cast z') ∉ W → Nm z ≤ Nm z' := by
    intro W hW
    have hex : ∃ z0 : Fin m → ℤ, P (cast z0) ∉ W := by
      by_contra h
      push Not at h
      apply hW
      rw [eq_top_iff]
      intro u _
      set y : Fin m → ℝ := Te.symm (Q.symm u) with hy
      have e : P y = u := by
        show Q (T y) = u
        rw [← hTe', hy, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
      have ey : y = ∑ i, y i • cast (Pi.single i 1) := by
        funext k
        rw [Finset.sum_apply, Finset.sum_eq_single k]
        · simp [hcast]
        · intro i _ hi
          simp [hcast, Pi.single_eq_of_ne' hi]
        · intro h'; exact absurd (Finset.mem_univ k) h'
      rw [← e, ey, map_sum]
      refine Submodule.sum_mem _ fun i _ => ?_
      rw [map_smul]
      exact Submodule.smul_mem _ _ (h _)
    obtain ⟨z0, hz0⟩ := hex
    set F : Set (Fin m → ℤ) := {z | Nm z ≤ Nm z0 ∧ P (cast z) ∉ W} with hF
    have hFfin : F.Finite := (hfin (Nm z0)).subset fun z hz => hz.1
    obtain ⟨z, hzF, hzmin⟩ := Set.exists_min_image F Nm hFfin ⟨z0, le_rfl, hz0⟩
    refine ⟨z, hzF.2, fun z' hz' => ?_⟩
    by_cases h : Nm z' ≤ Nm z0
    · exact hzmin z' ⟨h, hz'⟩
    · exact le_trans hzF.1 (not_le.1 h).le
  have hfr : finrank ℝ (EuclideanSpace ℝ (Fin m)) = m := finrank_euclideanSpace_fin
  -- successive minima
  have hind : ∀ j, j ≤ m → ∃ v : Fin j → (Fin m → ℤ),
      LinearIndependent ℝ (fun i => P (cast (v i))) ∧
        ∀ i : Fin j, ∀ z, P (cast z) ∉ span ℝ ((fun k => P (cast (v k))) '' {k | k < i}) →
          Nm (v i) ≤ Nm z := by
    intro j
    induction j with
    | zero =>
      intro _
      exact ⟨Fin.elim0, linearIndependent_empty_type, fun i => i.elim0⟩
    | succ j ih =>
      intro hj
      obtain ⟨v, hli, hprop⟩ := ih (by omega)
      set W := span ℝ (Set.range fun i => P (cast (v i))) with hW
      have hWtop : W ≠ ⊤ := by
        intro h
        have h1 : finrank ℝ W ≤ j := by
          refine (finrank_range_le_card (R := ℝ) fun i => P (cast (v i))).trans ?_
          rw [Fintype.card_fin]
        rw [h, finrank_top, hfr] at h1
        omega
      obtain ⟨z, hz, hzmin⟩ := hmin W hWtop
      set v' : Fin (j + 1) → (Fin m → ℤ) := Fin.snoc v z with hv'
      have hcomp : (fun i => P (cast (v' i)))
          = Fin.snoc (α := fun _ => EuclideanSpace ℝ (Fin m)) (fun i => P (cast (v i)))
              (P (cast z)) := by
        funext i
        induction i using Fin.lastCases with
        | last => simp [hv']
        | cast i => simp [hv']
      have himg : ∀ i0 : Fin j, (fun k => P (cast (v' k))) '' {k | k < i0.castSucc}
          = (fun k => P (cast (v k))) '' {k | k < i0} := by
        intro i0
        ext u
        constructor
        · rintro ⟨k, hk, rfl⟩
          induction k using Fin.lastCases with
          | last => exact absurd hk (not_lt.2 (Fin.le_last _))
          | cast k =>
            exact ⟨k, Fin.castSucc_lt_castSucc_iff.1 hk, by simp [hv']⟩
        · rintro ⟨k, hk, rfl⟩
          exact ⟨k.castSucc, Fin.castSucc_lt_castSucc_iff.2 hk, by simp [hv']⟩
      have himgl : (fun k => P (cast (v' k))) '' {k | k < Fin.last j}
          = Set.range fun i => P (cast (v i)) := by
        ext u
        constructor
        · rintro ⟨k, hk, rfl⟩
          induction k using Fin.lastCases with
          | last => exact absurd (show Fin.last j < Fin.last j from hk) (lt_irrefl _)
          | cast k => exact ⟨k, by simp [hv']⟩
        · rintro ⟨k, rfl⟩
          exact ⟨k.castSucc, Fin.castSucc_lt_last k, by simp [hv']⟩
      refine ⟨v', ?_, fun i => ?_⟩
      · rw [hcomp]
        exact linearIndependent_finSnoc.2 ⟨hli, hz⟩
      · induction i using Fin.lastCases with
        | last =>
          intro z' hz'
          rw [himgl] at hz'
          have e : v' (Fin.last j) = z := by simp [hv']
          rw [e]
          exact hzmin z' hz'
        | cast i =>
          intro z' hz'
          rw [himg i] at hz'
          have e : v' i.castSucc = v i := by simp [hv']
          rw [e]
          exact hprop i z' hz'
  obtain ⟨v, hli, hprop⟩ := hind m le_rfl
  set f : Fin m → EuclideanSpace ℝ (Fin m) := fun i => P (cast (v i)) with hf
  set lm : Fin m → ℝ := fun i => ‖f i‖ with hlm
  have hfne : ∀ i, f i ≠ 0 := fun i => hli.ne_zero i
  have hlmlam : ∀ i, lam ≤ lm i := by
    intro i
    have hv0 : v i ≠ 0 := by
      intro h
      apply hfne i
      have e : cast (v i) = 0 := by
        funext k; simp [hcast, h]
      show P (cast (v i)) = 0
      rw [e, map_zero]
    exact le_trans (hshort (v i) hv0) (hsup _)
  have hlm0 : ∀ i, 0 < lm i := fun i => lt_of_lt_of_le hlam (hlmlam i)
  have hmono : ∀ i j : Fin m, i ≤ j → lm i ≤ lm j := by
    intro i j hij
    refine hprop i (v j) fun h => ?_
    refine hli.notMem_span_image (x := j) (s := {k | k < i}) ?_ h
    exact fun h' => absurd (lt_of_lt_of_le h' hij) (lt_irrefl _)
  have hcard : finrank ℝ (EuclideanSpace ℝ (Fin m)) = Fintype.card (Fin m) := by
    rw [hfr, Fintype.card_fin]
  set bb := InnerProductSpace.gramSchmidtOrthonormalBasis hcard f with hbb
  have htop : span ℝ (Set.range f) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank' (by rw [hcard])
  -- every non-zero lattice point is outside the ellipsoid
  have hell : ∀ z : Fin m → ℤ, z ≠ 0 → 1 ≤ ∑ i, (⟪bb i, P (cast z)⟫ / lm i) ^ 2 := by
    intro z hz
    set u := P (cast z) with hu
    have hu0 : u ≠ 0 := by
      intro h
      have h1 := hshort z hz
      have h2 : ‖T (cast z)‖ ≤ ‖u‖ := hsup _
      rw [h, norm_zero] at h2
      have h3 : lam ≤ 0 := le_trans h1 h2
      exact absurd hlam (not_lt.2 h3)
    set S : Finset (Fin m) := univ.filter fun j => u ∈ span ℝ (f '' {k | k ≤ j}) with hS
    have hSne : S.Nonempty := by
      refine ⟨⟨m - 1, by omega⟩, mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      have e : {k : Fin m | k ≤ ⟨m - 1, by omega⟩} = Set.univ := by
        refine Set.eq_univ_of_forall fun k => ?_
        show k.val ≤ m - 1
        have := k.isLt; omega
      rw [e, Set.image_univ, htop]; exact Submodule.mem_top
    set j := S.min' hSne with hj
    have hjmem : u ∈ span ℝ (f '' {k | k ≤ j}) := (mem_filter.1 (S.min'_mem hSne)).2
    have hjlow : u ∉ span ℝ (f '' {k | k < j}) := by
      intro h
      rcases Nat.eq_zero_or_pos j.val with h0 | h0
      · have e : {k : Fin m | k < j} = ∅ := by
          refine Set.eq_empty_of_forall_notMem fun k hk => ?_
          have : k.val < j.val := hk
          omega
        rw [e, Set.image_empty, span_empty, Submodule.mem_bot] at h
        exact hu0 h
      · set j' : Fin m := ⟨j.val - 1, by have := j.isLt; omega⟩ with hj'
        have e : {k : Fin m | k < j} = {k : Fin m | k ≤ j'} := by
          ext k
          show k.val < j.val ↔ k.val ≤ j.val - 1
          omega
        rw [e] at h
        have h1 : j ≤ j' := S.min'_le j' (mem_filter.2 ⟨mem_univ _, h⟩)
        have h2 : j.val ≤ j.val - 1 := h1
        omega
    have hlj : lm j ≤ ‖u‖ := hprop j z hjlow
    have hzero : ∀ i, j < i → ⟪bb i, u⟫ = 0 := by
      intro i hi
      have h1 : span ℝ (f '' {k | k ≤ j}) ≤ LinearMap.ker (innerₛₗ ℝ (bb i)) := by
        rw [span_le]
        rintro _ ⟨k, hk, rfl⟩
        show ⟪bb i, f k⟫ = 0
        exact InnerProductSpace.gramSchmidtOrthonormalBasis_inv_triangular hcard f
          (lt_of_le_of_lt hk hi)
      exact h1 hjmem
    have hpars : ‖u‖ ^ 2 = ∑ i, ⟪bb i, u⟫ ^ 2 := by
      rw [← bb.sum_sq_norm_inner_right u]
      exact sum_congr rfl fun i _ => by rw [Real.norm_eq_abs, sq_abs]
    have hterm : ∀ i, ⟪bb i, u⟫ ^ 2 / (lm j) ^ 2 ≤ (⟪bb i, u⟫ / lm i) ^ 2 := by
      intro i
      by_cases hi : j < i
      · rw [hzero i hi]; simp
      · have h1 := hmono i j (not_lt.1 hi)
        rw [div_pow]
        exact div_le_div_of_nonneg_left (sq_nonneg _) (pow_pos (hlm0 i) 2)
          (pow_le_pow_left₀ (hlm0 i).le h1 2)
    calc (1 : ℝ) ≤ ‖u‖ ^ 2 / (lm j) ^ 2 := by
          rw [le_div_iff₀ (pow_pos (hlm0 j) 2), one_mul]
          exact pow_le_pow_left₀ (hlm0 j).le hlj 2
      _ = ∑ i, ⟪bb i, u⟫ ^ 2 / (lm j) ^ 2 := by rw [hpars, sum_div]
      _ ≤ ∑ i, (⟪bb i, u⟫ / lm i) ^ 2 := sum_le_sum fun i _ => hterm i
  -- the convex body theorem
  set O : Matrix (Fin m) (Fin m) ℝ :=
    bb.toBasis.toMatrix (EuclideanSpace.basisFun (Fin m) ℝ) with hO
  set G : (Fin m → ℝ) →ₗ[ℝ] (Fin m → ℝ) :=
    (Matrix.toLin' (Matrix.diagonal fun i => (lm i)⁻¹)).comp ((Matrix.toLin' O).comp T) with hG
  have hGa : ∀ y i, G y i = ⟪bb i, P y⟫ / lm i := by
    intro y i
    have h1 : (Matrix.toLin' O (T y)) i = ⟪bb i, P y⟫ := by
      have h2 : P y = ∑ k, (T y) k • EuclideanSpace.basisFun (Fin m) ℝ k := by
        show Q (T y) = _
        have h3 := (EuclideanSpace.basisFun (Fin m) ℝ).sum_repr (Q (T y))
        rw [← h3]
        exact sum_congr rfl fun k _ => by rw [EuclideanSpace.basisFun_repr, hQa]
      rw [h2, inner_sum, Matrix.toLin'_apply, Matrix.mulVec, dotProduct]
      refine sum_congr rfl fun k _ => ?_
      rw [real_inner_smul_right, hO, Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
        OrthonormalBasis.repr_apply_apply, mul_comm]
    show (Matrix.toLin' (Matrix.diagonal fun i => (lm i)⁻¹)) (Matrix.toLin' O (T y)) i = _
    rw [Matrix.toLin'_apply, Matrix.mulVec_diagonal, h1, inv_mul_eq_div]
  have hOdet : |O.det| = 1 := by
    have h1 : O ∈ Matrix.orthogonalGroup (Fin m) ℝ :=
      bb.toMatrix_orthonormalBasis_mem_orthogonal (EuclideanSpace.basisFun (Fin m) ℝ)
    have h2 := (Matrix.mem_orthogonalGroup_iff (Fin m) ℝ).1 h1
    have h3 := congrArg Matrix.det h2
    rw [Matrix.det_mul, Matrix.det_one] at h3
    have h3' : O.det * O.det = 1 := by
      simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial,
        Matrix.det_transpose] using h3
    have h4 : |O.det| * |O.det| = 1 := by rw [← abs_mul, h3', abs_one]
    nlinarith [abs_nonneg O.det]
  have hGdet : |LinearMap.det G| = (∏ i, lm i)⁻¹ * |LinearMap.det T| := by
    rw [hG, LinearMap.det_comp, LinearMap.det_comp, LinearMap.det_toLin', LinearMap.det_toLin',
      Matrix.det_diagonal, abs_mul, abs_mul, hOdet, one_mul, prod_inv_distrib, abs_inv,
      abs_of_pos (prod_pos fun i _ => hlm0 i)]
  have hprod0 : 0 < ∏ i, lm i := prod_pos fun i _ => hlm0 i
  have hTdet : 0 < |LinearMap.det T| := abs_pos.2 hT
  have hGne : LinearMap.det G ≠ 0 := by
    have h : 0 < |LinearMap.det G| := by
      rw [hGdet]; exact mul_pos (inv_pos.2 hprod0) hTdet
    exact abs_pos.1 h
  set S : Set (Fin m → ℝ) := G ⁻¹' B with hSdef
  have hSsymm : ∀ y ∈ S, -y ∈ S := by
    intro y hy
    have h1 : ‖Q (G y)‖ < 1 := mem_ball_zero_iff.1 hy
    show Q (G (-y)) ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin m)) 1
    rw [map_neg, map_neg]
    exact mem_ball_zero_iff.2 (by rwa [norm_neg])
  have hSconv : Convex ℝ S :=
    ((convex_ball (0 : EuclideanSpace ℝ (Fin m)) 1).linear_preimage Q.toLinearMap).linear_preimage G
  have hSvol : volume S ≤ 2 ^ m := by
    set b0 := Pi.basisFun ℝ (Fin m) with hb0
    set Lt : AddSubgroup (Fin m → ℝ) := (span ℤ (Set.range b0)).toAddSubgroup with hLt
    have : Countable Lt := inferInstanceAs (Countable (span ℤ (Set.range b0)))
    have hfund : IsAddFundamentalDomain Lt (ZSpan.fundamentalDomain b0) volume :=
      ZSpan.isAddFundamentalDomain' b0 volume
    have hF1 : volume (ZSpan.fundamentalDomain b0) = 1 := by
      rw [hb0, ZSpan.fundamentalDomain_pi_basisFun, volume_pi, Measure.pi_pi]
      simp
    by_contra h
    have h1 : volume (ZSpan.fundamentalDomain b0) * 2 ^ finrank ℝ (Fin m → ℝ) < volume S := by
      rw [hF1, one_mul, finrank_fin_fun]
      exact not_le.1 h
    obtain ⟨y, hy0, hyS⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure hfund
      hSsymm hSconv h1
    have hyint : ∀ i, ∃ z : ℤ, (y : Fin m → ℝ) i = (z : ℝ) := by
      intro i
      have h2 : (y : Fin m → ℝ) ∈ span ℤ (Set.range b0) := y.2
      have h3 := (b0.mem_span_iff_repr_mem ℤ _).1 h2 i
      obtain ⟨z, hz⟩ := h3
      refine ⟨z, ?_⟩
      have h4 : b0.repr (y : Fin m → ℝ) i = (y : Fin m → ℝ) i := by rw [hb0, Pi.basisFun_repr]
      rw [← h4, ← hz]; rfl
    choose z hz using hyint
    have hzy : cast z = (y : Fin m → ℝ) := funext fun i => (hz i).symm
    have hz0 : z ≠ 0 := by
      intro h2
      apply hy0
      refine Subtype.ext (funext fun i => ?_)
      rw [hz i, h2]
      simp
    have h5 := hell z hz0
    have h6 : ‖Q (G (y : Fin m → ℝ))‖ < 1 := mem_ball_zero_iff.1 hyS
    have h7 : ‖Q (G (y : Fin m → ℝ))‖ ^ 2 = ∑ i, (⟪bb i, P (cast z)⟫ / lm i) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine sum_congr rfl fun i _ => ?_
      rw [hQa, hGa, ← hzy, Real.norm_eq_abs, sq_abs]
    have h8 : ‖Q (G (y : Fin m → ℝ))‖ ^ 2 < 1 := by
      have := norm_nonneg (Q (G (y : Fin m → ℝ)))
      nlinarith
    linarith
  have hprodle : ∏ i, lm i ≤ 2 ^ m * |LinearMap.det T| / κ := by
    rw [hSdef, Measure.addHaar_preimage_linearMap volume hGne, abs_inv, hGdet] at hSvol
    have h1 : ((∏ i, lm i)⁻¹ * |LinearMap.det T|)⁻¹ * κ ≤ 2 ^ m := by
      have h2 := ENNReal.toReal_mono (by simp) hSvol
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.2
        (mul_nonneg (inv_nonneg.2 hprod0.le) hTdet.le))] at h2
      simpa [hκ] using h2
    rw [mul_inv, inv_inv] at h1
    rw [le_div_iff₀ hκ0]
    have h3 : (∏ i, lm i) * |LinearMap.det T|⁻¹ * κ * |LinearMap.det T|
        ≤ 2 ^ m * |LinearMap.det T| := mul_le_mul_of_nonneg_right h1 hTdet.le
    have e : (∏ i, lm i) * |LinearMap.det T|⁻¹ * κ * |LinearMap.det T| = (∏ i, lm i) * κ := by
      have := hTdet.ne'
      field_simp
    linarith
  -- the largest minimum
  set last : Fin m := ⟨m - 1, by omega⟩ with hlast
  have hlastmax : ∀ i, lm i ≤ lm last := fun i =>
    hmono i last (by show i.val ≤ m - 1; have := i.isLt; omega)
  have hlastle : lm last ≤ 2 ^ m * |LinearMap.det T| / (κ * lam ^ (m - 1)) := by
    have h1 : lm last * lam ^ (m - 1) ≤ ∏ i, lm i := by
      rw [← mul_prod_erase univ lm (mem_univ last)]
      refine mul_le_mul_of_nonneg_left ?_ (hlm0 last).le
      have h2 : (univ.erase last).card = m - 1 := by
        rw [card_erase_of_mem (mem_univ _), card_univ, Fintype.card_fin]
      rw [← h2, ← prod_const]
      exact Finset.prod_le_prod₀ (fun _ _ => hlam.le) fun i _ => hlmlam i
    have h3 := le_trans h1 hprodle
    rw [le_div_iff₀ (mul_pos hκ0 (pow_pos hlam _))]
    rw [le_div_iff₀ hκ0] at h3
    have e : lm last * (κ * lam ^ (m - 1)) = lm last * lam ^ (m - 1) * κ := by ring
    linarith
  -- rounding
  have : Nonempty (Fin m) := ⟨last⟩
  set bf : Basis (Fin m) ℝ (EuclideanSpace ℝ (Fin m)) :=
    basisOfLinearIndependentOfCardEqFinrank hli (by rw [hcard]) with hbf
  have hbfa : ∀ i, bf i = f i := fun i => by
    rw [hbf, coe_basisOfLinearIndependentOfCardEqFinrank]
  set t : Fin m → ℝ := fun i => bf.repr (Q x) i with ht
  set z : Fin m → ℤ := ∑ i, round (t i) • v i with hz
  have hPz : P (cast z) = ∑ i, (round (t i) : ℝ) • f i := by
    have e : cast z = ∑ i, (round (t i) : ℝ) • cast (v i) := by
      funext k
      simp only [hcast, hz, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      rfl
    rw [e, map_sum]
    exact sum_congr rfl fun i _ => by rw [map_smul]
  have hQx : Q x = ∑ i, t i • f i := by
    have h1 := bf.sum_repr (Q x)
    simp only [hbfa] at h1
    exact h1.symm
  refine ⟨z, ?_⟩
  have h1 : ‖x - T (cast z)‖ ≤ ‖Q x - P (cast z)‖ := by
    have h2 := hsup (x - T (cast z))
    rwa [map_sub] at h2
  have h3 : ‖Q x - P (cast z)‖ ≤ (m : ℝ) / 2 * lm last := by
    rw [hQx, hPz, ← sum_sub_distrib]
    refine (norm_sum_le _ _).trans ?_
    have h4 : ∀ i ∈ (univ : Finset (Fin m)),
        ‖t i • f i - (round (t i) : ℝ) • f i‖ ≤ 1 / 2 * lm last := by
      intro i _
      rw [← sub_smul, norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (abs_sub_round _) (hlastmax i) (hlm0 i).le (by norm_num)
    refine (sum_le_sum h4).trans (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  refine h1.trans (h3.trans ?_)
  have h5 := mul_le_mul_of_nonneg_left hlastle (by positivity : (0 : ℝ) ≤ (m : ℝ) / 2)
  refine h5.trans (le_of_eq ?_)
  have := hκ0.ne'
  have := (pow_pos hlam (m - 1)).ne'
  field_simp

end TwoPrimesFlag
