import LeanCheck.TwoPrimesManyChanges
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue

/-!
# TwoPrimes: small solutions of integer linear equations

* `exists_rows` — independent columns have a nonsingular square part.
* `kernel_small` — the solutions of integer equations with entries at most `B` in `N` unknowns have
  a basis with integer entries at most `N! B ^ N`, dual to `d` of the coordinates.
* `solve_small` — the solution of a system with independent integer columns is a quotient of two
  determinants, with the corresponding bounds.
-/

namespace TwoPrimesFlag

open Finset Matrix

lemma exists_rows {m r : ℕ} (C : Matrix (Fin m) (Fin r) ℚ)
    (h : LinearIndependent ℚ fun t : Fin r => fun i => C i t) :
    ∃ I : Fin r → Fin m, (C.submatrix I id).det ≠ 0 := by
  classical
  set R : Fin m → Fin r → ℚ := fun i t => C i t with hR
  have htop : Submodule.span ℚ (Set.range R) = ⊤ := by
    by_contra hne
    obtain ⟨f, hf0, hfk⟩ := Submodule.exists_le_ker_of_lt_top _ (lt_top_iff_ne_top.2 hne)
    set y : Fin r → ℚ := fun t => f (Pi.single t 1) with hy
    have hfx : ∀ x : Fin r → ℚ, f x = ∑ t, x t * y t := by
      intro x
      have e : x = ∑ t, x t • (Pi.single t (1 : ℚ) : Fin r → ℚ) := by
        refine funext fun u => ?_
        rw [Finset.sum_apply]
        simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
        rw [sum_ite_eq univ u]
        simp
      conv_lhs => rw [e]
      rw [map_sum]
      exact sum_congr rfl fun t _ => by rw [map_smul, smul_eq_mul]
    have hy0 : ∑ t, y t • (fun i => C i t) = 0 := by
      refine funext fun i => ?_
      have h1 : f (R i) = 0 := hfk (Submodule.subset_span (Set.mem_range_self i))
      rw [hfx] at h1
      rw [Finset.sum_apply, Pi.zero_apply, ← h1]
      exact sum_congr rfl fun t _ => by simp only [Pi.smul_apply, smul_eq_mul, hR]; ring
    have h2 := Fintype.linearIndependent_iff.1 h y hy0
    refine hf0 (LinearMap.ext fun x => ?_)
    rw [hfx, LinearMap.zero_apply]
    exact sum_eq_zero fun t _ => by rw [h2 t, mul_zero]
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℚ R
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  have hcard : Fintype.card κ = r := by
    have h1 := finrank_span_eq_card hli
    rw [hsp, htop, finrank_top, Module.finrank_fin_fun] at h1
    exact h1.symm
  let e : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨fun t => a (e t), ?_⟩
  have hrows : LinearIndependent ℚ (C.submatrix (fun t => a (e t)) id).row :=
    hli.comp e e.injective
  have hu := Matrix.linearIndependent_rows_iff_isUnit.1 hrows
  exact ((Matrix.isUnit_iff_isUnit_det _).1 hu).ne_zero

/-- A determinant of order at most `N` with entries at most `B`. -/
lemma det_small {r N B : ℕ} (M : Matrix (Fin r) (Fin r) ℤ) (hrN : r ≤ N) (hB : 1 ≤ B)
    (hM : ∀ i j, |M i j| ≤ (B : ℤ)) : |M.det| ≤ ((N.factorial * B ^ N : ℕ) : ℤ) := by
  have h := Matrix.det_le (abv := AbsoluteValue.abs) (A := M) (x := (B : ℤ)) hM
  rw [Fintype.card_fin, nsmul_eq_mul] at h
  refine le_trans h ?_
  rw [← Nat.cast_pow, ← Nat.cast_mul, Nat.cast_le]
  exact Nat.mul_le_mul (Nat.factorial_le hrN) (Nat.pow_le_pow_right hB hrN)

theorem kernel_small {m N : ℕ} (A : Matrix (Fin m) (Fin N) ℤ) (B : ℕ) (hB : 1 ≤ B)
    (hA : ∀ i j, |A i j| ≤ (B : ℤ)) :
    ∃ (d : ℕ) (free : Fin d → Fin N) (δ : ℤ) (b : Fin d → Fin N → ℤ),
      Function.Injective free ∧ δ ≠ 0 ∧ |δ| ≤ ((N.factorial * B ^ N : ℕ) : ℤ) ∧
      (∀ f j, |b f j| ≤ ((N.factorial * B ^ N : ℕ) : ℤ)) ∧
      (∀ f i, ∑ j, (A i j : ℚ) * (b f j : ℚ) = 0) ∧
      (∀ f f', b f (free f') = if f = f' then δ else 0) ∧
      (∀ w : Fin N → ℚ, (∀ i, ∑ j, (A i j : ℚ) * w j = 0) →
        ∀ j, w j = ∑ f, w (free f) / (δ : ℚ) * (b f j : ℚ)) := by
  classical
  set col : Fin N → Fin m → ℚ := fun j i => (A i j : ℚ) with hcol
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' ℚ col
  have : Finite κ := Finite.of_injective a ha
  have : Fintype κ := Fintype.ofFinite κ
  set r := Fintype.card κ with hr
  let e : Fin r ≃ κ := (Fintype.equivFin κ).symm
  set p : Fin r → Fin N := fun t => a (e t) with hp
  have hpinj : Function.Injective p := ha.comp e.injective
  have hpli : LinearIndependent ℚ fun t : Fin r => col (p t) := hli.comp e e.injective
  have hrN : r ≤ N := by
    have := Fintype.card_le_of_injective p hpinj
    simpa only [Fintype.card_fin] using this
  obtain ⟨I, hI⟩ := exists_rows (Matrix.of fun i t => col (p t) i) hpli
  set M0 : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun a t => A (I a) (p t) with hM0
  have hM0Q : M0.map (Int.castRingHom ℚ)
      = (Matrix.of fun i t => col (p t) i).submatrix I id := by
    ext x t
    rfl
  have hdetQ : (M0.map (Int.castRingHom ℚ)).det = (M0.det : ℚ) := by
    have := (Int.castRingHom ℚ).map_det M0
    rw [RingHom.mapMatrix_apply] at this
    exact this.symm
  have hδ0 : M0.det ≠ 0 := by
    intro h0
    apply hI
    rw [← hM0Q, hdetQ, h0, Int.cast_zero]
  -- the free coordinates
  set Fr : Finset (Fin N) := univ \ univ.image p with hFr
  set d := Fr.card with hd
  set free : Fin d → Fin N := fun f => (Fr.equivFin.symm f).1 with hfree
  have hfreeinj : Function.Injective free := fun x y hxy =>
    Fr.equivFin.symm.injective (Subtype.ext hxy)
  have hfp : ∀ f t, free f ≠ p t := by
    intro f t h
    have h1 : free f ∈ Fr := (Fr.equivFin.symm f).2
    rw [hFr, mem_sdiff] at h1
    exact h1.2 (mem_image.2 ⟨t, mem_univ _, h.symm⟩)
  set rhs : Fin d → Fin r → ℤ := fun f a => A (I a) (free f) with hrhs
  set q : Fin d → Fin r → ℤ := fun f => M0.cramer (rhs f) with hq
  set b : Fin d → Fin N → ℤ := fun f j =>
    (if j = free f then M0.det else 0) - ∑ t, (if j = p t then q f t else 0) with hb
  have hMq : ∀ f, M0 *ᵥ q f = M0.det • rhs f := fun f => by
    simp only [hq]
    exact Matrix.mulVec_cramer M0 (rhs f)
  have hqb : ∀ f t, |q f t| ≤ ((N.factorial * B ^ N : ℕ) : ℤ) := by
    intro f t
    simp only [hq, Matrix.cramer_apply]
    refine det_small _ hrN hB fun x y => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hA _ _
    · exact hA _ _
  have hδb : |M0.det| ≤ ((N.factorial * B ^ N : ℕ) : ℤ) :=
    det_small _ hrN hB fun x y => hA _ _
  have hbfree : ∀ f f', b f (free f') = if f = f' then M0.det else 0 := by
    intro f f'
    have h1 : ∑ t, (if free f' = p t then q f t else 0) = 0 :=
      sum_eq_zero fun t _ => if_neg (hfp f' t)
    simp only [hb, h1, sub_zero]
    by_cases hff : f = f'
    · subst hff; simp
    · rw [if_neg (fun h => hff (hfreeinj h).symm), if_neg hff]
  have hbp : ∀ f t, b f (p t) = -q f t := by
    intro f t
    have h1 : ∑ u, (if p t = p u then q f u else 0) = q f t := by
      rw [sum_eq_single t]
      · rw [if_pos rfl]
      · intro u _ hu
        exact if_neg fun h => hu (hpinj h).symm
      · intro h; exact absurd (mem_univ t) h
    have h2 : p t ≠ free f := fun h : p t = free f => hfp f t h.symm
    simp only [hb, h1, if_neg h2, zero_sub]
  have hbbound : ∀ f j, |b f j| ≤ ((N.factorial * B ^ N : ℕ) : ℤ) := by
    intro f j
    by_cases h1 : ∃ t, j = p t
    · obtain ⟨t, rfl⟩ := h1
      rw [hbp, abs_neg]
      exact hqb f t
    · have h2 : ∑ t, (if j = p t then q f t else 0) = 0 :=
        sum_eq_zero fun t _ => if_neg fun h => h1 ⟨t, h⟩
      simp only [hb, h2, sub_zero]
      split_ifs
      · exact hδb
      · rw [abs_zero]; exact Int.natCast_nonneg _
  -- the sum of a row of `A` against a basis vector
  have hrow : ∀ f i, ∑ j, (A i j : ℚ) * (b f j : ℚ)
      = (M0.det : ℚ) * col (free f) i - ∑ t, (q f t : ℚ) * col (p t) i := by
    intro f i
    have h1 : ∀ j, (A i j : ℚ) * (b f j : ℚ)
        = (if j = free f then (M0.det : ℚ) * (A i j : ℚ) else 0)
          - ∑ t, (if j = p t then (q f t : ℚ) * (A i j : ℚ) else 0) := by
      intro j
      simp only [hb]
      rw [Int.cast_sub, Int.cast_sum, mul_sub, mul_sum]
      congr 1
      · split_ifs
        · rw [mul_comm]
        · rw [Int.cast_zero, mul_zero]
      · refine sum_congr rfl fun t _ => ?_
        split_ifs
        · rw [mul_comm]
        · rw [Int.cast_zero, mul_zero]
    rw [sum_congr rfl fun j _ => h1 j, sum_sub_distrib, sum_comm]
    congr 1
    · rw [sum_ite_eq' univ (free f), if_pos (mem_univ _)]
    · refine sum_congr rfl fun t _ => ?_
      rw [sum_ite_eq' univ (p t), if_pos (mem_univ _)]
  have hker : ∀ f i, ∑ j, (A i j : ℚ) * (b f j : ℚ) = 0 := by
    intro f
    have h1 : col (free f) ∈ Submodule.span ℚ (Set.range fun t : Fin r => col (p t)) := by
      have h2 : Set.range (fun t : Fin r => col (p t)) = Set.range (col ∘ a) := by
        refine Set.Subset.antisymm (Set.range_subset_iff.2 fun t => ⟨e t, rfl⟩)
          (Set.range_subset_iff.2 fun u => ⟨e.symm u, ?_⟩)
        simp only [hp, Function.comp, Equiv.apply_symm_apply]
      rw [h2, hsp]
      exact Submodule.subset_span (Set.mem_range_self _)
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 h1
    have hcr : ∀ i, ∑ t, c t * col (p t) i = col (free f) i := by
      intro i
      have := congrFun hc i
      rwa [Finset.sum_apply] at this
    set z : Fin r → ℚ := fun t => (M0.det : ℚ) * c t - (q f t : ℚ) with hz
    have hz0 : (M0.map (Int.castRingHom ℚ)) *ᵥ z = 0 := by
      refine funext fun x => ?_
      have h3 := congrFun (hMq f) x
      have h4 : ∑ t, (A (I x) (p t) : ℚ) * (q f t : ℚ) = (M0.det : ℚ) * (A (I x) (free f) : ℚ) := by
        have := congrArg (Int.cast : ℤ → ℚ) h3
        simpa only [Matrix.mulVec, dotProduct, hM0, Matrix.of_apply, Int.cast_sum, Int.cast_mul,
          Pi.smul_apply, smul_eq_mul, hrhs] using this
      have h5 := hcr (I x)
      simp only [hcol] at h5
      have h6 : ∑ t, (A (I x) (p t) : ℚ) * z t
          = (M0.det : ℚ) * (∑ t, c t * (A (I x) (p t) : ℚ))
            - ∑ t, (A (I x) (p t) : ℚ) * (q f t : ℚ) := by
        rw [mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun t _ => by simp only [hz]; ring
      change ∑ t, (A (I x) (p t) : ℚ) * z t = 0
      rw [h6, h5, h4, sub_self]
    have hdet : (M0.map (Int.castRingHom ℚ)).det ≠ 0 := by
      rw [hdetQ]; exact_mod_cast hδ0
    have hz1 := Matrix.eq_zero_of_mulVec_eq_zero hdet hz0
    intro i
    rw [hrow]
    have h7 : ∑ t, (q f t : ℚ) * col (p t) i = (M0.det : ℚ) * ∑ t, c t * col (p t) i := by
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      have h8 : (q f t : ℚ) = (M0.det : ℚ) * c t := by
        have := congrFun hz1 t
        simp only [hz, Pi.zero_apply] at this
        linarith
      rw [h8, mul_assoc]
    rw [h7, hcr, sub_self]
  refine ⟨d, free, M0.det, b, hfreeinj, hδ0, hδb, hbbound, hker, hbfree, ?_⟩
  intro w hw
  set w' : Fin N → ℚ := fun j => w j - ∑ f, w (free f) / (M0.det : ℚ) * (b f j : ℚ) with hw'
  have hδQ : (M0.det : ℚ) ≠ 0 := by exact_mod_cast hδ0
  have hw'free : ∀ f', w' (free f') = 0 := by
    intro f'
    have h1 : ∑ f, w (free f) / (M0.det : ℚ) * (b f (free f') : ℚ) = w (free f') := by
      rw [sum_eq_single f']
      · rw [hbfree, if_pos rfl, div_mul_cancel₀ _ hδQ]
      · intro f _ hf
        rw [hbfree, if_neg hf, Int.cast_zero, mul_zero]
      · intro h; exact absurd (mem_univ f') h
    simp only [hw', h1, sub_self]
  have hw'ker : ∀ i, ∑ j, (A i j : ℚ) * w' j = 0 := by
    intro i
    have h1 : ∑ j, (A i j : ℚ) * w' j = ∑ j, (A i j : ℚ) * w j
        - ∑ f, w (free f) / (M0.det : ℚ) * ∑ j, (A i j : ℚ) * (b f j : ℚ) := by
      have h2 : ∑ f, w (free f) / (M0.det : ℚ) * ∑ j, (A i j : ℚ) * (b f j : ℚ)
          = ∑ j, (A i j : ℚ) * ∑ f, w (free f) / (M0.det : ℚ) * (b f j : ℚ) := by
        simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun j _ => sum_congr rfl fun f _ => by ring
      rw [h2, ← sum_sub_distrib]
      exact sum_congr rfl fun j _ => by simp only [hw']; ring
    rw [h1, hw i, zero_sub, neg_eq_zero]
    exact sum_eq_zero fun f _ => by rw [hker f i, mul_zero]
  have hsupp : ∀ i, ∑ t, w' (p t) * col (p t) i = 0 := by
    intro i
    rw [← hw'ker i]
    have h1 : ∑ t, w' (p t) * col (p t) i = ∑ j ∈ univ.image p, (A i j : ℚ) * w' j := by
      rw [sum_image fun x _ y _ h => hpinj h]
      exact sum_congr rfl fun t _ => by simp only [hcol]; ring
    rw [h1]
    refine sum_subset (subset_univ _) fun j _ hj => ?_
    have h2 : j ∈ Fr := mem_sdiff.2 ⟨mem_univ _, hj⟩
    have h3 : free (Fr.equivFin ⟨j, h2⟩) = j := by
      simp only [hfree, Equiv.symm_apply_apply]
    rw [← h3, hw'free, mul_zero]
  have hzero : ∀ t, w' (p t) = 0 := by
    refine Fintype.linearIndependent_iff.1 hpli (fun t => w' (p t)) (funext fun i => ?_)
    rw [Finset.sum_apply]
    exact hsupp i
  intro j
  have h1 : w' j = 0 := by
    by_cases h2 : j ∈ univ.image p
    · obtain ⟨t, _, rfl⟩ := mem_image.1 h2
      exact hzero t
    · have h3 : j ∈ Fr := mem_sdiff.2 ⟨mem_univ _, h2⟩
      have h4 : free (Fr.equivFin ⟨j, h3⟩) = j := by
        simp only [hfree, Equiv.symm_apply_apply]
      rw [← h4]
      exact hw'free _
  simp only [hw'] at h1
  linarith

/-- The solution of a system with independent integer columns. -/
theorem solve_small {m r N B : ℕ} (G : Matrix (Fin m) (Fin r) ℤ) (v : Fin m → ℤ)
    (hrN : r ≤ N) (hB : 1 ≤ B) (hG : ∀ i j, |G i j| ≤ (B : ℤ)) (hv : ∀ i, |v i| ≤ (B : ℤ))
    (hind : LinearIndependent ℚ fun t : Fin r => fun i => (G i t : ℚ))
    (a : Fin r → ℚ) (ha : ∀ i, ∑ t, a t * (G i t : ℚ) = (v i : ℚ)) :
    ∀ t, ∃ num den : ℤ, den ≠ 0 ∧ |den| ≤ ((N.factorial * B ^ N : ℕ) : ℤ) ∧
      |num| ≤ ((N.factorial * B ^ N : ℕ) : ℤ) ∧ a t = (num : ℚ) / (den : ℚ) := by
  classical
  obtain ⟨I, hI⟩ := exists_rows (Matrix.of fun i t => (G i t : ℚ)) hind
  set M0 : Matrix (Fin r) (Fin r) ℤ := G.submatrix I id with hM0
  have hM0Q : M0.map (Int.castRingHom ℚ)
      = (Matrix.of fun i t => (G i t : ℚ)).submatrix I id := by
    ext x t
    rfl
  have hdetQ : (M0.map (Int.castRingHom ℚ)).det = (M0.det : ℚ) := by
    have := (Int.castRingHom ℚ).map_det M0
    rw [RingHom.mapMatrix_apply] at this
    exact this.symm
  have hδ0 : M0.det ≠ 0 := by
    intro h0
    apply hI
    rw [← hM0Q, hdetQ, h0, Int.cast_zero]
  set rhs : Fin r → ℤ := fun x => v (I x) with hrhs
  set q := M0.cramer rhs with hq
  have hMq : M0 *ᵥ q = M0.det • rhs := Matrix.mulVec_cramer M0 rhs
  set z : Fin r → ℚ := fun t => (M0.det : ℚ) * a t - (q t : ℚ) with hz
  have hz0 : (M0.map (Int.castRingHom ℚ)) *ᵥ z = 0 := by
    refine funext fun x => ?_
    have h4 : ∑ t, (G (I x) t : ℚ) * (q t : ℚ) = (M0.det : ℚ) * (v (I x) : ℚ) := by
      have := congrArg (Int.cast : ℤ → ℚ) (congrFun hMq x)
      simpa only [Matrix.mulVec, dotProduct, hM0, Matrix.submatrix_apply, id_eq, Int.cast_sum,
        Int.cast_mul, Pi.smul_apply, smul_eq_mul, hrhs] using this
    have h6 : ∑ t, (G (I x) t : ℚ) * z t
        = (M0.det : ℚ) * (∑ t, a t * (G (I x) t : ℚ)) - ∑ t, (G (I x) t : ℚ) * (q t : ℚ) := by
      rw [mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun t _ => by simp only [hz]; ring
    change ∑ t, (G (I x) t : ℚ) * z t = 0
    rw [h6, ha, h4, sub_self]
  have hdet : (M0.map (Int.castRingHom ℚ)).det ≠ 0 := by
    rw [hdetQ]; exact_mod_cast hδ0
  have hz1 := Matrix.eq_zero_of_mulVec_eq_zero hdet hz0
  intro t
  refine ⟨q t, M0.det, hδ0, det_small _ hrN hB fun x y => hG _ _, ?_, ?_⟩
  · rw [hq, Matrix.cramer_apply]
    refine det_small _ hrN hB fun x y => ?_
    rw [Matrix.updateCol_apply]
    split_ifs
    · exact hv _
    · exact hG _ _
  · have h1 := congrFun hz1 t
    simp only [hz, Pi.zero_apply] at h1
    have hδQ : (M0.det : ℚ) ≠ 0 := by exact_mod_cast hδ0
    rw [eq_div_iff hδQ]
    linarith

end TwoPrimesFlag
