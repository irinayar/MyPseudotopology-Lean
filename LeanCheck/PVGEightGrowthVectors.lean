import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# Vectors with integral products in a space of bounded dimension

Let `v x` be finitely many vectors in a space `K` of dimension at most `k`, with integral products
`v x · v y` for `x ≠ y`, with weights `P x`, and with a vector `w` such that `w · v x = 1` and
`w · w = 1 - 1 / n`. If the weighted squares form a multiple of the identity, then `n` is bounded by
a number that depends only on `k` (`Sys.bound`).
-/

open Finset Module

namespace PVGEight

local notation "⟪" x ", " y "⟫" => inner ℝ x y

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A bound for determinants of integral `d × d` matrices with entries at most `R`, `d ≤ k`. -/
def detB (k R : ℕ) : ℕ := k.factorial * R ^ k

omit [FiniteDimensional ℝ E] in
/-- The part of `w` in the span of independent vectors with integral products. -/
theorem det_step {d k R : ℕ} (hd : d ≤ k) (hR : 1 ≤ R) (b : Fin d → E)
    (li : LinearIndependent ℝ b) (M : Matrix (Fin d) (Fin d) ℤ)
    (hM : ∀ i j, ⟪b i, b j⟫ = (M i j : ℝ)) (hMR : ∀ i j, |M i j| ≤ R) {u : E}
    (hu : u ∈ Submodule.span ℝ (Set.range b)) (h1 : ∀ i, ⟪b i, u⟫ = 1) (lt : ⟪u, u⟫ < 1) :
    1 ≤ (detB k R : ℝ) * (1 - ⟪u, u⟫) := by
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp hu
  have uu : ⟪∑ i, c i • b i, ∑ i, c i • b i⟫ = ∑ i, c i := by
    nth_rewrite 1 [sum_inner]
    refine sum_congr rfl fun i _ => ?_
    rw [real_inner_smul_left, h1, mul_one]
  have mc : (M.map (Int.cast : ℤ → ℝ)).mulVec c = 1 := by
    funext i
    have := h1 i
    rw [inner_sum] at this
    rw [Matrix.mulVec, dotProduct, Pi.one_apply, ← this]
    refine sum_congr rfl fun j _ => ?_
    rw [real_inner_smul_right, hM, Matrix.map_apply, mul_comm]
  have dM : ((M.det : ℤ) : ℝ) = (M.map (Int.cast : ℤ → ℝ)).det := by
    have := RingHom.map_det (Int.castRingHom ℝ) M
    simpa using this
  have d0 : M.det ≠ 0 := by
    intro h0
    have h0' : (M.map (Int.cast : ℤ → ℝ)).det = 0 := by rw [← dM, h0, Int.cast_zero]
    obtain ⟨a, a0, ha⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr h0'
    have : ⟪∑ i, a i • b i, ∑ i, a i • b i⟫ = 0 := by
      rw [sum_inner]
      refine sum_eq_zero fun i _ => ?_
      have e := congrFun ha i
      rw [Matrix.mulVec, dotProduct, Pi.zero_apply] at e
      rw [real_inner_smul_left, inner_sum]
      have : ∑ j, ⟪b i, a j • b j⟫ = 0 := by
        rw [← e]
        refine sum_congr rfl fun j _ => ?_
        rw [real_inner_smul_right, hM, Matrix.map_apply, mul_comm]
      rw [this, mul_zero]
    exact a0 (funext (Fintype.linearIndependent_iff.mp li a (inner_self_eq_zero.mp this)))
  obtain ⟨z, hz⟩ : ∃ z : ℤ, (M.det : ℝ) * ∑ i, c i = z := by
    refine ⟨∑ i, ∑ j, M.adjugate i j, ?_⟩
    have e : ((M.map (Int.cast : ℤ → ℝ)).adjugate).mulVec ((M.map (Int.cast : ℤ → ℝ)).mulVec c)
        = (M.map (Int.cast : ℤ → ℝ)).det • c := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec]
    have ad : (M.map (Int.cast : ℤ → ℝ)).adjugate = M.adjugate.map (Int.cast : ℤ → ℝ) :=
      ((Int.castRingHom ℝ).map_adjugate M).symm
    rw [mc, ad, ← dM] at e
    rw [mul_sum, Int.cast_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [Int.cast_sum]
    have := congrFun e i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    refine this.symm.trans ?_
    simp [Matrix.mulVec, dotProduct]
  have bd : |(M.det : ℝ)| ≤ detB k R := by
    have := Matrix.det_le (A := M) (abv := AbsoluteValue.abs) (x := (R : ℤ)) hMR
    simp only [Fintype.card_fin, nsmul_eq_mul, AbsoluteValue.abs_apply] at this
    have h2 : (d.factorial * R ^ d : ℕ) ≤ detB k R :=
      Nat.mul_le_mul (Nat.factorial_le hd) (Nat.pow_le_pow_right hR hd)
    have h3 : |M.det| ≤ (detB k R : ℤ) := this.trans (by exact_mod_cast h2)
    exact_mod_cast h3
  rw [uu] at lt ⊢
  have ne : M.det - z ≠ 0 := by
    intro h
    have : (M.det : ℝ) * (1 - ∑ i, c i) = 0 := by
      rw [mul_sub, hz, mul_one]; exact_mod_cast h
    rcases mul_eq_zero.mp this with h | h
    · exact d0 (by exact_mod_cast h)
    · linarith
  have ge : (1 : ℝ) ≤ |(M.det : ℝ) * (1 - ∑ i, c i)| := by
    rw [mul_sub, hz, mul_one]; exact_mod_cast Int.one_le_abs ne
  rw [abs_mul, abs_of_pos (sub_pos.mpr lt)] at ge
  exact ge.trans (mul_le_mul_of_nonneg_right bd (sub_pos.mpr lt).le)

/-- Few vectors of bounded length have a square that is not an integer. -/
theorem nonint_card {k R : ℕ} (v : ι → E) (K : Submodule ℝ E) (hK : finrank ℝ K ≤ k)
    (vK : ∀ x, v x ∈ K) (int : ∀ x y, x ≠ y → ∃ z : ℤ, ⟪v x, v y⟫ = z) (A : Finset ι)
    (hA : ∀ x ∈ A, ⟪v x, v x⟫ ≤ R ∧ ¬ ∃ z : ℤ, ⟪v x, v x⟫ = z) :
    A.card ≤ k + (2 * R + 1) ^ k := by
  classical
  obtain ⟨b, bA, -, sp, li⟩ := exists_linearIndepOn_extension
    (linearIndepOn_empty ℝ v) (Set.empty_subset (A : Set ι))
  have cb : b.toFinset.card ≤ k := by
    have l2 : LinearIndependent ℝ (fun x : b => (⟨v x, vK x⟩ : K)) := by
      refine LinearIndependent.of_comp K.subtype ?_
      exact li
    have := l2.fintype_card_le_finrank
    rw [← Set.toFinset_card] at this
    exact this.trans hK
  have bA' : b.toFinset ⊆ A := by intro x hx; exact bA (Set.mem_toFinset.mp hx)
  choose! z hz using int
  have cs : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → |z x y| ≤ R := by
    intro x hx y hy hxy
    have h1 := abs_real_inner_le_norm (v x) (v y)
    rw [hz x y hxy] at h1
    have h2 := (hA x hx).1
    have h3 := (hA y hy).1
    rw [real_inner_self_eq_norm_sq] at h2 h3
    have : (|(z x y : ℝ)|) ≤ R := by nlinarith [sq_nonneg (‖v x‖ - ‖v y‖)]
    exact_mod_cast this
  have inj : (A \ b.toFinset).card ≤
      (Fintype.piFinset fun _ : b => Finset.Icc (-(R : ℤ)) R).card := by
    refine card_le_card_of_injOn (fun x e => z x e) ?_ ?_
    · intro x hx
      obtain ⟨xA, xb⟩ := mem_sdiff.mp hx
      refine Fintype.mem_piFinset.mpr fun e => ?_
      have : x ≠ e := fun h => xb (Set.mem_toFinset.mpr (h ▸ e.2))
      exact mem_Icc.mpr (abs_le.mp (cs x xA e (bA e.2) this))
    · intro x hx y hy hxy
      obtain ⟨xA, xb⟩ := mem_sdiff.mp hx
      obtain ⟨yA, yb⟩ := mem_sdiff.mp hy
      by_contra ne
      have o : ∀ e ∈ b, ⟪v x - v y, v e⟫ = 0 := by
        intro e he
        have h1 : x ≠ e := fun h => xb (Set.mem_toFinset.mpr (h ▸ he))
        have h2 : y ≠ e := fun h => yb (Set.mem_toFinset.mpr (h ▸ he))
        have h3 : z x e = z y e := congrFun hxy ⟨e, he⟩
        rw [inner_sub_left, hz x e h1, hz y e h2, h3, sub_self]
      have o2 : ∀ c ∈ Submodule.span ℝ (v '' b), ⟪v x - v y, c⟫ = 0 := by
        intro c hc
        induction hc using Submodule.span_induction with
        | mem c hc => obtain ⟨e, he, rfl⟩ := hc; exact o e he
        | zero => simp
        | add c c' _ _ h1 h2 => rw [inner_add_right, h1, h2, add_zero]
        | smul a c _ h1 => rw [real_inner_smul_right, h1, mul_zero]
      have eq : v x - v y = 0 := (inner_self_eq_zero (𝕜 := ℝ)).mp
        (o2 _ (Submodule.sub_mem _ (sp ⟨x, xA, rfl⟩) (sp ⟨y, yA, rfl⟩)))
      refine (hA x xA).2 ⟨z x y, ?_⟩
      nth_rewrite 2 [sub_eq_zero.mp eq]
      exact hz x y ne
  have cp : (Fintype.piFinset fun _ : b => Finset.Icc (-(R : ℤ)) R).card
      = (2 * R + 1) ^ b.toFinset.card := by
    rw [Fintype.card_piFinset, prod_const, Int.card_Icc, card_univ, Set.toFinset_card]
    congr 1; omega
  rw [cp] at inj
  have p := Nat.pow_le_pow_right (n := 2 * R + 1) (by omega) cb
  have := card_sdiff_add_card_eq_card bA'
  omega

/-- The data that a law with few patterns gives. -/
structure Sys (P : ι → ℝ) (v : ι → E) (w : E) (K : Submodule ℝ E) (n l : ℝ) (k : ℕ) : Prop where
  dim : finrank ℝ K ≤ k
  k1 : 1 ≤ k
  n0 : 0 < n
  l1 : 1 ≤ l
  pos : ∀ x, 0 < P x
  small : ∀ x, P x ≤ 2 / n
  vK : ∀ x, v x ∈ K
  wK : w ∈ K
  int : ∀ x y, x ≠ y → ∃ z : ℤ, ⟪v x, v y⟫ = z
  one : ∀ x, ⟪v x, w⟫ = 1
  ww : ⟪w, w⟫ = 1 - 1 / n
  frame : ∀ c ∈ K, ∑ x, P x * ⟪c, v x⟫ ^ 2 = l * ⟪c, c⟫
  cen : ∀ c ∈ K, ∑ x, P x * ⟪c, v x⟫ = l * ⟪c, w⟫
  trace : ∑ x, P x * ⟪v x, v x⟫ ≤ 2 * k

variable {P : ι → ℝ} {v : ι → E} {w : E} {K : Submodule ℝ E} {n l : ℝ} {k : ℕ}

/-- The span of the vectors with integral square at most `R`. -/
def sp (v : ι → E) (R : ℕ) : Submodule ℝ E :=
  Submodule.span ℝ (v '' {x | (∃ z : ℤ, ⟪v x, v x⟫ = z) ∧ ⟪v x, v x⟫ ≤ R})

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
theorem sp_mono {R R' : ℕ} (h : R ≤ R') : sp v R ≤ sp v R' := by
  refine Submodule.span_mono (Set.image_mono fun x hx => ⟨hx.1, hx.2.trans ?_⟩)
  exact_mod_cast h

/-- The next length to look at. -/
def nxt (k R : ℕ) : ℕ := 4 * k * detB k R

/-- The bound for `n` that comes from the length `R`. -/
def bnd (k R : ℕ) : ℕ := 2 * detB k R * (1 + 2 * (k + (2 * nxt k R + 1) ^ k))

/-- If the span does not grow between `R` and `nxt k R`, then `n` is bounded. -/
theorem Sys.step (h : Sys P v w K n l k) {R : ℕ} (hR : 1 ≤ R) (eq : sp v R = sp v (nxt k R)) :
    n ≤ bnd k R := by
  classical
  have n0 := h.n0
  set U := sp v R with hU
  set u := (U.orthogonalProjectionOnto w : E) with hu
  have uU : u ∈ U := (U.orthogonalProjectionOnto w).2
  have orth : ∀ c ∈ U, ⟪c, w - u⟫ = 0 := by
    intro c hc
    exact (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal w) c hc
  have UK : U ≤ K := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨x, _, rfl⟩
    exact h.vK x
  have uw : ⟪u, w⟫ = ⟪u, u⟫ := by
    have := orth u uU
    rw [inner_sub_right] at this; linarith
  have dd : ⟪w - u, w - u⟫ = 1 - 1 / n - ⟪u, u⟫ := by
    rw [inner_sub_left, orth u uU, inner_sub_right, real_inner_comm u w, uw, h.ww]; ring
  have d0 : 0 ≤ ⟪w - u, w - u⟫ := real_inner_self_nonneg
  have n1 : 0 < 1 / n := by positivity
  -- the determinant
  have D1 : 1 ≤ (detB k R : ℝ) * (1 - ⟪u, u⟫) := by
    obtain ⟨b, bA, -, spn, li⟩ := exists_linearIndepOn_extension (linearIndepOn_empty ℝ v)
      (Set.empty_subset {x | (∃ z : ℤ, ⟪v x, v x⟫ = z) ∧ ⟪v x, v x⟫ ≤ R})
    have l2 : LinearIndependent ℝ (fun x : b => (⟨v x, h.vK x⟩ : K)) :=
      LinearIndependent.of_comp K.subtype li
    have cb := l2.fintype_card_le_finrank.trans h.dim
    let e := (Fintype.equivFin b).symm
    have int : ∀ x : b, ∀ y : b, ∃ z : ℤ, ⟪v x, v y⟫ = z ∧ |z| ≤ R := by
      intro x y
      obtain ⟨z, hz⟩ : ∃ z : ℤ, ⟪v x, v y⟫ = z := by
        by_cases hxy : x = y
        · subst hxy; exact (bA x.2).1
        · exact h.int x y fun h => hxy (Subtype.ext h)
      refine ⟨z, hz, ?_⟩
      have h1 := abs_real_inner_le_norm (v x) (v y)
      rw [hz] at h1
      have h2 := (bA x.2).2
      have h3 := (bA y.2).2
      rw [real_inner_self_eq_norm_sq] at h2 h3
      have : (|(z : ℝ)|) ≤ R := by nlinarith [sq_nonneg (‖v x‖ - ‖v y‖)]
      exact_mod_cast this
    choose M hM hMR using int
    refine det_step cb hR (fun i => v (e i)) (li.comp e e.injective) (fun i j => M (e i) (e j))
      (fun i j => hM _ _) (fun i j => hMR _ _) ?_ (fun i => ?_) (by linarith)
    · have r : Set.range (fun i => v (e i)) = v '' b := by
        ext c; constructor
        · rintro ⟨i, rfl⟩; exact ⟨_, (e i).2, rfl⟩
        · rintro ⟨x, hx, rfl⟩; exact ⟨e.symm ⟨x, hx⟩, by simp⟩
      rw [r]
      exact (Submodule.span_le.mpr spn) uU
    · have : v (e i) ∈ U := Submodule.subset_span ⟨_, bA (e i).2, rfl⟩
      have := orth _ this
      rw [inner_sub_right, h.one] at this; linarith
  -- the mass outside `U`
  set O := univ.filter fun x => v x ∉ U with hO
  have mass : ⟪w - u, w - u⟫ ≤ ∑ x ∈ O, P x := by
    have cK : w - u ∈ K := K.sub_mem h.wK (UK uU)
    have z : ∀ x, x ∉ O → ⟪w - u, v x⟫ = 0 := by
      intro x hx
      have : v x ∈ U := by simpa [hO] using hx
      rw [real_inner_comm]; exact orth _ this
    have a1 := h.cen _ cK
    have a2 := h.frame _ cK
    have a3 : ⟪w - u, w⟫ = ⟪w - u, w - u⟫ := by
      have : ⟪w - u, u⟫ = 0 := by rw [real_inner_comm]; exact orth u uU
      rw [inner_sub_right (w - u) w u, this, sub_zero]
    rw [a3, ← sum_subset (subset_univ O) fun x _ hx => by rw [z x hx, mul_zero]] at a1
    rw [← sum_subset (subset_univ O) fun x _ hx => by rw [z x hx]; ring] at a2
    have cs := sum_mul_sq_le_sq_mul_sq O (fun x => Real.sqrt (P x))
      (fun x => Real.sqrt (P x) * ⟪w - u, v x⟫)
    have q : ∀ x, Real.sqrt (P x) * Real.sqrt (P x) = P x := fun x =>
      Real.mul_self_sqrt (h.pos x).le
    have c1 : ∑ x ∈ O, Real.sqrt (P x) * (Real.sqrt (P x) * ⟪w - u, v x⟫)
        = ∑ x ∈ O, P x * ⟪w - u, v x⟫ := sum_congr rfl fun x _ => by rw [← mul_assoc, q x]
    have c2 : ∑ x ∈ O, Real.sqrt (P x) ^ 2 = ∑ x ∈ O, P x :=
      sum_congr rfl fun x _ => by rw [pow_two, q x]
    have c3 : ∑ x ∈ O, (Real.sqrt (P x) * ⟪w - u, v x⟫) ^ 2 = ∑ x ∈ O, P x * ⟪w - u, v x⟫ ^ 2 :=
      sum_congr rfl fun x _ => by rw [mul_pow, pow_two (Real.sqrt _), q x]
    rw [c1, c2, c3, a1, a2] at cs
    set t := ⟪w - u, w - u⟫
    rcases d0.eq_or_lt with t0 | t0
    · rw [← t0]; exact sum_nonneg fun x _ => (h.pos x).le
    · have l1 := h.l1
      have lt0 : 0 < l * t := by positivity
      have : l * t ≤ ∑ x ∈ O, P x := by
        refine le_of_mul_le_mul_right ?_ lt0
        nlinarith
      nlinarith
  set R' := nxt k R with hR'
  have kp : (1 : ℝ) ≤ k := by exact_mod_cast h.k1
  have Dp : (1 : ℝ) ≤ detB k R := by
    have : 1 ≤ detB k R := Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos hR)
    exact_mod_cast this
  have R'e : (R' : ℝ) = 4 * k * detB k R := by rw [hR', nxt]; push_cast; ring
  have R'p : (0 : ℝ) < R' := by rw [R'e]; positivity
  set A := univ.filter fun x => ⟪v x, v x⟫ ≤ R' ∧ ¬ ∃ z : ℤ, ⟪v x, v x⟫ = z with hA
  set B := univ.filter fun x => (R' : ℝ) < ⟪v x, v x⟫ with hB
  have sub : O ⊆ A ∪ B := by
    intro x hx
    by_contra hn
    have hx := (mem_filter.mp hx).2
    simp only [hA, hB, mem_union, mem_filter, mem_univ, true_and, not_or, not_and, not_not,
      not_lt] at hn
    exact hx (eq ▸ Submodule.subset_span ⟨x, ⟨hn.1 hn.2, hn.2⟩, rfl⟩)
  have mB : (∑ x ∈ B, P x) * R' ≤ 2 * k := by
    refine le_trans ?_ h.trace
    rw [sum_mul]
    refine (sum_le_sum fun x hx => mul_le_mul_of_nonneg_left (mem_filter.mp hx).2.le
      (h.pos x).le).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun x _ _ => ?_)
    exact mul_nonneg (h.pos x).le real_inner_self_nonneg
  have mA : ∑ x ∈ A, P x ≤ (k + (2 * R' + 1) ^ k : ℕ) * (2 / n) := by
    have c := nonint_card v K h.dim h.vK h.int A fun x hx => (mem_filter.mp hx).2
    refine (sum_le_card_nsmul _ _ _ fun x _ => h.small x).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast c) (by positivity)
  have mO : ∑ x ∈ O, P x ≤ ∑ x ∈ A, P x + ∑ x ∈ B, P x := by
    refine (sum_le_sum_of_subset_of_nonneg sub fun x _ _ => (h.pos x).le).trans ?_
    rw [← sum_union_inter]
    exact le_add_of_nonneg_right (sum_nonneg fun x _ => (h.pos x).le)
  have mB' : (∑ x ∈ B, P x) * (2 * detB k R) ≤ 1 := by
    rw [R'e] at mB
    refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < 2 * k)
    linarith
  rw [dd] at mass
  set C : ℕ := k + (2 * R' + 1) ^ k
  have fin : 1 ≤ 2 * detB k R * (1 / n + C * (2 / n)) := by nlinarith
  have : n ≤ 2 * detB k R * (1 + 2 * C) := by
    have e : 2 * detB k R * (1 / n + C * (2 / n)) = 2 * detB k R * (1 + 2 * C) / n := by
      field_simp
    rw [e, le_div_iff₀ n0, one_mul] at fin
    exact fin
  rw [bnd]; push_cast; exact_mod_cast this

/-- The lengths. -/
def lng (k : ℕ) : ℕ → ℕ
  | 0 => 1
  | j + 1 => nxt k (lng k j)

/-- The bound for `n` in terms of `k`. -/
def grow (k : ℕ) : ℕ := ∑ j ∈ range (k + 1), bnd k (lng k j)

theorem lng_pos {k : ℕ} (hk : 1 ≤ k) (j : ℕ) : 1 ≤ lng k j := by
  induction j with
  | zero => exact le_refl _
  | succ j ih =>
    exact Nat.mul_pos (by omega) (Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos ih))

theorem lng_le {k : ℕ} (hk : 1 ≤ k) (j : ℕ) : lng k j ≤ lng k (j + 1) := by
  have p := lng_pos hk j
  have : lng k j ≤ detB k (lng k j) :=
    (Nat.le_self_pow (by omega) _).trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos _))
  exact this.trans (Nat.le_mul_of_pos_left _ (by omega))

/-- `n` is bounded in terms of `k`. -/
theorem Sys.bound (h : Sys P v w K n l k) : n ≤ grow k := by
  obtain ⟨j, hj, eq⟩ : ∃ j ≤ k, sp v (lng k j) = sp v (lng k (j + 1)) := by
    by_contra hn
    push Not at hn
    have : ∀ j ≤ k + 1, j ≤ finrank ℝ (sp v (lng k j)) := by
      intro j
      induction j with
      | zero => intro _; exact Nat.zero_le _
      | succ j ih =>
        intro hj
        have lt := lt_of_le_of_ne (sp_mono (v := v) (lng_le h.k1 j)) (hn j (by omega))
        have := Submodule.finrank_lt_finrank_of_lt lt
        have := ih (by omega)
        omega
    have top := this (k + 1) (le_refl _)
    have UK : sp v (lng k (k + 1)) ≤ K := by
      refine Submodule.span_le.mpr ?_
      rintro _ ⟨x, _, rfl⟩
      exact h.vK x
    have := (Submodule.finrank_mono UK).trans h.dim
    omega
  refine (h.step (lng_pos h.k1 j) eq).trans ?_
  exact_mod_cast single_le_sum (f := fun j => bnd k (lng k j)) (fun _ _ => Nat.zero_le _)
    (mem_range.mpr (by omega : j < k + 1))

end PVGEight
