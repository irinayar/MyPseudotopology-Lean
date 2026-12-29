import LeanCheck.PVGEightDivFour
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional

/-!
# The vectors of a boundary law

For a boundary law with `4 ∣ n` we take the space `K` of all relations between the scaled
patterns. It has dimension at most `|s| - n + 1`. Each pattern `x` gives a vector `t x` in `K`
with `t x · t y = - (x · y) / 4` for `x ≠ y`.
-/

open Finset Module

namespace PVGEight

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s : Finset (V → ℤ)} {p : (V → ℤ) → ℝ}

local notation "⟪" x ", " y "⟫" => inner ℝ x y

/-- The scaled column of a site. -/
noncomputable def col (s : Finset (V → ℤ)) (p : (V → ℤ) → ℝ) (v : V) : EuclideanSpace ℝ s :=
  WithLp.toLp 2 fun x => Real.sqrt (p x) * ((x : V → ℤ) v : ℝ)

/-- The relations between the scaled patterns. -/
noncomputable def rel (s : Finset (V → ℤ)) (p : (V → ℤ) → ℝ) : Submodule ℝ (EuclideanSpace ℝ s) :=
  (Submodule.span ℝ (Set.range (col s p)))ᗮ

omit [Fintype V] [DecidableEq V] in
theorem mem_rel {c : EuclideanSpace ℝ s} :
    c ∈ rel s p ↔ ∀ v, ∑ x : s, c x * (Real.sqrt (p x) * ((x : V → ℤ) v : ℝ)) = 0 := by
  have e : ∀ v, ⟪col s p v, c⟫ = ∑ x : s, c x * (Real.sqrt (p x) * ((x : V → ℤ) v : ℝ)) := by
    intro v; simp [PiLp.inner_apply, col]
  constructor
  · intro h v
    rw [← e]
    exact (Submodule.mem_orthogonal _ _).mp h _ (Submodule.subset_span ⟨v, rfl⟩)
  · intro h
    refine (Submodule.mem_orthogonal _ _).mpr fun u hu => ?_
    induction hu using Submodule.span_induction with
    | mem x hx => obtain ⟨v, rfl⟩ := hx; rw [e]; exact h v
    | zero => simp
    | add x y _ _ hx hy => rw [inner_add_left, hx, hy, add_zero]
    | smul a x _ hx => rw [real_inner_smul_left, hx, mul_zero]

omit [DecidableEq V] in
/-- The columns of all sites but one are independent. -/
theorem IsBoundaryLaw.rel_finrank (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V) :
    finrank ℝ (rel s p) + Fintype.card V ≤ s.card + 1 := by
  classical
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  obtain ⟨v0⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have li : LinearIndependent ℝ (fun v : {v // v ≠ v0} => col s p v) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    let b : V → ℝ := fun v => if hv : v ≠ v0 then a ⟨v, hv⟩ else 0
    have hb : ∀ f : V → ℝ, ∑ v, b v * f v = ∑ v : {v // v ≠ v0}, a v * f v := by
      intro f
      rw [← Fintype.sum_subtype_add_sum_subtype (fun v => v ≠ v0)]
      rw [sum_eq_zero (s := (univ : Finset {v // ¬ v ≠ v0})), add_zero]
      · exact sum_congr rfl fun v _ => by simp [b, v.2]
      · intro v _; simp [b, v.2]
    have m := h.second_moment b
    have z : ∑ x ∈ s, p x * (∑ v, b v * (x v : ℝ)) ^ 2 = 0 := by
      refine sum_eq_zero fun x hx => ?_
      have := congrArg (fun c : EuclideanSpace ℝ s => c ⟨x, hx⟩) ha
      simp only [col, WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
        WithLp.ofLp_zero, Pi.zero_apply] at this
      have e : Real.sqrt (p x) * ∑ v, b v * (x v : ℝ) = 0 := by
        rw [hb, mul_sum, ← this]
        exact sum_congr rfl fun v _ => by ring
      rcases mul_eq_zero.mp e with e | e
      · exact absurd e (Real.sqrt_pos.mpr (h.pos x hx)).ne'
      · rw [e]; ring
    rw [z] at m
    have cs : (∑ v, b v) ^ 2 ≤ ((Fintype.card V : ℝ) - 1) * ∑ v, b v ^ 2 := by
      have e0 : b v0 = 0 := by simp [b]
      have := sq_sum_le_card_mul_sum_sq (s := univ.erase v0) (f := b)
      rw [card_erase_of_mem (mem_univ _), card_univ, Nat.cast_sub (by omega), Nat.cast_one] at this
      rw [← add_sum_erase _ _ (mem_univ v0), ← add_sum_erase _ _ (mem_univ v0), e0]
      simpa using this
    have n1 : (0 : ℝ) < (Fintype.card V : ℝ) - 1 := by linarith
    have m' : (Fintype.card V : ℝ) * ∑ v, b v ^ 2 = (∑ v, b v) ^ 2 := by
      field_simp at m; linarith
    have z2 : ∑ v, b v ^ 2 = 0 :=
      le_antisymm (by linarith) (sum_nonneg fun _ _ => sq_nonneg _)
    intro v
    have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp z2 v (mem_univ _)
    have := pow_eq_zero_iff (two_ne_zero) |>.mp this
    simpa [b, v.2] using this
  have c1 : Fintype.card {v // v ≠ v0} = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  have r1 := finrank_span_eq_card li
  have r2 : finrank ℝ (Submodule.span ℝ (Set.range fun v : {v // v ≠ v0} => col s p v))
      ≤ finrank ℝ (Submodule.span ℝ (Set.range (col s p))) :=
    Submodule.finrank_mono (Submodule.span_mono (by rintro _ ⟨v, rfl⟩; exact ⟨v, rfl⟩))
  have r3 := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℝ (Set.range (col s p)))
  rw [finrank_euclideanSpace, Fintype.card_coe] at r3
  unfold rel
  omega

omit [DecidableEq V] in
theorem IsBoundaryLaw.two_moment [DecidableEq V] (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V)
    {x : V → ℤ} (bx : ∑ v, x v = 0) (v : V) :
    ∑ y ∈ s, p y * ((dot x y : ℝ) * (y v : ℝ))
      = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) * x v := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have h1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
  have bx' : ∑ v, (x v : ℝ) = 0 := by exact_mod_cast bx
  have e : ∑ y ∈ s, p y * ((dot x y : ℝ) * (y v : ℝ))
      = ∑ u, (x u : ℝ) * ∑ y ∈ s, p y * ((y u : ℝ) * (y v : ℝ)) := by
    simp only [dot, mul_sum]; push_cast
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun u _ => sum_congr rfl fun y _ => by ring
  have sq : ∑ y ∈ s, p y * ((y v : ℝ) * (y v : ℝ)) = 1 := by
    rw [← h.total]
    refine sum_congr rfl fun x hx => ?_
    rcases h.sign x hx v with h | h <;> simp [h]
  rw [e, ← add_sum_erase _ _ (mem_univ v), sq,
    sum_congr rfl fun u hu => by rw [h.corr u v (ne_of_mem_erase hu)], ← sum_mul]
  have : ∑ u ∈ univ.erase v, (x u : ℝ) = - x v := by
    rw [← add_sum_erase _ _ (mem_univ v)] at bx'; linarith
  rw [this]; field_simp; ring

/-- The scale of the vector of a pattern. -/
noncomputable def scl (V : Type*) [Fintype V] (p : (V → ℤ) → ℝ) (x : V → ℤ) : ℝ :=
  Real.sqrt ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) / 2 / Real.sqrt (p x)

/-- The vector of a pattern. -/
noncomputable def vec (s : Finset (V → ℤ)) (p : (V → ℤ) → ℝ) (x : s) : EuclideanSpace ℝ s :=
  WithLp.toLp 2 fun y => scl V p x * ((if y = x then 1 else 0) - Real.sqrt (p x) * Real.sqrt (p y)
    * (dot (x : V → ℤ) y : ℝ) / ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)))

/-- The vector with product `1` with all `vec s p x`. -/
noncomputable def ctr (s : Finset (V → ℤ)) (p : (V → ℤ) → ℝ) : EuclideanSpace ℝ s :=
  WithLp.toLp 2 fun y =>
    2 / Real.sqrt ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) * Real.sqrt (p y)

theorem IsBoundaryLaw.vec_mem (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V) (x : s) :
    vec s p x ∈ rel s p := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have l0 : (0 : ℝ) < (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  refine mem_rel.mpr fun v => ?_
  have m := h.two_moment hV (h.balanced hV x.2) v
  set l := (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) with hl
  have e : ∀ y : s, vec s p x y * (Real.sqrt (p y) * ((y : V → ℤ) v : ℝ))
      = (if y = x then scl V p x * (Real.sqrt (p x) * ((x : V → ℤ) v : ℝ)) else 0)
        - scl V p x * Real.sqrt (p x) / l * (p y * ((dot (x : V → ℤ) y : ℝ) * ((y : V → ℤ) v : ℝ))) := by
    intro y
    have q := Real.mul_self_sqrt (h.pos y y.2).le
    simp only [vec, ← hl]
    split_ifs with hy
    · subst hy
      linear_combination (- scl V p y * Real.sqrt (p y) / l * (dot (y : V → ℤ) y : ℝ) * ((y : V → ℤ) v : ℝ)) * q
    · linear_combination (- scl V p x * Real.sqrt (p x) / l * (dot (x : V → ℤ) y : ℝ) * ((y : V → ℤ) v : ℝ)) * q
  rw [sum_congr rfl fun y _ => e y, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _), ← mul_sum,
    sum_coe_sort s (fun y => p y * ((dot (x : V → ℤ) y : ℝ) * (y v : ℝ))), m]
  field_simp; ring

omit [DecidableEq V] in
theorem IsBoundaryLaw.ctr_mem [DecidableEq V] (h : IsBoundaryLaw s p) : ctr s p ∈ rel s p := by
  refine mem_rel.mpr fun v => ?_
  have e : ∀ y : s, ctr s p y * (Real.sqrt (p y) * ((y : V → ℤ) v : ℝ))
      = 2 / Real.sqrt ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1))
        * (p y * ((y : V → ℤ) v : ℝ)) := by
    intro y
    have q := Real.mul_self_sqrt (h.pos y y.2).le
    simp only [ctr]
    linear_combination (2 / Real.sqrt ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1))
        * ((y : V → ℤ) v : ℝ)) * q
  rw [sum_congr rfl fun y _ => e y, ← mul_sum, sum_coe_sort s (fun y => p y * (y v : ℝ)), h.fair v,
    mul_zero]

omit [DecidableEq V] in
/-- Products of a relation with `vec s p x` are read off at `x`. -/
theorem vec_inner (x : s) {c : EuclideanSpace ℝ s} (hc : c ∈ rel s p) :
    ⟪c, vec s p x⟫ = scl V p x * c x := by
  have hc := mem_rel.mp hc
  have z : ∑ y : s, c y * (Real.sqrt (p y) * (dot (x : V → ℤ) y : ℝ)) = 0 := by
    have : ∀ y : s, c y * (Real.sqrt (p y) * (dot (x : V → ℤ) y : ℝ))
        = ∑ v, ((x : V → ℤ) v : ℝ) * (c y * (Real.sqrt (p y) * ((y : V → ℤ) v : ℝ))) := by
      intro y
      simp only [dot]; push_cast
      simp only [mul_sum]
      exact sum_congr rfl fun v _ => by ring
    rw [sum_congr rfl fun y _ => this y, sum_comm]
    refine sum_eq_zero fun v _ => ?_
    rw [← mul_sum, hc v, mul_zero]
  have e : ⟪c, vec s p x⟫ = ∑ y : s, ((if y = x then scl V p x * c x else 0)
      - scl V p x * Real.sqrt (p x) / ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1))
        * (c y * (Real.sqrt (p y) * (dot (x : V → ℤ) y : ℝ)))) := by
    simp only [PiLp.inner_apply, vec, RCLike.inner_apply, conj_trivial]
    refine sum_congr rfl fun y _ => ?_
    split_ifs with hy
    · subst hy; ring
    · ring
  rw [e, sum_sub_distrib, sum_ite_eq', ite_eq_left (mem_univ _), ← mul_sum, z, mul_zero, sub_zero]

omit [DecidableEq V] in
/-- The number of pairwise adjacent patterns is even if it is `n / 4 + 1`. -/
theorem IsBoundaryLaw.clique (h : IsBoundaryLaw s p) {ν : ℕ} (hn : Fintype.card V = 4 * ν)
    (hν : 0 < ν) (A : Finset s) (hA : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → dot (x : V → ℤ) y = -4)
    (hc : A.card = ν + 1) : Odd ν := by
  have e : ∑ v, (∑ x ∈ A, (x : V → ℤ) v) ^ 2 = ∑ x ∈ A, ∑ y ∈ A, dot (x : V → ℤ) y := by
    simp only [pow_two, sum_mul_sum, dot]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    rw [sum_comm]
  have z : ∑ x ∈ A, ∑ y ∈ A, dot (x : V → ℤ) y = 0 := by
    refine sum_eq_zero fun x hx => ?_
    rw [← add_sum_erase _ _ hx, h.dot_self x.2,
      sum_congr rfl fun y hy => hA x hx y (mem_of_mem_erase hy) (ne_of_mem_erase hy).symm,
      sum_const, card_erase_of_mem hx, hc, hn]
    simp; ring
  rw [z] at e
  obtain ⟨v⟩ : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have := (sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp e v (mem_univ _)
  have s0 : ∑ x ∈ A, (x : V → ℤ) v = 0 := pow_eq_zero_iff (two_ne_zero) |>.mp this
  have even : (2 : ℤ) ∣ ∑ x ∈ A, ((x : V → ℤ) v + 1) := by
    refine dvd_sum fun x _ => ?_
    rcases h.sign x x.2 v with h | h <;> rw [h] <;> norm_num
  rw [sum_add_distrib, s0, sum_const, hc] at even
  simp at even
  rw [Nat.odd_iff]; omega

end PVGEight
