import LeanCheck.PVGEightBridge
import LeanCheck.PVGEightGrowthVectors
import LeanCheck.PVGEightEven
import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# The difference `S n - n` tends to infinity

Main results:
* `IsBoundaryLaw.grow`: a law on `n ≥ 2` sites with at most `n + k - 1` patterns has `n ≤ grow k`;
* `tendsto_S_sub`: `S (2 m) - 2 m → ∞` as `m → ∞`.
-/

open Finset Module Filter

namespace PVGEight

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s : Finset (V → ℤ)} {p : (V → ℤ) → ℝ}

local notation "⟪" x ", " y "⟫" => inner ℝ x y

theorem IsBoundaryLaw.sys (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V) {k : ℕ} (k1 : 1 ≤ k)
    (hk : s.card + 1 ≤ Fintype.card V + k) :
    Sys (fun x : s => p x) (fun x : s => (2 : ℝ) • vec s p x) ((1 / 2 : ℝ) • ctr s p) (rel s p)
      (Fintype.card V : ℝ) ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) k := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have fr := h.rel_finrank hV
  set n := (Fintype.card V : ℝ) with hn
  set l := n / (n - 1) with hl
  have n1 : 0 < n - 1 := by linarith
  have l0 : 0 < l := div_pos (by linarith) n1
  have l1 : 1 ≤ l := by rw [hl, le_div_iff₀ n1]; linarith
  have l2 : l ≤ 2 := by rw [hl, div_le_iff₀ n1]; linarith
  have ln : l * (n - 1) = n := by rw [hl]; field_simp
  have sl := Real.mul_self_sqrt l0.le
  have sl0 := Real.sqrt_pos.mpr l0
  have sp := fun x : s => Real.mul_self_sqrt (h.pos x x.2).le
  have sp0 := fun x : s => Real.sqrt_pos.mpr (h.pos x x.2)
  have scl2 : ∀ x : s, p x * (2 * scl V p x) ^ 2 = l := by
    intro x
    have : 2 * scl V p x = Real.sqrt l / Real.sqrt (p x) := by rw [scl, ← hn, ← hl]; ring
    rw [this, div_pow, Real.sq_sqrt l0.le, Real.sq_sqrt (h.pos x x.2).le]
    have := (h.pos x x.2).ne'
    field_simp
  have sclp : ∀ x : s, p x * (2 * scl V p x) = Real.sqrt l * Real.sqrt (p x) := by
    intro x
    have a := (sp0 x).ne'
    rw [scl, ← hn, ← hl]
    nth_rewrite 1 [← sp x]
    field_simp
  -- the products
  have prod : ∀ x y : s, ⟪(2 : ℝ) • vec s p x, (2 : ℝ) • vec s p y⟫
      = (if x = y then l / p x else 0) - (dot (x : V → ℤ) y : ℝ) := by
    intro x y
    rw [real_inner_smul_left, real_inner_smul_right, vec_inner y (h.vec_mem hV x)]
    have a := (sp0 x).ne'
    have b := (sp0 y).ne'
    have e : ∀ q : ℝ, 2 * (2 * (scl V p y * (scl V p x * (q - Real.sqrt (p x) * Real.sqrt (p y)
        * (dot (x : V → ℤ) y : ℝ) / l))))
        = q * (l / (Real.sqrt (p x) * Real.sqrt (p y))) - (dot (x : V → ℤ) y : ℝ) := by
      intro q
      simp only [scl, ← hn, ← hl]
      have c := sl0.ne'
      have : Real.sqrt l ^ 2 = l := Real.sq_sqrt l0.le
      field_simp
      rw [this]
    simp only [vec, ← hn, ← hl]
    rw [e]
    by_cases hxy : x = y
    · subst hxy; simp [sp x]
    · rw [ite_eq_right (Ne.symm hxy), ite_eq_right hxy, zero_mul]
  have self : ∀ x : s, ⟪(2 : ℝ) • vec s p x, (2 : ℝ) • vec s p x⟫ = l / p x - n := by
    intro x
    rw [prod, ite_eq_left rfl, h.dot_self x.2]; push_cast; rw [hn]
  have frame : ∀ c ∈ rel s p, ∀ x : s, ⟪c, (2 : ℝ) • vec s p x⟫ = 2 * scl V p x * c x := by
    intro c hc x
    rw [real_inner_smul_right, vec_inner x hc]; ring
  have tot : ∑ x : s, p x = 1 := by rw [sum_coe_sort s p]; exact h.total
  refine
    { dim := by omega
      k1 := k1
      n0 := by linarith
      l1 := l1
      pos := fun x => h.pos x x.2
      small := fun x => ?_
      vK := fun x => Submodule.smul_mem _ _ (h.vec_mem hV x)
      wK := Submodule.smul_mem _ _ h.ctr_mem
      int := fun x y hxy => ⟨- dot (x : V → ℤ) y, by rw [prod, ite_eq_right hxy]; push_cast; ring⟩
      one := fun x => ?_
      ww := ?_
      frame := fun c hc => ?_
      cen := fun c hc => ?_
      trace := ?_ }
  · have := self x
    have nn : 0 ≤ ⟪(2 : ℝ) • vec s p x, (2 : ℝ) • vec s p x⟫ := real_inner_self_nonneg
    rw [this, sub_nonneg, le_div_iff₀ (h.pos x x.2)] at nn
    rw [le_div_iff₀ (by linarith)]; linarith
  · rw [real_inner_comm, frame _ (Submodule.smul_mem _ _ h.ctr_mem)]
    have a := (sp0 x).ne'
    have c := sl0.ne'
    simp only [scl, ctr, PiLp.smul_apply, smul_eq_mul, ← hn, ← hl]
    field_simp
  · rw [real_inner_smul_left, real_inner_smul_right]
    have : ⟪ctr s p, ctr s p⟫ = 4 / l := by
      simp only [PiLp.inner_apply, ctr, RCLike.inner_apply, conj_trivial, ← hn, ← hl]
      have e : ∀ x : s, 2 / Real.sqrt l * Real.sqrt (p x) * (2 / Real.sqrt l * Real.sqrt (p x))
          = 4 / l * p x := by
        intro x
        have c := sl0.ne'
        calc _ = 4 / (Real.sqrt l * Real.sqrt l) * (Real.sqrt (p x) * Real.sqrt (p x)) := by
              field_simp; ring
          _ = _ := by rw [sl, sp]
      rw [sum_congr rfl fun x _ => e x, ← mul_sum, tot, mul_one]
    rw [this, hl]
    have : n ≠ 0 := by linarith
    field_simp; ring
  · rw [PiLp.inner_apply, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [frame c hc x, mul_pow, ← mul_assoc, scl2]
    simp only [RCLike.inner_apply, conj_trivial]; ring
  · rw [PiLp.inner_apply, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    rw [frame c hc x, ← mul_assoc, sclp]
    simp only [RCLike.inner_apply, conj_trivial, PiLp.smul_apply, smul_eq_mul, ctr, ← hn, ← hl]
    have c := sl0.ne'
    have : Real.sqrt l ^ 2 = l := Real.sq_sqrt l0.le
    field_simp
    rw [this]; ring
  · have e : ∀ x : s, p x * ⟪(2 : ℝ) • vec s p x, (2 : ℝ) • vec s p x⟫ = l - n * p x := by
      intro x
      have := (h.pos x x.2).ne'
      rw [self]; field_simp
    rw [sum_congr rfl fun x _ => e x, sum_sub_distrib, ← mul_sum, tot, sum_const, card_univ,
      Fintype.card_coe, nsmul_eq_mul]
    have hk' : (s.card : ℝ) + 1 ≤ n + k := by rw [hn]; exact_mod_cast hk
    have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    nlinarith

/-- **Main theorem.** If a boundary law on `n ≥ 2` sites uses at most `n + k - 1` patterns, then
`n` is at most `grow k`, a number that depends only on `k`. -/
theorem IsBoundaryLaw.grow (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V) {k : ℕ} (k1 : 1 ≤ k)
    (hk : s.card + 1 ≤ Fintype.card V + k) : Fintype.card V ≤ grow k := by
  exact_mod_cast (h.sys hV k1 hk).bound

/-- `S n ≥ n + k` for all even `n` above `grow k`. -/
theorem S_grow {k m : ℕ} (k1 : 1 ≤ k) (hm : 1 ≤ m) (hn : PVGEight.grow k < 2 * m) :
    2 * m + k ≤ S (2 * m) := by
  obtain ⟨s, p, hp, hc⟩ : HasLaw (Fin (2 * m)) (S (2 * m)) :=
    Nat.sInf_mem (s := {k | HasLaw (Fin (2 * m)) k}) (hasLaw_even hm)
  by_contra hlt
  have := hp.grow (by rw [Fintype.card_fin]; omega) k1 (by rw [Fintype.card_fin]; omega)
  rw [Fintype.card_fin] at this
  omega

/-- The difference `S n - n` tends to infinity along the even numbers. -/
theorem tendsto_S_sub : Tendsto (fun m : ℕ => S (2 * m) - 2 * m) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [eventually_ge_atTop (PVGEight.grow (b + 1) + 1)] with m hm
  have := S_grow (k := b + 1) (m := m) (by omega) (by omega) (by omega)
  omega

end PVGEight
