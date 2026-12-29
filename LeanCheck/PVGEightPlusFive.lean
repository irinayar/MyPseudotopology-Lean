import LeanCheck.PVGEightBridge
import LeanCheck.PVGEightFrame

/-!
# At least `n + 5` patterns when `4 ∣ n` and `n ≥ 16`

Main results:
* `IsBoundaryLaw.lower_five`: a boundary law on `n` sites uses at least `n + 5` patterns if
  `4 ∣ n` and `n ≥ 16`;
* `S_sixteen'`, `S_twenty'`, `S_twentyfour'`, `S_twentyeight'`: the resulting bounds for
  16, 20, 24 and 28 sites.
-/

open Finset Module

namespace PVGEight

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {s : Finset (V → ℤ)} {p : (V → ℤ) → ℝ}

local notation "⟪" x ", " y "⟫" => inner ℝ x y

omit [DecidableEq V] in
theorem IsBoundaryLaw.scl_sq (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V) (x : s) :
    scl V p x ^ 2 = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) / (4 * p x) := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have l0 : (0 : ℝ) < (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  rw [scl, div_pow, div_pow, Real.sq_sqrt l0.le, Real.sq_sqrt (h.pos x x.2).le, div_div]
  norm_num

/-- The products of the vectors. -/
theorem IsBoundaryLaw.vec_prod (h : IsBoundaryLaw s p) (hV : 2 ≤ Fintype.card V) (x y : s) :
    ⟪vec s p x, vec s p y⟫
      = (if x = y then (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) / (4 * p x) else 0)
        - (dot (x : V → ℤ) y : ℝ) / 4 := by
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have l0 : (0 : ℝ) < (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  have px := Real.sqrt_pos.mpr (h.pos x x.2)
  have py := Real.sqrt_pos.mpr (h.pos y y.2)
  have e : scl V p y * scl V p x * (Real.sqrt (p x) * Real.sqrt (p y))
      = (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) / 4 := by
    have := Real.sq_sqrt l0.le
    set w := Real.sqrt ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) with hw
    rw [← this]
    simp only [scl, ← hw]
    field_simp; ring
  rw [vec_inner y (h.vec_mem hV x)]
  simp only [vec]
  set l := (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) with hl
  have e2 : scl V p y * (scl V p x * (Real.sqrt (p x) * Real.sqrt (p y) * (dot (x : V → ℤ) y : ℝ) / l))
      = (dot (x : V → ℤ) y : ℝ) / 4 := by
    have : scl V p y * (scl V p x * (Real.sqrt (p x) * Real.sqrt (p y) * (dot (x : V → ℤ) y : ℝ) / l))
        = scl V p y * scl V p x * (Real.sqrt (p x) * Real.sqrt (p y))
          * ((dot (x : V → ℤ) y : ℝ) / l) := by ring
    rw [this, e]; field_simp
  by_cases hxy : x = y
  · subst hxy
    rw [ite_eq_left rfl, ite_eq_left rfl, mul_sub, mul_sub, e2, ← h.scl_sq hV x]; ring
  · rw [ite_eq_right hxy, ite_eq_right (Ne.symm hxy), mul_sub, mul_sub, e2]; ring

/-- A law with `n + 4` patterns gives a frame. -/
theorem IsBoundaryLaw.frame (h : IsBoundaryLaw s p) {ν : ℕ} (hν : 0 < ν)
    (hn : Fintype.card V = 4 * ν) (hs : s.card = 4 * ν + 4) :
    Frame ν (fun x : s => (⟨vec s p x, h.vec_mem (by omega) x⟩ : rel s p)) ⟨ctr s p, h.ctr_mem⟩ := by
  have hV : 2 ≤ Fintype.card V := by omega
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  have n0 : (0 : ℝ) < ν := by exact_mod_cast hν
  have hnr : (Fintype.card V : ℝ) = 4 * ν := by exact_mod_cast hn
  have l0 : (0 : ℝ) < (Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1) :=
    div_pos (by linarith) (by linarith)
  have W : ∀ x : s, wt ν (fun x : s => (⟨vec s p x, h.vec_mem hV x⟩ : rel s p)) x
      * scl V p x ^ 2 = 1 := by
    intro x
    have px := h.pos x x.2
    show 1 / ((ν : ℝ) + ⟪vec s p x, vec s p x⟫) * _ = 1
    rw [h.vec_prod hV, ite_eq_left rfl, h.dot_self x.2, h.scl_sq hV, Int.cast_natCast, hnr]
    have : (ν : ℝ) + (4 * ν / (4 * ν - 1) / (4 * p x) - 4 * ν / 4) = 4 * ν / (4 * ν - 1) / (4 * p x) := by
      ring
    rw [this]
    rw [hnr] at l0
    exact one_div_mul_cancel (by positivity)
  refine ⟨fun x y hxy => ?_, fun v w => ?_, fun x => ?_, ?_, ?_, fun A hA hc => ?_⟩
  · obtain ⟨z, hz⟩ := h.dot_dvd ⟨ν, hn⟩ hV x.2 y.2
    refine ⟨-z, ?_⟩
    show ⟪vec s p x, vec s p y⟫ = _
    rw [h.vec_prod hV, ite_eq_right hxy, hz]; push_cast; ring
  · show ∑ x : s, ⟪(v : EuclideanSpace ℝ s), vec s p x⟫ * ⟪(w : EuclideanSpace ℝ s), vec s p x⟫ * _
      = ⟪(v : EuclideanSpace ℝ s), w⟫
    rw [PiLp.inner_apply]
    refine sum_congr rfl fun x _ => ?_
    rw [vec_inner x v.2, vec_inner x w.2]
    simp only [RCLike.inner_apply, conj_trivial]
    linear_combination ((v : EuclideanSpace ℝ s) x * (w : EuclideanSpace ℝ s) x) * W x
  · show ⟪vec s p x, ctr s p⟫ = 1
    rw [real_inner_comm, vec_inner x h.ctr_mem]
    simp only [ctr, scl]
    have px := Real.sqrt_pos.mpr (h.pos x x.2)
    have pl := Real.sqrt_pos.mpr l0
    field_simp
  · show ⟪ctr s p, ctr s p⟫ = _
    have e : ∀ y : s, ctr s p y * ctr s p y
        = 4 / ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1)) * p y := by
      intro y
      simp only [ctr]
      have a := Real.sq_sqrt l0.le
      have b := Real.sq_sqrt (h.pos y y.2).le
      have pl := Real.sqrt_pos.mpr l0
      set w := Real.sqrt ((Fintype.card V : ℝ) / ((Fintype.card V : ℝ) - 1))
      rw [← a]
      nth_rewrite 3 [← b]
      field_simp; ring
    rw [PiLp.inner_apply]
    simp only [RCLike.inner_apply, conj_trivial]
    rw [sum_congr rfl fun y _ => e y, ← mul_sum, sum_coe_sort s p, h.total, hnr]
    have : (4 * (ν : ℝ) - 1) ≠ 0 := by rw [← hnr]; linarith
    field_simp
  · rw [Fintype.card_coe, hs]
  · refine h.clique hn hν A (fun x hx y hy hxy => ?_) hc
    have := hA x hx y hy hxy
    change ⟪vec s p x, vec s p y⟫ = 1 at this
    rw [h.vec_prod hV, ite_eq_right hxy] at this
    have : (dot (x : V → ℤ) y : ℝ) = -4 := by linarith
    exact_mod_cast this

/-- **Main theorem.** If `4 ∣ n` and `n ≥ 16`, a boundary law on `n` sites uses at least
`n + 5` patterns. -/
theorem IsBoundaryLaw.lower_five (h : IsBoundaryLaw s p) (h4 : 4 ∣ Fintype.card V)
    (h16 : 16 ≤ Fintype.card V) : Fintype.card V + 5 ≤ s.card := by
  by_contra hc
  have := h.lower_four_strong h4 (by omega)
  obtain ⟨ν, hν⟩ := h4
  have f := h.frame (ν := ν) (by omega) hν (by omega)
  have r := h.rel_finrank (by omega)
  exact frame_false f (by omega) (by omega)

theorem S_lower_five {n k : ℕ} (h : HasLaw (Fin n) k) (h4 : 4 ∣ n) (h16 : 16 ≤ n) :
    n + 5 ≤ S n := by
  obtain ⟨s, p, hp, hc⟩ : HasLaw (Fin n) (S n) := Nat.sInf_mem (s := {k | HasLaw (Fin n) k}) ⟨k, h⟩
  have := hp.lower_five (by simpa using h4) (by simpa using h16)
  rw [Fintype.card_fin] at this; omega

theorem S_sixteen' : 21 ≤ S 16 ∧ S 16 ≤ 26 :=
  ⟨S_lower_five hasLaw_16 (by norm_num) (by norm_num), S_le hasLaw_16⟩
theorem S_twenty' : 25 ≤ S 20 ∧ S 20 ≤ 30 :=
  ⟨S_lower_five hasLaw_20 (by norm_num) (by norm_num), S_le hasLaw_20⟩
theorem S_twentyfour' : 29 ≤ S 24 ∧ S 24 ≤ 34 :=
  ⟨S_lower_five hasLaw_24 (by norm_num) (by norm_num), S_le hasLaw_24⟩
theorem S_twentyeight' : 33 ≤ S 28 ∧ S 28 ≤ 38 :=
  ⟨S_lower_five hasLaw_28 (by norm_num) (by norm_num), S_le hasLaw_28⟩

end PVGEight
