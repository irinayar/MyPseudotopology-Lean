import LeanCheck.TwoPrimesMoreChanges

/-!
# TwoPrimes: the linear forms for the theorem on few changes

The coordinate forms of the vectors `(γ, u)`, and the relations when not all `γ` vanish.
-/

namespace TwoPrimesFlag

open Finset Real Filter TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

variable {s h : ℕ}

/-- The coordinate of `γ i`. -/
noncomputable def pfF (s h : ℕ) (i : Fin s) : (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj (Fin.castAdd h i)

/-- The coordinate of `u t`. -/
noncomputable def pgF (s h : ℕ) (t : Fin h) : (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ :=
  LinearMap.proj (Fin.natAdd s t)

/-- The sum of the terms of the base `i`. -/
noncomputable def pthF (bs : Fin h → Fin s) (θ : Fin h → ℚ) (i : Fin s) :
    (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ :=
  ∑ t ∈ univ.filter (fun t => bs t = i), θ t • pgF s h t

/-- The form whose value is the difference of the later approximations of `i` and `j`. -/
noncomputable def FlF (bs : Fin h → Fin s) (θ : Fin h → ℚ) (i j : Fin s) :
    (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ :=
  pfF s h i - pfF s h j + pthF bs θ i - pthF bs θ j

/-- The span of the forms of the `u` on `W`. -/
noncomputable def Hsp (s h : ℕ) (W : Submodule ℚ (Fin (s + h) → ℚ)) :
    Submodule ℚ (Module.Dual ℚ W) :=
  Submodule.span ℚ (Set.range fun t => (pgF s h t).comp W.subtype)

/-- When never all `γ` vanish, every relation among the `γ` and `u` has coefficients of the `γ`
with sum zero. -/
lemma ones_mem (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 0 < s) (L : ℕ) (hL : L ≠ 0) (P : ℝ)
    (hP0 : 0 ≤ P) (D : ℕ → ℕ) (hD0 : ∀ n, D n ≠ 0) (γ : ℕ → Fin s → ℚ) (u : ℕ → Fin h → ℚ)
    (x : ℕ → Fin s → ℤ) (y : ℕ → Fin h → ℤ) (M : Set ℕ) (hMi : M.Infinite)
    (hxq : ∀ n i, (x n i : ℚ) = (D n : ℚ) * (L : ℚ) * γ n i)
    (hyq : ∀ n ∈ M, ∀ t, (y n t : ℚ) = (D n : ℚ) * (L : ℚ) * u n t)
    (c0 w : ℕ → ℝ) (hc00 : ∀ n, 0 ≤ c0 n) (hwt : Tendsto w atTop atTop)
    (hγclose : ∀ n i j, |(γ n i : ℝ) - γ n j| ≤ 2 * P * exp (-(c0 n + w n)))
    (huc : ∀ n ∈ M, ∀ t, |(u n t : ℝ)| ≤ exp (-(c0 n + w n)))
    (hγlat : ∀ n i, InLat (L * l i ^ ⌊c0 n / log (l i)⌋₊) (γ n i))
    (hnz : ∀ n ∈ M, ∃ i, γ n i ≠ 0) :
    Fin.append (fun _ : Fin s => (1 : ℚ)) (fun _ : Fin h => (0 : ℚ))
      ∈ spanW (fun n => Fin.append (x n) (y n)) M := by
  classical
  set v : ℕ → Fin (s + h) → ℤ := fun n => Fin.append (x n) (y n) with hv
  set i0 : Fin s := ⟨0, hs⟩ with hi0
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hDL : ∀ n, (D n : ℚ) * (L : ℚ) ≠ 0 := fun n =>
    mul_ne_zero (by exact_mod_cast hD0 n) (by exact_mod_cast hL)
  have hvx : ∀ n i, v n (Fin.castAdd h i) = x n i := fun n i => by
    simp only [hv, Fin.append_left]
  have hvy : ∀ n t, v n (Fin.natAdd s t) = y n t := fun n t => by
    simp only [hv, Fin.append_right]
  intro c hc
  set cs : Fin s → ℚ := fun i => c (Fin.castAdd h i) with hcs
  set cu : Fin h → ℚ := fun t => c (Fin.natAdd s t) with hcu
  have hgoal : ∑ j, c j * (Fin.append (fun _ : Fin s => (1 : ℚ)) (fun _ : Fin h => (0 : ℚ))) j
      = ∑ i, cs i := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right, mul_one, mul_zero, sum_const_zero, add_zero, hcs]
  rw [hgoal]
  by_contra hsum
  have hrel : ∀ n ∈ M, (∑ i, cs i * γ n i) + ∑ t, cu t * u n t = 0 := by
    intro n hn
    have h1 := hc n hn
    rw [Fin.sum_univ_add] at h1
    simp only [hvx, hvy, hxq, hyq n hn] at h1
    have h2 : ((D n : ℚ) * L) * ((∑ i, cs i * γ n i) + ∑ t, cu t * u n t) = 0 := by
      rw [mul_add, mul_sum, mul_sum, ← h1]
      congr 1
      · exact sum_congr rfl fun i _ => by simp only [hcs]; ring
      · exact sum_congr rfl fun t _ => by simp only [hcu]; ring
    exact (mul_eq_zero.1 h2).resolve_left (hDL n)
  set σ : ℝ := |((∑ i, cs i : ℚ) : ℝ)| with hσ
  have hσ0 : 0 < σ := abs_pos.2 (by exact_mod_cast hsum)
  set Ac : ℝ := ∑ i, |(cs i : ℝ)| with hAc
  set Au : ℝ := ∑ t, |(cu t : ℝ)| with hAu
  have hAc0 : 0 ≤ Ac := sum_nonneg fun _ _ => abs_nonneg _
  have hAu0 : 0 ≤ Au := sum_nonneg fun _ _ => abs_nonneg _
  set Bc : ℝ := (Ac * (2 * P) + Au) / σ + 2 * P with hBc
  have hBc0 : 0 ≤ Bc := by
    have : 0 ≤ (Ac * (2 * P) + Au) / σ :=
      div_nonneg (add_nonneg (mul_nonneg hAc0 (by linarith only [hP0])) hAu0) hσ0.le
    rw [hBc]; linarith only [this, hP0]
  have htend : Tendsto (fun n => exp (-(w n))) atTop (nhds 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp hwt
  have hsmall : ∀ᶠ n in atTop, exp (-(w n)) < 1 / ((Bc + 1) * L) :=
    htend.eventually_lt_const (one_div_pos.2 (mul_pos (by linarith only [hBc0]) hLR))
  obtain ⟨n, hnM, hnsmall⟩ :=
    (Nat.frequently_atTop_iff_infinite.2 hMi |>.and_eventually hsmall).exists
  have hall : ∀ i, |(γ n i : ℝ)| ≤ Bc * exp (-(c0 n + w n)) := by
    intro i
    have h1 : (γ n i0 : ℝ) * ((∑ i, cs i : ℚ) : ℝ)
        = ∑ i, (cs i : ℝ) * ((γ n i0 : ℝ) - γ n i) - ∑ t, (cu t : ℝ) * (u n t : ℝ) := by
      have h2 : ∑ i, (cs i : ℝ) * (γ n i : ℝ) + ∑ t, (cu t : ℝ) * (u n t : ℝ) = 0 := by
        have := congrArg (fun q : ℚ => (q : ℝ)) (hrel n hnM)
        simpa only [Rat.cast_add, Rat.cast_sum, Rat.cast_mul, Rat.cast_zero] using this
      have h3 : ∑ i, (cs i : ℝ) * ((γ n i0 : ℝ) - γ n i)
          = (γ n i0 : ℝ) * ((∑ i, cs i : ℚ) : ℝ) - ∑ i, (cs i : ℝ) * (γ n i : ℝ) := by
        rw [Rat.cast_sum, mul_sum, ← sum_sub_distrib]
        exact sum_congr rfl fun i _ => by ring
      linarith only [h2, h3]
    have h3 : |(γ n i0 : ℝ)| * σ ≤ (Ac * (2 * P) + Au) * exp (-(c0 n + w n)) := by
      rw [hσ, ← abs_mul, h1, add_mul]
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [hAc, sum_mul, sum_mul]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
        rw [abs_mul, mul_assoc]
        exact mul_le_mul_of_nonneg_left (hγclose n i0 i) (abs_nonneg _)
      · rw [hAu, sum_mul]
        refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun t _ => ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (huc n hnM t) (abs_nonneg _)
    have h4 : |(γ n i0 : ℝ)| ≤ (Ac * (2 * P) + Au) * exp (-(c0 n + w n)) / σ :=
      (le_div_iff₀ hσ0).2 h3
    have h5 : |(γ n i : ℝ)| ≤ |(γ n i0 : ℝ)| + 2 * P * exp (-(c0 n + w n)) := by
      have h6 := hγclose n i i0
      have h7 := abs_sub_abs_le_abs_sub (γ n i : ℝ) (γ n i0)
      linarith only [h6, h7]
    have e : Bc * exp (-(c0 n + w n))
        = (Ac * (2 * P) + Au) * exp (-(c0 n + w n)) / σ + 2 * P * exp (-(c0 n + w n)) := by
      rw [hBc]; ring
    linarith only [h4, h5, e]
  have hzero : ∀ i, γ n i = 0 := by
    intro i
    by_contra h0
    have h1 := lattice_low (hl i) hL (hc00 n) (hγlat n i) h0
    have h2 := h1.trans (hall i)
    have h3 : exp (-(c0 n + w n)) = exp (-(c0 n)) * exp (-(w n)) := by
      rw [← exp_add]; congr 1; ring
    rw [h3, div_le_iff₀ hLR] at h2
    have h4 : (1 : ℝ) ≤ Bc * exp (-(w n)) * L := by
      have h5 : exp (-(c0 n)) * 1 ≤ exp (-(c0 n)) * (Bc * exp (-(w n)) * L) := by
        rw [mul_one]
        refine h2.trans (le_of_eq ?_)
        ring
      exact le_of_mul_le_mul_left h5 (exp_pos _)
    have h6 : Bc * exp (-(w n)) * L < 1 := by
      have h7 : exp (-(w n)) * ((Bc + 1) * L) < 1 :=
        (lt_div_iff₀ (mul_pos (by linarith only [hBc0]) hLR)).1 hnsmall
      have h8 : Bc * exp (-(w n)) * L ≤ exp (-(w n)) * ((Bc + 1) * L) := by
        have h9 : 0 ≤ exp (-(w n)) * L := mul_nonneg (exp_pos _).le hLR.le
        have e9 : exp (-(w n)) * ((Bc + 1) * L) = Bc * exp (-(w n)) * L + exp (-(w n)) * L := by
          ring
        rw [e9]
        exact le_add_of_nonneg_right h9
      exact lt_of_le_of_lt h8 h7
    exact absurd h4 (not_le.2 h6)
  obtain ⟨i, hi⟩ := hnz n hnM
  exact hi (hzero i)

end TwoPrimesFlag
