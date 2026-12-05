import LeanCheck.TwoPrimesLowerDim

/-!
# TwoPrimes: solutions for arbitrary targets, the common engine

`Sol l θ C R Y ξ` says that every `l i ^ n i * ξ`, with `n i = ⌊Y / log (l i)⌋`, is within
`C * exp (-(R - 1) Y)` of `θ i (n i)` modulo one, and `Wset` is the set of the `ξ` for which this
holds for arbitrarily large `Y`.

* `engine_dim` — if at the heights `Y k` there are balls of radius `ρ k` of solutions whose centres
  come within `w k` of every point, and `2 w k < ρ k ^ d`, then `Wset` (without the rationals) has
  Hausdorff dimension at least `d`;
* `engine_residual` — if moreover `w k → 0`, then `Wset` is residual.

The mass transference principle is the **hypothesis** `MassTransference`, used in `engine_dim` only.
-/

namespace TwoPrimesFlag

open Finset Real Filter MeasureTheory TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio
open scoped ENNReal NNReal Topology

variable {s : ℕ}

/-- The exponent of the base `i` at the height `Y`. -/
noncomputable def expAt (l : Fin s → ℕ) (Y : ℝ) (i : Fin s) : ℕ := ⌊Y / log (l i)⌋₊

/-- `ξ` satisfies at the height `Y`, with the constant `C`, all the inequalities for the targets. -/
def Sol (l : Fin s → ℕ) (θ : Fin s → ℕ → ℝ) (C R Y ξ : ℝ) : Prop :=
  ∀ i, ∃ z : ℤ, |(l i : ℝ) ^ expAt l Y i * ξ - θ i (expAt l Y i) - z| ≤ C * exp (-((R - 1) * Y))

/-- The numbers which are solutions for arbitrarily large heights. -/
def Wset (l : Fin s → ℕ) (θ : Fin s → ℕ → ℝ) (C R : ℝ) : Set ℝ :=
  {ξ | ∀ Y0 : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧ Sol l θ C R Y ξ}

/-- Balls of solutions around centres which come close to every point give dimension. -/
theorem engine_dim (hMT : MassTransference) (l : Fin s → ℕ) (θ : Fin s → ℕ → ℝ) (C R : ℝ)
    (Y : ℕ → ℝ) (hY : ∀ k : ℕ, (k : ℝ) ≤ Y k) (c : ℕ → ℝ → ℝ) (w ρ : ℕ → ℝ)
    (hw : ∀ k, 0 < w k) (hwt : Tendsto w atTop (𝓝 0)) (hρ : ∀ k, 0 < ρ k)
    (hρt : Tendsto ρ atTop (𝓝 0))
    (hnear : ∀ᶠ k in atTop, ∀ z : ℝ, |z - c k z| ≤ w k)
    (hsol : ∀ᶠ k in atTop, ∀ z t : ℝ, |t - c k z| < ρ k → Sol l θ C R (Y k) t)
    (d : ℝ) (hd0 : 0 < d) (hd1 : d < 1) (hwr : ∀ᶠ k in atTop, 2 * w k < ρ k ^ d) :
    ENNReal.ofReal d ≤ dimH (Wset l θ C R ∩ {y | Irrational y}) := by
  classical
  set N : ℕ → ℤ := fun k => ⌈((k : ℝ) + 1) / w k⌉ with hN
  set F : ℕ → Finset ℝ := fun k =>
    (Finset.Icc (-(N k)) (N k)).image fun j : ℤ => c k ((j : ℝ) * w k) with hF
  have hN0 : ∀ k, 0 ≤ N k := fun k =>
    Int.ceil_nonneg (div_nonneg (by positivity) (hw k).le)
  have hne : ∀ᶠ k in atTop, (F k).Nonempty := Eventually.of_forall fun k => by
    refine ⟨c k (((0 : ℤ) : ℝ) * w k), mem_image.2 ⟨0, Finset.mem_Icc.2 ⟨?_, hN0 k⟩, rfl⟩⟩
    have := hN0 k
    omega
  have hfull : ∀ᵐ y : ℝ, ∀ᶠ k in atTop, ∃ x ∈ F k, |y - x| < ρ k ^ d := by
    refine Eventually.of_forall fun y => ?_
    have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
    filter_upwards [hnear, hwr, hnat.eventually_ge_atTop |y|,
      hwt.eventually_le_const (show (0 : ℝ) < 1 by norm_num)] with k h1 h2 h3 h4
    set j : ℤ := ⌊y / w k⌋ with hj
    have hwk := hw k
    have hj1 : (j : ℝ) * w k ≤ y := by
      have := Int.floor_le (y / w k)
      rw [le_div_iff₀ hwk] at this
      exact this
    have hj2 : y < ((j : ℝ) + 1) * w k := by
      have := Int.lt_floor_add_one (y / w k)
      rw [div_lt_iff₀ hwk] at this
      exact this
    have hjN : -(N k) ≤ j ∧ j ≤ N k := by
      have hb : |y / w k| ≤ (k : ℝ) / w k := by
        rw [abs_div, abs_of_pos hwk]
        exact div_le_div_of_nonneg_right h3 hwk.le
      have hb' := abs_le.1 hb
      have hk1 : (k : ℝ) / w k + 1 ≤ ((k : ℝ) + 1) / w k := by
        rw [add_div]
        have : 1 ≤ 1 / w k := by rw [le_div_iff₀ hwk, one_mul]; exact h4
        linarith
      have hc := Int.le_ceil (((k : ℝ) + 1) / w k)
      have f1 := Int.floor_le (y / w k)
      have f2 := Int.lt_floor_add_one (y / w k)
      constructor
      · have : (-(N k) : ℝ) ≤ (j : ℝ) := by
          simp only [hN, hj]
          linarith [hb'.1]
        exact_mod_cast this
      · have : (j : ℝ) ≤ (N k : ℝ) := by
          simp only [hN, hj]
          linarith [hb'.2]
        exact_mod_cast this
    refine ⟨c k ((j : ℝ) * w k), mem_image.2 ⟨j, Finset.mem_Icc.2 hjN, rfl⟩, ?_⟩
    have h5 : |y - (j : ℝ) * w k| ≤ w k := by
      rw [abs_le]
      constructor <;> linarith
    have h6 := h1 ((j : ℝ) * w k)
    have h7 := abs_sub_le y ((j : ℝ) * w k) (c k ((j : ℝ) * w k))
    linarith
  refine dim_of_heights hMT F ρ hρ hρt d hd0 hd1 (Wset l θ C R) hne hfull fun y hy Y0 => ?_
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  obtain ⟨k, ⟨x, hx, hyx⟩, hk1, hk2⟩ :=
    (hy.and_eventually ((hnat.eventually_ge_atTop Y0).and hsol)).exists
  obtain ⟨j, _, rfl⟩ := mem_image.1 hx
  exact ⟨Y k, le_trans hk1 (hY k), hk2 _ y hyx⟩

/-- The same balls make the set of the solutions residual. -/
theorem engine_residual (l : Fin s → ℕ) (θ : Fin s → ℕ → ℝ) (C R : ℝ)
    (Y : ℕ → ℝ) (hY : ∀ k : ℕ, (k : ℝ) ≤ Y k) (c : ℕ → ℝ → ℝ) (w ρ : ℕ → ℝ)
    (hwt : Tendsto w atTop (𝓝 0)) (hρ : ∀ k, 0 < ρ k)
    (hnear : ∀ᶠ k in atTop, ∀ z : ℝ, |z - c k z| ≤ w k)
    (hsol : ∀ᶠ k in atTop, ∀ z t : ℝ, |t - c k z| < ρ k → Sol l θ C R (Y k) t) :
    Wset l θ C R ∈ residual ℝ := by
  classical
  obtain ⟨K, hK⟩ := eventually_atTop.1 hsol
  set U : ℕ → Set ℝ := fun n =>
    ⋃ k, ⋃ (_ : max n K ≤ k), ⋃ z : ℝ, Metric.ball (c k z) (ρ k) with hU
  have hUo : ∀ n, IsOpen (U n) := fun n =>
    isOpen_iUnion fun k => isOpen_iUnion fun _ => isOpen_iUnion fun _ => Metric.isOpen_ball
  have hUd : ∀ n, Dense (U n) := by
    intro n
    rw [Metric.dense_iff]
    intro y r hr
    obtain ⟨k, hk1, hk2, hk3⟩ := ((eventually_ge_atTop (max n K)).and
      (hnear.and (hwt.eventually_lt_const hr))).exists
    refine ⟨c k y, ?_, ?_⟩
    · rw [Metric.mem_ball, dist_comm, Real.dist_eq]
      exact lt_of_le_of_lt (hk2 y) hk3
    · exact Set.mem_iUnion.2 ⟨k, Set.mem_iUnion.2 ⟨hk1, Set.mem_iUnion.2
        ⟨y, Metric.mem_ball_self (hρ k)⟩⟩⟩
  have h1 : (⋂ n, U n) ∈ residual ℝ :=
    countable_iInter_mem.2 fun n => residual_of_dense_open (hUo n) (hUd n)
  refine Filter.mem_of_superset h1 fun y hy Y0 => ?_
  obtain ⟨n, hn⟩ := exists_nat_ge Y0
  have hyn := Set.mem_iInter.1 hy n
  obtain ⟨k, hk⟩ := Set.mem_iUnion.1 hyn
  obtain ⟨hk1, hk2⟩ := Set.mem_iUnion.1 hk
  obtain ⟨z, hz⟩ := Set.mem_iUnion.1 hk2
  rw [Metric.mem_ball, Real.dist_eq] at hz
  refine ⟨Y k, ?_, hK k (le_trans (le_max_right _ _) hk1) z y hz⟩
  have h2 : (n : ℝ) ≤ (k : ℝ) := by exact_mod_cast le_trans (le_max_left _ _) hk1
  exact le_trans hn (le_trans h2 (hY k))

end TwoPrimesFlag
