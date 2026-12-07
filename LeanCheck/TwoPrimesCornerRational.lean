import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Algebra.Order.Round
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination

/-!
# TwoPrimes: rational targets at the corner, the elementary parts

Two parts of TwoPrimesVI (rational targets at the ratio `R = 2 - λ`).

* `cornerF μ δ = e^{μ δ} + e^{(μ-1) δ}` is the size `F` of `(a + b) e^{-(1-λ) y}` at the left end of a stretch.
  It is strictly smaller than the larger of its two end values on the open interval (the strict endpoint-maximum inequality, proved from the convexity of the exponential), and
  the dichotomy for the critical constants `k / F(δ_n)` holds when the offsets `δ_n` are dense: if
  `C ≤ k / M` no stretch has a solution, and if `k / M < C` there are arbitrarily late stretches whose room
  is at least `(C - k / M) / 2`.  The density of the offsets in their classes is a hypothesis here.
* `free_base`: if `P` is coprime to `g`, the points `x + k / g` make `P ξ - θ` as small as `1 / (2 g)` modulo
  `1`; this is why a third base coprime to the common factor does not restrict the solutions of the pair.

No cited theorem is used.
-/

namespace TwoPrimesFlag

noncomputable def cornerF (μ δ : ℝ) : ℝ := Real.exp (μ * δ) + Real.exp ((μ - 1) * δ)

theorem cornerF_pos (μ δ : ℝ) : 0 < cornerF μ δ := by
  unfold cornerF
  positivity

theorem cornerF_continuous (μ : ℝ) : Continuous (cornerF μ) := by
  unfold cornerF
  fun_prop

/-- Convexity of the exponential along `0 ≤ t ≤ 1`. -/
theorem exp_mul_le (c L t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    Real.exp (c * (t * L)) ≤ (1 - t) + t * Real.exp (c * L) := by
  have h := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (c * L)) (show 0 ≤ 1 - t by linarith) ht0
    (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  have e : c * (t * L) = t * (c * L) := by ring
  rw [e]
  exact h

/-- Strict convexity, for `c ≠ 0` and `L ≠ 0`, along `0 < t < 1`. -/
theorem exp_mul_lt (c L t : ℝ) (hc : c ≠ 0) (hL : L ≠ 0) (ht0 : 0 < t) (ht1 : t < 1) :
    Real.exp (c * (t * L)) < (1 - t) + t * Real.exp (c * L) := by
  have hne : (0 : ℝ) ≠ c * L := by
    intro h
    rcases mul_eq_zero.mp h.symm with h' | h'
    · exact hc h'
    · exact hL h'
  have h := strictConvexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (c * L)) hne
    (show 0 < 1 - t by linarith) ht0 (by ring)
  simp only [smul_eq_mul, mul_zero, zero_add, Real.exp_zero, mul_one] at h
  have e : c * (t * L) = t * (c * L) := by ring
  rw [e]
  exact h

/-- On the open interval `cornerF` is strictly below the larger of its end values. -/
theorem cornerF_lt_max (μ L δ : ℝ) (hL : 0 < L) (h0 : 0 < δ) (hδ : δ < L) :
    cornerF μ δ < max (cornerF μ 0) (cornerF μ L) := by
  set t : ℝ := δ / L with ht
  have ht0 : 0 < t := div_pos h0 hL
  have ht1 : t < 1 := by rw [ht, div_lt_one hL]; exact hδ
  have hδt : δ = t * L := by rw [ht]; field_simp
  have hL' : L ≠ 0 := hL.ne'
  have hA : Real.exp (μ * δ) ≤ (1 - t) + t * Real.exp (μ * L) := by
    rw [hδt]; exact exp_mul_le μ L t ht0.le ht1.le
  have hB : Real.exp ((μ - 1) * δ) ≤ (1 - t) + t * Real.exp ((μ - 1) * L) := by
    rw [hδt]; exact exp_mul_le (μ - 1) L t ht0.le ht1.le
  have hstrict : Real.exp (μ * δ) + Real.exp ((μ - 1) * δ) <
      ((1 - t) + t * Real.exp (μ * L)) + ((1 - t) + t * Real.exp ((μ - 1) * L)) := by
    by_cases hμ : μ = 0
    · have hc : (μ - 1) ≠ 0 := by rw [hμ]; norm_num
      have := exp_mul_lt (μ - 1) L t hc hL' ht0 ht1
      rw [← hδt] at this
      linarith
    · have := exp_mul_lt μ L t hμ hL' ht0 ht1
      rw [← hδt] at this
      linarith
  have hconv : cornerF μ δ < (1 - t) * cornerF μ 0 + t * cornerF μ L := by
    unfold cornerF at *
    simp only [mul_zero, Real.exp_zero]
    nlinarith
  have hmax : (1 - t) * cornerF μ 0 + t * cornerF μ L ≤ max (cornerF μ 0) (cornerF μ L) := by
    have h1 : cornerF μ 0 ≤ max (cornerF μ 0) (cornerF μ L) := le_max_left _ _
    have h2 : cornerF μ L ≤ max (cornerF μ 0) (cornerF μ L) := le_max_right _ _
    nlinarith
  linarith

/-- The dichotomy for the critical constants `k / F(δ_n)` of the stretches at the corner. -/
theorem corner_dichotomy (μ L k : ℝ) (hL : 0 < L) (hk : 0 < k) (δ : ℕ → ℝ)
    (hδ : ∀ n, 0 < δ n ∧ δ n < L)
    (hdense : ∀ x ∈ Set.Icc (0 : ℝ) L, ∀ ε > 0, ∀ N : ℕ, ∃ n ≥ N, |δ n - x| < ε) (C : ℝ) :
    (C ≤ k / max (cornerF μ 0) (cornerF μ L) → ∀ n, C < k / cornerF μ (δ n)) ∧
    (k / max (cornerF μ 0) (cornerF μ L) < C → ∀ N : ℕ, ∃ n ≥ N,
      (C - k / max (cornerF μ 0) (cornerF μ L)) / 2 ≤ C - k / cornerF μ (δ n)) := by
  set M := max (cornerF μ 0) (cornerF μ L) with hM
  have hM0 : 0 < M := lt_of_lt_of_le (cornerF_pos μ 0) (le_max_left _ _)
  constructor
  · intro hC n
    have hlt : cornerF μ (δ n) < M := cornerF_lt_max μ L (δ n) hL (hδ n).1 (hδ n).2
    have hpos := cornerF_pos μ (δ n)
    have : k / M < k / cornerF μ (δ n) := div_lt_div_of_pos_left hk hpos hlt
    linarith
  · intro hC N
    -- an endpoint `e` with `cornerF μ e = M`
    obtain ⟨e, heI, hfe⟩ : ∃ e ∈ Set.Icc (0 : ℝ) L, cornerF μ e = M := by
      rcases max_choice (cornerF μ 0) (cornerF μ L) with h | h
      · exact ⟨0, ⟨le_rfl, hL.le⟩, by rw [hM, h]⟩
      · exact ⟨L, ⟨hL.le, le_rfl⟩, by rw [hM, h]⟩
    set ρ : ℝ := (C - k / M) / 2 with hρ
    have hρ0 : 0 < ρ := by rw [hρ]; linarith
    have hkM : 0 < k / M := div_pos hk hM0
    -- `M' = k / (k / M + ρ)` is below `M`
    set M' : ℝ := k / (k / M + ρ) with hM'
    have hden : 0 < k / M + ρ := by linarith
    have hM'lt : M' < M := by
      rw [hM', div_lt_iff₀ hden]
      have : k = (k / M) * M := by field_simp
      nlinarith
    -- continuity at `e`
    have hcont := (cornerF_continuous μ).continuousAt (x := e)
    rw [Metric.continuousAt_iff] at hcont
    obtain ⟨ε, hε, hεf⟩ := hcont (M - M') (by linarith)
    obtain ⟨n, hnN, hn⟩ := hdense e heI ε hε N
    have hfn : M' < cornerF μ (δ n) := by
      have := hεf (by rw [Real.dist_eq]; exact hn)
      rw [Real.dist_eq, hfe] at this
      have := (abs_lt.mp this).1
      linarith
    have hpos := cornerF_pos μ (δ n)
    have hM'pos : 0 < M' := div_pos hk hden
    have hdiv : k / cornerF μ (δ n) < k / M' := div_lt_div_of_pos_left hk hM'pos hfn
    have hk' : k / M' = k / M + ρ := by
      rw [hM']; field_simp
    refine ⟨n, hnN, ?_⟩
    linarith [hρ]

/-- If `P` is coprime to `g`, some `k` makes `P (x + k / g) - θ` at most `1 / (2 g)` from an integer. -/
theorem free_base (P g : ℕ) (hg : 0 < g) (hP : Nat.Coprime P g) (x θ : ℝ) :
    ∃ k z : ℤ, |(P : ℝ) * (x + (k : ℝ) / g) - θ - z| ≤ 1 / (2 * g) := by
  have hg' : (0 : ℝ) < g := by exact_mod_cast hg
  obtain ⟨u, v, huv⟩ := Nat.isCoprime_iff_coprime.mpr hP
  set j : ℤ := round ((g : ℝ) * (θ - P * x)) with hj
  refine ⟨j * u, -(j * v), ?_⟩
  have huvR : (u : ℝ) * P + v * g = 1 := by
    have := congrArg (Int.cast : ℤ → ℝ) huv
    push_cast at this
    exact this
  have hPk : (P : ℝ) * ((j * u : ℤ) : ℝ) = j - j * v * g := by
    push_cast
    linear_combination (j : ℝ) * huvR
  have hE : (P : ℝ) * (x + ((j * u : ℤ) : ℝ) / g) - θ - ((-(j * v) : ℤ) : ℝ) =
      -((g * (θ - P * x) - j) / g) := by
    have : (P : ℝ) * (((j * u : ℤ) : ℝ) / g) = (j - j * v * g) / g := by
      rw [← hPk]; ring
    push_cast
    field_simp
    push_cast at hPk
    nlinarith [hPk]
  rw [hE, abs_neg, abs_div, abs_of_pos hg']
  have hr : |(g : ℝ) * (θ - P * x) - j| ≤ 1 / 2 := by
    rw [hj]; exact abs_sub_round _
  rw [div_le_div_iff₀ hg' (by positivity)]
  nlinarith [hr]

end TwoPrimesFlag
