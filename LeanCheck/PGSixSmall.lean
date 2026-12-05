import Mathlib
import LeanCheck.PGSixMetric
import LeanCheck.PGFiveReflect

/-!
# PGsix: the semigroup property in an arbitrary compact group (Lean check)

* `haar_average` : in a compact group with a dense sequence `e` of a countably enumerated subgroup, the averages
  over the points `∑ k i • e i`, `k i < N`, tend to the Haar integral;
* `null_holes` : for a null set `E` of a compact metrizable quotient, countable or not, and weights converging to
  the Haar measure, there are points whose images have closure missing `E` and whose closure contains a given
  fibre;
* `not_semigroup_small_infinite` : if a metrizable quotient `π` makes `π (M)` infinite, null and of cardinality
  less than the continuum, and `{g | π (c g) ∈ π (M)}` has infinite index, there are `p` converging to `0` and `q`
  finer than the vicinity filter with `p + q` not finer than it;
* `not_semigroup_small_finite` : the finite index case, with the covering property of the quotient as a hypothesis;
* `not_semigroup_countable_infinite`, `not_semigroup_countable_finite` : both conclusions for countable `M`.

That a set of cardinality less than `non (null)` is null, and that fewer than `cov (meagre)` nowhere dense sets do
not cover a compact metrizable group without isolated points, are not formalized; they enter as hypotheses.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise Cardinal MeasureTheory
open PG PG.BelowFive PG.SemiSix

attribute [local instance] Ultrafilter.add

namespace PG
namespace SmallSix

/-! ### Averages that converge to the Haar integral -/

section Averages

variable {C : Type} [AddCommGroup C]

/-- The points of the `N`-th average. -/
def pt (e : ℕ → C) (N : ℕ) (k : Fin N → Fin N) : C := ∑ i, ((k i : ℕ)) • e i

noncomputable def wt (N : ℕ) : ℝ := ((N : ℝ) ^ N)⁻¹

noncomputable def avg (e : ℕ → C) (N : ℕ) (φ : C → ℝ) : ℝ := ∑ k : Fin N → Fin N, wt N * φ (pt e N k)

theorem wt_nonneg (N : ℕ) : 0 ≤ wt N := by
  unfold wt
  positivity

theorem sum_wt (N : ℕ) (hN : 1 ≤ N) : ∑ _k : Fin N → Fin N, wt N = 1 := by
  have : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, wt, Nat.cast_pow]
  exact mul_inv_cancel₀ (pow_ne_zero _ this)

theorem avg_abs_le (e : ℕ → C) (N : ℕ) (hN : 1 ≤ N) (φ : C → ℝ) (B : ℝ) (hB : ∀ x, |φ x| ≤ B) :
    |avg e N φ| ≤ B := by
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have h1 : ∀ k : Fin N → Fin N, |wt N * φ (pt e N k)| ≤ wt N * B := fun k => by
    rw [abs_mul, abs_of_nonneg (wt_nonneg N)]
    exact mul_le_mul_of_nonneg_left (hB _) (wt_nonneg N)
  refine le_trans (Finset.sum_le_sum fun k _ => h1 k) ?_
  rw [← Finset.sum_mul, sum_wt N hN, one_mul]

/-- A translation by one of the first `N` points changes the average by at most `2 B / N`. -/
theorem avg_shift (e : ℕ → C) (N : ℕ) (i : ℕ) (hi : i < N) (φ : C → ℝ) (B : ℝ) (hB : ∀ x, |φ x| ≤ B) :
    |avg e N (fun x => φ (x + e i)) - avg e N φ| ≤ 2 * B / N := by
  classical
  have hN : 0 < N := lt_of_le_of_lt (Nat.zero_le i) hi
  haveI : NeZero N := ⟨hN.ne'⟩
  set j : Fin N := ⟨i, hi⟩ with hj
  set σ : (Fin N → Fin N) ≃ (Fin N → Fin N) := Equiv.piCongrRight fun l =>
    if l = j then Equiv.addRight (1 : Fin N) else Equiv.refl _ with hσ
  have shift : avg e N φ = ∑ k : Fin N → Fin N, wt N * φ (pt e N (σ k)) :=
    (Equiv.sum_comp σ fun k => wt N * φ (pt e N k)).symm
  have σj : ∀ k : Fin N → Fin N, σ k j = k j + 1 := fun k => by
    simp [hσ, Equiv.piCongrRight_apply, Pi.map_apply]
  have σne : ∀ (k : Fin N → Fin N) (l : Fin N), l ≠ j → σ k l = k l := fun k l hl => by
    simp [hσ, Equiv.piCongrRight_apply, Pi.map_apply, hl]
  have good : ∀ k : Fin N → Fin N, (k j : ℕ) + 1 < N → pt e N (σ k) = pt e N k + e i := by
    intro k hk
    have hv : ((σ k j : Fin N) : ℕ) = (k j : ℕ) + 1 := by
      rw [σj, Fin.val_add, Fin.val_one', Nat.add_mod_mod, Nat.mod_eq_of_lt hk]
    unfold pt
    have h1 : ∀ l : Fin N, ((σ k l : ℕ)) • e l = (k l : ℕ) • e l + if l = j then e l else 0 := by
      intro l
      by_cases hl : l = j
      · subst hl
        rw [if_pos rfl, hv, succ_nsmul]
      · rw [σne k l hl, if_neg hl, add_zero]
    rw [Finset.sum_congr rfl fun l _ => h1 l, Finset.sum_add_distrib, Finset.sum_ite_eq' Finset.univ j,
      if_pos (Finset.mem_univ _)]
  set Bad : Finset (Fin N → Fin N) := Finset.univ.filter fun k => ¬ (k j : ℕ) + 1 < N with hBad
  have cardBad : (Bad.card : ℝ) * wt N ≤ 1 / N := by
    have h1 : Bad.card ≤ N ^ (N - 1) := by
      let last : Fin N := ⟨N - 1, by omega⟩
      have h2 : Bad ⊆ Fintype.piFinset (fun l => if l = j then ({last} : Finset (Fin N)) else Finset.univ) := by
        intro k hk
        rw [hBad, Finset.mem_filter] at hk
        rw [Fintype.mem_piFinset]
        intro l
        by_cases hl : l = j
        · subst hl
          rw [if_pos rfl, Finset.mem_singleton]
          apply Fin.ext
          have := (k j).isLt
          show (k j : ℕ) = N - 1
          omega
        · rw [if_neg hl]
          exact Finset.mem_univ _
      refine le_trans (Finset.card_le_card h2) (le_of_eq ?_)
      rw [Fintype.card_piFinset, Finset.prod_eq_mul_prod_sdiff_singleton_of_mem (Finset.mem_univ j), if_pos rfl,
        Finset.card_singleton, one_mul,
        Finset.prod_congr rfl (g := fun _ => N) (fun l hl => by
          rw [Finset.mem_sdiff, Finset.mem_singleton] at hl
          rw [if_neg hl.2, Finset.card_univ, Fintype.card_fin]),
        Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
        Fintype.card_fin, Finset.card_singleton]
    have hNr : (0 : ℝ) < N := Nat.cast_pos.2 hN
    have h3 : (Bad.card : ℝ) ≤ (N : ℝ) ^ (N - 1) := by exact_mod_cast h1
    have h4 : (N : ℝ) ^ N = (N : ℝ) ^ (N - 1) * N := by
      rw [← pow_succ, Nat.sub_add_cancel hN]
    refine le_trans (mul_le_mul_of_nonneg_right h3 (wt_nonneg N)) (le_of_eq ?_)
    rw [wt, h4, mul_inv, ← mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hNr.ne'), one_mul, one_div]
  have diff : avg e N (fun x => φ (x + e i)) - avg e N φ =
      ∑ k : Fin N → Fin N, wt N * (φ (pt e N k + e i) - φ (pt e N (σ k))) := by
    rw [shift]
    unfold avg
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [diff]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  have each : ∀ k : Fin N → Fin N, |wt N * (φ (pt e N k + e i) - φ (pt e N (σ k)))| ≤
      if k ∈ Bad then wt N * (2 * B) else 0 := by
    intro k
    split_ifs with hk
    · rw [abs_mul, abs_of_nonneg (wt_nonneg N)]
      refine mul_le_mul_of_nonneg_left ?_ (wt_nonneg N)
      refine le_trans (abs_sub _ _) ?_
      rw [two_mul]
      exact add_le_add (hB _) (hB _)
    · have : (k j : ℕ) + 1 < N := by
        by_contra h
        exact hk (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      rw [good k this, sub_self, mul_zero, abs_zero]
  refine le_trans (Finset.sum_le_sum fun k _ => each k) ?_
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, ← mul_assoc]
  have B0 : 0 ≤ B := le_trans (abs_nonneg _) (hB 0)
  have := mul_le_mul_of_nonneg_right cardBad (by positivity : (0 : ℝ) ≤ 2 * B)
  refine le_trans this (le_of_eq ?_)
  ring

end Averages

section Haar

variable {C : Type} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C] [CompactSpace C] [T2Space C]
variable [MeasurableSpace C] [BorelSpace C]

theorem haar_average (μ : Measure C) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (e : ℕ → C)
    (he : DenseRange e) (f : C(C, ℝ)) :
    Tendsto (fun N => avg e N f) atTop (𝓝 (∫ x, f x ∂μ)) := by
  classical
  rw [tendsto_iff_ultrafilter]
  intro u hu
  have ev1 : ∀ᶠ N in (u : Filter ℕ), 1 ≤ N := hu (eventually_ge_atTop 1)
  have bound : ∀ g : C(C, ℝ), ∀ x, |g x| ≤ ‖g‖ := fun g x => by
    have := g.norm_coe_le_norm x
    rwa [Real.norm_eq_abs] at this
  have exist : ∀ g : C(C, ℝ), ∃ l : ℝ, Tendsto (fun N => avg e N g) u (𝓝 l) := by
    intro g
    have h1 : ((u.map fun N => avg e N g : Ultrafilter ℝ) : Filter ℝ) ≤ 𝓟 (Icc (-‖g‖) ‖g‖) := by
      rw [le_principal_iff, Ultrafilter.mem_coe, Ultrafilter.mem_map]
      refine mem_of_superset ev1 fun N hN => ?_
      exact abs_le.1 (avg_abs_le e N hN g _ (bound g))
    obtain ⟨l, _, hl⟩ := isCompact_Icc.ultrafilter_le_nhds _ h1
    exact ⟨l, hl⟩
  choose Λ hΛ using exist
  have add : ∀ g h : C(C, ℝ), Λ (g + h) = Λ g + Λ h := by
    intro g h
    refine tendsto_nhds_unique (hΛ (g + h)) (((hΛ g).add (hΛ h)).congr fun N => ?_)
    unfold avg
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_add]
  have smul : ∀ (a : ℝ) (g : C(C, ℝ)), Λ (a • g) = a * Λ g := by
    intro a g
    refine tendsto_nhds_unique (hΛ (a • g)) (((hΛ g).const_mul a).congr fun N => ?_)
    unfold avg
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by simp [mul_left_comm]
  have le : ∀ g : C(C, ℝ), ‖Λ g‖ ≤ 1 * ‖g‖ := by
    intro g
    rw [one_mul, Real.norm_eq_abs]
    refine le_of_tendsto (hΛ g).abs ?_
    exact ev1.mono fun N hN => avg_abs_le e N hN g _ (bound g)
  let L : C(C, ℝ) →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := Λ, map_add' := add, map_smul' := smul } 1 le
  have Lapp : ∀ g, L g = Λ g := fun _ => rfl
  have one : Λ 1 = 1 := by
    refine tendsto_nhds_unique (hΛ 1) (tendsto_const_nhds.congr' ?_)
    refine ev1.mono fun N hN => ?_
    show (1 : ℝ) = avg e N (1 : C(C, ℝ))
    unfold avg
    simp only [ContinuousMap.one_apply, mul_one]
    exact (sum_wt N hN).symm
  let τ : C → C(C, ℝ) := fun x => f.comp ⟨fun z => z + x, continuous_add_const x⟩
  have τc : Continuous τ := by
    refine ContinuousMap.continuous_of_continuous_uncurry τ ?_
    exact f.continuous.comp (continuous_snd.add continuous_fst)
  have inv_e : ∀ i, Λ (τ (e i)) = Λ f := by
    intro i
    have h1 : Tendsto (fun N => avg e N (τ (e i)) - avg e N f) u (𝓝 (Λ (τ (e i)) - Λ f)) :=
      (hΛ _).sub (hΛ f)
    have h2 : Tendsto (fun N => avg e N (τ (e i)) - avg e N f) u (𝓝 0) := by
      have h3 : Tendsto (fun N : ℕ => 2 * ‖f‖ / (N : ℝ)) u (𝓝 0) :=
        (tendsto_const_div_atTop_nhds_zero_nat (2 * ‖f‖)).mono_left hu
      refine squeeze_zero_norm' ?_ h3
      have ev : ∀ᶠ N in (u : Filter ℕ), i < N := hu (eventually_gt_atTop i)
      refine ev.mono fun N hN => ?_
      rw [Real.norm_eq_abs]
      exact avg_shift e N i hN f _ (bound f)
    exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)
  have inv : ∀ x, Λ (τ x) = Λ f := by
    intro x
    have h1 : IsClosed {x : C | L (τ x) = Λ f} := isClosed_eq (L.continuous.comp τc) continuous_const
    have h2 : range e ⊆ {x : C | L (τ x) = Λ f} := by
      rintro _ ⟨i, rfl⟩
      exact inv_e i
    exact h1.closure_subset_iff.2 h2 (he x)
  have τint : Integrable τ μ := τc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have intτ : (∫ x, τ x ∂μ) = (∫ x, f x ∂μ) • (1 : C(C, ℝ)) := by
    refine ContinuousMap.ext fun y => ?_
    rw [ContinuousMap.integral_apply τint]
    simp only [ContinuousMap.smul_apply, ContinuousMap.one_apply, smul_eq_mul, mul_one]
    exact integral_add_left_eq_self (fun x => f x) y
  have key : Λ f = ∫ x, f x ∂μ := by
    have h1 := L.integral_comp_comm τint
    rw [intτ, map_smul, Lapp 1, one, smul_eq_mul, mul_one] at h1
    have h2 : (fun x => L (τ x)) = fun _ => Λ f := funext inv
    rw [h2, integral_const, probReal_univ, one_smul] at h1
    exact h1
  rw [← key]
  exact hΛ f

end Haar

/-! ### Avoiding a null set -/

section Holes

variable {C : Type} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C] [CompactSpace C] [T2Space C]
variable [MeasurableSpace C] [BorelSpace C]
variable {L : Type} [AddCommGroup L] [MetricSpace L] [IsTopologicalAddGroup L] [CompactSpace L]
variable [MeasurableSpace L] [BorelSpace L]

theorem null_holes (μ : Measure C) [μ.IsAddHaarMeasure] [IsProbabilityMeasure μ] (π : C →+ L)
    (πc : Continuous π) (πs : Function.Surjective π)
    (ι : ℕ → Type) [∀ n, Fintype (ι n)] (w : ∀ n, ι n → ℝ) (w0 : ∀ n i, 0 ≤ w n i) (p : ∀ n, ι n → C)
    (hw : ∀ f : C(C, ℝ), Tendsto (fun n => ∑ i, w n i * f (p n i)) atTop (𝓝 (∫ x, f x ∂μ)))
    (E : Set L) (hE : (μ.map π) E = 0) (hp : ∀ n i, 0 < w n i → π (p n i) ∉ E) (s : L) (hs : s ∉ E) :
    ∃ A : Set C, (∀ a ∈ A, ∃ n i, 0 < w n i ∧ p n i = a) ∧ Disjoint (closure (π '' A)) E ∧
      π ⁻¹' {s} ⊆ closure A := by
  classical
  set lam : Measure L := μ.map π with hlam
  haveI : IsProbabilityMeasure lam := inferInstanceAs (IsProbabilityMeasure (μ.map π))
  have lam_apply : ∀ S : Set L, MeasurableSet S → lam S = μ (π ⁻¹' S) := fun S hS =>
    Measure.map_apply πc.measurable hS
  have lam_open : ∀ V : Set L, IsOpen V → V.Nonempty → 0 < lam V := by
    intro V hV ⟨y, hy⟩
    rw [lam_apply V hV.measurableSet]
    obtain ⟨x, rfl⟩ := πs y
    exact (hV.preimage πc).measure_pos μ ⟨x, hy⟩
  set E' := toMeasurable lam E with hE'
  have E'0 : lam E' = 0 := by rw [hE', measure_toMeasurable]; exact hE
  have E'm : MeasurableSet E' := measurableSet_toMeasurable _ _
  have EE' : E ⊆ E' := subset_toMeasurable _ _
  have pick : ∀ m : ℕ, ∃ K : Set L, IsCompact K ∧ K ⊆ Metric.ball s (1 / ((m : ℝ) + 1)) \ E' ∧ 0 < lam K := by
    intro m
    have hr : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have h1 : 0 < lam (Metric.ball s (1 / ((m : ℝ) + 1)) \ E') := by
      rw [measure_sdiff_null E'0]
      exact lam_open _ Metric.isOpen_ball ⟨s, Metric.mem_ball_self hr⟩
    obtain ⟨K, hK, hKc, hK0⟩ := (Metric.isOpen_ball.measurableSet.diff E'm).exists_lt_isCompact h1
    exact ⟨K, hKc, hK, hK0⟩
  choose K Kc Ksub Kpos using pick
  set P : Set L := insert s (⋃ m, K m) with hP
  have Pc : IsCompact P := by
    refine isCompact_of_finite_subcover fun {κ} U hUo hU => ?_
    obtain ⟨j0, hj0⟩ := mem_iUnion.1 (hU (mem_insert s _))
    obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 (hUo j0) s hj0
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt r0
    have fin : IsCompact (⋃ m ∈ Finset.range N, K m) := (Finset.range N).isCompact_biUnion fun m _ => Kc m
    have sub : (⋃ m ∈ Finset.range N, K m) ⊆ ⋃ j, U j := by
      intro y hy
      obtain ⟨m, _, hm⟩ := mem_iUnion₂.1 hy
      exact hU (mem_insert_of_mem _ (mem_iUnion.2 ⟨m, hm⟩))
    obtain ⟨t, ht⟩ := fin.elim_finite_subcover U hUo sub
    refine ⟨insert j0 t, fun y hy => ?_⟩
    have inj0 : y ∈ U j0 → y ∈ ⋃ i ∈ insert j0 t, U i := fun h =>
      mem_iUnion₂.2 ⟨j0, Finset.mem_insert_self _ _, h⟩
    rcases hy with rfl | hy
    · exact inj0 hj0
    obtain ⟨m, hm⟩ := mem_iUnion.1 hy
    by_cases hmN : m < N
    · have : y ∈ ⋃ i ∈ t, U i := ht (mem_iUnion₂.2 ⟨m, Finset.mem_range.2 hmN, hm⟩)
      obtain ⟨i, hi, hiy⟩ := mem_iUnion₂.1 this
      exact mem_iUnion₂.2 ⟨i, Finset.mem_insert_of_mem hi, hiy⟩
    · refine inj0 (hr ?_)
      have h1 := (Ksub m hm).1
      rw [Metric.mem_ball] at h1 ⊢
      refine lt_of_lt_of_le h1 (le_trans ?_ hN.le)
      refine one_div_le_one_div_of_le (by positivity) ?_
      have : (N : ℝ) ≤ m := by exact_mod_cast not_lt.1 hmN
      linarith
  have Pcl : IsClosed P := Pc.isClosed
  have Pne : P.Nonempty := ⟨s, mem_insert _ _⟩
  have PE : Disjoint P E := by
    rw [Set.disjoint_left]
    rintro y (rfl | hy) hyE
    · exact hs hyE
    · obtain ⟨m, hm⟩ := mem_iUnion.1 hy
      exact (Ksub m hm).2 (EE' hyE)
  set Q : Set C := π ⁻¹' P with hQ
  have Qm : MeasurableSet Q := (Pcl.preimage πc).measurableSet
  set h : ℕ → L → ℝ := fun k x => max 0 (1 - Metric.infDist x P * ((k : ℝ) + 1)) with hh
  have hc : ∀ k, Continuous (h k) := fun k =>
    continuous_const.max (continuous_const.sub ((Metric.continuous_infDist_pt P).mul continuous_const))
  have h0 : ∀ k x, 0 ≤ h k x := fun k x => le_max_left _ _
  have h1 : ∀ k x, h k x ≤ 1 := fun k x => by
    refine max_le zero_le_one (sub_le_self _ ?_)
    exact mul_nonneg Metric.infDist_nonneg (by positivity)
  have hP1 : ∀ k x, x ∈ P → h k x = 1 := fun k x hx => by
    simp only [hh, Metric.infDist_zero_of_mem hx, zero_mul, sub_zero]
    exact max_eq_right zero_le_one
  have hpos : ∀ k x, 0 < h k x → Metric.infDist x P * ((k : ℝ) + 1) < 1 := fun k x hx => by
    rcases lt_max_iff.1 hx with h2 | h2
    · exact absurd h2 (lt_irrefl _)
    · linarith
  let H : ℕ → C(C, ℝ) := fun k => ⟨fun x => h k (π x), (hc k).comp πc⟩
  have intH : ∀ k, μ.real Q ≤ ∫ x, H k x ∂μ := by
    intro k
    have h2 : ∫ x, Q.indicator (fun _ => (1 : ℝ)) x ∂μ = μ.real Q := by
      rw [integral_indicator_const _ Qm, smul_eq_mul, mul_one]
    rw [← h2]
    refine integral_mono ((integrable_const 1).indicator Qm)
      ((H k).continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)) fun x => ?_
    by_cases hx : x ∈ Q
    · rw [indicator_of_mem hx]
      exact le_of_eq (hP1 k _ hx).symm
    · rw [indicator_of_notMem hx]
      exact h0 _ _
  have Nk : ∀ k : ℕ, ∃ N, ∀ n ≥ N, μ.real Q - 1 / ((k : ℝ) + 1) ≤ ∑ i, w n i * H k (p n i) := by
    intro k
    have h2 : μ.real Q - 1 / ((k : ℝ) + 1) < ∫ x, H k x ∂μ := by
      have : (0 : ℝ) < 1 / ((k : ℝ) + 1) := by positivity
      linarith [intH k]
    obtain ⟨N, hN⟩ := eventually_atTop.1 ((hw (H k)).eventually_const_lt h2)
    exact ⟨N, fun n hn => (hN n hn).le⟩
  choose N hN using Nk
  set n_ : ℕ → ℕ := fun k => Nat.rec (N 0) (fun k x => max (x + 1) (N (k + 1))) k with hn_
  have n_succ : ∀ k, n_ (k + 1) = max (n_ k + 1) (N (k + 1)) := fun _ => rfl
  have n_N : ∀ k, N k ≤ n_ k := by
    intro k
    cases k with
    | zero => exact le_rfl
    | succ k => rw [n_succ]; exact le_max_right _ _
  have n_mono : StrictMono n_ := strictMono_nat_of_lt_succ fun k => by
    rw [n_succ]
    exact lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
  have n_id : ∀ k, k ≤ n_ k := fun k => n_mono.id_le k
  set blk : ℕ → ℕ := fun n => Nat.findGreatest (fun k => n_ k ≤ n) n with hblk
  have blk_le : ∀ n, n_ 0 ≤ n → n_ (blk n) ≤ n := fun n hn =>
    Nat.findGreatest_spec (P := fun k => n_ k ≤ n) (Nat.zero_le n) hn
  have blk_ge : ∀ n k, n_ k ≤ n → k ≤ blk n := fun n k hk =>
    Nat.le_findGreatest (le_trans (n_id k) hk) hk
  set S : Set (Σ n, ι n) := {x | n_ 0 ≤ x.1 ∧ 0 < w x.1 x.2 ∧ 0 < h (blk x.1) (π (p x.1 x.2))} with hS
  set A : Set C := (fun x : Σ n, ι n => p x.1 x.2) '' S with hA
  have Apts : ∀ a ∈ A, ∃ n i, 0 < w n i ∧ p n i = a := by
    rintro _ ⟨⟨n, i⟩, hx, rfl⟩
    exact ⟨n, i, hx.2.1, rfl⟩
  have AE : ∀ y ∈ π '' A, y ∉ E := by
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨n, i, hwi, rfl⟩ := Apts a ha
    exact hp n i hwi
  have clA : closure (π '' A) ⊆ π '' A ∪ P := by
    intro y hy
    by_cases hyP : y ∈ P
    · exact Or.inr hyP
    left
    have δ0 : 0 < Metric.infDist y P := (Pcl.notMem_iff_infDist_pos Pne).1 hyP
    set δ := Metric.infDist y P with hδ
    obtain ⟨k0, hk0⟩ := exists_nat_one_div_lt (half_pos δ0)
    set Small : Set (Σ n, ι n) := S ∩ {x | x.1 < n_ k0} with hSmall
    set Big : Set (Σ n, ι n) := S ∩ {x | n_ k0 ≤ x.1} with hBig
    have split : π '' A = (fun x : Σ n, ι n => π (p x.1 x.2)) '' Small ∪
        (fun x : Σ n, ι n => π (p x.1 x.2)) '' Big := by
      rw [hA, image_image, ← image_union]
      congr 1
      ext x
      constructor
      · intro hx
        rcases lt_or_ge x.1 (n_ k0) with h2 | h2
        · exact Or.inl ⟨hx, h2⟩
        · exact Or.inr ⟨hx, h2⟩
      · rintro (hx | hx) <;> exact hx.1
    have Smallfin : Small.Finite := by
      have : Small ⊆ ↑((Finset.range (n_ k0)).sigma fun n => (Finset.univ : Finset (ι n))) := by
        intro x hx
        rw [Finset.mem_coe, Finset.mem_sigma]
        exact ⟨Finset.mem_range.2 hx.2, Finset.mem_univ _⟩
      exact (Finset.finite_toSet _).subset this
    have near : ∀ z ∈ (fun x : Σ n, ι n => π (p x.1 x.2)) '' Big, Metric.infDist z P ≤ δ / 2 := by
      rintro _ ⟨x, hx, rfl⟩
      have h2 := hpos _ _ hx.1.2.2
      have h3 : k0 ≤ blk x.1 := blk_ge _ _ hx.2
      have h4 : (k0 : ℝ) + 1 ≤ (blk x.1 : ℝ) + 1 := by
        have : (k0 : ℝ) ≤ blk x.1 := by exact_mod_cast h3
        linarith
      have h5 : Metric.infDist (π (p x.1 x.2)) P * ((k0 : ℝ) + 1) < 1 :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left h4 Metric.infDist_nonneg) h2
      have h6 : Metric.infDist (π (p x.1 x.2)) P < 1 / ((k0 : ℝ) + 1) := by
        rw [lt_div_iff₀ (by positivity)]
        exact h5
      exact (lt_trans h6 hk0).le
    have notBig : y ∉ closure ((fun x : Σ n, ι n => π (p x.1 x.2)) '' Big) := by
      intro h2
      have h3 : closure ((fun x : Σ n, ι n => π (p x.1 x.2)) '' Big) ⊆ {z | Metric.infDist z P ≤ δ / 2} :=
        closure_minimal near (isClosed_le (Metric.continuous_infDist_pt P) continuous_const)
      have h4 : δ ≤ δ / 2 := h3 h2
      linarith
    rw [split, closure_union] at hy
    rcases hy with hy | hy
    · rw [(Smallfin.image _).isClosed.closure_eq] at hy
      rw [split]
      exact Or.inl hy
    · exact absurd hy notBig
  have disj : Disjoint (closure (π '' A)) E := by
    rw [Set.disjoint_left]
    intro y hy hyE
    rcases clA hy with h2 | h2
    · exact AE y h2 hyE
    · exact Set.disjoint_left.1 PE h2 hyE
  -- every continuous function of positive integral over `Q` is positive somewhere on `A`
  have main : ∀ f : C(C, ℝ), (∀ x, 0 ≤ f x) → (∀ x, f x ≤ 1) → 0 < ∫ x in Q, f x ∂μ →
      ∃ a ∈ A, f a ≠ 0 := by
    intro f f0 f1 fpos
    by_contra hno
    push Not at hno
    set g : C(C, ℝ) := 1 - f with hg
    have g0 : ∀ x, 0 ≤ g x := fun x => by simp [hg, f1 x]
    have step : ∀ j : ℕ, μ.real Q ≤ ∫ x, g x * H j x ∂μ := by
      intro j
      have h2 : Tendsto (fun n => ∑ i, w n i * (g * H j) (p n i)) atTop (𝓝 (∫ x, g x * H j x ∂μ)) :=
        hw (g * H j)
      have blk_top : Tendsto blk atTop atTop := tendsto_atTop.2 fun k =>
        (eventually_ge_atTop (n_ k)).mono fun n hn => blk_ge n k hn
      have inv0 : Tendsto (fun n => 1 / ((blk n : ℝ) + 1)) atTop (𝓝 0) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.comp blk_top
      have h3 : Tendsto (fun n => (μ.real Q - 1 / ((blk n : ℝ) + 1)) * (1 - ((j : ℝ) + 1) * (1 / ((blk n : ℝ) + 1))))
          atTop (𝓝 ((μ.real Q - 0) * (1 - ((j : ℝ) + 1) * 0))) :=
        (tendsto_const_nhds.sub inv0).mul (tendsto_const_nhds.sub (inv0.const_mul _))
      rw [sub_zero, mul_zero, sub_zero, mul_one] at h3
      refine le_of_tendsto_of_tendsto h3 h2 ?_
      have big1 : ∀ᶠ n in atTop, n_ (j + 1) ≤ n := eventually_ge_atTop _
      have big2 : ∀ᶠ n in atTop, 1 / ((blk n : ℝ) + 1) ≤ μ.real Q ∨ μ.real Q = 0 := by
        by_cases hq : μ.real Q = 0
        · exact Eventually.of_forall fun _ => Or.inr hq
        · have : 0 < μ.real Q := lt_of_le_of_ne measureReal_nonneg (Ne.symm hq)
          exact (inv0.eventually_le_const this).mono fun n hn => Or.inl hn
      have qpos : 0 < μ.real Q := by
        refine lt_of_le_of_ne measureReal_nonneg fun hq => ?_
        have : μ Q = 0 := by
          rw [← measureReal_eq_zero_iff]
          exact hq.symm
        rw [setIntegral_measure_zero _ this] at fpos
        exact lt_irrefl _ fpos
      filter_upwards [big1, big2] with n hn hq
      have hq' : 1 / ((blk n : ℝ) + 1) ≤ μ.real Q := hq.resolve_right qpos.ne'
      have n0 : n_ 0 ≤ n := le_trans (n_mono.monotone (Nat.zero_le (j + 1))) hn
      have jk : j + 1 ≤ blk n := blk_ge n _ hn
      have kpos : (0 : ℝ) < (blk n : ℝ) + 1 := by positivity
      set c : ℝ := 1 - ((j : ℝ) + 1) * (1 / ((blk n : ℝ) + 1)) with hc'
      have c0 : 0 ≤ c := by
        have h4 : ((j : ℝ) + 1) ≤ (blk n : ℝ) + 1 := by
          have : ((j : ℝ) + 1) ≤ (blk n : ℝ) := by exact_mod_cast jk
          linarith
        rw [hc', mul_one_div, sub_nonneg, div_le_one kpos]
        exact h4
      have low : μ.real Q - 1 / ((blk n : ℝ) + 1) ≤
          ∑ i, (if 0 < h (blk n) (π (p n i)) then w n i else 0) := by
        refine le_trans (hN (blk n) n (le_trans (n_N _) (blk_le n n0))) (Finset.sum_le_sum fun i _ => ?_)
        split_ifs with h4
        · exact le_trans (mul_le_mul_of_nonneg_left (h1 _ _) (w0 n i)) (le_of_eq (mul_one _))
        · have : h (blk n) (π (p n i)) = 0 := le_antisymm (not_lt.1 h4) (h0 _ _)
          show w n i * h (blk n) (π (p n i)) ≤ 0
          rw [this, mul_zero]
      refine le_trans (mul_le_mul_of_nonneg_right low c0) ?_
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      have rhs0 : 0 ≤ w n i * (g * H j) (p n i) :=
        mul_nonneg (w0 n i) (mul_nonneg (g0 _) (h0 _ _))
      split_ifs with h4
      · by_cases hwi : 0 < w n i
        · have fz : f (p n i) = 0 := hno _ ⟨⟨n, i⟩, ⟨n0, hwi, h4⟩, rfl⟩
          have gz : g (p n i) = 1 := by simp [hg, fz]
          have h5 : c ≤ h j (π (p n i)) := by
            have h6 := hpos _ _ h4
            have h7 : Metric.infDist (π (p n i)) P < 1 / ((blk n : ℝ) + 1) := by
              rw [lt_div_iff₀ kpos]
              exact h6
            refine le_trans ?_ (le_max_right _ _)
            rw [hc']
            have := mul_le_mul_of_nonneg_right h7.le (by positivity : (0 : ℝ) ≤ (j : ℝ) + 1)
            nlinarith
          have : (g * H j) (p n i) = h j (π (p n i)) := by
            show g (p n i) * h j (π (p n i)) = _
            rw [gz, one_mul]
          rw [this]
          exact mul_le_mul_of_nonneg_left h5 (w0 n i)
        · have : w n i = 0 := le_antisymm (not_lt.1 hwi) (w0 n i)
          rw [this, zero_mul, zero_mul]
      · rw [zero_mul]
        exact rhs0
    have lim : Tendsto (fun j => ∫ x, g x * H j x ∂μ) atTop (𝓝 (∫ x, Q.indicator (fun y => g y) x ∂μ)) := by
      refine tendsto_integral_of_dominated_convergence (fun x => |g x|)
        (fun j => ((g * H j).continuous).aestronglyMeasurable)
        (g.continuous.abs.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
        (fun j => Eventually.of_forall fun x => ?_) (Eventually.of_forall fun x => ?_)
      · rw [Real.norm_eq_abs, abs_mul]
        refine le_trans (mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)) (le_of_eq (mul_one _))
        show |h j (π x)| ≤ 1
        rw [abs_of_nonneg (h0 _ _)]
        exact h1 _ _
      · by_cases hx : x ∈ Q
        · rw [indicator_of_mem hx]
          refine tendsto_const_nhds.congr fun j => ?_
          show g x = g x * h j (π x)
          rw [hP1 j _ hx, mul_one]
        · rw [indicator_of_notMem hx]
          have δ0 : 0 < Metric.infDist (π x) P := (Pcl.notMem_iff_infDist_pos Pne).1 hx
          obtain ⟨j0, hj0⟩ := exists_nat_one_div_lt δ0
          refine tendsto_const_nhds.congr' ((eventually_ge_atTop j0).mono fun j hj => ?_)
          have h2 : h j (π x) = 0 := by
            refine max_eq_left (sub_nonpos.2 ?_)
            have h3 : 1 / ((j0 : ℝ) + 1) * ((j : ℝ) + 1) < Metric.infDist (π x) P * ((j : ℝ) + 1) :=
              mul_lt_mul_of_pos_right hj0 (by positivity)
            have h4 : (1 : ℝ) ≤ 1 / ((j0 : ℝ) + 1) * ((j : ℝ) + 1) := by
              rw [div_mul_eq_mul_div, one_mul, le_div_iff₀ (by positivity), one_mul]
              have : (j0 : ℝ) ≤ j := by exact_mod_cast hj
              linarith
            linarith
          show (0 : ℝ) = g x * h j (π x)
          rw [h2, mul_zero]
    have h3 : μ.real Q ≤ ∫ x, Q.indicator (fun y => g y) x ∂μ :=
      ge_of_tendsto lim (Eventually.of_forall step)
    rw [integral_indicator Qm] at h3
    have fint : IntegrableOn (fun x => f x) Q μ :=
      (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
    have h4 : ∫ x in Q, g x ∂μ = μ.real Q - ∫ x in Q, f x ∂μ := by
      have : (fun x => g x) = fun x => 1 - f x := by
        funext x
        simp [hg]
      rw [this, integral_sub (integrableOn_const (measure_ne_top μ Q)) fint, setIntegral_const, smul_eq_mul,
        mul_one]
    rw [h4] at h3
    linarith
  -- the fibre over `s`
  have fibre : π ⁻¹' {s} ⊆ closure A := by
    intro x hx
    have hxs : π x = s := hx
    refine mem_closure_iff.2 fun W Wo xW => ?_
    have pos : 0 < μ (W ∩ Q) := by
      have Fc : IsCompact (π ⁻¹' {s}) := (isClosed_singleton.preimage πc).isCompact
      have cover : π ⁻¹' {s} ⊆ ⋃ k : {k : C // π k = 0}, (fun y => y - k.1) ⁻¹' W := by
        intro y hy
        have hys : π y = s := hy
        refine mem_iUnion.2 ⟨⟨y - x, by rw [map_sub, hys, hxs, sub_self]⟩, ?_⟩
        show y - (y - x) ∈ W
        rwa [sub_sub_cancel]
      obtain ⟨T, hT⟩ := Fc.elim_finite_subcover _
        (fun k : {k : C // π k = 0} => Wo.preimage (continuous_sub_right k.1)) cover
      set U : Set C := ⋃ k ∈ T, (fun y => y - k.1) ⁻¹' W with hU
      have Uo : IsOpen U := isOpen_biUnion fun k _ => Wo.preimage (continuous_sub_right k.1)
      have clim : IsClosed (π '' Uᶜ) := (Uo.isClosed_compl.isCompact.image πc).isClosed
      set V : Set L := (π '' Uᶜ)ᶜ with hV
      have sV : s ∈ V := by
        rintro ⟨y, hy, hys⟩
        exact hy (hT (show y ∈ π ⁻¹' {s} from hys))
      have VU : π ⁻¹' V ⊆ U := by
        intro y hy
        by_contra h2
        exact hy ⟨y, h2, rfl⟩
      have posV : 0 < lam (V ∩ P) := by
        obtain ⟨r, r0, hr⟩ := Metric.isOpen_iff.1 clim.isOpen_compl s sV
        obtain ⟨m, hm⟩ := exists_nat_one_div_lt r0
        refine lt_of_lt_of_le (Kpos m) (measure_mono fun y hy => ?_)
        refine ⟨hr ?_, mem_insert_of_mem _ (mem_iUnion.2 ⟨m, hy⟩)⟩
        have h2 := (Ksub m hy).1
        rw [Metric.mem_ball] at h2 ⊢
        exact lt_trans h2 hm
      rw [lam_apply _ (clim.isOpen_compl.measurableSet.inter Pcl.measurableSet)] at posV
      have sub : π ⁻¹' (V ∩ P) ⊆ ⋃ k ∈ T, (fun y => y - k.1) ⁻¹' (W ∩ Q) := by
        intro y hy
        obtain ⟨k, hk, hkW⟩ := mem_iUnion₂.1 (VU hy.1)
        refine mem_iUnion₂.2 ⟨k, hk, hkW, ?_⟩
        show π (y - k.1) ∈ P
        rw [map_sub, k.2, sub_zero]
        exact hy.2
      by_contra h2
      have h3 : μ (W ∩ Q) = 0 := le_antisymm (not_lt.1 h2) zero_le
      have h4 : μ (⋃ k ∈ T, (fun y => y - k.1) ⁻¹' (W ∩ Q)) = 0 := by
        refine (measure_biUnion_null_iff T.countable_toSet).2 fun k _ => ?_
        have : (fun y => y - k.1) ⁻¹' (W ∩ Q) = (fun y => y + -k.1) ⁻¹' (W ∩ Q) := by
          ext y
          simp [sub_eq_add_neg]
        rw [this, measure_preimage_add_right]
        exact h3
      exact absurd (lt_of_lt_of_le posV (le_trans (measure_mono sub) h4.le)) (lt_irrefl _)
    obtain ⟨F, Fsub, Fc, F0⟩ := (Wo.measurableSet.inter Qm).exists_lt_isCompact pos
    obtain ⟨f, f0, f1, f01⟩ := exists_continuous_zero_one_of_isClosed Wo.isClosed_compl Fc.isClosed
      (Set.disjoint_left.2 fun y hy hyF => hy (Fsub hyF).1)
    have fpos : 0 < ∫ y in Q, f y ∂μ := by
      have h2 : μ.real F ≤ ∫ y in Q, f y ∂μ := by
        have h3 : ∫ y in Q, F.indicator (fun _ => (1 : ℝ)) y ∂μ = μ.real F := by
          rw [setIntegral_indicator Fc.isClosed.measurableSet,
            inter_eq_self_of_subset_right (fun y hy => (Fsub hy).2), setIntegral_const, smul_eq_mul, mul_one]
        rw [← h3]
        refine setIntegral_mono ((integrableOn_const (measure_ne_top μ Q)).indicator Fc.isClosed.measurableSet)
          (f.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)).integrableOn
          fun y => ?_
        by_cases hy : y ∈ F
        · rw [indicator_of_mem hy]
          exact le_of_eq (f1 hy).symm
        · rw [indicator_of_notMem hy]
          exact (f01 y).1
      refine lt_of_lt_of_le ?_ h2
      exact ENNReal.toReal_pos F0.ne' (measure_ne_top μ F)
    obtain ⟨a, ha, hfa⟩ := main f (fun y => (f01 y).1) (fun y => (f01 y).2) fpos
    refine ⟨a, ?_, ha⟩
    by_contra haW
    exact hfa (f0 haW)
  exact ⟨A, Apts, disj, fibre⟩

end Holes

end SmallSix
end PG
