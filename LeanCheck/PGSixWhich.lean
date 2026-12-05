import Mathlib
import LeanCheck.PGFiveBohr
import LeanCheck.PGSixSemigroup

/-!
# PGsix: which countable groups carry a subgroup meeting every closure (Lean check)

`bohr G` is the Bohr compactification of the discrete abelian group `G`, as the closure of `G` in the product of
circles over all characters, and `e : G →+ bohr G` the embedding.

* `condition_of_meets` : if a subgroup `M` meets `e G` only in `0` and meets the closure of `e '' W` for every
  infinite `W`, then `G` has prime exponent or `{g | n • g = 0}` is finite for every `n ≠ 0`;
* `meets_of_condition` : for countable `G` the converse holds, and for infinite `G` the subgroup constructed has
  continuum many elements (`which_groups` states the equivalence);
* `card_le_of_meets` : for every infinite `G` such a subgroup forces `#G ≤ 2 ^ continuum`;
* `torsion_finite` : if `G` has finitely many elements of order dividing `k`, so does `bohr G`;
* `meets_general` : the converse for `#G ≤ 2 ^ continuum`, assuming that the closures in `bohr G` of the countably
  infinite subsets have at least `2 ^ continuum` points (van Douwen's theorem, not formalized);
* `consequences` : for such an `M` on an infinite `G`: the vicinity filter consists of the sets that
  contain `0` and have a finite complement; an ultrafilter is finer than it exactly when it is `pure 0` or free;
  these are closed under sums; every member of the vicinity filter contains an open set containing `0`; every group topology with that
  property is indiscrete; some ultrafilter finer than the vicinity filter does not converge to `0`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise Cardinal MeasureTheory
open PG PG.BelowFive PG.SemiSix

attribute [local instance] Ultrafilter.add

namespace PG
namespace WhichSix

variable {G : Type} [AddCommGroup G]

/-- The Bohr compactification of `G`. -/
abbrev bohr (G : Type) [AddCommGroup G] : AddSubgroup (PG.Bohr.Circles G) :=
  (PG.Bohr.iota (G := G)).range.topologicalClosure

theorem bohr_closed : IsClosed (bohr G : Set (PG.Bohr.Circles G)) := AddSubgroup.isClosed_topologicalClosure _

instance : CompactSpace (bohr G) := isCompact_iff_compactSpace.1 bohr_closed.isCompact

/-- The embedding of `G`. -/
def e : G →+ bohr G :=
  (PG.Bohr.iota (G := G)).codRestrict (bohr G) fun g => AddSubgroup.le_topologicalClosure _ ⟨g, rfl⟩

theorem e_val (g : G) (χ : G →+ UnitAddCircle) : (e g).1 χ = χ g := rfl

theorem e_injective : Function.Injective (e (G := G)) := fun _ _ h =>
  PG.Bohr.iota_injective (congrArg Subtype.val h)

theorem dense_e : DenseRange (e (G := G)) := by
  intro z
  rw [closure_subtype]
  have h1 : Subtype.val '' range (e (G := G)) = ((PG.Bohr.iota (G := G)).range : Set (PG.Bohr.Circles G)) := by
    ext w
    constructor
    · rintro ⟨_, ⟨g, rfl⟩, rfl⟩
      exact ⟨g, rfl⟩
    · rintro ⟨g, rfl⟩
      exact ⟨e g, ⟨g, rfl⟩, rfl⟩
  rw [h1]
  exact z.2

/-- A continuous identity which holds on `G` holds on the compactification. -/
theorem nsmul_const (n : ℕ) (x : bohr G) (S : Set G) (g0 : G) (hS : ∀ g ∈ S, n • g = n • g0)
    (hx : x ∈ closure (e '' S)) : n • x = n • e g0 := by
  have h1 : closure (e '' S) ⊆ {y : bohr G | n • y = n • e g0} := by
    refine closure_minimal ?_ (isClosed_eq (continuous_nsmul n) continuous_const)
    rintro _ ⟨g, hg, rfl⟩
    show n • e g = n • e g0
    rw [← map_nsmul, ← map_nsmul, hS g hg]
  exact h1 hx

/-! ### Necessity -/

theorem finite_of_prime_finite (h : ∀ p : ℕ, p.Prime → {g : G | p • g = 0}.Finite) :
    ∀ n : ℕ, n ≠ 0 → {g : G | n • g = 0}.Finite := by
  intro n
  induction n using Nat.recOnMul with
  | zero => exact fun h0 => absurd rfl h0
  | one =>
    intro _
    refine (finite_singleton (0 : G)).subset fun g hg => ?_
    simpa using hg
  | prime p hp => exact fun _ => h p hp
  | mul a b iha ihb =>
    intro hab
    have ha : a ≠ 0 := left_ne_zero_of_mul hab
    have hb : b ≠ 0 := right_ne_zero_of_mul hab
    have A := iha ha
    have B := ihb hb
    have : {g : G | (a * b) • g = 0} ⊆ ⋃ y ∈ {g : G | a • g = 0}, (fun g => b • g) ⁻¹' {y} ∩
        {g : G | (a * b) • g = 0} := by
      intro g hg
      refine mem_iUnion₂.2 ⟨b • g, ?_, rfl, hg⟩
      show a • (b • g) = 0
      rw [← mul_nsmul']
      exact hg
    refine (A.biUnion fun y _ => ?_).subset this
    by_cases hne : ((fun g => b • g) ⁻¹' {y} ∩ {g : G | (a * b) • g = 0}).Nonempty
    · obtain ⟨g1, hg1, _⟩ := hne
      refine (B.image fun z => g1 + z).subset fun g hg => ⟨g - g1, ?_, add_sub_cancel g1 g⟩
      show b • (g - g1) = 0
      have h1 : b • g = y := hg.1
      have h2 : b • g1 = y := hg1
      rw [nsmul_sub, h1, h2, sub_self]
    · rw [not_nonempty_iff_eq_empty] at hne
      rw [hne]
      exact finite_empty

theorem condition_of_meets (M : AddSubgroup (bohr G)) (h0 : ∀ g : G, e g ∈ M → g = 0)
    (hM : ∀ W : Set G, W.Infinite → ∃ m ∈ M, m ∈ closure (e '' W)) :
    (∃ p : ℕ, p.Prime ∧ ∀ g : G, p • g = 0) ∨ ∀ n : ℕ, n ≠ 0 → {g : G | n • g = 0}.Finite := by
  by_cases hp : ∀ p : ℕ, p.Prime → {g : G | p • g = 0}.Finite
  · exact Or.inr (finite_of_prime_finite hp)
  left
  push Not at hp
  obtain ⟨p, pp, hinf⟩ := hp
  refine ⟨p, pp, fun g0 => ?_⟩
  by_contra hg0
  set W : Set G := (fun h => g0 + h) '' {h : G | p • h = 0} with hW
  have Winf : W.Infinite := Set.Infinite.image (add_right_injective g0).injOn hinf
  obtain ⟨m, hm, hcl⟩ := hM W Winf
  have h1 : p • m = p • e g0 := by
    refine nsmul_const p m W g0 ?_ hcl
    rintro _ ⟨h, hh, rfl⟩
    rw [nsmul_add, show p • h = 0 from hh, add_zero]
  have h2 : e (p • g0) ∈ M := by
    rw [map_nsmul, ← h1]
    exact M.nsmul_mem hm p
  exact hg0 (h0 _ h2)

/-! ### A character that sends an infinite set to a dense set -/

theorem exists_dense_character [Countable G] (hfin : ∀ n : ℕ, n ≠ 0 → {g : G | n • g = 0}.Finite)
    (W : Set G) (hW : W.Infinite) :
    ∃ χ : G →+ UnitAddCircle, Dense (χ '' W) := by
  classical
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  set X := PG.BohrFive.dual G with hX
  haveI : CompactSpace X := isCompact_iff_compactSpace.1 PG.BohrFive.dual_closed.isCompact
  letI : MeasurableSpace X := borel X
  haveI : BorelSpace X := ⟨rfl⟩
  set μ : Measure X := Measure.addHaarMeasure ⊤ with hμ
  haveI : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self⟩
  set ev : G → X → UnitAddCircle := fun g χ => (χ : G → UnitAddCircle) g with hev
  have evc : ∀ g, Continuous (ev g) := fun g => (continuous_apply g).comp continuous_subtype_val
  let f : G → C(X, ℂ) := fun g => (fourier 1 : C(UnitAddCircle, ℂ)).comp ⟨ev g, evc g⟩
  have fapp : ∀ g χ, f g χ = fourier 1 (ev g χ) := fun _ _ => rfl
  have fadd : ∀ a b : UnitAddCircle, (fourier 1 (a + b) : ℂ) = fourier 1 a * fourier 1 b := by
    intro a b
    simp [fourier_apply, AddCircle.toCircle_add]
  have fne : ∀ a : UnitAddCircle, a ≠ 0 → (fourier 1 a : ℂ) ≠ 1 := by
    intro a ha h
    refine ha (AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0) ?_)
    rw [AddCircle.toCircle_zero]
    refine Subtype.ext ?_
    simpa [fourier_apply] using h
  have zero : ∀ g : G, g ≠ 0 → ∫ χ, f g χ ∂μ = 0 := by
    intro g hg
    obtain ⟨d, hd⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hg
    set χ0 : G →+ UnitAddCircle := PG.Bohr.ratCircle.comp (d : G →+ AddCircle (1 : ℚ)) with hχ0
    have h0 : χ0 g ≠ 0 := by
      intro h
      exact hd (PG.Bohr.ratCircle_injective (by rw [map_zero]; exact h))
    let c0 : X := ⟨χ0, fun a b => map_add χ0 a b⟩
    have h1 : ∫ χ, f g (c0 + χ) ∂μ = ∫ χ, f g χ ∂μ := integral_add_left_eq_self (fun χ => f g χ) c0
    have h2 : (fun χ => f g (c0 + χ)) = fun χ => fourier 1 (χ0 g) * f g χ := by
      funext χ
      exact fadd _ _
    rw [h2, integral_const_mul] at h1
    have h3 : (fourier 1 (χ0 g) - 1) * ∫ χ, f g χ ∂μ = 0 := by rw [sub_mul, one_mul, h1, sub_self]
    rcases mul_eq_zero.1 h3 with h | h
    · exact absurd (sub_eq_zero.1 h) (fne _ h0)
    · exact h
  set v : G → Lp ℂ 2 μ := fun g => ContinuousMap.toLp (E := ℂ) 2 μ ℂ (f g) with hv
  have orth : Orthonormal ℂ v := by
    rw [orthonormal_iff_ite]
    intro g h
    rw [hv]
    simp only [ContinuousMap.inner_toLp]
    have prod : ∀ χ : X, f h χ * (starRingEnd ℂ) (f g χ) = f (h - g) χ := by
      intro χ
      have add : ∀ a b : G, ev (a + b) χ = ev a χ + ev b χ := fun a b => χ.2 a b
      have e1 : ev h χ = ev (h - g) χ + ev g χ := by
        rw [← add, sub_add_cancel]
      have e2 : (fourier 1 (ev g χ) : ℂ) * (starRingEnd ℂ) (fourier 1 (ev g χ)) = 1 := by
        rw [RCLike.mul_conj]
        simp [fourier_apply]
      rw [fapp, fapp, fapp, e1, fadd, mul_assoc, e2, mul_one]
    rw [integral_congr_ae (Eventually.of_forall prod)]
    split_ifs with hgh
    · subst hgh
      have : (fun χ => f (g - g) χ) = fun _ => (1 : ℂ) := by
        funext χ
        have z : ev (g - g) χ = 0 := by
          have add : ev (0 + 0) χ = ev 0 χ + ev 0 χ := χ.2 0 0
          rw [add_zero] at add
          have := left_eq_add.1 add
          rw [sub_self]
          exact this
        rw [fapp, z]
        simp [fourier_apply]
      rw [this]
      simp
    · exact zero _ (sub_ne_zero.2 fun hh => hgh hh.symm)
  -- an enumeration of part of `W`
  set w : ℕ → G := fun n => (hW.natEmbedding W n).1 with hwdef
  have winj : Function.Injective w := Subtype.val_injective.comp (hW.natEmbedding W).injective
  have wW : ∀ n, w n ∈ W := fun n => (hW.natEmbedding W n).2
  have away : ∀ k : ℤ, k ≠ 0 → Tendsto (fun n => k • w n) cofinite cofinite := by
    intro k hk
    refine Tendsto.cofinite_of_finite_preimage_singleton fun y => ?_
    have tors : {g : G | k • g = 0}.Finite := by
      refine (hfin k.natAbs (Int.natAbs_ne_zero.2 hk)).subset fun g hg => ?_
      have hg' : k • g = 0 := hg
      show k.natAbs • g = 0
      rcases Int.natAbs_eq k with h | h
      · rw [← natCast_zsmul, ← h]
        exact hg'
      · have : ((k.natAbs : ℤ)) = -k := by omega
        rw [← natCast_zsmul, this, neg_zsmul, hg', neg_zero]
    by_cases hne : (w ⁻¹' {g : G | k • g = y}).Nonempty
    · obtain ⟨n0, hn0⟩ := hne
      have : w ⁻¹' {g : G | k • g = y} ⊆ w ⁻¹' ((fun z => w n0 + z) '' {g : G | k • g = 0}) := by
        intro n hn
        refine ⟨w n - w n0, ?_, add_sub_cancel _ _⟩
        show k • (w n - w n0) = 0
        rw [zsmul_sub, show k • w n = y from hn, show k • w n0 = y from hn0, sub_self]
      exact ((tors.image _).preimage winj.injOn).subset this
    · rw [not_nonempty_iff_eq_empty] at hne
      have : (fun n => k • w n) ⁻¹' {y} = w ⁻¹' {g : G | k • g = y} := rfl
      rw [this, hne]
      exact finite_empty
  set haar : Measure UnitAddCircle := AddCircle.haarAddCircle with hhaar
  have null : ∀ J : Set UnitAddCircle, IsOpen J → J.Nonempty → μ {χ : X | ∀ n, ev (w n) χ ∉ J} = 0 := by
    intro J Jo ⟨j0, hj0⟩
    set B : Set X := {χ : X | ∀ n, ev (w n) χ ∉ J} with hB
    have Bc : IsClosed B := by
      have : B = ⋂ n, (ev (w n)) ⁻¹' Jᶜ := by
        ext χ
        simp [hB]
      rw [this]
      exact isClosed_iInter fun n => Jo.isClosed_compl.preimage (evc _)
    have Bm : MeasurableSet B := Bc.measurableSet
    set I : C(UnitAddCircle, ℂ) → ℕ → ℂ := fun g n => ∫ χ in B, g (ev (w n) χ) ∂μ with hI
    set lim : C(UnitAddCircle, ℂ) → ℂ := fun g => (μ.real B : ℂ) * ∫ t, g t ∂haar with hlim
    have intX : ∀ (g : C(UnitAddCircle, ℂ)) n, IntegrableOn (fun χ => g (ev (w n) χ)) B μ := fun g n =>
      ((g.continuous.comp (evc _)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)).integrableOn
    have intT : ∀ g : C(UnitAddCircle, ℂ), Integrable g haar := fun g =>
      g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    let S : Submodule ℂ C(UnitAddCircle, ℂ) :=
      { carrier := {g | Tendsto (I g) atTop (𝓝 (lim g))}
        zero_mem' := by
          have h1 : I 0 = fun _ => 0 := funext fun n => by simp [hI]
          have h2 : lim 0 = 0 := by simp [hlim]
          show Tendsto (I 0) atTop (𝓝 (lim 0))
          rw [h1, h2]
          exact tendsto_const_nhds
        add_mem' := by
          intro a b ha hb
          have h1 : I (a + b) = fun n => I a n + I b n := funext fun n => by
            simp only [hI, ContinuousMap.add_apply]
            exact integral_add (intX a n) (intX b n)
          have h2 : lim (a + b) = lim a + lim b := by
            simp only [hlim, ContinuousMap.add_apply]
            rw [integral_add (intT a) (intT b), mul_add]
          show Tendsto (I (a + b)) atTop (𝓝 (lim (a + b)))
          rw [h1, h2]
          exact ha.add hb
        smul_mem' := by
          intro c a ha
          have h1 : I (c • a) = fun n => c * I a n := funext fun n => by
            simp only [hI, ContinuousMap.smul_apply, smul_eq_mul]
            exact integral_const_mul _ _
          have h2 : lim (c • a) = c * lim a := by
            simp only [hlim, ContinuousMap.smul_apply, smul_eq_mul]
            rw [integral_const_mul]
            ring
          show Tendsto (I (c • a)) atTop (𝓝 (lim (c • a)))
          rw [h1, h2]
          exact ha.const_mul c }
    have Ibound : ∀ (g h : C(UnitAddCircle, ℂ)) n, ‖I g n - I h n‖ ≤ ‖g - h‖ := by
      intro g h n
      simp only [hI]
      rw [← integral_sub (intX g n) (intX h n)]
      refine le_trans (norm_setIntegral_le_of_norm_le_const (C := ‖g - h‖) (measure_lt_top μ B) fun χ _ => ?_) ?_
      · exact (g - h).norm_coe_le_norm _
      · exact le_trans (mul_le_mul_of_nonneg_left measureReal_le_one (norm_nonneg _)) (mul_one _).le
    have limbound : ∀ g h : C(UnitAddCircle, ℂ), ‖lim g - lim h‖ ≤ ‖g - h‖ := by
      intro g h
      simp only [hlim]
      rw [← mul_sub, ← integral_sub (intT g) (intT h), norm_mul, Complex.norm_real,
        Real.norm_of_nonneg measureReal_nonneg]
      refine le_trans (mul_le_mul measureReal_le_one ?_ (norm_nonneg _) zero_le_one) (one_mul _).le
      refine le_trans (norm_integral_le_of_norm_le_const (C := ‖g - h‖)
        (Eventually.of_forall fun t => (g - h).norm_coe_le_norm t)) ?_
      rw [probReal_univ, mul_one]
    have Sclosed : IsClosed (S : Set C(UnitAddCircle, ℂ)) := by
      refine isClosed_of_closure_subset fun g hg => ?_
      show Tendsto (I g) atTop (𝓝 (lim g))
      refine Metric.tendsto_atTop.2 fun ε ε0 => ?_
      obtain ⟨h, hhS, hgh⟩ := Metric.mem_closure_iff.1 hg (ε / 3) (by positivity)
      have hh : Tendsto (I h) atTop (𝓝 (lim h)) := hhS
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hh (ε / 3) (by positivity)
      refine ⟨N, fun n hn => ?_⟩
      rw [dist_eq_norm] at hgh
      have h1 := hN n hn
      rw [dist_eq_norm] at h1 ⊢
      have e1 : I g n - lim g = (I g n - I h n) + (I h n - lim h) + (lim h - lim g) := by ring
      rw [e1]
      refine lt_of_le_of_lt (norm_add₃_le) ?_
      have h2 := Ibound g h n
      have h3 := limbound h g
      rw [norm_sub_rev h g] at h3
      linarith
    have four : ∀ k : ℤ, (fourier k : C(UnitAddCircle, ℂ)) ∈ S := by
      intro k
      show Tendsto (I (fourier k)) atTop (𝓝 (lim (fourier k)))
      by_cases hk : k = 0
      · subst hk
        have h1 : I (fourier 0) = fun _ => (μ.real B : ℂ) := funext fun n => by
          simp only [hI, fourier_zero]
          rw [setIntegral_const, Complex.real_smul, mul_one]
        have h2 : lim (fourier 0) = (μ.real B : ℂ) := by
          simp only [hlim, fourier_zero]
          rw [integral_const, probReal_univ, one_smul, mul_one]
        rw [h1, h2]
        exact tendsto_const_nhds
      have h2 : lim (fourier k) = 0 := by
        have h3 : ∫ t, (fourier k : C(UnitAddCircle, ℂ)) t ∂haar = 0 := by
          have h4 := (orthonormal_iff_ite.1 (orthonormal_fourier (T := (1 : ℝ)))) 0 k
          rw [if_neg (Ne.symm hk), fourierLp, fourierLp, ContinuousMap.inner_toLp] at h4
          simp only [fourier_zero, map_one, mul_one] at h4
          exact h4
        simp only [hlim, h3, mul_zero]
      rw [h2]
      have h5 : ∀ n, I (fourier k) n = ∫ χ in B, v (k • w n) χ ∂μ := by
        intro n
        refine integral_congr_ae (ae_restrict_of_ae ?_)
        filter_upwards [ContinuousMap.coeFn_toLp (E := ℂ) (𝕜 := ℂ) (p := 2) μ (f (k • w n))] with χ hχ
        rw [hv]
        simp only [hχ, fapp]
        have hz : ev (k • w n) χ = k • ev (w n) χ :=
          map_zsmul (AddMonoidHom.mk' (χ : G → UnitAddCircle) χ.2) k (w n)
        rw [hz]
        simp [fourier_apply]
      have bessel : Tendsto (fun g : G => ∫ χ in B, v g χ ∂μ) cofinite (𝓝 0) := by
        set b : Lp ℂ 2 μ := indicatorConstLp 2 Bm (measure_ne_top μ B) (1 : ℂ) with hb
        have h6 := (orth.inner_products_summable b).tendsto_cofinite_zero
        have h7 : ∀ g, ‖∫ χ in B, v g χ ∂μ‖ = Real.sqrt (‖inner ℂ (v g) b‖ ^ 2) := by
          intro g
          rw [Real.sqrt_sq (norm_nonneg _), norm_inner_symm, hb,
            MeasureTheory.L2.inner_indicatorConstLp_one (𝕜 := ℂ) Bm (measure_ne_top μ B)]
        refine tendsto_zero_iff_norm_tendsto_zero.2 ?_
        have h8 := h6.sqrt
        rw [Real.sqrt_zero] at h8
        exact h8.congr fun g => (h7 g).symm
      have h9 := (bessel.comp (away k hk))
      rw [Nat.cofinite_eq_atTop] at h9
      exact h9.congr fun n => (h5 n).symm
    have all : ∀ g : C(UnitAddCircle, ℂ), g ∈ S := by
      intro g
      have h1 : (Submodule.span ℂ (range (@fourier (1 : ℝ)))).topologicalClosure ≤ S := by
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_) Sclosed
        rintro _ ⟨k, rfl⟩
        exact four k
      rw [span_fourier_closure_eq_top] at h1
      exact h1 Submodule.mem_top
    obtain ⟨u, u0, u1, u01⟩ := exists_continuous_zero_one_of_isClosed Jo.isClosed_compl
      (isClosed_singleton (x := j0)) (Set.disjoint_singleton_right.2 (not_not_intro hj0))
    set g : C(UnitAddCircle, ℂ) := ⟨fun t => (u t : ℂ), Complex.continuous_ofReal.comp u.continuous⟩ with hg
    have Ig : I g = fun _ => 0 := funext fun n => by
      simp only [hI]
      refine setIntegral_eq_zero_of_forall_eq_zero fun χ hχ => ?_
      show ((u (ev (w n) χ) : ℝ) : ℂ) = 0
      have : u (ev (w n) χ) = 0 := u0 (hχ n)
      rw [this, Complex.ofReal_zero]
    have h1 : Tendsto (I g) atTop (𝓝 (lim g)) := all g
    rw [Ig] at h1
    have h2 : lim g = 0 := (tendsto_nhds_unique tendsto_const_nhds h1).symm
    have pos : 0 < ∫ t, u t ∂haar := by
      refine (integral_pos_iff_support_of_nonneg (fun t => (u01 t).1)
        (u.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).2 ?_
      refine (u.continuous.isOpen_support).measure_pos haar ⟨j0, ?_⟩
      rw [Function.mem_support, u1 (mem_singleton j0)]
      exact one_ne_zero
    have h3 : ∫ t, g t ∂haar = ((∫ t, u t ∂haar : ℝ) : ℂ) := integral_ofReal
    simp only [hlim] at h2
    rw [h3, ← Complex.ofReal_mul, Complex.ofReal_eq_zero] at h2
    rcases mul_eq_zero.1 h2 with h | h
    · exact (measureReal_eq_zero_iff (measure_ne_top μ B)).1 h
    · exact absurd h pos.ne'
  have basis := TopologicalSpace.isBasis_countableBasis UnitAddCircle
  set 𝓑 := TopologicalSpace.countableBasis UnitAddCircle with h𝓑
  have union : μ (⋃ J ∈ 𝓑, {χ : X | ∀ n, ev (w n) χ ∉ J}) = 0 := by
    refine (measure_biUnion_null_iff (TopologicalSpace.countable_countableBasis UnitAddCircle)).2 fun J hJ => ?_
    refine null J (basis.isOpen hJ) (nonempty_iff_ne_empty.2 fun h => ?_)
    exact TopologicalSpace.empty_notMem_countableBasis UnitAddCircle (h ▸ hJ)
  obtain ⟨χ, hχ⟩ : ∃ χ : X, χ ∉ ⋃ J ∈ 𝓑, {χ : X | ∀ n, ev (w n) χ ∉ J} := by
    by_contra h
    push Not at h
    rw [eq_univ_of_forall h, measure_univ] at union
    exact one_ne_zero union
  refine ⟨AddMonoidHom.mk' (χ : G → UnitAddCircle) χ.2, basis.dense_iff.2 fun J hJ _ => ?_⟩
  have h1 : ¬ ∀ n, ev (w n) χ ∉ J := fun h => hχ (mem_iUnion₂.2 ⟨J, hJ, h⟩)
  push Not at h1
  obtain ⟨n, hn⟩ := h1
  exact ⟨ev (w n) χ, hn, w n, wW n, rfl⟩

/-! ### Sufficiency -/

/-- A transfinite choice of generators. -/
theorem transfinite {A I : Type} [AddCommGroup A] (c : G →+ A) (cinj : Function.Injective c)
    (κ : Cardinal.{0}) (hκ : ℵ₀ < κ) (hI : #I ≤ κ) (T : I → Set A)
    (pick : ∀ (i : I) (S : Set A), #S < κ → (∀ n, c n ∈ AddSubgroup.closure S → n = 0) →
      ∃ x ∈ T i, x ∉ S ∧ ∀ n, c n ∈ AddSubgroup.closure (insert x S) → n = 0) :
    ∃ x : I → A, Function.Injective x ∧ (∀ n, c n ∈ AddSubgroup.closure (range x) → n = 0) ∧
      ∀ i, x i ∈ T i := by
  classical
  have c0 : ∀ n, c n = 0 → n = 0 := fun n h => cinj (by rw [h, map_zero])
  have pick' : ∀ (i : I) (S : Set A), #S < κ →
      ∃ x ∈ T i, (∀ n, c n ∈ AddSubgroup.closure S → n = 0) →
        x ∉ S ∧ ∀ n, c n ∈ AddSubgroup.closure (insert x S) → n = 0 := by
    intro i S hS
    by_cases h : ∀ n, c n ∈ AddSubgroup.closure S → n = 0
    · obtain ⟨x, hx, h'⟩ := pick i S hS h
      exact ⟨x, hx, fun _ => h'⟩
    · have e0 : #(∅ : Set A) < κ := lt_of_le_of_lt mk_le_aleph0 hκ
      obtain ⟨x, hx, -⟩ := pick i ∅ e0 (fun n hn => by
        rw [AddSubgroup.closure_empty, AddSubgroup.mem_bot] at hn
        exact c0 n hn)
      exact ⟨x, hx, fun h' => absurd h' h⟩
  obtain ⟨r, wo, hr⟩ := exists_ord_eq I
  haveI := wo
  have pred : ∀ α : I, #{β // r β α} < κ := by
    intro α
    have h1 := card_typein_lt (r := r) α hr
    rw [Ordinal.card_typein] at h1
    exact lt_of_lt_of_le h1 hI
  have rng : ∀ (α : I) (g : ∀ β, r β α → A), #(range fun β : {β // r β α} => g β.1 β.2) < κ := fun α g =>
    lt_of_le_of_lt mk_range_le (pred α)
  let x : I → A := wo.wf.fix fun α g =>
    Classical.choose (pick' α (range fun β : {β // r β α} => g β.1 β.2) (rng α g))
  have hx : ∀ α, x α ∈ T α ∧
      ((∀ n, c n ∈ AddSubgroup.closure (range fun β : {β // r β α} => x β.1) → n = 0) →
        x α ∉ (range fun β : {β // r β α} => x β.1) ∧
        ∀ n, c n ∈ AddSubgroup.closure (insert (x α) (range fun β : {β // r β α} => x β.1)) → n = 0) := by
    intro α
    have h1 : x α = Classical.choose (pick' α (range fun β : {β // r β α} => x β.1)
        (rng α fun β _ => x β)) :=
      wo.wf.fix_eq _ α
    rw [h1]
    exact Classical.choose_spec (pick' α (range fun β : {β // r β α} => x β.1) (rng α fun β _ => x β))
  have mono : ∀ {β γ : I}, r β γ →
      AddSubgroup.closure (x '' {δ | r δ β ∨ δ = β}) ≤ AddSubgroup.closure (x '' {δ | r δ γ ∨ δ = γ}) := by
    intro β γ h
    refine AddSubgroup.closure_mono (image_mono fun δ hδ => Or.inl ?_)
    rcases hδ with hδ | rfl
    · exact _root_.trans hδ h
    · exact h
  -- an element of the group generated by points with indices in `P` is generated below one index in `P`
  have fin : ∀ (P : I → Prop), ∀ y ∈ AddSubgroup.closure (x '' {β | P β}),
      y = 0 ∨ ∃ β, P β ∧ y ∈ AddSubgroup.closure (x '' {γ | r γ β ∨ γ = β}) := by
    intro P y hy
    induction hy using AddSubgroup.closure_induction with
    | mem z hz =>
      obtain ⟨β, hβ, rfl⟩ := hz
      exact Or.inr ⟨β, hβ, AddSubgroup.subset_closure ⟨β, Or.inr rfl, rfl⟩⟩
    | zero => exact Or.inl rfl
    | add a b _ _ iha ihb =>
      rcases iha with rfl | ⟨β, hβ, ha⟩
      · rw [zero_add]
        exact ihb
      rcases ihb with rfl | ⟨γ, hγ, hb⟩
      · rw [add_zero]
        exact Or.inr ⟨β, hβ, ha⟩
      rcases trichotomous_of r β γ with h | h | h
      · exact Or.inr ⟨γ, hγ, add_mem (mono h ha) hb⟩
      · subst h
        exact Or.inr ⟨β, hβ, add_mem ha hb⟩
      · exact Or.inr ⟨β, hβ, add_mem ha (mono h hb)⟩
    | neg a _ iha =>
      rcases iha with rfl | ⟨β, hβ, ha⟩
      · exact Or.inl neg_zero
      · exact Or.inr ⟨β, hβ, neg_mem ha⟩
  have rg : ∀ α, (range fun β : {β // r β α} => x β.1) = x '' {β | r β α} := by
    intro α
    ext y
    constructor
    · rintro ⟨β, rfl⟩
      exact ⟨β.1, β.2, rfl⟩
    · rintro ⟨β, hβ, rfl⟩
      exact ⟨⟨β, hβ⟩, rfl⟩
  have step : ∀ α, (∀ β, r β α → ∀ n, c n ∈ AddSubgroup.closure (x '' {γ | r γ β ∨ γ = β}) → n = 0) →
      ∀ n, c n ∈ AddSubgroup.closure (range fun β : {β // r β α} => x β.1) → n = 0 := by
    intro α ih n hn
    rw [rg] at hn
    rcases fin _ _ hn with h0 | ⟨β, hβ, h⟩
    · exact c0 n h0
    · exact ih β hβ n h
  have good : ∀ α, ∀ n, c n ∈ AddSubgroup.closure (x '' {β | r β α ∨ β = α}) → n = 0 := by
    intro α
    induction α using wo.wf.induction with
    | _ α ih =>
      intro n hn
      have split : x '' {β | r β α ∨ β = α} = insert (x α) (range fun β : {β // r β α} => x β.1) := by
        rw [rg, ← image_insert_eq]
        congr 1
        ext β
        exact or_comm
      rw [split] at hn
      exact ((hx α).2 (step α ih)).2 n hn
  have new : ∀ α β, r β α → x α ≠ x β := by
    intro α β h heq
    exact ((hx α).2 (step α fun β _ => good β)).1 ⟨⟨β, h⟩, heq.symm⟩
  refine ⟨x, fun α β h => ?_, fun n hn => ?_, fun i => (hx i).1⟩
  · rcases trichotomous_of r α β with h1 | h1 | h1
    · exact absurd h.symm (new β α h1)
    · exact h1
    · exact absurd h (new α β h1)
  have hn' : c n ∈ AddSubgroup.closure (x '' {β : I | True}) := by
    rwa [show x '' {β : I | True} = range x by rw [setOf_true, image_univ]]
  rcases fin _ _ hn' with h0 | ⟨β, -, h⟩
  · exact c0 n h0
  · exact good β n h

theorem card_closure_le {A : Type} [AddCommGroup A] (S : Set A) :
    #(AddSubgroup.closure S) ≤ max ℵ₀ #S := by
  have h0 : (AddSubgroup.closure S : Set A) =
      range (Finsupp.linearCombination ℤ (fun s : S => (s : A))) := by
    rw [← LinearMap.coe_range, Finsupp.range_linearCombination, Subtype.range_coe,
      ← Submodule.span_int_eq_addSubgroupClosure]
    rfl
  have h1 : #(AddSubgroup.closure S) ≤ #(S →₀ ℤ) := by
    change #((AddSubgroup.closure S : Set A)) ≤ _
    rw [h0]
    exact mk_range_le
  refine le_trans h1 ?_
  rcases finite_or_infinite S with h | h
  · exact le_trans (mk_le_aleph0 (α := S →₀ ℤ)) (le_max_left _ _)
  · rw [mk_finsupp_of_infinite, mk_int, max_comm]

/-- Fewer than continuum many elements generate fewer than continuum many sums with `G`. -/
theorem small_sums [Countable G] (S : Set (bohr G)) (hS : #S < 𝔠) :
    #{y : bohr G | ∃ g : G, ∃ a ∈ AddSubgroup.closure S, y = e g + a} < 𝔠 := by
  have hA : #(AddSubgroup.closure S) < 𝔠 :=
    lt_of_le_of_lt (card_closure_le S) (max_lt aleph0_lt_continuum hS)
  have h1 : #{y : bohr G | ∃ g : G, ∃ a ∈ AddSubgroup.closure S, y = e g + a} ≤
      #(G × AddSubgroup.closure S) := by
    have h2 : {y : bohr G | ∃ g : G, ∃ a ∈ AddSubgroup.closure S, y = e g + a} ⊆
        range fun p : G × AddSubgroup.closure S => e p.1 + (p.2 : bohr G) := by
      rintro y ⟨g, a, ha, rfl⟩
      exact ⟨(g, ⟨a, ha⟩), rfl⟩
    exact le_trans (mk_le_mk_of_subset h2) mk_range_le
  refine lt_of_le_of_lt h1 ?_
  rw [mk_prod, lift_id, lift_id]
  exact mul_lt_of_lt aleph0_le_continuum (lt_of_le_of_lt mk_le_aleph0 aleph0_lt_continuum) hA

theorem mk_unitAddCircle : #UnitAddCircle = 𝔠 := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  rw [mk_congr (AddCircle.equivIco (1 : ℝ) 0)]
  exact mk_Ico_real (by norm_num)

/-- The step of the construction when every `G[n]` is finite. -/
theorem pick_finite [Countable G] (hfin : ∀ n : ℕ, n ≠ 0 → {g : G | n • g = 0}.Finite)
    (W : Set G) (hW : W.Infinite) (S : Set (bohr G)) (hS : #S < 𝔠)
    (inv : ∀ n : G, e n ∈ AddSubgroup.closure S → n = 0) :
    ∃ x ∈ closure (e '' W), x ∉ S ∧ ∀ n : G, e n ∈ AddSubgroup.closure (insert x S) → n = 0 := by
  obtain ⟨χ, hχ⟩ := exists_dense_character hfin W hW
  let ev : bohr G →+ UnitAddCircle :=
    { toFun := fun x => x.1 χ
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have evc : Continuous ev := (continuous_apply χ).comp continuous_subtype_val
  have surj : SurjOn ev (closure (e '' W)) univ := by
    have h1 : IsClosed (ev '' closure (e '' W)) := (isClosed_closure.isCompact.image evc).isClosed
    have h2 : χ '' W ⊆ ev '' closure (e '' W) := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨e w, subset_closure (mem_image_of_mem e hw), rfl⟩
    intro y _
    exact h1.closure_subset_iff.2 h2 (hχ y)
  set Y := {y : bohr G | ∃ g : G, ∃ a ∈ AddSubgroup.closure S, y = e g + a} with hY
  have Ys : #Y < 𝔠 := small_sums S hS
  set E : Set UnitAddCircle := ⋃ p : ℕ × Y, {t | p.1 ≠ 0 ∧ p.1 • t = ev p.2} with hE
  have Es : #E < 𝔠 := by
    have one : ∀ p : ℕ × Y, #{t : UnitAddCircle | p.1 ≠ 0 ∧ p.1 • t = ev p.2} ≤ ℵ₀ := by
      intro p
      refine le_of_lt (Set.Finite.lt_aleph0 ?_)
      by_cases hne : {t : UnitAddCircle | p.1 ≠ 0 ∧ p.1 • t = ev p.2}.Nonempty
      · obtain ⟨t0, h0, ht0⟩ := hne
        haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
        have tors := AddCircle.finite_torsion (p := (1 : ℝ)) (Nat.pos_of_ne_zero h0)
        refine (tors.image fun u => t0 + u).subset fun t ht => ⟨t - t0, ?_, add_sub_cancel _ _⟩
        show p.1 • (t - t0) = 0
        rw [nsmul_sub, ht.2, ht0, sub_self]
      · rw [not_nonempty_iff_eq_empty] at hne
        rw [hne]
        exact finite_empty
    have h1 := mk_iUnion_le (fun p : ℕ × Y => {t : UnitAddCircle | p.1 ≠ 0 ∧ p.1 • t = ev p.2})
    refine lt_of_le_of_lt h1 (mul_lt_of_lt aleph0_le_continuum ?_ ?_)
    · rw [mk_prod, lift_id, lift_id]
      exact mul_lt_of_lt aleph0_le_continuum (lt_of_le_of_lt mk_le_aleph0 aleph0_lt_continuum) Ys
    · exact lt_of_le_of_lt (ciSup_le' one) aleph0_lt_continuum
  obtain ⟨t, ht⟩ : ∃ t : UnitAddCircle, t ∉ E := by
    by_contra h
    push Not at h
    rw [eq_univ_of_forall h, mk_univ, mk_unitAddCircle] at Es
    exact lt_irrefl _ Es
  obtain ⟨x, hx, hxt⟩ := surj (mem_univ t)
  refine ⟨x, hx, fun hxS => ?_, fun n hn => ?_⟩
  · have h1 : x ∈ Y := ⟨0, x, AddSubgroup.subset_closure hxS, by rw [map_zero, zero_add]⟩
    refine ht (mem_iUnion.2 ⟨(1, ⟨x, h1⟩), one_ne_zero, ?_⟩)
    show (1 : ℕ) • t = ev x
    rw [one_nsmul, hxt]
  rw [Set.insert_eq, AddSubgroup.closure_union] at hn
  obtain ⟨b, hb, a, ha, hab⟩ := AddSubgroup.mem_sup.1 hn
  obtain ⟨l, rfl⟩ := AddSubgroup.mem_closure_singleton.1 hb
  by_cases hl : l = 0
  · subst hl
    rw [zero_smul, zero_add] at hab
    exact inv n (hab ▸ ha)
  exfalso
  have key : ∃ y ∈ Y, l.natAbs • x = y := by
    have h1 : l • x = e n - a := eq_sub_of_add_eq hab
    rcases Int.natAbs_eq l with h | h
    · refine ⟨e n + -a, ⟨n, -a, neg_mem ha, rfl⟩, ?_⟩
      rw [← natCast_zsmul, ← h, h1, sub_eq_add_neg]
    · refine ⟨e (-n) + a, ⟨-n, a, ha, rfl⟩, ?_⟩
      have h2 : ((l.natAbs : ℤ)) = -l := by omega
      rw [← natCast_zsmul, h2, neg_zsmul, h1, map_neg]
      abel
  obtain ⟨y, hy, hxy⟩ := key
  refine ht (mem_iUnion.2 ⟨(l.natAbs, ⟨y, hy⟩), Int.natAbs_ne_zero.2 hl, ?_⟩)
  show l.natAbs • t = ev y
  rw [← hxt, ← map_nsmul, hxy]

/-- In a group of prime exponent the closure of an infinite subset has at least continuum many points. -/
theorem continuum_le_closure_prime (p : ℕ) (pp : p.Prime) (hp : ∀ g : G, p • g = 0)
    (W : Set G) (hW : W.Infinite) : 𝔠 ≤ #(closure (e '' W)) := by
  classical
  haveI : Fact p.Prime := ⟨pp⟩
  haveI : NeZero p := ⟨pp.ne_zero⟩
  obtain ⟨_⟩ : Nonempty (Module (ZMod p) G) := ⟨AddCommGroup.zmodModule hp⟩
  obtain ⟨b, hbW, hspan, hli⟩ := exists_linearIndependent (ZMod p) W
  have binf : b.Infinite := by
    intro hfin
    haveI := Module.Finite.span_of_finite (ZMod p) hfin
    haveI : Finite ↥(Submodule.span (ZMod p) b) := Module.finite_of_finite (ZMod p)
    have h1 : W ⊆ (Submodule.span (ZMod p) b : Set G) := by
      rw [hspan]
      exact Submodule.subset_span
    exact hW ((Set.toFinite (Submodule.span (ZMod p) b : Set G)).subset h1)
  set w : ℕ → G := fun j => (binf.natEmbedding b j).1 with hw
  have wli : LinearIndependent (ZMod p) w := hli.comp (binf.natEmbedding b) (binf.natEmbedding b).injective
  have wW : ∀ j, w j ∈ W := fun j => hbW (binf.natEmbedding b j).2
  -- a character with prescribed values on the sequence
  have chars : ∀ a : ℕ → ZMod p, ∃ χ : G →+ UnitAddCircle, ∀ j, χ (w j) = ZMod.toAddCircle (a j) := by
    intro a
    set v := Module.Basis.span wli with hv
    obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (v.constr (ZMod p) a)
    refine ⟨(ZMod.toAddCircle (N := p)).comp φ.toAddMonoidHom, fun j => ?_⟩
    have h1 : φ.toAddMonoidHom (w j) = a j := by
      have h2 := LinearMap.congr_fun hφ (v j)
      rw [LinearMap.comp_apply, Module.Basis.constr_basis] at h2
      have h3 : (Submodule.span (ZMod p) (range w)).subtype (v j) = w j := by
        rw [hv, Module.Basis.span_apply]
        rfl
      rw [h3] at h2
      exact h2
    show ZMod.toAddCircle (φ.toAddMonoidHom (w j)) = ZMod.toAddCircle (a j)
    rw [h1]
  choose χ hχ using fun k : ℕ => chars fun j => if k ∈ (Denumerable.eqv (Finset ℕ)).symm j then 1 else 0
  set val : Bool → UnitAddCircle := fun d => ZMod.toAddCircle (N := p) (if d then 1 else 0) with hval
  have valinj : Function.Injective val := by
    intro a c h
    have h1 := ZMod.toAddCircle_injective p h
    revert h1
    cases a <;> cases c <;> simp
  have point : ∀ f : ℕ → Bool, ∃ x ∈ closure (e '' W), ∀ k, x.1 (χ k) = val (f k) := by
    intro f
    set C : ℕ → Set (bohr G) := fun n => closure (e '' W) ∩ {x | ∀ k < n, x.1 (χ k) = val (f k)} with hC
    have Cc : ∀ n, IsClosed (C n) := by
      intro n
      refine isClosed_closure.inter ?_
      have : {x : bohr G | ∀ k < n, x.1 (χ k) = val (f k)} = ⋂ k < n, {x : bohr G | x.1 (χ k) = val (f k)} := by
        ext x
        simp
      rw [this]
      exact isClosed_biInter fun k _ =>
        isClosed_eq ((continuous_apply (χ k)).comp continuous_subtype_val) continuous_const
    have Cne : ∀ n, (C n).Nonempty := by
      intro n
      set j := Denumerable.eqv (Finset ℕ) ((Finset.range n).filter fun k => f k = true) with hj
      refine ⟨e (w j), subset_closure (mem_image_of_mem e (wW j)), fun k hk => ?_⟩
      show χ k (w j) = val (f k)
      have h1 : (Denumerable.eqv (Finset ℕ)).symm j = (Finset.range n).filter fun k => f k = true := by
        rw [hj, Equiv.symm_apply_apply]
      rw [hχ k j, h1]
      simp only [hval, Finset.mem_filter, Finset.mem_range, hk, true_and]
    have Cmono : ∀ n, C (n + 1) ⊆ C n := fun n x hx => ⟨hx.1, fun k hk => hx.2 k (Nat.lt_succ_of_lt hk)⟩
    obtain ⟨x, hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed C Cmono Cne
      (Cc 0).isCompact Cc
    rw [mem_iInter] at hx
    exact ⟨x, (hx 0).1, fun k => (hx (k + 1)).2 k (Nat.lt_succ_self k)⟩
  choose x hxW hxv using point
  have xinj : Function.Injective x := by
    intro f g h
    funext k
    apply valinj
    rw [← hxv f k, ← hxv g k, h]
  have h1 : #(ℕ → Bool) ≤ #(closure (e '' W)) :=
    mk_le_of_injective (f := fun f => (⟨x f, hxW f⟩ : closure (e '' W))) fun f g h =>
      xinj (congrArg Subtype.val h)
  have h2 : #(ℕ → Bool) = 𝔠 := by simp
  rwa [h2] at h1

/-- The step of the construction in a group of prime exponent. -/
theorem pick_prime [Countable G] (p : ℕ) (pp : p.Prime) (hp : ∀ g : G, p • g = 0)
    (W : Set G) (hW : W.Infinite) (S : Set (bohr G)) (hS : #S < 𝔠)
    (inv : ∀ n : G, e n ∈ AddSubgroup.closure S → n = 0) :
    ∃ x ∈ closure (e '' W), x ∉ S ∧ ∀ n : G, e n ∈ AddSubgroup.closure (insert x S) → n = 0 := by
  set Y := {y : bohr G | ∃ g : G, ∃ a ∈ AddSubgroup.closure S, y = e g + a} with hY
  have Ys : #Y < 𝔠 := small_sums S hS
  obtain ⟨x, hx, hxY⟩ : ∃ x ∈ closure (e '' W), x ∉ Y := by
    by_contra h
    push Not at h
    have h1 : #(closure (e '' W)) ≤ #Y := mk_le_mk_of_subset fun x hx => h x hx
    exact lt_irrefl _ (lt_of_le_of_lt (le_trans (continuum_le_closure_prime p pp hp W hW) h1) Ys)
  have px : p • x = 0 := by
    have h1 : x ∈ closure (e '' (univ : Set G)) := by
      rw [image_univ]
      exact dense_e x
    have h2 := nsmul_const p x univ 0 (fun g _ => by rw [hp g, hp 0]) h1
    rwa [map_zero, nsmul_zero] at h2
  refine ⟨x, hx, fun hxS => hxY ⟨0, x, AddSubgroup.subset_closure hxS, by rw [map_zero, zero_add]⟩,
    fun n hn => ?_⟩
  rw [Set.insert_eq, AddSubgroup.closure_union] at hn
  obtain ⟨b, hb, a, ha, hab⟩ := AddSubgroup.mem_sup.1 hn
  obtain ⟨l, rfl⟩ := AddSubgroup.mem_closure_singleton.1 hb
  have pxz : (p : ℤ) • x = 0 := by rw [natCast_zsmul]; exact px
  by_cases hl : (p : ℤ) ∣ l
  · obtain ⟨m, hm⟩ := hl
    have h1 : l • x = 0 := by rw [hm, mul_comm, mul_zsmul, pxz, smul_zero]
    rw [h1, zero_add] at hab
    exact inv n (hab ▸ ha)
  exfalso
  have cop : IsCoprime l (p : ℤ) :=
    ((Nat.prime_iff_prime_int.1 pp).coprime_iff_not_dvd.2 hl).symm
  obtain ⟨u, v, huv⟩ := cop
  have h1 : l • x = e n - a := eq_sub_of_add_eq hab
  have h2 : x = e (u • n) + -(u • a) := by
    have h3 : x = u • (l • x) + v • ((p : ℤ) • x) := by
      have h4 : l * u + (p : ℤ) * v = 1 := by rw [← huv]; ring
      rw [← mul_zsmul', ← mul_zsmul', ← add_zsmul, h4, one_zsmul]
    rw [pxz, smul_zero, add_zero, h1, smul_sub] at h3
    rw [map_zsmul, ← sub_eq_add_neg]
    exact h3
  exact hxY ⟨u • n, -(u • a), neg_mem (zsmul_mem ha u), h2⟩

theorem meets_of_condition [Countable G]
    (h : (∃ p : ℕ, p.Prime ∧ ∀ g : G, p • g = 0) ∨ ∀ n : ℕ, n ≠ 0 → {g : G | n • g = 0}.Finite) :
    ∃ M : AddSubgroup (bohr G), (∀ g : G, e g ∈ M → g = 0) ∧
      (∀ W : Set G, W.Infinite → ∃ m ∈ M, m ∈ closure (e '' W)) ∧ (Infinite G → #M = 𝔠) := by
  have Ic : #{W : Set G // W.Infinite} ≤ 𝔠 := by
    refine le_trans (mk_subtype_le _) ?_
    rw [mk_set, ← two_power_aleph0]
    exact power_le_power_left two_ne_zero mk_le_aleph0
  have step : ∀ (W : {W : Set G // W.Infinite}) (S : Set (bohr G)), #S < 𝔠 →
      (∀ n : G, e n ∈ AddSubgroup.closure S → n = 0) →
      ∃ x ∈ closure (e '' W.1), x ∉ S ∧ ∀ n : G, e n ∈ AddSubgroup.closure (insert x S) → n = 0 := by
    intro W S hS inv
    rcases h with ⟨p, pp, hp⟩ | hfin
    · exact pick_prime p pp hp W.1 W.2 S hS inv
    · exact pick_finite hfin W.1 W.2 S hS inv
  obtain ⟨x, xinj, h0, hxT⟩ := transfinite (e (G := G)) e_injective 𝔠 aleph0_lt_continuum Ic
    (fun W : {W : Set G // W.Infinite} => closure (e '' W.1)) step
  refine ⟨AddSubgroup.closure (range x), h0,
    fun W hW => ⟨x ⟨W, hW⟩, AddSubgroup.subset_closure (mem_range_self _), hxT ⟨W, hW⟩⟩, fun _ => ?_⟩
  refine le_antisymm ?_ ?_
  · refine le_trans (card_closure_le _) (max_le aleph0_le_continuum ?_)
    exact le_trans mk_range_le Ic
  · set g := Infinite.natEmbedding G with hg
    set W : (ℕ → Bool) → Set G := fun f => range fun n => g (2 * n + cond (f n) 1 0) with hW
    have Winf : ∀ f, (W f).Infinite := by
      intro f
      refine infinite_range_of_injective fun a b h => ?_
      have h1 := g.injective h
      cases ha : f a <;> cases hb : f b <;> simp [ha, hb] at h1 <;> omega
    have Wsub : ∀ f f', W f = W f' → ∀ n, f n = f' n := by
      intro f f' h n
      have h1 : g (2 * n + cond (f n) 1 0) ∈ W f' := h ▸ mem_range_self n
      obtain ⟨m, hm⟩ := h1
      have h2 := g.injective hm
      cases ha : f n <;> cases hb : f' m <;> simp [ha, hb] at h2
      · obtain rfl : m = n := by omega
        rw [hb]
      · omega
      · omega
      · obtain rfl : m = n := by omega
        rw [hb]
    have h1 : #(ℕ → Bool) ≤ #{W : Set G // W.Infinite} :=
      mk_le_of_injective (f := fun f => (⟨W f, Winf f⟩ : {W : Set G // W.Infinite})) fun f f' h =>
        funext (Wsub f f' (congrArg Subtype.val h))
    have h2 : #(ℕ → Bool) = 𝔠 := by simp
    rw [h2] at h1
    refine le_trans h1 ?_
    exact mk_le_of_injective (f := fun i => (⟨x i, AddSubgroup.subset_closure (mem_range_self i)⟩ :
      AddSubgroup.closure (range x))) fun i j h => xinj (congrArg Subtype.val h)

/-- Which countably infinite groups carry a subgroup of `bG` meeting `G` in `0` and every closure. -/
theorem which_groups [Countable G] :
    (∃ M : AddSubgroup (bohr G), (∀ g : G, e g ∈ M → g = 0) ∧
      ∀ W : Set G, W.Infinite → ∃ m ∈ M, m ∈ closure (e '' W)) ↔
    ((∃ p : ℕ, p.Prime ∧ ∀ g : G, p • g = 0) ∨ ∀ n : ℕ, n ≠ 0 → {g : G | n • g = 0}.Finite) :=
  ⟨fun ⟨M, h0, hM⟩ => condition_of_meets M h0 hM, fun h =>
    let ⟨M, h0, hM, _⟩ := meets_of_condition h
    ⟨M, h0, hM⟩⟩

theorem consequences [Infinite G] (M : AddSubgroup (bohr G)) (h0 : ∀ g : G, e g ∈ M → g = 0)
    (hM : ∀ W : Set G, W.Infinite → ∃ m ∈ M, m ∈ closure (e '' W)) :
    (∀ A : Set G, A ∈ vicU (null e M) ↔ (0 : G) ∈ A ∧ Aᶜ.Finite) ∧
    (∀ q : Ultrafilter G, (q : Filter G) ≤ vicU (null e M) ↔ q = pure 0 ∨ (q : Filter G) ≤ cofinite) ∧
    (∀ q r : Ultrafilter G, (q : Filter G) ≤ vicU (null e M) → (r : Filter G) ≤ vicU (null e M) →
      ((q + r : Ultrafilter G) : Filter G) ≤ vicU (null e M)) ∧
    (∀ A ∈ vicU (null e M), IsNbhd (vicU (null e M)) A) ∧
    (∀ t : TopologicalSpace G, @IsTopologicalAddGroup G t _ →
      (∀ U ∈ @nhds G t 0, IsNbhd (vicU (null e M)) U) → ∀ U ∈ @nhds G t 0, U = Set.univ) ∧
    (∃ q : Ultrafilter G, (q : Filter G) ≤ vicU (null e M) ∧ q ∉ null e M) := by
  have hv : ∀ A : Set G, A ∈ vicU (null e M) ↔ (0 : G) ∈ A ∧ Aᶜ.Finite := by
    intro A
    constructor
    · intro hA
      refine ⟨zero_mem_of_mem_vicU e M A hA, ?_⟩
      by_contra hinf
      obtain ⟨m, hm, hcl⟩ := hM _ hinf
      exact (mem_vicU_iff e M A).1 hA m hm hcl
    · rintro ⟨hz, hfin⟩
      refine (mem_vicU_iff e M A).2 fun m hm hcl => ?_
      rw [(hfin.image e).isClosed.closure_eq] at hcl
      obtain ⟨n, hn, rfl⟩ := hcl
      exact hn (h0 n hm ▸ hz)
  have hnb : ∀ A ∈ vicU (null e M), IsNbhd (vicU (null e M)) A := by
    intro A hA
    obtain ⟨hz, hfin⟩ := (hv A).1 hA
    refine ⟨A, Subset.rfl, hz, fun x hx => (hv _).2 ⟨by simpa using hx, ?_⟩⟩
    have : {y | x + y ∈ A}ᶜ = (fun y => x + y) ⁻¹' Aᶜ := rfl
    rw [this]
    exact hfin.preimage (add_right_injective x).injOn
  refine ⟨hv, fun q => ?_, fun q r hq hr => semigroup_of_nbhds hnb q r hq hr, hnb,
    fun t ht hU U hU0 => ?_, ?_⟩
  · constructor
    · intro hq
      rcases Ultrafilter.le_cofinite_or_eq_pure q with h | ⟨a, ha⟩
      · exact Or.inr h
      refine Or.inl ?_
      by_cases ha0 : a = 0
      · rw [ha, ha0]
      have h1 : ({a}ᶜ : Set G) ∈ vicU (null e M) :=
        (hv _).2 ⟨fun h => ha0 (mem_singleton_iff.1 h).symm, by rw [compl_compl]; exact finite_singleton a⟩
      have h2 : ({a}ᶜ : Set G) ∈ q := hq h1
      rw [ha, Ultrafilter.mem_pure] at h2
      exact absurd rfl h2
    · rintro (rfl | h) A hA
      · exact (hv A).1 hA |>.1
      · exact h (show Aᶜ.Finite from ((hv A).1 hA).2)
  · letI := t
    haveI := ht
    obtain ⟨W, hW, hWU⟩ := exists_nhds_zero_half hU0
    have cof : ∀ V ∈ 𝓝 (0 : G), Vᶜ.Finite := fun V hV =>
      ((hv V).1 (mem_of_isNbhd (hU V hV))).2
    refine Set.eq_univ_of_forall fun z => ?_
    have h1 : (Wᶜ ∪ (fun v => z - v) ⁻¹' Wᶜ).Finite :=
      (cof W hW).union ((cof W hW).preimage sub_right_injective.injOn)
    obtain ⟨v, hv'⟩ := h1.exists_notMem
    rw [mem_union, not_or] at hv'
    have h2 : v ∈ W := not_not.1 hv'.1
    have h3 : z - v ∈ W := not_not.1 hv'.2
    have h4 := hWU v h2 (z - v) h3
    rwa [add_sub_cancel] at h4
  · obtain ⟨g, hg⟩ := exists_ne (0 : G)
    have h1 : e g ∉ M := fun h => hg (h0 g h)
    obtain ⟨q, hq1, hq2⟩ : ∃ q : Ultrafilter G, (q : Filter G) ≤ cofinite ∧ lam e q = e g := by
      have hne : (comap e (𝓝 (e g)) ⊓ cofinite).NeBot := by
        refine inf_neBot_iff.2 fun {s} hs {t} ht => ?_
        obtain ⟨u, hu, hus⟩ := mem_comap.1 hs
        have hfin : tᶜ.Finite := ht
        have h2 : (u ∩ range e).Infinite := by
          intro hf
          haveI : Infinite (bohr G) := Infinite.of_injective e e_injective
          haveI := neBot_nhdsNE (e g)
          obtain ⟨W, hWu, hWo, h1W⟩ := mem_nhds_iff.1 hu
          have hf' : ((W ∩ range e) \ {e g}).Finite := (hf.subset (inter_subset_inter_left _ hWu)).subset sdiff_subset
          have hW' : IsOpen (W \ ((W ∩ range e) \ {e g})) := hWo.sdiff hf'.isClosed
          have h1W' : e g ∈ W \ ((W ∩ range e) \ {e g}) := ⟨h1W, fun h => h.2 rfl⟩
          have h3 : (W \ ((W ∩ range e) \ {e g})) ∩ {e g}ᶜ ∈ 𝓝[≠] (e g) :=
            inter_mem (mem_nhdsWithin_of_mem_nhds (hW'.mem_nhds h1W')) self_mem_nhdsWithin
          obtain ⟨y, hy⟩ := Filter.nonempty_of_mem h3
          have h4 : IsOpen ((W \ ((W ∩ range e) \ {e g})) \ {e g}) := hW'.sdiff isClosed_singleton
          obtain ⟨w, hw, a, ha⟩ := mem_closure_iff.1 (dense_e y) _ h4 ⟨hy.1, hy.2⟩
          exact hw.1.2 ⟨⟨hw.1.1, a, ha⟩, hw.2⟩
        have h5 : ((u ∩ range e) \ (e '' tᶜ)).Nonempty := (h2.sdiff (hfin.image e)).nonempty
        obtain ⟨_, ⟨hyu, a, rfl⟩, hyt⟩ := h5
        refine ⟨a, hus hyu, ?_⟩
        by_contra hat
        exact hyt ⟨a, hat, rfl⟩
      haveI := hne
      refine ⟨Ultrafilter.of (comap e (𝓝 (e g)) ⊓ cofinite), (Ultrafilter.of_le _).trans inf_le_right, ?_⟩
      exact lam_eq e (tendsto_comap.mono_left ((Ultrafilter.of_le _).trans inf_le_left))
    refine ⟨q, fun A hA => hq1 (show Aᶜ.Finite from ((hv A).1 hA).2), fun h => h1 ?_⟩
    have : lam e q ∈ M := h
    rwa [hq2] at this

/-! ### Groups of arbitrary cardinality -/

/-- The elements of the compactification are additive in the character. -/
theorem val_add (x : bohr G) (a b : G →+ UnitAddCircle) : x.1 (a + b) = x.1 a + x.1 b := by
  have h : ∀ y : bohr G, y ∈ closure (range (e (G := G))) → y.1 (a + b) = y.1 a + y.1 b := by
    intro y hy
    have h1 : closure (range (e (G := G))) ⊆ {y : bohr G | y.1 (a + b) = y.1 a + y.1 b} := by
      refine closure_minimal ?_ (isClosed_eq ((continuous_apply _).comp continuous_subtype_val)
        (((continuous_apply a).comp continuous_subtype_val).add ((continuous_apply b).comp continuous_subtype_val)))
      rintro _ ⟨g, rfl⟩
      rfl
    exact h1 hy
  exact h x (dense_e x)

/-- A closure of a countably infinite set has at most `2 ^ continuum` points. -/
theorem closure_countable_le (W : Set G) (hW : W.Infinite) (hc : W.Countable) :
    #(closure (e '' W)) ≤ 2 ^ 𝔠 := by
  classical
  haveI := hc.to_subtype
  haveI := hW.to_subtype
  obtain ⟨_⟩ := nonempty_denumerable W
  set w : ℕ → G := fun n => ((Denumerable.eqv W).symm n).1 with hw
  have rw' : range w = W := by
    ext y
    constructor
    · rintro ⟨n, rfl⟩
      exact ((Denumerable.eqv W).symm n).2
    · intro hy
      exact ⟨Denumerable.eqv W ⟨y, hy⟩, by simp [hw]⟩
  have lim : ∀ x : closure (e '' W), ∃ U : Ultrafilter ℕ, Tendsto (fun n => e (w n)) U (𝓝 x.1) := by
    intro x
    have h1 : (comap (fun n => e (w n)) (𝓝 x.1)).NeBot := by
      refine comap_neBot fun s hs => ?_
      obtain ⟨y, hys, g, hg, hgy⟩ := mem_closure_iff_nhds.1 x.2 s hs
      rw [← rw'] at hg
      obtain ⟨n, rfl⟩ := hg
      exact ⟨n, show e (w n) ∈ s by rw [hgy]; exact hys⟩
    haveI := h1
    exact ⟨Ultrafilter.of (comap (fun n => e (w n)) (𝓝 x.1)), tendsto_comap.mono_left (Ultrafilter.of_le _)⟩
  choose U hU using lim
  have inj : Function.Injective U := by
    intro x y h
    exact Subtype.ext (tendsto_nhds_unique (hU x) (h ▸ hU y))
  refine le_trans (mk_le_of_injective inj) ?_
  have h2 : Function.Injective fun V : Ultrafilter ℕ => (V : Filter ℕ).sets :=
    fun a b h => Ultrafilter.coe_injective (Filter.filter_eq h)
  refine le_trans (mk_le_of_injective h2) (le_of_eq ?_)
  rw [mk_set, mk_set, mk_nat, two_power_aleph0]

/-- Necessity of the bound on the cardinality of `G`. -/
theorem card_le_closure (M : AddSubgroup (bohr G)) (h0 : ∀ g : G, e g ∈ M → g = 0)
    (hM : ∀ W : Set G, W.Infinite → ∃ m ∈ M, m ∈ closure (e '' W)) (W : Set G) (hW : W.Infinite) :
    #G ≤ #(closure (e '' W)) := by
  have pick : ∀ g : G, ∃ m ∈ M, m - e g ∈ closure (e '' W) := by
    intro g
    obtain ⟨m, hm, hcl⟩ := hM _ (hW.image (add_right_injective g).injOn)
    refine ⟨m, hm, ?_⟩
    refine map_mem_closure (f := fun y : bohr G => y - e g) (continuous_id.sub continuous_const) hcl ?_
    rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    refine ⟨w, hw, ?_⟩
    show e w = e (g + w) - e g
    rw [map_add, add_sub_cancel_left]
  choose m hmM hmc using pick
  refine mk_le_of_injective (f := fun g => (⟨m g - e g, hmc g⟩ : closure (e '' W))) fun g h hgh => ?_
  have h1 : m g - e g = m h - e h := congrArg Subtype.val hgh
  have h2 : e (g - h) = m g - m h := by
    rw [map_sub]
    have : m g = m h - e h + e g := by rw [← h1, sub_add_cancel]
    rw [this]
    abel
  exact sub_eq_zero.1 (h0 _ (h2 ▸ M.sub_mem (hmM g) (hmM h)))

theorem card_le_of_meets [Infinite G] (M : AddSubgroup (bohr G)) (h0 : ∀ g : G, e g ∈ M → g = 0)
    (hM : ∀ W : Set G, W.Infinite → ∃ m ∈ M, m ∈ closure (e '' W)) : #G ≤ 2 ^ 𝔠 := by
  set W := range (Infinite.natEmbedding G) with hW
  have Wi : W.Infinite := infinite_range_of_injective (Infinite.natEmbedding G).injective
  exact le_trans (card_le_closure M h0 hM W Wi) (closure_countable_le W Wi (countable_range _))

/-- A subgroup of `G` is closed in the Bohr topology. -/
theorem mem_of_e_mem_closure (H : AddSubgroup G) (g : G) (hg : e g ∈ closure (e '' (H : Set G))) : g ∈ H := by
  by_contra h
  have h1 : (QuotientAddGroup.mk g : G ⧸ H) ≠ 0 := fun h1 => h ((QuotientAddGroup.eq_zero_iff g).1 h1)
  obtain ⟨d, hd⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero h1
  set χ : G →+ UnitAddCircle :=
    PG.Bohr.ratCircle.comp ((d : (G ⧸ H) →+ AddCircle (1 : ℚ)).comp (QuotientAddGroup.mk' H)) with hχ
  have h2 : closure (e '' (H : Set G)) ⊆ {y : bohr G | y.1 χ = 0} := by
    refine closure_minimal ?_ (isClosed_eq ((continuous_apply χ).comp continuous_subtype_val) continuous_const)
    rintro _ ⟨a, ha, rfl⟩
    show χ a = 0
    have : (QuotientAddGroup.mk a : G ⧸ H) = 0 := (QuotientAddGroup.eq_zero_iff a).2 ha
    change PG.Bohr.ratCircle ((d : (G ⧸ H) →+ AddCircle (1 : ℚ)) (QuotientAddGroup.mk a)) = 0
    rw [this, map_zero, map_zero]
  have h3 : χ g = 0 := h2 hg
  exact hd (PG.Bohr.ratCircle_injective (by rw [map_zero]; exact h3))

/-- If `G` has finitely many elements of order dividing `k`, then so does the compactification. -/
theorem torsion_finite (k : ℕ) (hk : k ≠ 0) (hfin : {g : G | k • g = 0}.Finite) :
    {x : bohr G | k • x = 0}.Finite := by
  classical
  set F : AddSubgroup G := (nsmulAddMonoidHom k : G →+ G).ker with hF
  haveI : Finite F := hfin.to_subtype
  -- homomorphisms of the finite group `F` to the circle
  haveI : Finite (F →+ UnitAddCircle) := by
    haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    haveI : Fintype F := Fintype.ofFinite F
    have tors := AddCircle.finite_torsion (p := (1 : ℝ)) (Fintype.card_pos : 0 < Fintype.card F)
    haveI := tors.to_subtype
    refine Finite.of_injective (β := F → {u : UnitAddCircle | Fintype.card F • u = 0})
      (fun f a => ⟨f a, by
        show Fintype.card F • f a = 0
        rw [← map_nsmul, card_nsmul_eq_zero, map_zero]⟩) fun f g h => ?_
    exact AddMonoidHom.ext fun a => congrArg Subtype.val (congrFun h a)
  haveI : Finite ((F →+ UnitAddCircle) →+ UnitAddCircle) → True := fun _ => trivial
  set r : (G →+ UnitAddCircle) → (F →+ UnitAddCircle) := fun χ => χ.comp F.subtype with hr
  -- a character trivial on `F` is `k` times a character
  have factor : ∀ χ : G →+ UnitAddCircle, r χ = 0 → ∃ ψ : G →+ UnitAddCircle, χ = k • ψ := by
    intro χ hχ
    set f : G →+ G := nsmulAddMonoidHom k with hf
    have hker : f.ker ≤ χ.ker := fun a ha => by
      have := DFunLike.congr_fun hχ (⟨a, ha⟩ : F)
      exact this
    set χ' : f.range →+ UnitAddCircle :=
      (QuotientAddGroup.lift f.ker χ hker).comp (QuotientAddGroup.quotientKerEquivRange f).symm.toAddMonoidHom
      with hχ'
    obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property
      f.range.subtype.toIntLinearMap Subtype.val_injective χ'.toIntLinearMap
    refine ⟨ψ.toAddMonoidHom, AddMonoidHom.ext fun a => ?_⟩
    have h1 := LinearMap.congr_fun hψ ⟨f a, a, rfl⟩
    have h2 : (QuotientAddGroup.quotientKerEquivRange f).symm ⟨f a, a, rfl⟩ = QuotientAddGroup.mk a := by
      rw [AddEquiv.symm_apply_eq]
      rfl
    have h3 : χ' ⟨f a, a, rfl⟩ = χ a := by
      simp only [hχ', AddMonoidHom.comp_apply, AddEquiv.toAddMonoidHom_eq_coe, AddMonoidHom.coe_coe, h2]
      rfl
    have h4 : ψ (k • a) = χ a := h1.trans h3
    show χ a = k • ψ a
    rw [← h4, map_nsmul]
  have inv : ∀ x : bohr G, k • x = 0 → ∀ χ χ' : G →+ UnitAddCircle, r χ = r χ' → x.1 χ = x.1 χ' := by
    intro x hx χ χ' h
    have h1 : r (χ - χ') = 0 := by
      refine AddMonoidHom.ext fun a => ?_
      have := DFunLike.congr_fun h a
      show χ a - χ' a = 0
      exact sub_eq_zero.2 this
    obtain ⟨ψ, hψ⟩ := factor _ h1
    let xh : (G →+ UnitAddCircle) →+ UnitAddCircle := AddMonoidHom.mk' x.1 (val_add x)
    have h2 : xh (χ - χ') = 0 := by
      rw [hψ, map_nsmul]
      exact congrFun (congrArg (fun y : bohr G => y.1) hx) ψ
    rw [map_sub] at h2
    exact sub_eq_zero.1 h2
  -- so such an `x` is determined by a function on the finite set of characters of `F`
  have sec : ∀ φ : range r, ∃ χ, r χ = φ.1 := fun φ => φ.2
  choose s hs using sec
  haveI : Finite {u : UnitAddCircle | k • u = 0} := by
    haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    exact (AddCircle.finite_torsion (p := (1 : ℝ)) (Nat.pos_of_ne_zero hk)).to_subtype
  have key : ∀ x : bohr G, k • x = 0 → ∀ χ, k • x.1 χ = 0 := fun x hx χ =>
    congrFun (congrArg (fun y : bohr G => y.1) hx) χ
  refine Set.finite_coe_iff.1 (Finite.of_injective
    (β := range r → {u : UnitAddCircle | k • u = 0})
    (fun x φ => ⟨x.1.1 (s φ), key x.1 x.2 (s φ)⟩) fun x y h => ?_)
  refine Subtype.ext (Subtype.ext (funext fun χ => ?_))
  have h1 : x.1.1 (s ⟨r χ, χ, rfl⟩) = y.1.1 (s ⟨r χ, χ, rfl⟩) :=
    congrArg Subtype.val (congrFun h ⟨r χ, χ, rfl⟩)
  rw [inv x.1 x.2 χ _ (hs ⟨r χ, χ, rfl⟩).symm, inv y.1 y.2 χ _ (hs ⟨r χ, χ, rfl⟩).symm]
  exact h1

/-- The step of the construction for a group of arbitrary cardinality. -/
theorem pick_general
    (big : ∀ W : Set G, W.Infinite → W.Countable → 2 ^ 𝔠 ≤ #(closure (e '' W)))
    (h : (∃ p : ℕ, p.Prime ∧ ∀ g : G, p • g = 0) ∨ ∀ n : ℕ, n ≠ 0 → {g : G | n • g = 0}.Finite)
    (W : Set G) (hW : W.Infinite) (hc : W.Countable) (S : Set (bohr G)) (hS : #S < 2 ^ 𝔠)
    (inv : ∀ n : G, e n ∈ AddSubgroup.closure S → n = 0) :
    ∃ x ∈ closure (e '' W), x ∉ S ∧ ∀ n : G, e n ∈ AddSubgroup.closure (insert x S) → n = 0 := by
  classical
  have big0 : ℵ₀ < (2 : Cardinal.{0}) ^ 𝔠 := lt_trans aleph0_lt_continuum (cantor 𝔠)
  set H : AddSubgroup G := AddSubgroup.closure W with hH
  have Hc : (H : Set G).Countable := by
    haveI := hc.to_subtype
    have h1 : #(AddSubgroup.closure W) ≤ ℵ₀ :=
      le_trans (card_closure_le W) (max_le le_rfl mk_le_aleph0)
    exact le_aleph0_iff_set_countable.1 h1
  set K : AddSubgroup (bohr G) := (H.map e).topologicalClosure with hK
  have Kcl : (K : Set (bohr G)) = closure (e '' (H : Set G)) := rfl
  have WK : closure (e '' W) ⊆ K := by
    rw [Kcl]
    exact closure_mono (image_mono AddSubgroup.subset_closure)
  set Y : Set (bohr G) := {y | y ∈ K ∧ ∃ g : G, ∃ a ∈ AddSubgroup.closure S, y = e g + a} with hY
  have Ys : #Y < 2 ^ 𝔠 := by
    have hA : #(AddSubgroup.closure S) < 2 ^ 𝔠 := lt_of_le_of_lt (card_closure_le S) (max_lt big0 hS)
    have one : ∀ a : AddSubgroup.closure S, #{y : bohr G | y ∈ K ∧ ∃ g : G, y = e g + (a : bohr G)} ≤ ℵ₀ := by
      intro a
      refine le_aleph0_iff_set_countable.2 ?_
      by_cases hne : {y : bohr G | y ∈ K ∧ ∃ g : G, y = e g + (a : bohr G)}.Nonempty
      · obtain ⟨y0, h0, g0, hg0⟩ := hne
        refine (Hc.image fun d => y0 + e d).mono ?_
        rintro y ⟨hy, g, hg⟩
        have h1 : y - y0 = e (g - g0) := by
          rw [map_sub, hg, hg0]
          abel
        have h2 : g - g0 ∈ H := by
          refine mem_of_e_mem_closure H _ ?_
          rw [← h1, ← Kcl]
          exact K.sub_mem hy h0
        refine ⟨g - g0, h2, ?_⟩
        show y0 + e (g - g0) = y
        rw [← h1, add_sub_cancel]
      · rw [not_nonempty_iff_eq_empty] at hne
        rw [hne]
        exact countable_empty
    have h1 : Y ⊆ ⋃ a : AddSubgroup.closure S, {y : bohr G | y ∈ K ∧ ∃ g : G, y = e g + (a : bohr G)} := by
      rintro y ⟨hy, g, a, ha, hga⟩
      exact mem_iUnion.2 ⟨⟨a, ha⟩, hy, g, hga⟩
    refine lt_of_le_of_lt (le_trans (mk_le_mk_of_subset h1) (mk_iUnion_le _)) ?_
    exact mul_lt_of_lt big0.le hA (lt_of_le_of_lt (ciSup_le' one) big0)
  have xS : ∀ x ∈ closure (e '' W), x ∉ Y → x ∉ S := fun x hx hxY hxS =>
    hxY ⟨WK hx, 0, x, AddSubgroup.subset_closure hxS, by rw [map_zero, zero_add]⟩
  have conclude : ∀ x ∈ closure (e '' W), ∀ (n : G) (l : ℤ) (a : bohr G), a ∈ AddSubgroup.closure S →
      l • x + a = e n → l ≠ 0 → l.natAbs • x ∈ Y := by
    intro x hx n l a ha hab _
    have h1 : l • x = e n - a := eq_sub_of_add_eq hab
    refine ⟨K.nsmul_mem (WK hx) _, ?_⟩
    rcases Int.natAbs_eq l with h | h
    · refine ⟨n, -a, neg_mem ha, ?_⟩
      rw [← natCast_zsmul, ← h, h1, sub_eq_add_neg]
    · refine ⟨-n, a, ha, ?_⟩
      have h2 : ((l.natAbs : ℤ)) = -l := by omega
      rw [← natCast_zsmul, h2, neg_zsmul, h1, map_neg]
      abel
  rcases h with ⟨p, pp, hp⟩ | hfin
  · obtain ⟨x, hx, hxY⟩ : ∃ x ∈ closure (e '' W), x ∉ Y := by
      by_contra h
      push Not at h
      have h1 : #(closure (e '' W)) ≤ #Y := mk_le_mk_of_subset fun x hx => h x hx
      exact lt_irrefl _ (lt_of_le_of_lt (le_trans (big W hW hc) h1) Ys)
    have px : p • x = 0 := by
      have h1 : x ∈ closure (e '' (univ : Set G)) := by
        rw [image_univ]
        exact dense_e x
      have h2 := nsmul_const p x univ 0 (fun g _ => by rw [hp g, hp 0]) h1
      rwa [map_zero, nsmul_zero] at h2
    refine ⟨x, hx, xS x hx hxY, fun n hn => ?_⟩
    rw [Set.insert_eq, AddSubgroup.closure_union] at hn
    obtain ⟨b, hb, a, ha, hab⟩ := AddSubgroup.mem_sup.1 hn
    obtain ⟨l, rfl⟩ := AddSubgroup.mem_closure_singleton.1 hb
    have pxz : (p : ℤ) • x = 0 := by rw [natCast_zsmul]; exact px
    by_cases hl : (p : ℤ) ∣ l
    · obtain ⟨m, hm⟩ := hl
      have h1 : l • x = 0 := by rw [hm, mul_comm, mul_zsmul, pxz, smul_zero]
      rw [h1, zero_add] at hab
      exact inv n (hab ▸ ha)
    exfalso
    have cop : IsCoprime l (p : ℤ) :=
      ((Nat.prime_iff_prime_int.1 pp).coprime_iff_not_dvd.2 hl).symm
    obtain ⟨u, v, huv⟩ := cop
    have h1 : l • x = e n - a := eq_sub_of_add_eq hab
    have h2 : x = e (u • n) + -(u • a) := by
      have h3 : x = u • (l • x) + v • ((p : ℤ) • x) := by
        have h4 : l * u + (p : ℤ) * v = 1 := by rw [← huv]; ring
        rw [← mul_zsmul', ← mul_zsmul', ← add_zsmul, h4, one_zsmul]
      rw [pxz, smul_zero, add_zero, h1, smul_sub] at h3
      rw [map_zsmul, ← sub_eq_add_neg]
      exact h3
    exact hxY ⟨WK hx, u • n, -(u • a), neg_mem (zsmul_mem ha u), h2⟩
  · set E : Set (bohr G) := ⋃ q : ℕ × Y, {x | q.1 ≠ 0 ∧ q.1 • x = (q.2 : bohr G)} with hE
    have Es : #E < 2 ^ 𝔠 := by
      have one : ∀ q : ℕ × Y, #{x : bohr G | q.1 ≠ 0 ∧ q.1 • x = (q.2 : bohr G)} ≤ ℵ₀ := by
        intro q
        refine le_of_lt (Set.Finite.lt_aleph0 ?_)
        by_cases hne : {x : bohr G | q.1 ≠ 0 ∧ q.1 • x = (q.2 : bohr G)}.Nonempty
        · obtain ⟨x0, h0, hx0⟩ := hne
          have tors := torsion_finite q.1 h0 (hfin q.1 h0)
          refine (tors.image fun u => x0 + u).subset fun x hx => ⟨x - x0, ?_, add_sub_cancel _ _⟩
          show q.1 • (x - x0) = 0
          rw [nsmul_sub, hx.2, hx0, sub_self]
        · rw [not_nonempty_iff_eq_empty] at hne
          rw [hne]
          exact finite_empty
      refine lt_of_le_of_lt (mk_iUnion_le _) (mul_lt_of_lt big0.le ?_ (lt_of_le_of_lt (ciSup_le' one) big0))
      rw [mk_prod, lift_id, lift_id]
      exact mul_lt_of_lt big0.le (lt_of_le_of_lt mk_le_aleph0 big0) Ys
    obtain ⟨x, hx, hxE⟩ : ∃ x ∈ closure (e '' W), x ∉ E := by
      by_contra h
      push Not at h
      have h1 : #(closure (e '' W)) ≤ #E := mk_le_mk_of_subset fun x hx => h x hx
      exact lt_irrefl _ (lt_of_le_of_lt (le_trans (big W hW hc) h1) Es)
    have hxY : x ∉ Y := fun h1 =>
      hxE (mem_iUnion.2 ⟨(1, ⟨x, h1⟩), one_ne_zero, one_nsmul x⟩)
    refine ⟨x, hx, xS x hx hxY, fun n hn => ?_⟩
    rw [Set.insert_eq, AddSubgroup.closure_union] at hn
    obtain ⟨b, hb, a, ha, hab⟩ := AddSubgroup.mem_sup.1 hn
    obtain ⟨l, rfl⟩ := AddSubgroup.mem_closure_singleton.1 hb
    by_cases hl : l = 0
    · subst hl
      rw [zero_smul, zero_add] at hab
      exact inv n (hab ▸ ha)
    exfalso
    have h1 := conclude x hx n l a ha hab hl
    exact hxE (mem_iUnion.2 ⟨(l.natAbs, ⟨_, h1⟩), Int.natAbs_ne_zero.2 hl, rfl⟩)

/-- The converse for a group of arbitrary cardinality, given that the closures of the countably infinite
subsets have `2 ^ continuum` points (a theorem of van Douwen, not proved here). -/
theorem meets_general
    (big : ∀ W : Set G, W.Infinite → W.Countable → 2 ^ 𝔠 ≤ #(closure (e '' W)))
    (hG : #G ≤ 2 ^ 𝔠)
    (h : (∃ p : ℕ, p.Prime ∧ ∀ g : G, p • g = 0) ∨ ∀ n : ℕ, n ≠ 0 → {g : G | n • g = 0}.Finite) :
    ∃ M : AddSubgroup (bohr G), (∀ g : G, e g ∈ M → g = 0) ∧
      ∀ W : Set G, W.Infinite → ∃ m ∈ M, m ∈ closure (e '' W) := by
  have big0 : ℵ₀ < (2 : Cardinal.{0}) ^ 𝔠 := lt_trans aleph0_lt_continuum (cantor 𝔠)
  set I := {W : Set G // W.Infinite ∧ W.Countable} with hI
  have Ic : #I ≤ 2 ^ 𝔠 := by
    have enum : ∀ W : I, ∃ f : ℕ → G, range f = W.1 := by
      intro W
      obtain ⟨f, hf⟩ := W.2.2.exists_eq_range W.2.1.nonempty
      exact ⟨f, hf.symm⟩
    choose f hf using enum
    have inj : Function.Injective f := fun a b hab => Subtype.ext (by rw [← hf a, ← hf b, hab])
    refine le_trans (mk_le_of_injective inj) ?_
    rw [mk_arrow, lift_id, lift_id, mk_nat]
    refine le_trans (power_le_power_right hG) (le_of_eq ?_)
    rw [← power_mul, continuum_mul_aleph0]
  obtain ⟨x, -, h0, hxT⟩ := transfinite (e (G := G)) e_injective (2 ^ 𝔠) big0 Ic
    (fun W : I => closure (e '' W.1))
    (fun W S hS inv => pick_general big h W.1 W.2.1 W.2.2 S hS inv)
  refine ⟨AddSubgroup.closure (range x), h0, fun W hW => ?_⟩
  set V : Set G := range fun n => (hW.natEmbedding W n).1 with hV
  have Vi : V.Infinite :=
    infinite_range_of_injective (Subtype.val_injective.comp (hW.natEmbedding W).injective)
  have VW : V ⊆ W := by
    rintro _ ⟨n, rfl⟩
    exact (hW.natEmbedding W n).2
  refine ⟨x ⟨V, Vi, countable_range _⟩, AddSubgroup.subset_closure (mem_range_self _), ?_⟩
  exact closure_mono (image_mono VW) (hxT ⟨V, Vi, countable_range _⟩)

end WhichSix
end PG
