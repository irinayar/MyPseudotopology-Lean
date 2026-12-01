import Mathlib
import LeanCheck.PGFiveElementary

/-!
# PGfive: prescribed adherences on every group of unbounded exponent (Lean check)

`G` is a countable abelian group, `X = G →+ UnitAddCircle` its abstract character group, and `bG` the group of
all additive maps from `X` to the circle.

* `dense_of_ann` : a subgroup of the dual of an abstract group is dense when only `0` is annihilated by it;
* `unbounded` : if `G` has unbounded exponent there are distinct `t k` such that for different free
  ultrafilters `p j` and points `x j` there is a countable dense `M` which meets `G` only in `0` and whose
  adherence of a set of terms is computed exactly;
* `unbounded_long_chains` : for a suitable such `M` the iterates of the adherence do not stop before any given
  countable ordinal, and the three filters at `0` are different.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology MeasureTheory
open PG PG.BelowFive
open PG.ElementaryFive (second_strict)

namespace PG
namespace UnboundedFive

/-! ### A density criterion -/

section Dense

variable {A : Type} [AddCommGroup A]

instance compactDual : CompactSpace (PG.BohrFive.dual A) :=
  isCompact_iff_compactSpace.1 PG.BohrFive.dual_closed.isCompact

theorem dense_of_ann (H : AddSubgroup (PG.BohrFive.dual A))
    (h : ∀ a : A, (∀ f ∈ H, (f : A → UnitAddCircle) a = 0) → a = 0) :
    Dense (H : Set (PG.BohrFive.dual A)) := by
  haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
  intro φ
  by_contra hφ
  set S := H.topologicalClosure with hS
  have Sc : IsClosed (S : Set (PG.BohrFive.dual A)) := H.isClosed_topologicalClosure
  haveI : CompactSpace S := isCompact_iff_compactSpace.1 Sc.isCompact
  letI : MeasurableSpace S := borel _
  haveI : BorelSpace S := ⟨rfl⟩
  let μ : Measure S := Measure.addHaarMeasure ⊤
  haveI : IsProbabilityMeasure μ := ⟨Measure.addHaarMeasure_self⟩
  have vz : ∀ f : PG.BohrFive.dual A, (f : A → UnitAddCircle) 0 = 0 := by
    intro f
    exact map_zero (AddMonoidHom.mk' (f : A → UnitAddCircle) f.2)
  have vneg : ∀ (f : PG.BohrFive.dual A) (a : A), (f : A → UnitAddCircle) (-a) = -(f : A → UnitAddCircle) a := by
    intro f a
    exact map_neg (AddMonoidHom.mk' (f : A → UnitAddCircle) f.2) a
  let chi : A → C(PG.BohrFive.dual A, ℂ) := fun a =>
    ⟨fun f => fourier 1 ((f : A → UnitAddCircle) a),
      (map_continuous (fourier 1)).comp ((continuous_apply a).comp continuous_subtype_val)⟩
  have chiv : ∀ (a : A) (f : PG.BohrFive.dual A), chi a f = fourier 1 ((f : A → UnitAddCircle) a) :=
    fun _ _ => rfl
  have fadd : ∀ x y : UnitAddCircle, (fourier 1 (x + y) : ℂ) = fourier 1 x * fourier 1 y := by
    intro x y
    simp [fourier_apply, AddCircle.toCircle_add]
  have fzero : (fourier 1 (0 : UnitAddCircle) : ℂ) = 1 := by simp [fourier_apply]
  have fne : ∀ y : UnitAddCircle, y ≠ 0 → (fourier 1 y : ℂ) ≠ 1 := by
    intro y hy hc
    refine hy (AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0) ?_)
    rw [AddCircle.toCircle_zero]
    refine Subtype.ext ?_
    simpa [fourier_apply] using hc
  have finj : ∀ x y : UnitAddCircle, (fourier 1 x : ℂ) = fourier 1 y → x = y := by
    intro x y hxy
    refine AddCircle.injective_toCircle (one_ne_zero : (1 : ℝ) ≠ 0) (Subtype.ext ?_)
    simpa [fourier_apply] using hxy
  have fstar : ∀ x : UnitAddCircle, (starRingEnd ℂ) (fourier 1 x) = fourier 1 (-x) := by
    intro x
    have h1 : (fourier 1 (-x) : ℂ) = fourier (-1) x := by
      rw [fourier_apply, fourier_apply, one_smul, neg_one_zsmul]
    rw [h1, fourier_neg]
  have chi_zero : chi 0 = 1 := by
    ext f
    rw [chiv, vz, fzero, ContinuousMap.one_apply]
  have chi_add : ∀ a b : A, chi a * chi b = chi (a + b) := by
    intro a b
    ext f
    rw [ContinuousMap.mul_apply, chiv, chiv, chiv, f.2 a b, fadd]
  have chi_star : ∀ a : A, star (chi a) = chi (-a) := by
    intro a
    ext f
    rw [ContinuousMap.star_apply, chiv, chiv, vneg]
    exact fstar _
  let V : Submodule ℂ C(PG.BohrFive.dual A, ℂ) := Submodule.span ℂ (range chi)
  have V1 : (1 : C(PG.BohrFive.dual A, ℂ)) ∈ V := Submodule.subset_span ⟨0, chi_zero⟩
  have Vm : ∀ x y, x ∈ V → y ∈ V → x * y ∈ V := by
    intro x y hx hy
    have h1 := Submodule.mul_mem_mul hx hy
    rw [Submodule.span_mul_span] at h1
    refine Submodule.span_le.2 ?_ h1
    rintro _ ⟨_, ⟨a, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨a + b, (chi_add a b).symm⟩
  have Vs : ∀ x ∈ V, star x ∈ V := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      rw [chi_star]
      exact Submodule.subset_span ⟨-a, rfl⟩
    | zero =>
      rw [star_zero]
      exact V.zero_mem
    | add x y _ _ hx hy =>
      rw [star_add]
      exact V.add_mem hx hy
    | smul c x _ hx =>
      rw [star_smul]
      exact V.smul_mem _ hx
  let Alg : StarSubalgebra ℂ C(PG.BohrFive.dual A, ℂ) :=
    { V.toSubalgebra V1 Vm with
      star_mem' := fun {x} hx => Vs x hx }
  have sepA : Alg.toSubalgebra.SeparatesPoints := by
    intro f g hfg
    obtain ⟨a, ha⟩ : ∃ a : A, (f : A → UnitAddCircle) a ≠ (g : A → UnitAddCircle) a := by
      by_contra hc
      push Not at hc
      exact hfg (Subtype.ext (funext hc))
    refine ⟨chi a, ⟨chi a, Submodule.subset_span ⟨a, rfl⟩, rfl⟩, fun h1 => ha (finj _ _ ?_)⟩
    exact h1
  have dtop := ContinuousMap.starSubalgebra_topologicalClosure_eq_top_of_separatesPoints Alg sepA
  have integ : ∀ (f : C(PG.BohrFive.dual A, ℂ)) (ψ : PG.BohrFive.dual A),
      Integrable (fun s : S => f (ψ + (s : PG.BohrFive.dual A))) μ := by
    intro f ψ
    exact (f.continuous.comp (continuous_const.add continuous_subtype_val)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let Av : C(PG.BohrFive.dual A, ℂ) → PG.BohrFive.dual A → ℂ := fun f ψ =>
    ∫ s : S, f (ψ + (s : PG.BohrFive.dual A)) ∂μ
  have Avc : ∀ ψ, Continuous fun f => Av f ψ := by
    intro ψ
    refine (LipschitzWith.of_dist_le_mul (K := 1) fun f g => ?_).continuous
    rw [NNReal.coe_one, one_mul, dist_eq_norm]
    have h1 : Av f ψ - Av g ψ = ∫ s : S, (f - g) (ψ + (s : PG.BohrFive.dual A)) ∂μ :=
      (integral_sub (integ f ψ) (integ g ψ)).symm
    rw [h1]
    have h2 := norm_integral_le_of_norm_le_const (μ := μ) (C := dist f g)
      (f := fun s : S => (f - g) (ψ + (s : PG.BohrFive.dual A)))
      (Eventually.of_forall fun s => by
        rw [ContinuousMap.sub_apply, ← dist_eq_norm]
        exact ContinuousMap.dist_apply_le_dist _)
    simpa using h2
  -- the average of a character
  have Avchi : ∀ (a : A) (ψ : PG.BohrFive.dual A), Av (chi a) ψ = Av (chi a) 0 := by
    intro a ψ
    by_cases ha : a = 0
    · subst ha
      simp only [Av, chi_zero, ContinuousMap.one_apply]
    have key : ∀ ψ : PG.BohrFive.dual A, Av (chi a) ψ = chi a ψ * ∫ s : S, chi a (s : PG.BohrFive.dual A) ∂μ := by
      intro ψ
      have h1 : (fun s : S => chi a (ψ + (s : PG.BohrFive.dual A)))
          = fun s : S => chi a ψ * chi a (s : PG.BohrFive.dual A) := by
        funext s
        exact fadd _ _
      simp only [Av]
      rw [h1, integral_const_mul]
    have zero : ∫ s : S, chi a (s : PG.BohrFive.dual A) ∂μ = 0 := by
      obtain ⟨f0, f0H, f0a⟩ : ∃ f ∈ H, (f : A → UnitAddCircle) a ≠ 0 := by
        by_contra hc
        push Not at hc
        exact ha (h a hc)
      let s0 : S := ⟨f0, H.le_topologicalClosure f0H⟩
      have h1 : ∫ s : S, chi a ((s0 + s : S) : PG.BohrFive.dual A) ∂μ
          = ∫ s : S, chi a (s : PG.BohrFive.dual A) ∂μ :=
        integral_add_left_eq_self (fun s : S => chi a (s : PG.BohrFive.dual A)) s0
      have h2 : (fun s : S => chi a ((s0 + s : S) : PG.BohrFive.dual A))
          = fun s : S => fourier 1 ((f0 : A → UnitAddCircle) a) * chi a (s : PG.BohrFive.dual A) := by
        funext s
        exact fadd _ _
      rw [h2, integral_const_mul] at h1
      have h3 : (fourier 1 ((f0 : A → UnitAddCircle) a) - 1) * ∫ s : S, chi a (s : PG.BohrFive.dual A) ∂μ = 0 := by
        rw [sub_mul, one_mul, h1, sub_self]
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact absurd (sub_eq_zero.1 h4) (fne _ f0a)
      · exact h4
    rw [key, key 0, zero, mul_zero, mul_zero]
  let Good : Set C(PG.BohrFive.dual A, ℂ) := {f | ∀ ψ, Av f ψ = Av f 0}
  have Gc : IsClosed Good := by
    have h1 : Good = ⋂ ψ, {f | Av f ψ = Av f 0} := by
      ext f
      simp only [Good, mem_iInter, mem_setOf_eq]
    rw [h1]
    exact isClosed_iInter fun ψ => isClosed_eq (Avc ψ) (Avc 0)
  have VG : ∀ f ∈ V, f ∈ Good := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨a, rfl⟩ := hx
      exact Avchi a
    | zero =>
      intro ψ
      simp only [Av, ContinuousMap.zero_apply]
    | add x y _ _ hx hy =>
      intro ψ
      have h1 : ∀ φ, Av (x + y) φ = Av x φ + Av y φ := fun φ => integral_add (integ x φ) (integ y φ)
      rw [h1, h1, hx ψ, hy ψ]
    | smul c x _ hx =>
      intro ψ
      have h1 : ∀ φ, Av (c • x) φ = c * Av x φ := fun φ =>
        integral_const_mul c (fun s : S => x (φ + (s : PG.BohrFive.dual A)))
      rw [h1, h1, hx ψ]
  have all : ∀ f : C(PG.BohrFive.dual A, ℂ), f ∈ Good := by
    intro f
    have h1 : f ∈ closure (Alg : Set C(PG.BohrFive.dual A, ℂ)) := by
      rw [← StarSubalgebra.topologicalClosure_coe, dtop]
      trivial
    exact closure_minimal (fun x hx => VG x hx) Gc h1
  -- a function which vanishes on `S` and not at `φ`
  have hφS : φ ∉ (S : Set (PG.BohrFive.dual A)) := by
    rwa [hS, AddSubgroup.topologicalClosure_coe]
  obtain ⟨u, u0, u1, u01⟩ := exists_continuous_zero_one_of_isClosed Sc (isClosed_singleton (x := φ))
    (disjoint_singleton_right.2 hφS)
  let g : C(PG.BohrFive.dual A, ℂ) := ⟨fun x => (u x : ℂ), Complex.continuous_ofReal.comp u.continuous⟩
  have g0 : Av g 0 = 0 := by
    have h1 : (fun s : S => g (0 + (s : PG.BohrFive.dual A))) = fun _ => 0 := by
      funext s
      rw [zero_add]
      show ((u (s : PG.BohrFive.dual A) : ℝ) : ℂ) = 0
      rw [u0 s.2]
      simp
    simp only [Av]
    rw [h1, integral_zero]
  have gφ : Av g φ = ((∫ s : S, u (φ + (s : PG.BohrFive.dual A)) ∂μ : ℝ) : ℂ) :=
    integral_ofReal (f := fun s : S => u (φ + (s : PG.BohrFive.dual A)))
  have pos : 0 < ∫ s : S, u (φ + (s : PG.BohrFive.dual A)) ∂μ := by
    refine Continuous.integral_pos_of_hasCompactSupport_nonneg_nonzero (x := (0 : S))
      (u.continuous.comp (continuous_const.add continuous_subtype_val)) (HasCompactSupport.of_compactSpace _)
      (fun s => (u01 _).1) ?_
    show u (φ + ((0 : S) : PG.BohrFive.dual A)) ≠ 0
    rw [ZeroMemClass.coe_zero, add_zero, u1 (mem_singleton φ)]
    exact one_ne_zero
  have h1 := all g φ
  rw [g0, gφ] at h1
  exact pos.ne' (by exact_mod_cast h1)

end Dense

/-! ### The group and its compactification -/

variable {G : Type} [AddCommGroup G]

abbrev X (G : Type) [AddCommGroup G] : Type := G →+ UnitAddCircle

abbrev bG (G : Type) [AddCommGroup G] : Type := PG.BohrFive.dual (X G)

/-- The embedding of `G`. -/
def e : G →+ bG G :=
  AddMonoidHom.mk' (fun g => ⟨fun χ => χ g, fun _ _ => rfl⟩)
    (fun a b => Subtype.ext (funext fun χ => map_add χ a b))

def ev (χ : X G) : bG G →+ UnitAddCircle :=
  AddMonoidHom.mk' (fun f => (f : X G → UnitAddCircle) χ) (fun _ _ => rfl)

theorem ev_e (χ : X G) (g : G) : ev χ (e g) = χ g := rfl

theorem ev_continuous (χ : X G) : Continuous (ev χ) := (continuous_apply χ).comp continuous_subtype_val

theorem sep {H : Type} [AddCommGroup H] (g : H) (hg : g ≠ 0) : ∃ χ : H →+ UnitAddCircle, χ g ≠ 0 := by
  obtain ⟨d, hd⟩ := CharacterModule.exists_character_apply_ne_zero_of_ne_zero hg
  refine ⟨PG.Bohr.ratCircle.comp (d : H →+ AddCircle (1 : ℚ)), fun h => hd ?_⟩
  exact PG.Bohr.ratCircle_injective (by rw [map_zero]; exact h)

theorem e_injective : Function.Injective (e : G →+ bG G) := by
  rw [injective_iff_map_eq_zero]
  intro g hg
  by_contra h
  obtain ⟨χ, hχ⟩ := sep g h
  have h1 := congrArg (ev χ) hg
  rw [ev_e, map_zero] at h1
  exact hχ h1

theorem ext_char {H K : Type} [AddCommGroup H] [AddCommGroup K] (i : H →+ K) (hi : Function.Injective i)
    (χ : H →+ UnitAddCircle) : ∃ ψ : K →+ UnitAddCircle, ∀ x, ψ (i x) = χ x := by
  obtain ⟨ψ, hψ⟩ := (Module.Baer.of_divisible UnitAddCircle).extension_property i.toIntLinearMap hi
    χ.toIntLinearMap
  exact ⟨ψ.toAddMonoidHom, fun x => LinearMap.congr_fun hψ x⟩

/-! ### Limits along ultrafilters -/

noncomputable def L (t : ℕ → G) (p : Ultrafilter ℕ) : bG G := lam (e : G →+ bG G) (p.map t)

theorem tendsto_L (t : ℕ → G) (p : Ultrafilter ℕ) :
    Tendsto (fun k => (e (t k) : bG G)) (p : Filter ℕ) (𝓝 (L t p)) := by
  have h := tendsto_lam (e : G →+ bG G) (p.map t)
  rwa [Ultrafilter.coe_map, tendsto_map'_iff] at h

theorem L_val (t : ℕ → G) (p : Ultrafilter ℕ) (χ : X G) (w : UnitAddCircle)
    (h : Tendsto (fun k => χ (t k)) (p : Filter ℕ) (𝓝 w)) : ev χ (L t p) = w := by
  have h1 : Tendsto (fun k => ev χ (e (t k))) (p : Filter ℕ) (𝓝 (ev χ (L t p))) :=
    ((ev_continuous χ).tendsto _).comp (tendsto_L t p)
  exact tendsto_nhds_unique h1 h

theorem indep (t : ℕ → G)
    (I1 : ∀ g : G, g ≠ 0 → ∃ χ : X G, χ g ≠ 0 ∧ Tendsto (fun k => χ (t k)) atTop (𝓝 0))
    (I2 : ∀ z : ℕ → UnitAddCircle, ∃ χ : X G, Tendsto (fun k => χ (t k) - z k) atTop (𝓝 0))
    (C : Ultrafilter ℕ →₀ ℤ) (hC : ∀ p ∈ C.support, (p : Filter ℕ) ≤ atTop) (g : G)
    (h : (C.sum fun p a => a • L t p) = e g) : g = 0 ∧ C = 0 := by
  classical
  have evsum : ∀ χ : X G, ∑ p ∈ C.support, C p • ev χ (L t p) = χ g := by
    intro χ
    have h1 := congrArg (ev χ) h
    rw [ev_e, Finsupp.sum, map_sum] at h1
    rw [← h1]
    exact Finset.sum_congr rfl fun p _ => (map_zsmul (ev χ) (C p) (L t p)).symm
  have g0 : g = 0 := by
    by_contra hg
    obtain ⟨χ, hχ, ht⟩ := I1 g hg
    refine hχ ?_
    rw [← evsum χ]
    refine Finset.sum_eq_zero fun p hp => ?_
    rw [L_val t p χ 0 (ht.mono_left (hC p hp)), smul_zero]
  refine ⟨g0, Finsupp.ext fun p0 => ?_⟩
  rw [Finsupp.zero_apply]
  by_contra hp0
  have mem0 : p0 ∈ C.support := Finsupp.mem_support_iff.2 hp0
  have sepu : ∀ p r : Ultrafilter ℕ, ∃ A : Set ℕ, p ≠ r → A ∈ p ∧ Aᶜ ∈ r := by
    intro p r
    by_cases hpr : p = r
    · exact ⟨univ, fun h => absurd hpr h⟩
    have : ∃ A ∈ p, A ∉ r := by
      by_contra hc
      push Not at hc
      exact hpr (Ultrafilter.coe_le_coe.1 (fun A hA => by
        by_contra hAp
        have h1 : Aᶜ ∈ p := Ultrafilter.compl_mem_iff_notMem.2 hAp
        exact (Ultrafilter.compl_mem_iff_notMem.1 (hc _ h1)) hA)).symm.symm
    obtain ⟨A, h1, h2⟩ := this
    exact ⟨A, fun _ => ⟨h1, Ultrafilter.compl_mem_iff_notMem.2 h2⟩⟩
  choose A hA using sepu
  let P : Set ℕ := ⋂ r ∈ C.support.erase p0, A p0 r
  have Pm : P ∈ p0 := by
    refine (biInter_finset_mem _).2 fun r hr => ?_
    exact (hA p0 r (Finset.mem_erase.1 hr).1.symm).1
  have Pn : ∀ r ∈ C.support, r ≠ p0 → Pᶜ ∈ r := by
    intro r hr hne
    refine Filter.mem_of_superset (hA p0 r hne.symm).2 fun k hk hkP => hk ?_
    exact mem_iInter₂.1 hkP r (Finset.mem_erase.2 ⟨hne, hr⟩)
  set w : UnitAddCircle := ((1 / (2 * (C p0 : ℝ)) : ℝ) : UnitAddCircle) with hw
  have wne : C p0 • w ≠ 0 := by
    have h1 : C p0 • w = ((1 / 2 : ℝ) : UnitAddCircle) := by
      have h2 : (C p0 : ℝ) ≠ 0 := by exact_mod_cast hp0
      rw [hw, ← AddCircle.coe_zsmul, zsmul_eq_mul]
      congr 1
      field_simp
    rw [h1]
    intro h3
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h3
    rw [zsmul_eq_mul, mul_one] at hm
    have h4 : (2 * m : ℤ) = 1 := by
      have : (2 : ℝ) * m = 1 := by rw [hm]; norm_num
      exact_mod_cast this
    omega
  obtain ⟨χ, hχ⟩ := I2 fun k => if k ∈ P then w else 0
  have val : ∀ p ∈ C.support, ev χ (L t p) = if p = p0 then w else 0 := by
    intro p hp
    refine L_val t p χ _ ?_
    have h1 := hχ.mono_left (hC p hp)
    have h2 : Tendsto (fun k => if k ∈ P then w else 0) (p : Filter ℕ) (𝓝 (if p = p0 then w else 0)) := by
      refine tendsto_const_nhds.congr' ?_
      by_cases hpp : p = p0
      · rw [if_pos hpp]
        have : P ∈ p := by rw [hpp]; exact Pm
        filter_upwards [(this : P ∈ (p : Filter ℕ))] with k hk
        rw [if_pos hk]
      · rw [if_neg hpp]
        filter_upwards [(Pn p hp hpp : Pᶜ ∈ (p : Filter ℕ))] with k hk
        rw [if_neg hk]
    have h3 := h1.add h2
    rw [zero_add] at h3
    refine h3.congr fun k => ?_
    rw [sub_add_cancel]
  have h1 := evsum χ
  rw [g0, map_zero, Finset.sum_eq_single p0
    (fun r hr hne => by rw [val r hr, if_neg hne, smul_zero]) (fun hn => absurd mem0 hn),
    val p0 mem0, if_pos rfl] at h1
  exact wne h1

/-! ### The adherence formula from the interpolation properties -/

theorem formula [Countable G] (t : ℕ → G) (κ : X G) (tκ : Tendsto (fun k => κ (t k)) atTop (𝓝 0))
    (κinf : ∀ m : ℤ, m • κ = 0 → m = 0)
    (I1 : ∀ g : G, g ≠ 0 → ∃ χ : X G, χ g ≠ 0 ∧ Tendsto (fun k => χ (t k)) atTop (𝓝 0))
    (I2 : ∀ z : ℕ → UnitAddCircle, ∃ χ : X G, Tendsto (fun k => χ (t k) - z k) atTop (𝓝 0))
    (p : ℕ → Ultrafilter ℕ) (pinj : Function.Injective p) (pt : ∀ j, (p j : Filter ℕ) ≤ atTop) (x : ℕ → G) :
    ∃ M : AddSubgroup (bG G), (M : Set (bG G)).Countable ∧ Dense (M : Set (bG G)) ∧
      (∀ g : G, (e g : bG G) ∈ M → g = 0) ∧
      ∀ I : Set ℕ, PG.ElementaryFive.D (e : G →+ bG G) M (t '' I) = t '' I ∪ {g | ∃ j, g = x j ∧ I ∈ p j} := by
  classical
  -- a homomorphism to `ℚ` which takes `κ` to `1`
  let i : ℤ →+ X G := zmultiplesHom (X G) κ
  have iinj : Function.Injective i := by
    rw [injective_iff_map_eq_zero]
    exact fun m hm => κinf m hm
  obtain ⟨φ, hφ⟩ := (Module.Baer.of_divisible ℚ).extension_property i.toIntLinearMap iinj
    (Int.castAddHom ℚ).toIntLinearMap
  have φκ : φ κ = 1 := by
    have h1 : φ ((1 : ℤ) • κ) = ((1 : ℤ) : ℚ) := LinearMap.congr_fun hφ 1
    rwa [one_smul, Int.cast_one] at h1
  obtain ⟨gs, hgs⟩ := exists_surjective_nat G
  choose r hr using fun g : G => QuotientAddGroup.mk_surjective (κ g)
  let V : Submodule ℚ ℝ := Submodule.span ℚ (insert 1 (range r))
  have Vc : Countable V := by
    have : Countable (insert (1 : ℝ) (range r) : Set ℝ) := ((countable_range r).insert 1).to_subtype
    have h1 : (V : Set ℝ).Countable := by
      have h2 : V = LinearMap.range (Finsupp.linearCombination ℚ
          (Subtype.val : (insert (1 : ℝ) (range r) : Set ℝ) → ℝ)) := by
        rw [Finsupp.range_linearCombination, Subtype.range_coe]
      rw [h2]
      exact countable_range _
    exact h1.to_subtype
  obtain ⟨α, hα⟩ : ∃ α : ℕ → ℝ, LinearIndependent ℚ fun i => V.mkQ (α i) := by
    let b := Module.Basis.ofVectorSpace ℚ (ℝ ⧸ V)
    have inf : Infinite (Module.Basis.ofVectorSpaceIndex ℚ (ℝ ⧸ V)) := by
      refine not_finite_iff_infinite.1 fun fin => ?_
      have h1 : Countable (ℝ ⧸ V) := b.repr.toEquiv.injective.countable
      obtain ⟨W, hW⟩ := Submodule.exists_isCompl V
      have h2 : Countable W := (Submodule.quotientEquivOfIsCompl V W hW).symm.toEquiv.injective.countable
      have h3 : Countable ℝ := (Submodule.prodEquivOfIsCompl V W hW).symm.toEquiv.injective.countable
      exact Cardinal.not_countable_real (Set.countable_univ_iff.2 h3)
    let ν := Infinite.natEmbedding (Module.Basis.ofVectorSpaceIndex ℚ (ℝ ⧸ V))
    choose α hα using fun i => Submodule.mkQ_surjective V (b (ν i))
    refine ⟨α, ?_⟩
    have h1 : (fun i => V.mkQ (α i)) = b ∘ ν := funext hα
    rw [h1]
    exact b.linearIndependent.comp ν ν.injective
  have αind : ∀ d : ℕ →₀ ℤ, (∑ i ∈ d.support, (d i : ℝ) * α i) ∈ V → d = 0 := by
    intro d hd
    have h1 : ∑ i ∈ d.support, (d i : ℚ) • V.mkQ (α i) = 0 := by
      have h2 : V.mkQ (∑ i ∈ d.support, (d i : ℚ) • α i) = 0 := by
        refine (Submodule.Quotient.mk_eq_zero V).2 ?_
        have h3 : (∑ i ∈ d.support, (d i : ℚ) • α i) = ∑ i ∈ d.support, (d i : ℝ) * α i := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Rat.smul_def, Rat.cast_intCast]
        rw [h3]
        exact hd
      rw [map_sum] at h2
      rw [← h2]
      exact Finset.sum_congr rfl fun i _ => (map_smul V.mkQ _ _).symm
    refine Finsupp.ext fun i => ?_
    rw [Finsupp.zero_apply]
    by_contra hi
    have h2 := linearIndependent_iff'.1 hα d.support (fun i => (d i : ℚ)) h1 i (Finsupp.mem_support_iff.2 hi)
    exact hi (by exact_mod_cast h2)
  have αirr : ∀ m : ℤ, ∀ q : ℚ, (q : ℝ) * α 0 = m → q = 0 := by
    intro m q hq
    by_contra h0
    have h1 : α 0 ∈ V := by
      have h2 : α 0 = ((m : ℚ) / q) • (1 : ℝ) := by
        have h3 : (q : ℝ) ≠ 0 := by exact_mod_cast h0
        rw [Rat.smul_def, mul_one, Rat.cast_div, Rat.cast_intCast, eq_div_iff h3, mul_comm]
        exact hq
      rw [h2]
      exact V.smul_mem _ (Submodule.subset_span (mem_insert _ _))
    exact hα.ne_zero 0 ((Submodule.Quotient.mk_eq_zero V).2 h1)
  let a : ℕ → G := fun i => Nat.casesOn i 0 gs
  let H : ℕ → bG G := fun i =>
    ⟨fun χ => χ (a i) + ((α i * (φ χ : ℝ) : ℝ) : UnitAddCircle), fun χ ψ => by
      show (χ + ψ) (a i) + ((α i * (φ (χ + ψ) : ℝ) : ℝ) : UnitAddCircle)
        = (χ (a i) + ((α i * (φ χ : ℝ) : ℝ) : UnitAddCircle))
          + (ψ (a i) + ((α i * (φ ψ : ℝ) : ℝ) : UnitAddCircle))
      rw [map_add, Rat.cast_add, mul_add, AddCircle.coe_add, AddMonoidHom.add_apply]
      abel⟩
  let v : ℕ → bG G := fun j => L t (p j) - e (x j)
  let ψ : (ℕ →₀ ℤ) × (ℕ →₀ ℤ) →+ bG G :=
    (Finsupp.liftAddHom fun j => zmultiplesHom (bG G) (v j)).coprod
      (Finsupp.liftAddHom fun j => zmultiplesHom (bG G) (H j))
  have ψapp : ∀ c d : ℕ →₀ ℤ, ψ (c, d) = (c.sum fun j y => y • v j) + (d.sum fun j y => y • H j) :=
    fun _ _ => rfl
  let M : AddSubgroup (bG G) := ψ.range
  have Mv : ∀ j, v j ∈ M := by
    intro j
    refine ⟨(Finsupp.single j 1, 0), ?_⟩
    rw [ψapp, Finsupp.sum_single_index (h := fun i (y : ℤ) => y • v i) (by exact zero_smul ℤ (v j)), one_smul,
      Finsupp.sum_zero_index, add_zero]
  have MH : ∀ j, H j ∈ M := by
    intro j
    refine ⟨(0, Finsupp.single j 1), ?_⟩
    rw [ψapp, Finsupp.sum_single_index (h := fun i (y : ℤ) => y • H i) (by exact zero_smul ℤ (H j)), one_smul,
      Finsupp.sum_zero_index, zero_add]
  have Md : Dense (M : Set (bG G)) := by
    refine dense_of_ann M fun χ hχ => ?_
    have h0 : ((α 0 * (φ χ : ℝ) : ℝ) : UnitAddCircle) = 0 := by
      have h1 : χ (a 0) + ((α 0 * (φ χ : ℝ) : ℝ) : UnitAddCircle) = 0 := hχ _ (MH 0)
      have h2 : a 0 = 0 := rfl
      rwa [h2, map_zero, zero_add] at h1
    have q0 : φ χ = 0 := by
      obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
      rw [zsmul_eq_mul, mul_one] at hm
      exact αirr m _ (by rw [mul_comm, ← hm])
    refine AddMonoidHom.ext fun g => ?_
    obtain ⟨n, rfl⟩ := hgs g
    have h1 : χ (a (n + 1)) + ((α (n + 1) * (φ χ : ℝ) : ℝ) : UnitAddCircle) = 0 := hχ _ (MH (n + 1))
    rw [q0, Rat.cast_zero, mul_zero, AddCircle.coe_zero, add_zero] at h1
    exact h1
  have Hκ : ∀ i, ev κ (H i) = ((r (a i) + α i : ℝ) : UnitAddCircle) := by
    intro i
    show κ (a i) + ((α i * (φ κ : ℝ) : ℝ) : UnitAddCircle) = _
    rw [φκ, Rat.cast_one, mul_one, AddCircle.coe_add]
    exact congrArg (· + ((α i : ℝ) : UnitAddCircle)) (hr (a i)).symm
  have sepκ : ∀ (d : ℕ →₀ ℤ) (g : G), ev κ (d.sum fun j y => y • H j) = κ g → d = 0 := by
    intro d g hd
    have h1 : ev κ (d.sum fun j y => y • H j)
        = ((∑ i ∈ d.support, (d i : ℝ) * (r (a i) + α i) : ℝ) : UnitAddCircle) := by
      rw [Finsupp.sum, map_sum]
      have h2 : ((∑ i ∈ d.support, (d i : ℝ) * (r (a i) + α i) : ℝ) : UnitAddCircle)
          = ∑ i ∈ d.support, (((d i : ℝ) * (r (a i) + α i) : ℝ) : UnitAddCircle) :=
        map_sum (QuotientAddGroup.mk' (AddSubgroup.zmultiples (1 : ℝ))) _ _
      rw [h2]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, Hκ, ← AddCircle.coe_zsmul, zsmul_eq_mul]
    have h3 : ((∑ i ∈ d.support, (d i : ℝ) * (r (a i) + α i) - r g : ℝ) : UnitAddCircle) = 0 := by
      have h4 : ((r g : ℝ) : UnitAddCircle) = κ g := hr g
      rw [AddCircle.coe_sub, ← h1, h4, hd, sub_self]
    obtain ⟨m, hm⟩ := (AddCircle.coe_eq_zero_iff 1).1 h3
    rw [zsmul_eq_mul, mul_one] at hm
    refine αind d ?_
    have h5 : ∑ i ∈ d.support, (d i : ℝ) * α i
        = (m : ℝ) * 1 + r g - ∑ i ∈ d.support, (d i : ℝ) * r (a i) := by
      have h6 : ∑ i ∈ d.support, (d i : ℝ) * (r (a i) + α i)
          = ∑ i ∈ d.support, (d i : ℝ) * r (a i) + ∑ i ∈ d.support, (d i : ℝ) * α i := by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => mul_add _ _ _
      linarith
    rw [h5]
    refine V.sub_mem (V.add_mem ?_ ?_) (V.sum_mem fun i _ => ?_)
    · have h6 : (m : ℝ) * 1 = (m : ℚ) • (1 : ℝ) := by rw [Rat.smul_def, Rat.cast_intCast]
      rw [h6]
      exact V.smul_mem _ (Submodule.subset_span (mem_insert _ _))
    · exact Submodule.subset_span (mem_insert_of_mem _ ⟨g, rfl⟩)
    · have h6 : (d i : ℝ) * r (a i) = (d i : ℚ) • r (a i) := by rw [Rat.smul_def, Rat.cast_intCast]
      rw [h6]
      exact V.smul_mem _ (Submodule.subset_span (mem_insert_of_mem _ ⟨a i, rfl⟩))
  have Lκ : ∀ s : Ultrafilter ℕ, (s : Filter ℕ) ≤ atTop → ev κ (L t s) = 0 := fun s hs =>
    L_val t s κ 0 (tκ.mono_left hs)
  have atκ : ∀ c d : ℕ →₀ ℤ, ev κ (ψ (c, d))
      = ev κ (d.sum fun j y => y • H j) - κ (c.sum fun j y => y • x j) := by
    intro c d
    have h1 : ev κ (c.sum fun j y => y • v j) = -κ (c.sum fun j y => y • x j) := by
      rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : ev κ (v j) = -κ (x j) := by
        simp only [v]
        rw [map_sub, Lκ _ (pt j), ev_e, zero_sub]
      rw [map_zsmul, h2, smul_neg, map_zsmul]
    rw [ψapp, map_add, h1]
    abel
  have dzero : ∀ (c d : ℕ →₀ ℤ) (y : G), ev κ (ψ (c, d)) = κ y → d = 0 := by
    intro c d y hy
    refine sepκ d (y + c.sum fun j z => z • x j) ?_
    rw [atκ] at hy
    rw [map_add, ← hy, sub_add_cancel]
  have Cfsum : ∀ c : ℕ →₀ ℤ, ((Finsupp.mapDomain p c).sum fun s y => y • L t s)
      = ψ (c, 0) + e (c.sum fun j y => y • x j) := by
    intro c
    have h1 : ((Finsupp.mapDomain p c).sum fun s y => y • L t s) = c.sum fun j y => y • L t (p j) :=
      Finsupp.sum_mapDomain_index (h := fun s (y : ℤ) => y • L t s) (fun s => zero_smul ℤ (L t s))
        (fun s a b => add_smul a b (L t s))
    have h2 : (c.sum fun j y => y • L t (p j))
        = (c.sum fun j y => y • v j) + e (c.sum fun j y => y • x j) := by
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, ← smul_add]
      simp only [v, sub_add_cancel]
    rw [h1, h2, ψapp, Finsupp.sum_zero_index, add_zero]
  have Cfp : ∀ (c : ℕ →₀ ℤ) j, Finsupp.mapDomain p c (p j) = c j := fun c j =>
    Finsupp.mapDomain_apply_of_injective pinj c j
  have Cffree : ∀ c : ℕ →₀ ℤ, ∀ s ∈ (Finsupp.mapDomain p c).support, (s : Filter ℕ) ≤ atTop := by
    intro c s hs
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hs)
    exact pt j
  have trace : ∀ (c d : ℕ →₀ ℤ) (g : G), ψ (c, d) = e g → g = 0 := by
    intro c d g hg
    have d0 : d = 0 := dzero c d g (by rw [hg, ev_e])
    subst d0
    have h2 : ((Finsupp.mapDomain p c).sum fun s y => y • L t s) = e (g + c.sum fun j z => z • x j) := by
      rw [Cfsum, hg, map_add]
    obtain ⟨h3, h4⟩ := indep t I1 I2 _ (Cffree c) _ h2
    have c0 : c = 0 := by
      refine Finsupp.ext fun j => ?_
      rw [← Cfp c j, h4]
      rfl
    rw [c0, Finsupp.sum_zero_index, add_zero] at h3
    exact h3
  have hG : ∀ g : G, (e g : bG G) ∈ M → g = 0 := by
    intro g hg
    obtain ⟨⟨c, d⟩, hx⟩ := hg
    exact trace c d g hx
  have Mc : (M : Set (bG G)).Countable := countable_range _
  refine ⟨M, Mc, Md, hG, fun I => Subset.antisymm ?_ ?_⟩
  · rintro g ⟨m, hm, hcl⟩
    let F : ℕ → bG G := fun k => e (t k)
    have hF : (e : G →+ bG G) '' (t '' I) = F '' I := image_image _ _ _
    rw [hF] at hcl
    have hne : (comap F (𝓝 (e g - m)) ⊓ 𝓟 I).NeBot := by
      refine inf_principal_neBot_iff.2 fun U hU => ?_
      obtain ⟨W, hW, hWU⟩ := mem_comap.1 hU
      obtain ⟨_, hzW, k, hk, rfl⟩ := mem_closure_iff_nhds.1 hcl W hW
      exact ⟨k, hWU hzW, hk⟩
    haveI := hne
    set s : Ultrafilter ℕ := Ultrafilter.of (comap F (𝓝 (e g - m)) ⊓ 𝓟 I) with hs
    have ht : Tendsto F (s : Filter ℕ) (𝓝 (e g - m)) :=
      tendsto_comap.mono_left (le_trans (Ultrafilter.of_le _) inf_le_left)
    have sI : I ∈ s := Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
    rcases Ultrafilter.le_cofinite_or_eq_pure s with hc | ⟨k, hk⟩
    · right
      have st : (s : Filter ℕ) ≤ atTop := by rwa [Nat.cofinite_eq_atTop] at hc
      have ys : e g - m = L t s := tendsto_nhds_unique ht (tendsto_L t s)
      obtain ⟨⟨c, d⟩, hx⟩ := hm
      have hx' : ψ (c, d) = e g - L t s := by
        rw [hx, ← ys]
        abel
      have d0 : d = 0 := dzero c d g (by rw [hx', map_sub, Lκ s st, sub_zero, ev_e])
      subst d0
      let C : Ultrafilter ℕ →₀ ℤ := Finsupp.mapDomain p c + Finsupp.single s 1
      have h3 : (C.sum fun s y => y • L t s) = e (g + c.sum fun j z => z • x j) := by
        simp only [C]
        rw [Finsupp.sum_add_index' (h := fun s (y : ℤ) => y • L t s) (fun s => zero_smul ℤ (L t s))
            (fun s a b => add_smul a b (L t s)), Cfsum, hx',
          Finsupp.sum_single_index (h := fun s (y : ℤ) => y • L t s) (by exact zero_smul ℤ (L t s)), one_smul,
          map_add]
        abel
      have Cfree : ∀ r ∈ C.support, (r : Filter ℕ) ≤ atTop := by
        intro r hr
        rcases Finset.mem_union.1 (Finsupp.support_add hr) with h4 | h4
        · exact Cffree c r h4
        · have := Finset.mem_singleton.1 (Finsupp.support_single_subset h4)
          rw [this]
          exact st
      obtain ⟨g0, C0⟩ := indep t I1 I2 C Cfree _ h3
      have C0' : ∀ r, C r = 0 := fun r => by rw [C0]; rfl
      obtain ⟨j0, hj0⟩ : ∃ j0, p j0 = s := by
        by_contra hcon
        have h4 := C0' s
        have h5 : Finsupp.mapDomain p c s = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨j, hj⟩ => hcon ⟨j, hj⟩)
        simp only [C, Finsupp.add_apply, h5, Finsupp.single_eq_same, zero_add] at h4
        exact one_ne_zero h4
      have cj0 : c j0 = -1 := by
        have h4 := C0' (p j0)
        simp only [C, Finsupp.add_apply, Cfp] at h4
        rw [hj0, Finsupp.single_eq_same] at h4
        exact eq_neg_of_add_eq_zero_left h4
      have cother : ∀ j, j ≠ j0 → c j = 0 := by
        intro j hj
        have h4 := C0' (p j)
        have h5 : p j ≠ s := fun h6 => hj (pinj (h6.trans hj0.symm))
        simp only [C, Finsupp.add_apply, Cfp] at h4
        rwa [Finsupp.single_eq_of_ne h5, add_zero] at h4
      have csingle : c = Finsupp.single j0 (-1) := by
        refine Finsupp.ext fun j => ?_
        by_cases hj : j = j0
        · rw [hj, cj0, Finsupp.single_eq_same]
        · rw [cother j hj, Finsupp.single_eq_of_ne hj]
      refine ⟨j0, ?_, by rw [hj0]; exact sI⟩
      rw [csingle, Finsupp.sum_single_index (h := fun j (z : ℤ) => z • x j) (by exact zero_smul ℤ (x j0)),
        neg_one_zsmul, ← sub_eq_add_neg] at g0
      exact sub_eq_zero.1 g0
    · left
      have kI : k ∈ I := by
        rw [hk] at sI
        exact sI
      have yk : e g - m = F k := by
        rw [hk] at ht
        exact tendsto_nhds_unique ht (tendsto_pure_nhds F k)
      have h1 : e (g - t k) ∈ M := by
        have : e (g - t k) = m := by
          rw [map_sub, show (e (t k) : bG G) = F k from rfl, ← yk]
          abel
        rw [this]
        exact hm
      have h2 := hG _ h1
      exact ⟨k, kI, (sub_eq_zero.1 h2).symm⟩
  · rintro g (⟨k, hk, rfl⟩ | ⟨j, rfl, hj⟩)
    · refine ⟨0, M.zero_mem, ?_⟩
      rw [sub_zero]
      exact subset_closure ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    · refine ⟨-v j, M.neg_mem (Mv j), ?_⟩
      have h1 : e (x j) - -v j = L t (p j) := by
        simp only [v]
        abel
      rw [h1]
      refine mem_closure_of_tendsto (tendsto_L t (p j)) (Filter.mem_of_superset hj fun k hk => ?_)
      exact ⟨_, ⟨k, hk, rfl⟩, rfl⟩

/-! ### Choosing the sequence: an element of infinite order -/

theorem data_infinite (a : G) (ha : ∀ m : ℤ, m • a = 0 → m = 0) :
    ∃ (t : ℕ → G) (κ : X G), Function.Injective t ∧ Tendsto (fun k => κ (t k)) atTop (𝓝 0) ∧
      (∀ m : ℤ, m • κ = 0 → m = 0) ∧
      (∀ g : G, g ≠ 0 → ∃ χ : X G, χ g ≠ 0 ∧ Tendsto (fun k => χ (t k)) atTop (𝓝 0)) ∧
      (∀ z : ℕ → UnitAddCircle, ∃ χ : X G, Tendsto (fun k => χ (t k) - z k) atTop (𝓝 0)) := by
  let t : ℕ → G := fun k => (PG.RankOneFive.n k : ℤ) • a
  have iinj : Function.Injective (zmultiplesHom G a) := by
    rw [injective_iff_map_eq_zero]
    exact fun m hm => ha m hm
  have real : ∀ θ : ℝ, ∃ χ : X G, χ a = (θ : UnitAddCircle) := by
    intro θ
    obtain ⟨χ, hχ⟩ := ext_char (zmultiplesHom G a) iinj (zmultiplesHom UnitAddCircle (θ : UnitAddCircle))
    have h1 := hχ 1
    rw [zmultiplesHom_apply, zmultiplesHom_apply, one_smul, one_smul] at h1
    exact ⟨χ, h1⟩
  have val : ∀ (χ : X G) (θ : ℝ), χ a = (θ : UnitAddCircle) →
      ∀ k, χ (t k) = (PG.RankOneFive.n k : ℤ) • (θ : UnitAddCircle) := by
    intro χ θ h k
    simp only [t]
    rw [map_zsmul, h]
  have tinj : Function.Injective t := by
    intro k l h
    have h1 : ((PG.RankOneFive.n k : ℤ) - PG.RankOneFive.n l) • a = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.2 h
    exact PG.RankOneFive.n_injective (sub_eq_zero.1 (ha _ h1))
  obtain ⟨κ, hκ⟩ := real PG.RankOneFive.kap
  refine ⟨t, κ, tinj, ?_, ?_, ?_, ?_⟩
  · exact PG.RankOneFive.kap_tendsto.congr fun k => (val κ _ hκ k).symm
  · intro m hm
    have h1 : m • (PG.RankOneFive.kap : UnitAddCircle) = 0 := by
      have h2 := DFunLike.congr_fun hm a
      rwa [AddMonoidHom.zero_apply, show (m • κ) a = m • κ a from rfl, hκ] at h2
    rw [← AddCircle.coe_zsmul] at h1
    obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff 1).1 h1
    rw [zsmul_eq_mul, mul_one, zsmul_eq_mul] at hj
    exact PG.RankOneFive.kap_irr m j hj.symm
  · intro g hg
    by_cases h : g ∈ AddSubgroup.zmultiples a
    · obtain ⟨l, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 h
      have l0 : l ≠ 0 := fun h => hg (by rw [h, zero_smul])
      have lR : (l : ℝ) ≠ 0 := by exact_mod_cast l0
      have lpos : (0 : ℝ) < |(l : ℝ)| := abs_pos.2 lR
      obtain ⟨θ, hθ, htend⟩ := PG.RankOneFive.interp (fun _ => 0) (1 / (2 * (l : ℝ))) (1 / (4 * |(l : ℝ)|))
        (by positivity)
      obtain ⟨χ, hχ⟩ := real θ
      refine ⟨χ, ?_, ?_⟩
      · rw [map_zsmul, hχ, ← AddCircle.coe_zsmul, zsmul_eq_mul]
        intro h0
        obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff 1).1 h0
        rw [zsmul_eq_mul, mul_one] at hj
        have h1 : |(l : ℝ) * θ - 1 / 2| ≤ 1 / 4 := by
          have h2 : (l : ℝ) * θ - 1 / 2 = (l : ℝ) * (θ - 1 / (2 * (l : ℝ))) := by
            field_simp
          rw [h2, abs_mul]
          refine le_trans (mul_le_mul_of_nonneg_left hθ lpos.le) (le_of_eq ?_)
          field_simp
        rw [← hj] at h1
        obtain ⟨h2, h3⟩ := abs_le.1 h1
        have h4 : (0 : ℝ) < j := by linarith
        have h5 : (j : ℝ) < 1 := by linarith
        have h6 : (0 : ℤ) < j := by exact_mod_cast h4
        have h7 : j < (1 : ℤ) := by exact_mod_cast h5
        omega
      · refine htend.congr fun k => ?_
        rw [sub_zero, val χ θ hχ]
    · have h1 : QuotientAddGroup.mk' (AddSubgroup.zmultiples a) g ≠ 0 := fun h0 =>
        h ((QuotientAddGroup.eq_zero_iff g).1 h0)
      obtain ⟨χ, hχ⟩ := sep _ h1
      refine ⟨χ.comp (QuotientAddGroup.mk' _), hχ, ?_⟩
      refine tendsto_const_nhds.congr fun k => ?_
      have h2 : QuotientAddGroup.mk' (AddSubgroup.zmultiples a) (t k) = 0 :=
        (QuotientAddGroup.eq_zero_iff _).2 (AddSubgroup.zsmul_mem _ (AddSubgroup.mem_zmultiples a) _)
      rw [AddMonoidHom.comp_apply, h2, map_zero]
  · intro z
    obtain ⟨θ, _, htend⟩ := PG.RankOneFive.interp z 0 1 one_pos
    obtain ⟨χ, hχ⟩ := real θ
    exact ⟨χ, htend.congr fun k => by rw [val χ θ hχ]⟩

/-! ### Choosing the sequence: torsion groups -/

theorem data_torsion [Countable G] (htor : ∀ g : G, ∃ n : ℕ, 0 < n ∧ n • g = 0)
    (hub : ∀ n : ℕ, 0 < n → ∃ g : G, n • g ≠ 0) :
    ∃ (t : ℕ → G) (κ : X G), Function.Injective t ∧ Tendsto (fun k => κ (t k)) atTop (𝓝 0) ∧
      (∀ m : ℤ, m • κ = 0 → m = 0) ∧
      (∀ g : G, g ≠ 0 → ∃ χ : X G, χ g ≠ 0 ∧ Tendsto (fun k => χ (t k)) atTop (𝓝 0)) ∧
      (∀ z : ℕ → UnitAddCircle, ∃ χ : X G, Tendsto (fun k => χ (t k) - z k) atTop (𝓝 0)) := by
  classical
  obtain ⟨gs, hgs⟩ := exists_surjective_nat G
  let Bd : AddSubgroup G → Prop := fun F => ∃ N : ℕ, 0 < N ∧ ∀ f ∈ F, N • f = 0
  have pick : ∀ F : AddSubgroup G, Bd F → ∀ k : ℕ, ∃ t : G, ∀ m : ℕ, 0 < m → m ≤ 4 ^ (k + 1) → m • t ∉ F := by
    rintro F ⟨N, N0, hN⟩ k
    by_contra hc
    push Not at hc
    obtain ⟨g, hg⟩ := hub (N * Nat.factorial (4 ^ (k + 1))) (Nat.mul_pos N0 (Nat.factorial_pos _))
    obtain ⟨m, m0, mle, hm⟩ := hc g
    obtain ⟨q, hq⟩ := Nat.dvd_factorial m0 mle
    have h1 : Nat.factorial (4 ^ (k + 1)) • g ∈ F := by
      rw [hq, mul_comm, mul_smul]
      exact F.nsmul_mem hm q
    exact hg (by rw [mul_smul]; exact hN _ h1)
  have sup : ∀ (F : AddSubgroup G) (a : G), Bd F → Bd (F ⊔ AddSubgroup.zmultiples a) := by
    rintro F a ⟨N, N0, hN⟩
    obtain ⟨n, n0, hn⟩ := htor a
    refine ⟨N * n, Nat.mul_pos N0 n0, fun f hf => ?_⟩
    obtain ⟨y, hy, z, hz, rfl⟩ := AddSubgroup.mem_sup.1 hf
    obtain ⟨c, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hz
    have h1 : (N * n) • y = 0 := by rw [mul_comm, mul_smul, hN y hy, smul_zero]
    have h2 : (N * n) • (c • a) = 0 := by
      rw [smul_comm, mul_smul, hn, smul_zero, smul_zero]
    rw [smul_add, h1, h2, add_zero]
  have bot : Bd ⊥ := ⟨1, one_pos, fun f hf => by rw [AddSubgroup.mem_bot.1 hf, smul_zero]⟩
  let S : ℕ → {F : AddSubgroup G // Bd F} := fun n =>
    Nat.rec (motive := fun _ => {F : AddSubgroup G // Bd F}) ⟨⊥, bot⟩
      (fun k F => ⟨F.1 ⊔ AddSubgroup.zmultiples (pick F.1 F.2 k).choose ⊔ AddSubgroup.zmultiples (gs k),
        sup _ _ (sup _ _ F.2)⟩) n
  let t : ℕ → G := fun k => (pick (S k).1 (S k).2 k).choose
  let F : ℕ → AddSubgroup G := fun k => (S k).1
  have Fs : ∀ k, F (k + 1) = F k ⊔ AddSubgroup.zmultiples (t k) ⊔ AddSubgroup.zmultiples (gs k) :=
    fun _ => rfl
  have tnot : ∀ k m, 0 < m → m ≤ 4 ^ (k + 1) → m • t k ∉ F k := fun k =>
    (pick (S k).1 (S k).2 k).choose_spec
  have Fmono : Monotone F := monotone_nat_of_le_succ fun k => by
    rw [Fs]
    exact le_sup_left.trans le_sup_left
  have tF : ∀ k, t k ∈ F (k + 1) := fun k => by
    rw [Fs]
    exact AddSubgroup.mem_sup_left (AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _))
  have gF : ∀ g : G, ∃ n, g ∈ F n := by
    intro g
    obtain ⟨k, rfl⟩ := hgs g
    refine ⟨k + 1, ?_⟩
    rw [Fs]
    exact AddSubgroup.mem_sup_right (AddSubgroup.mem_zmultiples _)
  have tinj : Function.Injective t := by
    have h1 : ∀ j k, j < k → t j ≠ t k := by
      intro j k hjk h
      have h2 : t j ∈ F k := Fmono (Nat.succ_le_of_lt hjk) (tF j)
      rw [h] at h2
      exact tnot k 1 one_pos (Nat.one_le_pow _ _ (by norm_num)) (by rwa [one_smul])
    intro j k h
    rcases lt_trichotomy j k with hl | hl | hl
    · exact absurd h (h1 j k hl)
    · exact hl
    · exact absurd h.symm (h1 k j hl)
  have step : ∀ (k : ℕ) (ψ : X G) (z : UnitAddCircle), ∃ ψ' : X G, (∀ f ∈ F k, ψ' f = ψ f) ∧
      ∃ y : ℝ, 0 < y ∧ y ≤ (1 / 4 : ℝ) ^ (k + 1) ∧ ψ' (t k) - z = (y : UnitAddCircle) := by
    intro k ψ z
    set u : G ⧸ F k := QuotientAddGroup.mk' (F k) (t k) with hu
    set m := addOrderOf u with hm
    have mpos : 0 < m := by
      obtain ⟨n, n0, hn⟩ := htor (t k)
      refine (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨n, n0, ?_⟩).addOrderOf_pos
      rw [hu, ← map_nsmul, hn, map_zero]
    have mbig : 4 ^ (k + 1) < m := by
      by_contra hc
      refine tnot k m mpos (not_lt.1 hc) ?_
      refine (QuotientAddGroup.eq_zero_iff _).1 ?_
      have h1 : m • u = 0 := addOrderOf_nsmul_eq_zero u
      rw [hu, ← map_nsmul] at h1
      exact h1
    haveI : NeZero m := ⟨mpos.ne'⟩
    have zm : zmultiplesHom (G ⧸ F k) u (m : ℤ) = 0 := by
      rw [zmultiplesHom_apply, natCast_zsmul]
      exact addOrderOf_nsmul_eq_zero u
    let i : ZMod m →+ G ⧸ F k := ZMod.lift m ⟨zmultiplesHom (G ⧸ F k) u, zm⟩
    have iinj : Function.Injective i := by
      refine (ZMod.lift_injective _).2 fun c hc => ?_
      exact (ZMod.intCast_zmod_eq_zero_iff_dvd c m).2 (addOrderOf_dvd_iff_zsmul_eq_zero.2 hc)
    have i1 : i 1 = u := by
      have h1 : i ((1 : ℤ) : ZMod m) = zmultiplesHom (G ⧸ F k) u 1 := ZMod.lift_coe _ _ _
      rwa [Int.cast_one, zmultiplesHom_apply, one_smul] at h1
    obtain ⟨s, hs⟩ := QuotientAddGroup.mk_surjective (z - ψ (t k))
    set j : ℤ := ⌊s * m⌋ + 1 with hj
    obtain ⟨θ, hθ⟩ := ext_char i iinj (ZMod.toAddCircle.comp (AddMonoidHom.mulLeft (j : ZMod m)))
    have θu : θ u = (((j : ℝ) / m : ℝ) : UnitAddCircle) := by
      rw [← i1, hθ, AddMonoidHom.comp_apply, AddMonoidHom.coe_mulLeft, mul_one, ZMod.toAddCircle_intCast]
    have mR : (0 : ℝ) < m := by exact_mod_cast mpos
    refine ⟨ψ + θ.comp (QuotientAddGroup.mk' (F k)), fun f hf => ?_, (j : ℝ) / m - s, ?_, ?_, ?_⟩
    · have h1 : QuotientAddGroup.mk' (F k) f = 0 := (QuotientAddGroup.eq_zero_iff _).2 hf
      rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, h1, map_zero, add_zero]
    · rw [sub_pos, lt_div_iff₀ mR, hj]
      push_cast
      exact Int.lt_floor_add_one _
    · have h1 : (j : ℝ) / m - s ≤ 1 / m := by
        rw [sub_le_iff_le_add, div_add' _ _ _ mR.ne', div_le_div_iff_of_pos_right mR, hj]
        push_cast
        have := Int.floor_le (s * m)
        linarith
      refine h1.trans ?_
      rw [div_pow, one_pow]
      refine one_div_le_one_div_of_le (by positivity) ?_
      exact_mod_cast mbig.le
    · rw [AddMonoidHom.add_apply, AddMonoidHom.comp_apply, ← hu, θu, AddCircle.coe_sub]
      have h1 : ((s : ℝ) : UnitAddCircle) = z - ψ (t k) := hs
      rw [h1]
      abel
  have interpol : ∀ (z : ℕ → UnitAddCircle) (K : ℕ) (χ0 : X G), ∃ χ : X G, (∀ f ∈ F K, χ f = χ0 f) ∧
      ∀ k, K ≤ k → ∃ y : ℝ, 0 < y ∧ y ≤ (1 / 4 : ℝ) ^ (k + 1) ∧ χ (t k) - z k = (y : UnitAddCircle) := by
    intro z K χ0
    choose st hst1 hst2 using step
    let ψ : ℕ → X G := fun n =>
      Nat.rec (motive := fun _ => X G) χ0 (fun k prev => if K ≤ k then st k prev (z k) else prev) n
    have ψs : ∀ k, ψ (k + 1) = if K ≤ k then st k (ψ k) (z k) else ψ k := fun _ => rfl
    have stable : ∀ n m, n ≤ m → ∀ f ∈ F n, ψ m f = ψ n f := by
      intro n m hnm f hf
      induction hnm with
      | refl => rfl
      | @step m hnm ih =>
        rw [← ih, ψs]
        split
        · exact hst1 m (ψ m) (z m) f (Fmono hnm hf)
        · rfl
    have early : ∀ n, n ≤ K → ψ n = χ0 := by
      intro n
      induction n with
      | zero => intro _; rfl
      | succ n ih =>
        intro hn
        rw [ψs, if_neg (by omega), ih (by omega)]
    let N : G → ℕ := fun g => Nat.find (gF g)
    have Nspec : ∀ g, g ∈ F (N g) := fun g => Nat.find_spec (gF g)
    have val : ∀ (g : G) (n : ℕ), g ∈ F n → ψ (N g) g = ψ n g := by
      intro g n hg
      exact (stable (N g) n (Nat.find_le hg) g (Nspec g)).symm
    let χ : X G := AddMonoidHom.mk' (fun g => ψ (N g) g) (fun a b => by
      set n := max (max (N a) (N b)) (N (a + b)) with hn
      have ha : a ∈ F n := Fmono (le_trans (le_max_left _ _) (le_max_left _ _)) (Nspec a)
      have hb : b ∈ F n := Fmono (le_trans (le_max_right _ _) (le_max_left _ _)) (Nspec b)
      have hab : a + b ∈ F n := Fmono (le_max_right _ _) (Nspec (a + b))
      rw [val a n ha, val b n hb, val (a + b) n hab, map_add])
    have χv : ∀ (g : G) (n : ℕ), g ∈ F n → χ g = ψ n g := val
    refine ⟨χ, fun f hf => ?_, fun k hk => ?_⟩
    · rw [χv f K hf, early K le_rfl]
    · rw [χv (t k) (k + 1) (tF k), ψs, if_pos hk]
      exact hst2 k (ψ k) (z k)
  have tendz : ∀ (u : ℕ → UnitAddCircle) (K : ℕ),
      (∀ k, K ≤ k → ∃ y : ℝ, 0 < y ∧ y ≤ (1 / 4 : ℝ) ^ (k + 1) ∧ u k = (y : UnitAddCircle)) →
      Tendsto u atTop (𝓝 0) := by
    intro u K hu
    have h1 : ∀ k, ∃ y : ℝ, K ≤ k → 0 < y ∧ y ≤ (1 / 4 : ℝ) ^ (k + 1) ∧ u k = (y : UnitAddCircle) := by
      intro k
      by_cases hk : K ≤ k
      · obtain ⟨y, hy⟩ := hu k hk
        exact ⟨y, fun _ => hy⟩
      · exact ⟨0, fun h => absurd h hk⟩
    choose y hy using h1
    have h2 : Tendsto y atTop (𝓝 0) := by
      have h3 : Tendsto (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1)) atTop (𝓝 0) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp (tendsto_add_atTop_nat 1)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h3 ?_ ?_
      · filter_upwards [eventually_ge_atTop K] with k hk
        exact (hy k hk).1.le
      · filter_upwards [eventually_ge_atTop K] with k hk
        exact (hy k hk).2.1
    refine (PG.RankOneFive.coe_tendsto h2).congr' ?_
    filter_upwards [eventually_ge_atTop K] with k hk
    exact (hy k hk).2.2.symm
  obtain ⟨κ, _, hκ⟩ := interpol (fun _ => 0) 0 0
  refine ⟨t, κ, tinj, ?_, ?_, ?_, ?_⟩
  · refine tendz _ 0 fun k hk => ?_
    obtain ⟨y, h1, h2, h3⟩ := hκ k hk
    rw [sub_zero] at h3
    exact ⟨y, h1, h2, h3⟩
  · intro m hm
    by_contra m0
    have mR : (0 : ℝ) < |(m : ℝ)| := abs_pos.2 (by exact_mod_cast m0)
    obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < 1 / |(m : ℝ)| by positivity)
      (show (1 / 4 : ℝ) < 1 by norm_num)
    obtain ⟨y, y0, y1, y2⟩ := hκ k (Nat.zero_le _)
    rw [sub_zero] at y2
    have h1 : m • (y : UnitAddCircle) = 0 := by
      rw [← y2]
      have h2 := DFunLike.congr_fun hm (t k)
      exact h2
    rw [← AddCircle.coe_zsmul] at h1
    obtain ⟨c, hc⟩ := (AddCircle.coe_eq_zero_iff 1).1 h1
    rw [zsmul_eq_mul, mul_one, zsmul_eq_mul] at hc
    have h3 : |(c : ℝ)| < 1 := by
      rw [hc, abs_mul, abs_of_pos y0]
      have h4 : y ≤ (1 / 4 : ℝ) ^ k := by
        refine y1.trans ?_
        exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_succ k)
      have h5 : y < 1 / |(m : ℝ)| := lt_of_le_of_lt h4 hk
      have h6 := mul_lt_mul_of_pos_left h5 mR
      rwa [mul_one_div_cancel mR.ne'] at h6
    have h7 : |c| < 1 := by exact_mod_cast h3
    have h8 : c = 0 := Int.abs_lt_one_iff.1 h7
    rw [h8, Int.cast_zero] at hc
    rcases mul_eq_zero.1 hc.symm with h9 | h9
    · exact m0 (by exact_mod_cast h9)
    · exact y0.ne' h9
  · intro g hg
    obtain ⟨χ0, hχ0⟩ := sep g hg
    obtain ⟨K, hK⟩ := gF g
    obtain ⟨χ, h1, h2⟩ := interpol (fun _ => 0) K χ0
    refine ⟨χ, by rwa [h1 g hK], tendz _ K fun k hk => ?_⟩
    obtain ⟨y, h3, h4, h5⟩ := h2 k hk
    rw [sub_zero] at h5
    exact ⟨y, h3, h4, h5⟩
  · intro z
    obtain ⟨χ, _, h2⟩ := interpol z 0 0
    exact ⟨χ, tendz _ 0 h2⟩

/-! ### Every group of unbounded exponent -/

theorem unbounded [Countable G] (hub : ∀ n : ℕ, 0 < n → ∃ g : G, n • g ≠ 0) :
    ∃ t : ℕ → G, Function.Injective t ∧
      ∀ p : ℕ → Ultrafilter ℕ, Function.Injective p → (∀ j, (p j : Filter ℕ) ≤ atTop) → ∀ x : ℕ → G,
        ∃ M : AddSubgroup (bG G), (M : Set (bG G)).Countable ∧ Dense (M : Set (bG G)) ∧
          (∀ g : G, (e g : bG G) ∈ M → g = 0) ∧
          ∀ I : Set ℕ, PG.ElementaryFive.D (e : G →+ bG G) M (t '' I) = t '' I ∪ {g | ∃ j, g = x j ∧ I ∈ p j} := by
  have data : ∃ (t : ℕ → G) (κ : X G), Function.Injective t ∧ Tendsto (fun k => κ (t k)) atTop (𝓝 0) ∧
      (∀ m : ℤ, m • κ = 0 → m = 0) ∧
      (∀ g : G, g ≠ 0 → ∃ χ : X G, χ g ≠ 0 ∧ Tendsto (fun k => χ (t k)) atTop (𝓝 0)) ∧
      (∀ z : ℕ → UnitAddCircle, ∃ χ : X G, Tendsto (fun k => χ (t k) - z k) atTop (𝓝 0)) := by
    by_cases h : ∃ a : G, ∀ m : ℤ, m • a = 0 → m = 0
    · obtain ⟨a, ha⟩ := h
      exact data_infinite a ha
    · refine data_torsion (fun g => ?_) hub
      push Not at h
      obtain ⟨m, hm, m0⟩ := h g
      refine ⟨m.natAbs, Int.natAbs_pos.2 m0, ?_⟩
      rcases Int.natAbs_eq m with h1 | h1
      · rw [h1, natCast_zsmul] at hm
        exact hm
      · rw [h1, neg_zsmul, natCast_zsmul, neg_eq_zero] at hm
        exact hm
  obtain ⟨t, κ, tinj, tκ, κinf, I1, I2⟩ := data
  exact ⟨t, tinj, fun p pinj pt x => formula t κ tκ κinf I1 I2 p pinj pt x⟩

/-! ### Long chains and the three filters -/

open PG.RankOneFive (it it_eq T tree)

theorem unbounded_long_chains [Countable G] (hub : ∀ n : ℕ, 0 < n → ∃ g : G, n • g ≠ 0) :
    ∃ M : AddSubgroup (bG G), (M : Set (bG G)).Countable ∧ Dense (M : Set (bG G)) ∧
    (∀ g : G, (e g : bG G) ∈ M → g = 0) ∧
    (∀ α : Ordinal.{0}, (Iio α).Countable →
      ∃ A : Set G, it (PG.ElementaryFive.D (e : G →+ bG G) M) A α ≠ it (PG.ElementaryFive.D (e : G →+ bG G) M) A (α + 1)) ∧
    (∃ B ∈ sSup (Cm (e : G →+ bG G) M), ∀ O ⊆ B, (0 : G) ∈ O → ¬ IsOpenMod (Cm (e : G →+ bG G) M) O) ∧
    (∃ O : Set G, IsOpenMod (Cm (e : G →+ bG G) M) O ∧ (0 : G) ∈ O ∧
      O ∉ @nhds G (quo (e : G →+ bG G) M.topologicalClosure) 0) := by
  classical
  obtain ⟨t, tinj, ht⟩ := unbounded hub
  have : (atTop : Filter ℕ).NeBot := atTop_neBot
  set u : Ultrafilter ℕ := Ultrafilter.of atTop with hudef
  have hu : (u : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  haveI : Denumerable (List ℕ) := Denumerable.ofEncodableOfInfinite _
  let k : List ℕ ≃ ℕ := (Denumerable.eqv (List ℕ))
  let child : ℕ → ℕ → ℕ := fun j i => k (i :: k.symm j)
  have cinj : ∀ j, Function.Injective (child j) := by
    intro j a b h
    exact (List.cons.inj (k.injective h)).1
  let p : ℕ → Ultrafilter ℕ := fun j => u.map (child j)
  have pt : ∀ j, (p j : Filter ℕ) ≤ atTop := by
    intro j
    exact Tendsto.mono_left (cinj j).nat_tendsto_atTop hu
  have pr : ∀ j, range (child j) ∈ p j := fun j => mem_map.2 (Filter.univ_mem' fun i => ⟨i, rfl⟩)
  have pinj : Function.Injective p := by
    intro a b h
    obtain ⟨m, ⟨i, hi⟩, i', hi'⟩ := Ultrafilter.nonempty_of_mem (inter_mem (pr a) (h ▸ pr b : range (child b) ∈ p a))
    have h1 := k.injective (hi.trans hi'.symm)
    exact k.symm.injective (List.cons.inj h1).2
  obtain ⟨M, hc, hd, hG, hD⟩ := ht p pinj pt fun j => t j
  let φ : List ℕ → G := fun s => t (k s)
  have φinj : Function.Injective φ := fun a b h => k.injective (tinj h)
  have step : ∀ E : Set (List ℕ), PG.ElementaryFive.D (e : G →+ bG G) M (φ '' E) = φ '' (T u E) := by
    intro E
    have h1 : φ '' E = t '' (k '' E) := (image_image t k E).symm
    have h2 : ∀ s, (k '' E) ∈ p (k s) ↔ {i | (i :: s) ∈ E} ∈ u := by
      intro s
      have h3 : child (k s) ⁻¹' (k '' E) = {i | (i :: s) ∈ E} := by
        ext i
        simp only [child, mem_preimage, Equiv.symm_apply_apply, mem_setOf_eq]
        exact k.injective.mem_set_image
      show child (k s) ⁻¹' (k '' E) ∈ u ↔ _
      rw [h3]
    rw [h1, hD, ← h1, T, image_union]
    congr 1
    ext g
    constructor
    · rintro ⟨j, rfl, hj⟩
      refine ⟨k.symm j, ?_, by simp only [φ, Equiv.apply_symm_apply]⟩
      exact (h2 _).1 (by rwa [Equiv.apply_symm_apply])
    · rintro ⟨s, hs, rfl⟩
      exact ⟨k s, rfl, (h2 s).2 hs⟩
  have iter : ∀ (E : Set (List ℕ)) (α : Ordinal.{0}),
      it (PG.ElementaryFive.D (e : G →+ bG G) M) (φ '' E) α = φ '' (it (T u) E α) := by
    intro E α
    induction α using WellFoundedLT.induction with
    | _ α ih =>
      rw [it_eq, it_eq, image_union, image_iUnion]
      congr 1
      refine iUnion_congr fun δ => ?_
      rw [image_iUnion]
      refine iUnion_congr fun h => ?_
      rw [ih δ h, step]
  refine ⟨M, hc, hd, hG, fun α hα => ?_, ?_, ?_⟩
  · obtain ⟨A, _, h1, h2⟩ := tree u hu α hα []
    refine ⟨φ '' A, fun h => h1 ?_⟩
    rw [iter, iter] at h
    rw [φinj.image_injective h]
    exact h2
  · let A : Set (List ℕ) := {l | l.length = 2}
    have h1 : ([] : List ℕ) ∈ T u (T u A) := by
      refine Or.inr (Filter.univ_mem' fun i => Or.inr (Filter.univ_mem' fun j => ?_))
      rfl
    have h0 : ([] : List ℕ) ∉ T u A := by
      rintro (h | h)
      · exact absurd h (by simp [A])
      · obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem h
        exact absurd hi (by simp [A])
    refine second_strict (e : G →+ bG G) M (A := φ '' A) (g := φ []) ?_ ?_
    · rw [step, step]
      exact mem_image_of_mem _ h1
    · rw [step]
      intro h
      exact h0 (φinj.mem_set_image.1 h)
  · obtain ⟨g, hg⟩ : ∃ g : G, g ≠ 0 := by
      obtain ⟨g, hg⟩ := hub 1 one_pos
      exact ⟨g, fun h => hg (by rw [h, smul_zero])⟩
    have hcl : (e g : bG G) ∈ M.topologicalClosure := by
      rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe]
      exact hd _
    exact PG.NonMetricFive.first_strict_kernel (e : G →+ bG G) M hG _ hg hcl

end UnboundedFive
end PG
