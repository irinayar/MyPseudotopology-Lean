import Mathlib
import LeanCheck.PGFiveAdherence

/-!
# PGfive: prescribed adherences in an elementary abelian group, and direct sums (Lean check)

`G` is the direct sum of countably many copies of `ZMod q`, and the compactification is the group of all
additive maps from the abstract group `ℕ → ZMod q` to the circle.

* `elementary` : for different free ultrafilters `p j` and points `x j` there is a countable dense `M`
  which meets `G` only in `0` and whose adherence of a set of basis vectors is computed exactly;
* `elementary_long_chains` : for a suitable such `M` the iterates of the adherence do not stop before any
  given countable ordinal, and the three filters at `0` are different;
* `sum_adherence` : the adherence of a product subgroup on a set in the first factor.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology
open PG PG.BelowFive

namespace PG
namespace ElementaryFive

/-! ### The adherence of a countable subgroup -/

section General

variable {G C : Type} [AddCommGroup G] [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C]
  [CompactSpace C] [T2Space C] (e : G →+ C) (M : AddSubgroup C)

def D (A : Set G) : Set G := {g | ∃ m ∈ M, e g - m ∈ closure (e '' A)}

theorem D_mono {A B : Set G} (h : A ⊆ B) : D e M A ⊆ D e M B :=
  fun _ ⟨m, hm, hc⟩ => ⟨m, hm, closure_mono (image_mono h) hc⟩

theorem closed_of_open {U : Set G} (hU : IsOpenMod (Cm e M) U) : D e M Uᶜ ⊆ Uᶜ := by
  rintro g ⟨m, hm, h⟩ hgU
  have hne : (comap e (𝓝 (e g - m)) ⊓ 𝓟 Uᶜ).NeBot := by
    refine inf_principal_neBot_iff.2 fun V hV => ?_
    obtain ⟨W, hW, hWV⟩ := mem_comap.1 hV
    obtain ⟨_, hzW, y, hy, rfl⟩ := mem_closure_iff_nhds.1 h W hW
    exact ⟨y, hWV hzW, hy⟩
  haveI := hne
  set r : Ultrafilter G := Ultrafilter.of (comap e (𝓝 (e g - m)) ⊓ 𝓟 Uᶜ) with hr
  have h1 : lam e r = e g - m :=
    lam_eq e (tendsto_comap.mono_left (le_trans (Ultrafilter.of_le _) inf_le_left))
  have h2 : Uᶜ ∈ r := Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
  have h3 : conv (Cm e M) (r : Filter G) g := by
    refine ⟨r.neBot.map _, fun s hs => ?_⟩
    have hs' : s = r.map (fun y => y - g) := Ultrafilter.coe_le_coe.1 (by rwa [Ultrafilter.coe_map])
    have h4 : lam e s = -m := by
      refine lam_eq e ?_
      rw [hs', Ultrafilter.coe_map, tendsto_map'_iff]
      have he : ((e : G →+ C) ∘ fun y => y - g) = fun y => e y - e g := by
        funext y
        simp
      rw [he]
      have h5 := (tendsto_lam e r).sub_const (e g)
      rwa [h1, sub_sub_cancel_left] at h5
    rw [h4]
    exact M.neg_mem hm
  exact (Ultrafilter.compl_mem_iff_notMem.1 h2) (hU g hgU _ r.neBot h3)

theorem vicinity_of_notMem {A : Set G} {g : G} (h : g ∉ D e M A) :
    {a | g + a ∉ A} ∈ sSup (Cm e M) := by
  refine mem_sSup.2 fun F hF => Filter.mem_iff_ultrafilter.2 fun r hr => ?_
  by_contra hA
  have hA' : {a | g + a ∈ A} ∈ r := by
    have := Ultrafilter.compl_mem_iff_notMem.2 hA
    exact Filter.mem_of_superset this fun a ha => not_not.1 ha
  refine h ⟨-lam e r, M.neg_mem (hF.2 r hr), ?_⟩
  rw [sub_neg_eq_add]
  have h1 : Tendsto (fun a => e (g + a)) (r : Filter G) (𝓝 (e g + lam e r)) := by
    refine ((tendsto_lam e r).const_add (e g)).congr fun a => ?_
    rw [map_add]
  exact mem_closure_of_tendsto h1 (Filter.mem_of_superset hA' fun a ha => ⟨_, ha, rfl⟩)

/-- If the adherence is not idempotent, some vicinity of `0` is no neighbourhood of `0`. -/
theorem second_strict {A : Set G} {g : G} (h1 : g ∈ D e M (D e M A)) (h0 : g ∉ D e M A) :
    ∃ B ∈ sSup (Cm e M), ∀ O ⊆ B, (0 : G) ∈ O → ¬ IsOpenMod (Cm e M) O := by
  refine ⟨{a | g + a ∉ A}, vicinity_of_notMem e M h0, fun O hO h0O hopen => ?_⟩
  -- translate `A` to the origin
  set A' : Set G := {a | g + a ∈ A} with hA'
  have shift : ∀ (E : Set G) (y : G), y ∈ D e M E → y - g ∈ D e M {a | g + a ∈ E} := by
    rintro E y ⟨m, hm, hc⟩
    refine ⟨m, hm, ?_⟩
    have h2 : (fun z => -e g + z) (e y - m) ∈ closure ((fun z => -e g + z) '' (e '' E)) :=
      image_closure_subset_closure_image (continuous_const.add continuous_id) ⟨_, hc, rfl⟩
    have h3 : (fun z => -e g + z) '' (e '' E) = e '' {a | g + a ∈ E} := by
      ext z
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        refine ⟨b - g, by simpa using hb, ?_⟩
        rw [map_sub]
        abel
      · rintro ⟨a, ha, rfl⟩
        refine ⟨_, ⟨g + a, ha, rfl⟩, ?_⟩
        show -e g + e (g + a) = e a
        rw [map_add, neg_add_cancel_left]
    rw [h3] at h2
    have h4 : e (y - g) - m = -e g + (e y - m) := by
      rw [map_sub]
      abel
    rw [h4]
    exact h2
  have h00 : (0 : G) ∈ D e M (D e M A') := by
    have h2 := shift _ _ h1
    rw [sub_self] at h2
    refine D_mono e M (fun a ha => ?_) h2
    have h3 := shift A _ ha
    rwa [add_sub_cancel_left] at h3
  have h5 : A' ⊆ Oᶜ := fun a ha haO => hO haO ha
  have h6 : D e M (D e M A') ⊆ Oᶜ :=
    (D_mono e M ((D_mono e M h5).trans (closed_of_open e M hopen))).trans (closed_of_open e M hopen)
  exact h6 h00 h0O

end General

/-! ### Direct sums -/

theorem sum_adherence {G H C K : Type} [AddCommGroup G] [AddCommGroup H] [AddCommGroup C] [AddCommGroup K]
    [TopologicalSpace C] [TopologicalSpace K] [T1Space K] (e : G →+ C) (f : H →+ K) (M : AddSubgroup C)
    (N : AddSubgroup K) (hN : ∀ a : H, f a ∈ N → a = 0) (hf : Function.Injective f) (E : Set G) :
    {g : G × H | ∃ m ∈ M.prod N, e.prodMap f g - m ∈ closure (e.prodMap f '' (E ×ˢ {0}))}
      = {g | ∃ m ∈ M, e g - m ∈ closure (e '' E)} ×ˢ {0} := by
  have img : e.prodMap f '' (E ×ˢ {0}) = (e '' E) ×ˢ {(0 : K)} := by
    ext z
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
      rw [mem_singleton_iff] at hb
      subst hb
      exact ⟨⟨a, ha, rfl⟩, map_zero f⟩
    · rintro ⟨⟨a, ha, h1⟩, h2⟩
      refine ⟨(a, 0), ⟨ha, rfl⟩, Prod.ext h1 ?_⟩
      rw [mem_singleton_iff] at h2
      exact (map_zero f).trans h2.symm
  have cl : closure (e.prodMap f '' (E ×ˢ {0})) = closure (e '' E) ×ˢ {(0 : K)} := by
    rw [img, closure_prod_eq, closure_singleton]
  ext ⟨g, a⟩
  rw [mem_setOf_eq, cl]
  constructor
  · rintro ⟨⟨m, n⟩, ⟨hm, hn⟩, h1, h2⟩
    rw [mem_singleton_iff] at h2
    have h3 : f a = n := sub_eq_zero.1 h2
    refine ⟨⟨m, hm, h1⟩, hN a (h3 ▸ hn)⟩
  · rintro ⟨⟨m, hm, h1⟩, h2⟩
    rw [mem_singleton_iff] at h2
    subst h2
    refine ⟨(m, 0), ⟨hm, N.zero_mem⟩, h1, ?_⟩
    show f 0 - 0 = 0
    rw [map_zero, sub_zero]

/-! ### The elementary abelian group -/

variable (q : ℕ) [Fact q.Prime]

instance : NeZero q := ⟨(Fact.out : q.Prime).ne_zero⟩

abbrev X : Type := ℕ → ZMod q

abbrev G : Type := ℕ →₀ ZMod q

abbrev bG : Type := PG.BohrFive.dual (X q)

instance : CompactSpace (bG q) := isCompact_iff_compactSpace.1 PG.BohrFive.dual_closed.isCompact

/-- The pairing of `G` with `X`. -/
noncomputable def pair : G q →+ X q →+ ZMod q :=
  Finsupp.liftAddHom fun k => AddMonoidHom.mk' (fun a => AddMonoidHom.mk' (fun χ => a * χ k) (fun s t => by
    show a * (s k + t k) = a * s k + a * t k
    ring)) (fun a b => by
    ext χ
    show (a + b) * χ k = a * χ k + b * χ k
    ring)

theorem pair_apply (g : G q) (χ : X q) : pair q g χ = g.sum fun k a => a * χ k := by
  rw [pair, Finsupp.liftAddHom_apply, Finsupp.sum, AddMonoidHom.finsetSum_apply]
  rfl

theorem pair_single (k : ℕ) (a : ZMod q) (χ : X q) : pair q (Finsupp.single k a) χ = a * χ k := by
  rw [pair_apply, Finsupp.sum_single_index (zero_mul _)]

/-- The embedding of `G`. -/
noncomputable def e : G q →+ bG q where
  toFun g := ⟨fun χ => ZMod.toAddCircle (pair q g χ), fun s t => by
    show ZMod.toAddCircle (pair q g (s + t)) = _
    rw [map_add, map_add]⟩
  map_zero' := by
    refine Subtype.ext (funext fun χ => ?_)
    show ZMod.toAddCircle (pair q 0 χ) = 0
    rw [map_zero, AddMonoidHom.zero_apply, map_zero]
  map_add' a b := by
    refine Subtype.ext (funext fun χ => ?_)
    show ZMod.toAddCircle (pair q (a + b) χ) = ZMod.toAddCircle (pair q a χ) + ZMod.toAddCircle (pair q b χ)
    rw [map_add, AddMonoidHom.add_apply, map_add]

theorem e_val (g : G q) (χ : X q) : (e q g : X q → UnitAddCircle) χ = ZMod.toAddCircle (pair q g χ) := rfl

noncomputable def t (k : ℕ) : G q := Finsupp.single k 1

theorem e_t (k : ℕ) (χ : X q) : (e q (t q k) : X q → UnitAddCircle) χ = ZMod.toAddCircle (χ k) := by
  rw [e_val, t, pair_single, one_mul]

theorem e_injective : Function.Injective (e q) := by
  refine (injective_iff_map_eq_zero (e q)).2 fun g hg => Finsupp.ext fun k => ?_
  have h1 : ZMod.toAddCircle (pair q g (Pi.single k 1)) = 0 := congrFun (congrArg Subtype.val hg) _
  have h2 := ZMod.toAddCircle_injective q (h1.trans (map_zero _).symm)
  rw [pair_apply, Finsupp.sum, Finset.sum_eq_single k (fun j _ hj => by
    rw [Pi.single_eq_of_ne hj, mul_zero]) (fun h => by rw [Finsupp.notMem_support_iff.1 h, zero_mul]),
    Pi.single_eq_same, mul_one] at h2
  exact h2

theorem torsion (y : UnitAddCircle) (h : q • y = 0) : ∃ a : ZMod q, ZMod.toAddCircle a = y := by
  induction y using QuotientAddGroup.induction_on with
  | H z =>
    rw [← AddCircle.coe_nsmul] at h
    obtain ⟨j, hj⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h
    rw [zsmul_eq_mul, mul_one, nsmul_eq_mul] at hj
    refine ⟨(j : ZMod q), ?_⟩
    have hq : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne q)
    rw [ZMod.toAddCircle_intCast]
    congr 1
    rw [hj]
    field_simp

theorem dense_e : DenseRange (e q) := by
  intro φ
  refine mem_closure_iff.2 fun U hU hφU => ?_
  obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.1 hU
  obtain ⟨I, u, hu, huV⟩ := isOpen_pi_iff.1 hV _ hφU
  set W : Submodule (ZMod q) (X q) := Submodule.span (ZMod q) (I : Set (X q)) with hW
  have : FiniteDimensional (ZMod q) W := FiniteDimensional.span_finset (ZMod q) I
  -- `φ` on `W` is given by a linear form
  let φ' : X q →+ UnitAddCircle := AddMonoidHom.mk' (φ : X q → UnitAddCircle) φ.2
  have val : ∀ w : W, ∃ a : ZMod q, ZMod.toAddCircle a = φ' (w : X q) := by
    intro w
    refine torsion q _ ?_
    rw [← map_nsmul]
    have : q • (w : X q) = 0 := by
      funext k
      simp
    rw [this, map_zero]
  choose ψ0 hψ0 using val
  let ψ : W →+ ZMod q := AddMonoidHom.mk' ψ0 (fun a b => by
    refine ZMod.toAddCircle_injective q ?_
    rw [map_add, hψ0, hψ0, hψ0, Submodule.coe_add, map_add])
  let ψl : Module.Dual (ZMod q) W := ψ.toZModLinearMap q
  let r : G q →+ Module.Dual (ZMod q) W := AddMonoidHom.mk'
    (fun g => ((pair q g).toZModLinearMap q).comp W.subtype) (fun a b => by
      ext w
      show pair q (a + b) w = pair q a w + pair q b w
      rw [map_add, AddMonoidHom.add_apply])
  let rl := r.toZModLinearMap q
  have surj : LinearMap.range rl = ⊤ := by
    by_contra hne
    obtain ⟨Φ, hΦ, hmap⟩ := Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.2 hne) inferInstance
    obtain ⟨w, hw⟩ := (Module.evalEquiv (ZMod q) W).surjective Φ
    have w0 : w = 0 := by
      refine Subtype.ext (funext fun k => ?_)
      have h1 : Φ (rl (t q k)) = 0 := by
        have : Φ (rl (t q k)) ∈ Submodule.map Φ (LinearMap.range rl) :=
          ⟨_, ⟨_, rfl⟩, rfl⟩
        rw [hmap] at this
        exact (Submodule.mem_bot _).1 this
      rw [← hw] at h1
      have h2 : pair q (t q k) (w : X q) = 0 := h1
      rwa [t, pair_single, one_mul] at h2
    exact hΦ (by rw [← hw, w0, map_zero])
  obtain ⟨g, hg⟩ : ψl ∈ LinearMap.range rl := by
    rw [surj]
    trivial
  refine ⟨e q g, huV fun χ hχ => ?_, g, rfl⟩
  have χW : χ ∈ W := Submodule.subset_span hχ
  have h1 : pair q g χ = ψ0 ⟨χ, χW⟩ := LinearMap.congr_fun hg ⟨χ, χW⟩
  show ZMod.toAddCircle (pair q g χ) ∈ u χ
  rw [h1, hψ0]
  exact (hu χ hχ).2

/-! ### Limits along ultrafilters -/

noncomputable def L (p : Ultrafilter ℕ) : bG q := lam (e q) (p.map (t q))

theorem tendsto_L (p : Ultrafilter ℕ) : Tendsto (fun k => e q (t q k)) (p : Filter ℕ) (𝓝 (L q p)) := by
  have h := tendsto_lam (e q) (p.map (t q))
  rwa [Ultrafilter.coe_map, tendsto_map'_iff] at h

def ev (χ : X q) : bG q →+ UnitAddCircle where
  toFun f := (f : X q → UnitAddCircle) χ
  map_zero' := rfl
  map_add' _ _ := rfl

theorem ev_e (χ : X q) (g : G q) : ev q χ (e q g) = ZMod.toAddCircle (pair q g χ) := rfl

theorem L_val (p : Ultrafilter ℕ) (χ : X q) (a : ZMod q) (h : ∀ᶠ k in (p : Filter ℕ), χ k = a) :
    ev q χ (L q p) = ZMod.toAddCircle a := by
  have h1 : Tendsto (fun k => ev q χ (e q (t q k))) (p : Filter ℕ) (𝓝 (ev q χ (L q p))) :=
    (((continuous_apply χ).comp continuous_subtype_val).tendsto (L q p)).comp (tendsto_L q p)
  have h2 : Tendsto (fun k => ev q χ (e q (t q k))) (p : Filter ℕ) (𝓝 (ZMod.toAddCircle a)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h] with k hk
    show ZMod.toAddCircle a = (e q (t q k) : X q → UnitAddCircle) χ
    rw [e_t, hk]
  exact tendsto_nhds_unique h1 h2

theorem L_vanish (p : Ultrafilter ℕ) (hp : (p : Filter ℕ) ≤ atTop) (χ : X q) (N : ℕ) (h : ∀ k, N ≤ k → χ k = 0) :
    ev q χ (L q p) = 0 := by
  rw [← map_zero (ZMod.toAddCircle (N := q))]
  exact L_val q p χ 0 (hp (Filter.mem_of_superset (Ici_mem_atTop N) h))

theorem indep (C : Ultrafilter ℕ →₀ ℤ) (hC : ∀ p ∈ C.support, (p : Filter ℕ) ≤ atTop) (g : G q)
    (h : (C.sum fun p a => a • L q p) = e q g) : g = 0 ∧ ∀ p, (C p : ZMod q) = 0 := by
  classical
  set s := C.support with hs
  have sep : ∀ p r : Ultrafilter ℕ, ∃ A : Set ℕ, p ≠ r → A ∈ p ∧ Aᶜ ∈ r := by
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
  choose A hA using sep
  let P : Ultrafilter ℕ → Set ℕ := fun p => ⋂ r ∈ s.erase p, A p r ∩ (A r p)ᶜ
  have Pm : ∀ p, P p ∈ p := by
    intro p
    refine (biInter_finset_mem _).2 fun r hr => ?_
    have hne : r ≠ p := (Finset.mem_erase.1 hr).1
    exact inter_mem (hA p r hne.symm).1 (hA r p hne).2
  have Pd : ∀ p ∈ s, ∀ r ∈ s, p ≠ r → ∀ k, k ∈ P p → k ∉ P r := by
    intro p hp r hr hne k hkp hkr
    have h1 := mem_iInter₂.1 hkp r (Finset.mem_erase.2 ⟨hne.symm, hr⟩)
    have h2 := mem_iInter₂.1 hkr p (Finset.mem_erase.2 ⟨hne, hp⟩)
    exact h2.2 h1.1
  have key : ∀ (w : Ultrafilter ℕ → ZMod q) (a : ℕ → ZMod q),
      ∑ p ∈ s, C p • ZMod.toAddCircle (w p) = ZMod.toAddCircle (g.sum fun k b => b * a k) := by
    intro w a
    let χ : X q := fun k => if k ∈ g.support then a k else ∑ p ∈ s, if k ∈ P p then w p else 0
    have h1 := congrArg (ev q χ) h
    rw [ev_e, Finsupp.sum, map_sum] at h1
    have h2 : pair q g χ = g.sum fun k b => b * a k := by
      rw [pair_apply]
      refine Finset.sum_congr rfl fun k hk => ?_
      simp only [χ, if_pos hk]
    rw [← h2, ← h1]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [map_zsmul]
    refine congrArg (fun y => C p • y) (Eq.symm ?_)
    refine L_val q p χ (w p) ?_
    have hfin : ∀ᶠ k in (p : Filter ℕ), k ∉ g.support := by
      refine hC p hp ?_
      rw [← Nat.cofinite_eq_atTop]
      exact g.support.finite_toSet.compl_mem_cofinite
    filter_upwards [hfin, (Pm p : P p ∈ (p : Filter ℕ))] with k hk hkP
    simp only [χ, if_neg hk]
    refine (Finset.sum_eq_single p (fun r hr hne => if_neg fun hkr => ?_) (fun h => absurd hp h)).trans (if_pos hkP)
    exact Pd r hr p hp hne k hkr hkP
  have g0 : g = 0 := by
    refine Finsupp.ext fun j => ?_
    have h1 := key (fun _ => 0) (Pi.single j 1)
    simp only [map_zero, smul_zero, Finset.sum_const_zero] at h1
    have h2 := ZMod.toAddCircle_injective q (h1.symm.trans (map_zero _).symm)
    rw [Finsupp.sum, Finset.sum_eq_single j (fun i _ hi => by
      rw [Pi.single_eq_of_ne hi, mul_zero]) (fun hj => by rw [Finsupp.notMem_support_iff.1 hj, zero_mul]),
      Pi.single_eq_same, mul_one] at h2
    exact h2
  refine ⟨g0, fun p0 => ?_⟩
  by_cases hp0 : p0 ∈ s
  · have h1 := key (fun p => if p = p0 then 1 else 0) 0
    rw [g0, Finsupp.sum_zero_index, map_zero, Finset.sum_eq_single p0
      (fun r _ hne => by rw [if_neg hne, map_zero, smul_zero]) (fun h => absurd hp0 h), if_pos rfl,
      ← map_zsmul] at h1
    have h2 := ZMod.toAddCircle_injective q (h1.trans (map_zero _).symm)
    rwa [zsmul_eq_mul, mul_one] at h2
  · rw [Finsupp.notMem_support_iff.1 hp0, Int.cast_zero]

/-! ### The automorphism -/

theorem exists_sigma : ∃ σ : X q ≃ₗ[ZMod q] X q, ∀ g : G q, g ≠ 0 →
    ∀ N, ∃ i, N ≤ i ∧ pair q g (σ (Pi.single i 1)) ≠ 0 := by
  classical
  obtain ⟨en, hen⟩ := exists_surjective_nat (G q)
  let v : ℕ → G q := fun i => en (Nat.unpair i).1
  let top : ℕ → ℕ := fun i => (v i).support.sup id + 1
  let m : ℕ → ℕ := fun i => ∑ j ∈ Finset.range (i + 1), (top j + 1)
  have mstrict : StrictMono m := by
    refine strictMono_nat_of_lt_succ fun i => ?_
    simp only [m]
    rw [Finset.sum_range_succ _ (i + 1)]
    omega
  have mtop : ∀ i, top i < m i := by
    intro i
    have : top i + 1 ≤ m i :=
      Finset.single_le_sum (f := fun j => top j + 1) (fun _ _ => Nat.zero_le _) (Finset.self_mem_range_succ i)
    omega
  have vtop : ∀ i k, top i ≤ k → v i k = 0 := by
    intro i k hk
    refine Finsupp.notMem_support_iff.1 fun h => ?_
    have h1 : k ≤ (v i).support.sup id := Finset.le_sup (f := id) h
    simp only [top] at hk
    omega
  have mbig : ∀ i, i ≤ m i := fun i => mstrict.id_le i
  let χ : ℕ → X q := fun i => (v i : ℕ → ZMod q) + Pi.single (m i) 1
  have χat : ∀ i, χ i (m i) = 1 := by
    intro i
    show v i (m i) + (Pi.single (m i) (1 : ZMod q) : X q) (m i) = 1
    rw [vtop i _ (mtop i).le, zero_add, Pi.single_eq_same]
  have χabove : ∀ i k, m i < k → χ i k = 0 := by
    intro i k hk
    show v i k + (Pi.single (m i) (1 : ZMod q) : X q) k = 0
    rw [vtop i k (le_trans (mtop i).le hk.le), zero_add, Pi.single_eq_of_ne (Nat.ne_of_gt hk)]
  let δ : ℕ → X q := fun i => Pi.single i 1
  have liδ : LinearIndependent (ZMod q) δ := Pi.linearIndependent_single_one ℕ (ZMod q)
  have liχ : LinearIndependent (ZMod q) χ := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    by_contra hci
    set s' := s.filter (fun j => c j ≠ 0) with hs'
    have ne : s'.Nonempty := ⟨i, Finset.mem_filter.2 ⟨hi, hci⟩⟩
    set j := s'.max' ne with hj
    have jm := Finset.mem_filter.1 (s'.max'_mem ne)
    have h1 := congrFun hc (m j)
    rw [Finset.sum_apply, Pi.zero_apply, Finset.sum_eq_single j] at h1
    · rw [Pi.smul_apply, χat, smul_eq_mul, mul_one] at h1
      exact jm.2 h1
    · intro k hk hne
      by_cases hck : c k = 0
      · rw [hck, zero_smul, Pi.zero_apply]
      have : k ≤ j := s'.le_max' k (Finset.mem_filter.2 ⟨hk, hck⟩)
      have h2 : m k < m j := mstrict (lt_of_le_of_ne this hne)
      rw [Pi.smul_apply, χabove k _ h2, smul_zero]
    · intro h
      exact absurd jm.1 h
  set K : Submodule (ZMod q) (X q) := Submodule.span (ZMod q) (range δ) with hK
  set S : Submodule (ZMod q) (X q) := Submodule.span (ZMod q) (range χ) with hS
  have big : Cardinal.aleph0 < Module.rank (ZMod q) (X q) := by
    rw [rank_fun_infinite, Cardinal.mk_arrow, Cardinal.lift_id, Cardinal.lift_id, Cardinal.mk_nat]
    have h2 : (2 : Cardinal) ≤ Cardinal.mk (ZMod q) := by
      rw [Cardinal.mk_fintype, ZMod.card]
      exact_mod_cast (Fact.out : q.Prime).two_le
    exact lt_of_lt_of_le (Cardinal.cantor _) (Cardinal.power_le_power_right h2)
  have codim : ∀ T : Submodule (ZMod q) (X q), Module.rank (ZMod q) T ≤ Cardinal.aleph0 →
      Module.rank (ZMod q) (X q ⧸ T) = Module.rank (ZMod q) (X q) := by
    intro T hT
    have h1 := Submodule.rank_quotient_add_rank T
    refine le_antisymm (h1 ▸ self_le_add_right _ _) (not_lt.1 fun h2 => ?_)
    have h3 := Cardinal.add_lt_of_lt big.le h2 (lt_of_le_of_lt hT big)
    rw [h1] at h3
    exact lt_irrefl _ h3
  have small : ∀ f : ℕ → X q, Module.rank (ZMod q) (Submodule.span (ZMod q) (range f)) ≤ Cardinal.aleph0 :=
    fun f => le_trans (rank_span_le _) (Cardinal.le_aleph0_iff_set_countable.2 (countable_range f))
  obtain ⟨W, hW⟩ := Submodule.exists_isCompl K
  obtain ⟨W', hW'⟩ := Submodule.exists_isCompl S
  have rW : Module.rank (ZMod q) W = Module.rank (ZMod q) W' := by
    rw [← (Submodule.quotientEquivOfIsCompl K W hW).rank_eq, ← (Submodule.quotientEquivOfIsCompl S W' hW').rank_eq,
      codim K (small δ), codim S (small χ)]
  obtain ⟨φW⟩ := nonempty_linearEquiv_of_rank_eq rW
  let bδ : Module.Basis ℕ (ZMod q) K := Module.Basis.span liδ
  let bχ : Module.Basis ℕ (ZMod q) S := Module.Basis.span liχ
  let φK : K ≃ₗ[ZMod q] S := bδ.equiv bχ (Equiv.refl ℕ)
  let σ : X q ≃ₗ[ZMod q] X q :=
    ((Submodule.prodEquivOfIsCompl K W hW).symm.trans (φK.prodCongr φW)).trans
      (Submodule.prodEquivOfIsCompl S W' hW')
  have σδ : ∀ i, σ (δ i) = χ i := by
    intro i
    have h1 : (bδ i : X q) = δ i := congrArg Subtype.val (Module.Basis.span_apply liδ i)
    have h2 : (bχ i : X q) = χ i := congrArg Subtype.val (Module.Basis.span_apply liχ i)
    have h3 : (Submodule.prodEquivOfIsCompl K W hW).symm (δ i) = (bδ i, 0) := by
      rw [← h1]
      exact Submodule.prodEquivOfIsCompl_symm_apply_left K W hW (bδ i)
    have h4 : φK (bδ i) = bχ i := bδ.equiv_apply i bχ _
    show (Submodule.prodEquivOfIsCompl S W' hW')
      ((φK.prodCongr φW) ((Submodule.prodEquivOfIsCompl K W hW).symm (δ i))) = χ i
    rw [h3, LinearEquiv.prodCongr_apply, h4, map_zero, Submodule.coe_prodEquivOfIsCompl']
    simp only [ZeroMemClass.coe_zero, add_zero, h2]
  refine ⟨σ, fun g hg N => ?_⟩
  obtain ⟨k, hk⟩ : ∃ k, g k ≠ 0 := by
    by_contra hc
    push Not at hc
    exact hg (Finsupp.ext hc)
  obtain ⟨n0, hn0⟩ := hen (Finsupp.single k 1)
  set M0 := N + g.support.sup id + 1 with hM0
  set i := Nat.pair n0 M0 with hi
  have Mi : M0 ≤ i := Nat.right_le_pair _ _
  refine ⟨i, le_trans (by omega) Mi, ?_⟩
  have vi : v i = Finsupp.single k 1 := by
    simp only [v, hi, Nat.unpair_pair, hn0]
  rw [show (Pi.single i 1 : X q) = δ i from rfl, σδ]
  have h1 : pair q g (χ i) = g k := by
    have h2 : pair q g (Pi.single (m i) 1) = 0 := by
      rw [pair_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have h3 : j ≤ g.support.sup id := Finset.le_sup (f := id) hj
      have h4 := mbig i
      have h5 : j ≠ m i := by omega
      rw [Pi.single_eq_of_ne h5, mul_zero]
    show pair q g ((v i : ℕ → ZMod q) + Pi.single (m i) 1) = g k
    rw [map_add, h2, add_zero, vi, pair_apply, Finsupp.sum,
      Finset.sum_eq_single k (fun j _ hj => by rw [Finsupp.single_eq_of_ne hj, mul_zero])
        (fun h => absurd (Finsupp.mem_support_iff.2 hk) h), Finsupp.single_eq_same, mul_one]
  rw [h1]
  exact hk

/-! ### The subgroup -/

theorem t_injective : Function.Injective (t q) := Finsupp.single_left_injective one_ne_zero

theorem elementary (p : ℕ → Ultrafilter ℕ) (pinj : Function.Injective p) (pt : ∀ j, (p j : Filter ℕ) ≤ atTop)
    (x : ℕ → G q) :
    ∃ M : AddSubgroup (bG q), (M : Set (bG q)).Countable ∧ Dense (M : Set (bG q)) ∧
      (∀ g : G q, e q g ∈ M → g = 0) ∧
      ∀ I : Set ℕ, D (e q) M (t q '' I) = t q '' I ∪ {g | ∃ j, g = x j ∧ I ∈ p j} := by
  classical
  obtain ⟨σ, hσ⟩ := exists_sigma q
  let Φ : bG q →+ bG q :=
    { toFun := fun f => ⟨fun χ => (f : X q → UnitAddCircle) (σ χ), fun a b => by
        show (f : X q → UnitAddCircle) (σ (a + b)) = _
        rw [map_add]
        exact f.2 _ _⟩
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  have Φc : Continuous Φ := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_pi fun χ => (continuous_apply (σ χ)).comp continuous_subtype_val
  have Φs : Function.Surjective Φ := by
    intro ψ
    refine ⟨⟨fun χ => (ψ : X q → UnitAddCircle) (σ.symm χ), fun a b => by
      show (ψ : X q → UnitAddCircle) (σ.symm (a + b)) = _
      rw [map_add]
      exact ψ.2 _ _⟩, Subtype.ext (funext fun χ => ?_)⟩
    show (ψ : X q → UnitAddCircle) (σ.symm (σ χ)) = _
    rw [σ.symm_apply_apply]
  let h : G q →+ bG q := Φ.comp (e q)
  have hdense : DenseRange h := Φs.denseRange.comp (dense_e q) Φc
  let v : ℕ → bG q := fun j => L q (p j) - e q (x j)
  let φ : (ℕ →₀ ℤ) × G q →+ bG q :=
    (Finsupp.liftAddHom fun j => zmultiplesHom (bG q) (v j)).coprod h
  have φapp : ∀ (c : ℕ →₀ ℤ) (d : G q), φ (c, d) = (c.sum fun j y => y • v j) + h d := fun _ _ => rfl
  let M : AddSubgroup (bG q) := φ.range
  have Mv : ∀ j, v j ∈ M := by
    intro j
    refine ⟨(Finsupp.single j 1, 0), ?_⟩
    rw [φapp, Finsupp.sum_single_index (h := fun i (y : ℤ) => y • v i) (by exact zero_smul ℤ (v j)), one_smul,
      map_zero, add_zero]
  have Mh : ∀ d, h d ∈ M := by
    intro d
    refine ⟨(0, d), ?_⟩
    rw [φapp, Finsupp.sum_zero_index, zero_add]
  -- the order of `v j` divides `q`
  have vq : ∀ (j : ℕ) (y : ℤ), (y : ZMod q) = 0 → y • v j = 0 := by
    intro j y hy
    obtain ⟨a, rfl⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y q).1 hy
    have h1 : (q : ℤ) • v j = 0 := by
      refine Subtype.ext (funext fun χ => ?_)
      show (q : ℤ) • (v j : X q → UnitAddCircle) χ = 0
      rw [natCast_zsmul]
      have h2 : q • χ = 0 := by
        funext k
        simp
      have h3 : q • (v j : X q → UnitAddCircle) χ = (v j : X q → UnitAddCircle) (q • χ) :=
        (map_nsmul (AddMonoidHom.mk' (v j : X q → UnitAddCircle) (v j).2) q χ).symm
      rw [h3, h2]
      exact map_zero (AddMonoidHom.mk' (v j : X q → UnitAddCircle) (v j).2)
    rw [mul_comm, mul_smul, h1, smul_zero]
  -- values on finitely supported points of `X`
  have onK : ∀ (c : ℕ →₀ ℤ) (d : G q) (χ : X q) (N : ℕ), (∀ k, N ≤ k → χ k = 0) →
      ev q χ (φ (c, d)) = ZMod.toAddCircle (pair q d (σ χ) - c.sum fun j y => (y : ZMod q) * pair q (x j) χ) := by
    intro c d χ N hN
    have h1 : ev q χ (c.sum fun j y => y • v j)
        = -ZMod.toAddCircle (c.sum fun j y => (y : ZMod q) * pair q (x j) χ) := by
      rw [Finsupp.sum, Finsupp.sum, map_sum, map_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : ev q χ (v j) = -ZMod.toAddCircle (pair q (x j) χ) := by
        simp only [v]
        rw [map_sub, L_vanish q _ (pt j) χ N hN, ev_e, zero_sub]
      rw [map_zsmul, h2, smul_neg, ← map_zsmul, zsmul_eq_mul]
    rw [φapp, map_add, h1, map_sub]
    have h3 : ev q χ (h d) = ZMod.toAddCircle (pair q d (σ χ)) := rfl
    rw [h3]
    abel
  have Cfsum : ∀ c : ℕ →₀ ℤ, ((Finsupp.mapDomain p c).sum fun r y => y • L q r)
      = φ (c, 0) + e q (c.sum fun j y => y • x j) := by
    intro c
    have h1 : ((Finsupp.mapDomain p c).sum fun r y => y • L q r) = c.sum fun j y => y • L q (p j) :=
      Finsupp.sum_mapDomain_index (h := fun r (y : ℤ) => y • L q r) (fun r => zero_smul ℤ (L q r))
        (fun r a b => add_smul a b (L q r))
    have h2 : (c.sum fun j y => y • L q (p j)) = (c.sum fun j y => y • v j) + e q (c.sum fun j y => y • x j) := by
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [map_zsmul, ← smul_add]
      simp only [v, sub_add_cancel]
    rw [h1, h2, φapp, map_zero, add_zero]
  have Cfp : ∀ (c : ℕ →₀ ℤ) j, Finsupp.mapDomain p c (p j) = c j := fun c j =>
    Finsupp.mapDomain_apply_of_injective pinj c j
  have Cffree : ∀ c : ℕ →₀ ℤ, ∀ r ∈ (Finsupp.mapDomain p c).support, (r : Filter ℕ) ≤ atTop := by
    intro c r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
    exact pt j
  -- an element which agrees on the finitely supported points with an element of `G`
  have dzero : ∀ (c : ℕ →₀ ℤ) (d y : G q),
      (∀ (χ : X q) (N : ℕ), (∀ k, N ≤ k → χ k = 0) → ev q χ (φ (c, d)) = ev q χ (e q y)) →
      d = 0 ∧ y + (c.sum fun j z => z • x j) = 0 := by
    intro c d y hy
    set w : G q := y + c.sum fun j z => z • x j with hw
    have key : ∀ (χ : X q) (N : ℕ), (∀ k, N ≤ k → χ k = 0) → pair q d (σ χ) = pair q w χ := by
      intro χ N hN
      have h1 := hy χ N hN
      rw [onK c d χ N hN, ev_e] at h1
      have h2 := ZMod.toAddCircle_injective q h1
      have h3 : (c.sum fun j z => (z : ZMod q) * pair q (x j) χ) = pair q (c.sum fun j z => z • x j) χ := by
        rw [Finsupp.sum, Finsupp.sum, map_sum, AddMonoidHom.finsetSum_apply]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_zsmul, ← zsmul_eq_mul]
        rfl
      rw [hw, map_add, AddMonoidHom.add_apply, ← h3, ← h2, sub_add_cancel]
    have δK : ∀ i : ℕ, ∀ k, i + 1 ≤ k → (Pi.single i 1 : X q) k = 0 := fun i k hk =>
      Pi.single_eq_of_ne (by omega) _
    have d0 : d = 0 := by
      by_contra hd
      obtain ⟨i, hi, hne⟩ := hσ d hd (w.support.sup id + 1)
      refine hne ?_
      rw [key _ _ (δK i), pair_apply, Finsupp.sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      have h1 : j ≤ w.support.sup id := Finset.le_sup (f := id) hj
      have h2 : j ≠ i := by omega
      rw [Pi.single_eq_of_ne h2, mul_zero]
    refine ⟨d0, Finsupp.ext fun i => ?_⟩
    have h1 := key _ _ (δK i)
    rw [d0, map_zero, AddMonoidHom.zero_apply, pair_apply, Finsupp.sum,
      Finset.sum_eq_single i (fun j _ hj => by rw [Pi.single_eq_of_ne hj, mul_zero])
        (fun hi => by rw [Finsupp.notMem_support_iff.1 hi, zero_mul]), Pi.single_eq_same, mul_one] at h1
    exact h1.symm
  have trace : ∀ (c : ℕ →₀ ℤ) (d g : G q), φ (c, d) = e q g → φ (c, d) = 0 := by
    intro c d g hg
    obtain ⟨d0, hw⟩ := dzero c d g (fun χ _ _ => by rw [hg])
    subst d0
    have h2 : ((Finsupp.mapDomain p c).sum fun r y => y • L q r) = e q (g + c.sum fun j z => z • x j) := by
      rw [Cfsum, hg, map_add]
    have h3 := (indep q _ (Cffree c) _ h2).2
    rw [φapp, map_zero, add_zero, Finsupp.sum]
    refine Finset.sum_eq_zero fun j _ => vq j _ ?_
    rw [← Cfp c j]
    exact h3 (p j)
  have hG : ∀ g : G q, e q g ∈ M → g = 0 := by
    intro g hg
    obtain ⟨⟨c, d⟩, hx⟩ := hg
    have h1 := trace c d g hx
    rw [hx] at h1
    exact e_injective q (by rw [h1, map_zero])
  have Md : Dense (M : Set (bG q)) := by
    refine Dense.mono ?_ hdense
    rintro _ ⟨d, rfl⟩
    exact Mh d
  have Mc : (M : Set (bG q)).Countable := countable_range _
  refine ⟨M, Mc, Md, hG, fun I => Subset.antisymm ?_ ?_⟩
  · rintro g ⟨m, hm, hcl⟩
    let F : ℕ → bG q := fun k => e q (t q k)
    have hF : e q '' (t q '' I) = F '' I := image_image _ _ _
    rw [hF] at hcl
    have hne : (comap F (𝓝 (e q g - m)) ⊓ 𝓟 I).NeBot := by
      refine inf_principal_neBot_iff.2 fun V hV => ?_
      obtain ⟨W, hW, hWV⟩ := mem_comap.1 hV
      obtain ⟨_, hzW, k, hk, rfl⟩ := mem_closure_iff_nhds.1 hcl W hW
      exact ⟨k, hWV hzW, hk⟩
    haveI := hne
    set s : Ultrafilter ℕ := Ultrafilter.of (comap F (𝓝 (e q g - m)) ⊓ 𝓟 I) with hs
    have ht : Tendsto F (s : Filter ℕ) (𝓝 (e q g - m)) :=
      tendsto_comap.mono_left (le_trans (Ultrafilter.of_le _) inf_le_left)
    have sI : I ∈ s := Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
    rcases Ultrafilter.le_cofinite_or_eq_pure s with hc | ⟨k, hk⟩
    · right
      have st : (s : Filter ℕ) ≤ atTop := by rwa [Nat.cofinite_eq_atTop] at hc
      have ys : e q g - m = L q s := tendsto_nhds_unique ht (tendsto_L q s)
      obtain ⟨⟨c, d⟩, hx⟩ := hm
      have hx' : φ (c, d) = e q g - L q s := by
        rw [hx, ← ys]
        abel
      obtain ⟨d0, hw⟩ := dzero c d g (fun χ N hN => by
        rw [hx', map_sub, L_vanish q _ st χ N hN, sub_zero])
      subst d0
      let C : Ultrafilter ℕ →₀ ℤ := Finsupp.mapDomain p c + Finsupp.single s 1
      have h3 : (C.sum fun r y => y • L q r) = e q (g + c.sum fun j z => z • x j) := by
        simp only [C]
        rw [Finsupp.sum_add_index' (h := fun r (y : ℤ) => y • L q r) (fun r => zero_smul ℤ (L q r))
            (fun r a b => add_smul a b (L q r)), Cfsum, hx',
          Finsupp.sum_single_index (h := fun r (y : ℤ) => y • L q r) (by exact zero_smul ℤ (L q s)), one_smul,
          map_add]
        abel
      have Cfree : ∀ r ∈ C.support, (r : Filter ℕ) ≤ atTop := by
        intro r hr
        rcases Finset.mem_union.1 (Finsupp.support_add hr) with h4 | h4
        · exact Cffree c r h4
        · have := Finset.mem_singleton.1 (Finsupp.support_single_subset h4)
          rw [this]
          exact st
      have C0 := (indep q C Cfree _ h3).2
      obtain ⟨j0, hj0⟩ : ∃ j0, p j0 = s := by
        by_contra hcon
        have h4 := C0 s
        have h5 : Finsupp.mapDomain p c s = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨j, hj⟩ => hcon ⟨j, hj⟩)
        simp only [C, Finsupp.add_apply, h5, Finsupp.single_eq_same, zero_add, Int.cast_one] at h4
        exact one_ne_zero h4
      have cj0 : (c j0 : ZMod q) = -1 := by
        have h4 := C0 (p j0)
        simp only [C, Finsupp.add_apply, Cfp] at h4
        rw [hj0, Finsupp.single_eq_same, Int.cast_add, Int.cast_one] at h4
        exact eq_neg_of_add_eq_zero_left h4
      have cother : ∀ j, j ≠ j0 → (c j : ZMod q) = 0 := by
        intro j hj
        have h4 := C0 (p j)
        have h5 : p j ≠ s := fun h6 => hj (pinj (h6.trans hj0.symm))
        simp only [C, Finsupp.add_apply, Cfp] at h4
        rwa [Finsupp.single_eq_of_ne h5, add_zero] at h4
      refine ⟨j0, ?_, by rw [hj0]; exact sI⟩
      -- `g = x j0`
      have xq : ∀ (j : ℕ) (z : ℤ), z • x j = (z : ZMod q) • x j := fun j z =>
        (Int.cast_smul_eq_zsmul (ZMod q) z (x j)).symm
      have h6 : (c.sum fun j z => z • x j) = -x j0 := by
        rw [Finsupp.sum, Finset.sum_eq_single j0 (fun j _ hj => by rw [xq, cother j hj, zero_smul])
          (fun hj => by rw [Finsupp.notMem_support_iff.1 hj, zero_smul]), xq, cj0, neg_smul, one_smul]
      rw [h6, ← sub_eq_add_neg, sub_eq_zero] at hw
      exact hw
    · left
      have yk : e q g - m = F k := by
        refine tendsto_nhds_unique ht ?_
        rw [hk, Ultrafilter.coe_pure]
        exact tendsto_pure_nhds F k
      have kI : k ∈ I := by
        rw [hk] at sI
        exact sI
      have h1 : e q (g - t q k) ∈ M := by
        have : e q (g - t q k) = m := by
          rw [map_sub, show e q (t q k) = F k from rfl, ← yk]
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
      have h1 : e q (x j) - -v j = L q (p j) := by
        simp only [v]
        abel
      rw [h1]
      refine mem_closure_of_tendsto (tendsto_L q (p j)) (Filter.mem_of_superset hj fun k hk => ?_)
      exact ⟨_, ⟨k, hk, rfl⟩, rfl⟩

/-! ### Long chains and the three filters -/

open PG.RankOneFive (it it_eq T tree)

theorem elementary_long_chains : ∃ M : AddSubgroup (bG q), (M : Set (bG q)).Countable ∧ Dense (M : Set (bG q)) ∧
    (∀ g : G q, e q g ∈ M → g = 0) ∧
    (∀ α : Ordinal.{0}, (Iio α).Countable → ∃ A : Set (G q), it (D (e q) M) A α ≠ it (D (e q) M) A (α + 1)) ∧
    (∃ B ∈ sSup (Cm (e q) M), ∀ O ⊆ B, (0 : G q) ∈ O → ¬ IsOpenMod (Cm (e q) M) O) ∧
    (∃ O : Set (G q), IsOpenMod (Cm (e q) M) O ∧ (0 : G q) ∈ O ∧
      O ∉ @nhds (G q) (quo (e q) M.topologicalClosure) 0) := by
  classical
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
  obtain ⟨M, hc, hd, hG, hD⟩ := elementary q p pinj pt fun j => t q j
  let φ : List ℕ → G q := fun s => t q (k s)
  have φinj : Function.Injective φ := fun a b h => k.injective (t_injective q h)
  have step : ∀ E : Set (List ℕ), D (e q) M (φ '' E) = φ '' (T u E) := by
    intro E
    have h1 : φ '' E = t q '' (k '' E) := (image_image (t q) k E).symm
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
  have iter : ∀ (E : Set (List ℕ)) (α : Ordinal.{0}), it (D (e q) M) (φ '' E) α = φ '' (it (T u) E α) := by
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
  · -- a point of the second adherence outside the first one
    let A : Set (List ℕ) := {l | l.length = 2}
    have h1 : ([] : List ℕ) ∈ T u (T u A) := by
      refine Or.inr (Filter.univ_mem' fun i => Or.inr (Filter.univ_mem' fun j => ?_))
      rfl
    have h0 : ([] : List ℕ) ∉ T u A := by
      rintro (h | h)
      · exact absurd h (by simp [A])
      · obtain ⟨i, hi⟩ := Ultrafilter.nonempty_of_mem h
        exact absurd hi (by simp [A])
    refine second_strict (e q) M (A := φ '' A) (g := φ []) ?_ ?_
    · rw [step, step]
      exact mem_image_of_mem _ h1
    · rw [step]
      intro h
      exact h0 (φinj.mem_set_image.1 h)
  · have hne : t q 0 ≠ 0 := fun h => one_ne_zero (Finsupp.single_eq_zero.1 h)
    have hcl : e q (t q 0) ∈ M.topologicalClosure := by
      rw [← SetLike.mem_coe, AddSubgroup.topologicalClosure_coe]
      exact hd _
    exact PG.NonMetricFive.first_strict_kernel (e q) M hG _ hne hcl

end ElementaryFive
end PG
