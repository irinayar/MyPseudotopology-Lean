import Mathlib
import LeanCheck.PGSixSemigroup
import LeanCheck.PGFiveOneBohr

/-!
# PGsix: the countability of `M` is needed (Lean check)

`bZ` is the Bohr compactification of `ℤ`, the group of the homomorphisms of the discrete circle to the circle, and
`e : ℤ →+ bZ` the embedding.

* `exists_group` : there is a subgroup `M` of `bZ` with `e n ∈ M` only for `n = 0` which meets the closure of
  `e '' W` for every infinite `W`;
* `consequences` : for every such `M`, the members of the vicinity filter are the sets that contain `0` and have a
  finite complement; an ultrafilter is finer than it exactly when it is `pure 0` or free; every member contains an
  open set containing `0`; every group topology all of whose neighbourhoods of `0` have this property is
  indiscrete; and some ultrafilter finer than the vicinity filter does not converge to `0`.

* `continuum_le_inter` : every subgroup meeting `e ℤ` only in `0` and meeting the closure of `e '' W` for every
  infinite `W` has at least continuum many elements in each such closure, and so `continuum_le_card` at least
  continuum many elements (`separate` : for a sequence growing at least by the factor `10`, disjoint sets of terms
  have disjoint closures).

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise Cardinal
open PG PG.BelowFive PG.SemiSix PG.OneBohrFive

namespace PG
namespace UncountSix

theorem torsionFree (k : ℤ) (hk : k ≠ 0) (x : bZ) (h : k • x = 0) : x = 0 := by
  refine Subtype.ext (funext fun t => ?_)
  obtain ⟨s, hs⟩ : ∃ s : UnitAddCircle, k • s = t := by
    obtain ⟨u, rfl⟩ := QuotientAddGroup.mk_surjective t
    refine ⟨(((u / k : ℝ)) : UnitAddCircle), ?_⟩
    rw [← AddCircle.coe_zsmul]
    congr 1
    rw [zsmul_eq_mul]
    have : (k : ℝ) ≠ 0 := Int.cast_ne_zero.2 hk
    field_simp
  have hadd : ∀ a b, (x : UnitAddCircle → UnitAddCircle) (a + b) =
      (x : UnitAddCircle → UnitAddCircle) a + (x : UnitAddCircle → UnitAddCircle) b := x.2
  let ψ : UnitAddCircle →+ UnitAddCircle := AddMonoidHom.mk' (x : UnitAddCircle → UnitAddCircle) hadd
  have h1 : k • (x : UnitAddCircle → UnitAddCircle) s = 0 :=
    congrFun (congrArg (fun z : bZ => (z : UnitAddCircle → UnitAddCircle)) h) s
  show (x : UnitAddCircle → UnitAddCircle) t = 0
  rw [← hs]
  show ψ (k • s) = 0
  rw [map_zsmul]
  exact h1

/-- Some point of the circle has a dense orbit under an infinite set of integers. -/
theorem exists_dense_multiples (W : Set ℤ) (hW : W.Infinite) :
    ∃ t : UnitAddCircle, Dense ((fun w : ℤ => w • t) '' W) := by
  classical
  set B := TopologicalSpace.countableBasis UnitAddCircle with hB
  have basis := TopologicalSpace.isBasis_countableBasis UnitAddCircle
  set O : Set UnitAddCircle → Set UnitAddCircle := fun J => ⋃ w ∈ W, (fun t => w • t) ⁻¹' J with hO
  have Oopen : ∀ J ∈ B, IsOpen (O J) := fun J hJ =>
    isOpen_biUnion fun w _ => (basis.isOpen hJ).preimage (continuous_zsmul w)
  have Odense : ∀ J ∈ B, Dense (O J) := by
    intro J hJ
    have Jne : J.Nonempty := nonempty_iff_ne_empty.2 fun h =>
      TopologicalSpace.empty_notMem_countableBasis UnitAddCircle (h ▸ hJ)
    obtain ⟨j, hj⟩ := Jne
    obtain ⟨τ, rfl⟩ := QuotientAddGroup.mk_surjective j
    refine dense_iff_inter_open.2 fun U hU ⟨u, hu⟩ => ?_
    obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective u
    have h1 : (fun x : ℝ => (x : UnitAddCircle)) ⁻¹' U ∈ 𝓝 a :=
      (AddCircle.continuous_mk' (1 : ℝ)).continuousAt.preimage_mem_nhds (hU.mem_nhds hu)
    obtain ⟨δ, δ0, hδ⟩ := Metric.mem_nhds_iff.1 h1
    obtain ⟨N, hN⟩ := exists_nat_gt (1 / δ)
    obtain ⟨w, hwW, hwN⟩ : ∃ w ∈ W, N < w.natAbs := by
      by_contra h
      push Not at h
      refine hW ((finite_Icc (-(N : ℤ)) N).subset fun w hw => ?_)
      have := h w hw
      constructor <;> omega
    have w0 : w ≠ 0 := by
      intro h
      rw [h] at hwN
      simp at hwN
    have wr : (w : ℝ) ≠ 0 := Int.cast_ne_zero.2 w0
    have habs : 1 < δ * |(w : ℝ)| := by
      have h2 : (N : ℝ) < |(w : ℝ)| := by
        have : (N : ℝ) < (w.natAbs : ℝ) := by exact_mod_cast hwN
        rwa [Nat.cast_natAbs, Int.cast_abs] at this
      have h3 : 1 / δ < |(w : ℝ)| := lt_trans hN h2
      rw [div_lt_iff₀ δ0] at h3
      rwa [mul_comm]
    -- an integer shift of `τ / w` within `1 / |w|` of `a`
    set n : ℤ := round ((a - τ / w) * |(w : ℝ)|) with hn
    set s : ℝ := τ / w + n / |(w : ℝ)| with hs
    have wpos : 0 < |(w : ℝ)| := abs_pos.2 wr
    have close : |s - a| < δ := by
      have h2 := abs_sub_round ((a - τ / w) * |(w : ℝ)|)
      rw [← hn] at h2
      have h3 : s - a = -(((a - τ / w) * |(w : ℝ)| - n) / |(w : ℝ)|) := by
        rw [hs]
        field_simp
        ring
      rw [h3, abs_neg, abs_div, abs_abs, div_lt_iff₀ wpos]
      exact lt_of_le_of_lt h2 (lt_trans (by norm_num) habs)
    refine ⟨(s : UnitAddCircle), hδ (by rwa [Metric.mem_ball, Real.dist_eq]), ?_⟩
    refine mem_iUnion₂.2 ⟨w, hwW, ?_⟩
    show w • (s : UnitAddCircle) ∈ J
    have h4 : w • (s : UnitAddCircle) = (τ : UnitAddCircle) := by
      obtain ⟨m, hm⟩ : ∃ m : ℤ, (w : ℝ) * (n / |(w : ℝ)|) = m := by
        rcases le_total 0 w with h | h
        · refine ⟨n, ?_⟩
          rw [abs_of_nonneg (by exact_mod_cast h : (0 : ℝ) ≤ w)]
          field_simp
        · refine ⟨-n, ?_⟩
          rw [abs_of_nonpos (by exact_mod_cast h : (w : ℝ) ≤ 0)]
          push_cast
          field_simp
      rw [← AddCircle.coe_zsmul, zsmul_eq_mul, hs, mul_add, mul_div_cancel₀ _ wr, hm, AddCircle.coe_add]
      have : ((m : ℝ) : UnitAddCircle) = 0 :=
        (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨m, by simp⟩
      rw [this, add_zero]
    rw [h4]
    exact hj
  have hdense : Dense (⋂ J ∈ B, O J) :=
    dense_biInter_of_isOpen Oopen (TopologicalSpace.countable_countableBasis UnitAddCircle) Odense
  obtain ⟨t, ht⟩ := hdense.nonempty
  refine ⟨t, basis.dense_iff.2 fun J hJ _ => ?_⟩
  have h1 := mem_iInter₂.1 ht J hJ
  obtain ⟨w, hwW, hwJ⟩ := mem_iUnion₂.1 h1
  exact ⟨w • t, hwJ, w, hwW, rfl⟩

theorem continuum_le_closure (W : Set ℤ) (hW : W.Infinite) : 𝔠 ≤ #(closure (e '' W)) := by
  obtain ⟨t, ht⟩ := exists_dense_multiples W hW
  set ev : bZ → UnitAddCircle := fun x => (x : UnitAddCircle → UnitAddCircle) t with hev
  have evc : Continuous ev := (continuous_apply t).comp continuous_subtype_val
  have surj : SurjOn ev (closure (e '' W)) univ := by
    have h1 : IsClosed (ev '' closure (e '' W)) := (isClosed_closure.isCompact.image evc).isClosed
    have h2 : (fun w : ℤ => w • t) '' W ⊆ ev '' closure (e '' W) := by
      rintro _ ⟨w, hw, rfl⟩
      exact ⟨e w, subset_closure (mem_image_of_mem e hw), rfl⟩
    intro y _
    exact h1.closure_subset_iff.2 h2 (ht y)
  have h3 : #UnitAddCircle ≤ #(closure (e '' W)) := by
    refine mk_le_of_surjective (f := fun x : closure (e '' W) => ev x.1) fun y => ?_
    obtain ⟨x, hx, hxy⟩ := surj (mem_univ y)
    exact ⟨⟨x, hx⟩, hxy⟩
  have h4 : #UnitAddCircle = 𝔠 := by
    haveI : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩
    rw [mk_congr (AddCircle.equivIco (1 : ℝ) 0)]
    exact mk_Ico_real (by norm_num)
  rwa [h4] at h3

theorem exists_group :
    ∃ M : AddSubgroup bZ, (∀ n : ℤ, e n ∈ M → n = 0) ∧
      ∀ W : Set ℤ, W.Infinite → ∃ m ∈ M, m ∈ closure (e '' W) := by
  classical
  let I := {W : Set ℤ // W.Infinite}
  have Ic : #I ≤ 𝔠 := by
    refine le_trans (mk_subtype_le _) (le_of_eq ?_)
    rw [mk_set, mk_int, two_power_aleph0]
  obtain ⟨r, wo, hr⟩ := exists_ord_eq I
  haveI := wo
  -- the points that may not be taken
  let Bad : Set bZ → Set bZ := fun S =>
    {x | ∃ k : ℤ, k ≠ 0 ∧ ∃ z : ℤ, ∃ y ∈ AddSubgroup.closure S, k • x = e z + y}
  have small : ∀ S : Set bZ, #S < 𝔠 → #(Bad S) < 𝔠 := by
    intro S hS
    have hA : #(AddSubgroup.closure S) < 𝔠 := by
      have h0 : (AddSubgroup.closure S : Set bZ) =
          range (Finsupp.linearCombination ℤ (fun s : S => (s : bZ))) := by
        rw [← LinearMap.coe_range, Finsupp.range_linearCombination, Subtype.range_coe,
          ← Submodule.span_int_eq_addSubgroupClosure]
        rfl
      have h1 : #(AddSubgroup.closure S) ≤ #(S →₀ ℤ) := by
        change #((AddSubgroup.closure S : Set bZ)) ≤ _
        rw [h0]
        exact mk_range_le
      refine lt_of_le_of_lt h1 ?_
      rcases finite_or_infinite S with h | h
      · exact lt_of_le_of_lt (mk_le_aleph0 (α := S →₀ ℤ)) aleph0_lt_continuum
      · rw [mk_finsupp_of_infinite, mk_int, max_eq_left (aleph0_le_mk S)]
        exact hS
    have hsub : Bad S ⊆ ⋃ p : ℤ × ℤ × AddSubgroup.closure S,
        {x : bZ | p.1 ≠ 0 ∧ p.1 • x = e p.2.1 + (p.2.2 : bZ)} := by
      rintro x ⟨k, hk, z, y, hy, h⟩
      exact mem_iUnion.2 ⟨(k, z, ⟨y, hy⟩), hk, h⟩
    have one : ∀ p : ℤ × ℤ × AddSubgroup.closure S,
        {x : bZ | p.1 ≠ 0 ∧ p.1 • x = e p.2.1 + (p.2.2 : bZ)}.Subsingleton := by
      intro p x hx y hy
      have h1 : p.1 • (x - y) = 0 := by rw [smul_sub, hx.2, hy.2, sub_self]
      exact sub_eq_zero.1 (torsionFree p.1 hx.1 _ h1)
    have h2 : #(Bad S) ≤ #(ℤ × ℤ × AddSubgroup.closure S) := by
      have h3 : ∀ x : Bad S, ∃ p : ℤ × ℤ × AddSubgroup.closure S,
          (x : bZ) ∈ {x : bZ | p.1 ≠ 0 ∧ p.1 • x = e p.2.1 + (p.2.2 : bZ)} := fun x => mem_iUnion.1 (hsub x.2)
      choose f hf using h3
      refine mk_le_of_injective (f := f) fun x y hxy => Subtype.ext ?_
      exact one (f x) (hf x) (hxy ▸ hf y)
    refine lt_of_le_of_lt h2 ?_
    have h4 : ℵ₀ * (ℵ₀ * #(AddSubgroup.closure S)) < 𝔠 :=
      mul_lt_of_lt aleph0_le_continuum aleph0_lt_continuum
        (mul_lt_of_lt aleph0_le_continuum aleph0_lt_continuum hA)
    simpa [mk_prod, mk_int] using h4
  -- transfinite choice
  have pick : ∀ (α : I) (S : Set bZ), #S < 𝔠 → ∃ x, x ∈ closure (e '' α.1) ∧ x ∉ Bad S := by
    intro α S hS
    by_contra h
    push Not at h
    have h1 : #(closure (e '' α.1)) ≤ #(Bad S) := mk_le_mk_of_subset fun x hx => h x hx
    exact absurd (lt_of_le_of_lt (le_trans (continuum_le_closure α.1 α.2) h1) (small S hS)) (lt_irrefl _)
  have pred : ∀ α : I, #{β // r β α} < 𝔠 := by
    intro α
    have h1 := card_typein_lt (r := r) α hr
    rw [Ordinal.card_typein] at h1
    exact lt_of_lt_of_le h1 Ic
  have rng : ∀ (α : I) (g : ∀ β, r β α → bZ), #(range fun β : {β // r β α} => g β.1 β.2) < 𝔠 := fun α g =>
    lt_of_le_of_lt mk_range_le (pred α)
  let x : I → bZ := wo.wf.fix fun α g =>
    Classical.choose (pick α (range fun β : {β // r β α} => g β.1 β.2) (rng α g))
  have hx : ∀ α, x α ∈ closure (e '' α.1) ∧ x α ∉ Bad (range fun β : {β // r β α} => x β.1) := by
    intro α
    have h1 : x α = Classical.choose (pick α (range fun β : {β // r β α} => x β.1)
        (rng α fun β _ => x β)) :=
      wo.wf.fix_eq _ α
    rw [h1]
    exact Classical.choose_spec (pick α (range fun β : {β // r β α} => x β.1) (rng α fun β _ => x β))
  -- the groups generated by the points up to a stage meet `ℤ` only in `0`
  have good : ∀ α, ∀ n : ℤ, e n ∈ AddSubgroup.closure (x '' {β | r β α ∨ β = α}) → n = 0 := by
    intro α
    induction α using wo.wf.induction with
    | _ α ih =>
      intro n hn
      set S := range fun β : {β // r β α} => x β.1 with hS
      have prev : ∀ n : ℤ, e n ∈ AddSubgroup.closure S → n = 0 := by
        intro n hn
        -- a finite set of earlier points suffices, and it lies below its largest index
        have fin : ∀ y ∈ AddSubgroup.closure S, y = 0 ∨ ∃ β, r β α ∧
            y ∈ AddSubgroup.closure (x '' {γ | r γ β ∨ γ = β}) := by
          intro y hy
          induction hy using AddSubgroup.closure_induction with
          | mem z hz =>
            obtain ⟨β, rfl⟩ := hz
            exact Or.inr ⟨β.1, β.2, AddSubgroup.subset_closure ⟨β.1, Or.inr rfl, rfl⟩⟩
          | zero => exact Or.inl rfl
          | add a b _ _ iha ihb =>
            rcases iha with rfl | ⟨β, hβ, ha⟩
            · rw [zero_add]
              exact ihb
            rcases ihb with rfl | ⟨γ, hγ, hb⟩
            · rw [add_zero]
              exact Or.inr ⟨β, hβ, ha⟩
            have mono : ∀ {β γ : I}, r β γ →
                AddSubgroup.closure (x '' {δ | r δ β ∨ δ = β}) ≤
                  AddSubgroup.closure (x '' {δ | r δ γ ∨ δ = γ}) := by
              intro β γ h
              refine AddSubgroup.closure_mono (image_mono fun δ hδ => Or.inl ?_)
              rcases hδ with hδ | rfl
              · exact _root_.trans hδ h
              · exact h
            rcases trichotomous_of r β γ with h | h | h
            · exact Or.inr ⟨γ, hγ, add_mem (mono h ha) hb⟩
            · subst h
              exact Or.inr ⟨β, hβ, add_mem ha hb⟩
            · exact Or.inr ⟨β, hβ, add_mem ha (mono h hb)⟩
          | neg a _ iha =>
            rcases iha with rfl | ⟨β, hβ, ha⟩
            · exact Or.inl neg_zero
            · exact Or.inr ⟨β, hβ, neg_mem ha⟩
        rcases fin _ hn with h0 | ⟨β, hβ, h⟩
        · have h1 : e n = 0 := h0
          have h2 := congrFun (congrArg (fun z : bZ => (z : UnitAddCircle → UnitAddCircle)) h1)
            (((((n.natAbs : ℝ) + 1)⁻¹ : ℝ)) : UnitAddCircle)
          exact PG.OneBohrFive.small n h2
        · exact ih β hβ n h
      have split : x '' {β | r β α ∨ β = α} = insert (x α) S := by
        ext y
        constructor
        · rintro ⟨β, hβ | rfl, rfl⟩
          · exact Or.inr ⟨⟨β, hβ⟩, rfl⟩
          · exact Or.inl rfl
        · rintro (rfl | ⟨β, rfl⟩)
          · exact ⟨α, Or.inr rfl, rfl⟩
          · exact ⟨β.1, Or.inl β.2, rfl⟩
      rw [split, Set.insert_eq, AddSubgroup.closure_union] at hn
      obtain ⟨a, ha, y, hy, hay⟩ := AddSubgroup.mem_sup.1 hn
      obtain ⟨k, rfl⟩ := AddSubgroup.mem_closure_singleton.1 ha
      by_cases hk : k = 0
      · subst hk
        rw [zero_smul, zero_add] at hay
        exact prev n (hay ▸ hy)
      · refine absurd ?_ (hx α).2
        refine ⟨k, hk, n, -y, neg_mem hy, ?_⟩
        rw [← hay]
        abel
  refine ⟨AddSubgroup.closure (range x), fun n hn => ?_, fun W hW => ?_⟩
  · have fin : ∀ y ∈ AddSubgroup.closure (range x), y = 0 ∨ ∃ β,
        y ∈ AddSubgroup.closure (x '' {γ | r γ β ∨ γ = β}) := by
      intro y hy
      induction hy using AddSubgroup.closure_induction with
      | mem z hz =>
        obtain ⟨β, rfl⟩ := hz
        exact Or.inr ⟨β, AddSubgroup.subset_closure ⟨β, Or.inr rfl, rfl⟩⟩
      | zero => exact Or.inl rfl
      | add a b _ _ iha ihb =>
        rcases iha with rfl | ⟨β, ha⟩
        · rw [zero_add]
          exact ihb
        rcases ihb with rfl | ⟨γ, hb⟩
        · rw [add_zero]
          exact Or.inr ⟨β, ha⟩
        have mono : ∀ {β γ : I}, r β γ →
            AddSubgroup.closure (x '' {δ | r δ β ∨ δ = β}) ≤
              AddSubgroup.closure (x '' {δ | r δ γ ∨ δ = γ}) := by
          intro β γ h
          refine AddSubgroup.closure_mono (image_mono fun δ hδ => Or.inl ?_)
          rcases hδ with hδ | rfl
          · exact _root_.trans hδ h
          · exact h
        rcases trichotomous_of r β γ with h | h | h
        · exact Or.inr ⟨γ, add_mem (mono h ha) hb⟩
        · subst h
          exact Or.inr ⟨β, add_mem ha hb⟩
        · exact Or.inr ⟨β, add_mem ha (mono h hb)⟩
      | neg a _ iha =>
        rcases iha with rfl | ⟨β, ha⟩
        · exact Or.inl neg_zero
        · exact Or.inr ⟨β, neg_mem ha⟩
    rcases fin _ hn with h0 | ⟨β, h⟩
    · have h2 := congrFun (congrArg (fun z : bZ => (z : UnitAddCircle → UnitAddCircle)) h0)
        (((((n.natAbs : ℝ) + 1)⁻¹ : ℝ)) : UnitAddCircle)
      exact PG.OneBohrFive.small n h2
    · exact good β n h
  · exact ⟨x ⟨W, hW⟩, AddSubgroup.subset_closure (mem_range_self _), (hx ⟨W, hW⟩).1⟩

theorem consequences (M : AddSubgroup bZ) (h0 : ∀ n : ℤ, e n ∈ M → n = 0)
    (hM : ∀ W : Set ℤ, W.Infinite → ∃ m ∈ M, m ∈ closure (e '' W)) :
    (∀ A : Set ℤ, A ∈ vicU (null e M) ↔ (0 : ℤ) ∈ A ∧ Aᶜ.Finite) ∧
    (∀ q : Ultrafilter ℤ, (q : Filter ℤ) ≤ vicU (null e M) ↔ q = pure 0 ∨ (q : Filter ℤ) ≤ cofinite) ∧
    (∀ A ∈ vicU (null e M), IsNbhd (vicU (null e M)) A) ∧
    (∀ t : TopologicalSpace ℤ, @IsTopologicalAddGroup ℤ t _ →
      (∀ U ∈ @nhds ℤ t 0, IsNbhd (vicU (null e M)) U) → ∀ U ∈ @nhds ℤ t 0, U = Set.univ) ∧
    (∃ q : Ultrafilter ℤ, (q : Filter ℤ) ≤ vicU (null e M) ∧ q ∉ null e M) := by
  have e_inj : Function.Injective e := by
    intro a b hab
    have h1 : e (a - b) ∈ M := by
      rw [map_sub, hab, sub_self]
      exact M.zero_mem
    exact sub_eq_zero.1 (h0 _ h1)
  have hv : ∀ A : Set ℤ, A ∈ vicU (null e M) ↔ (0 : ℤ) ∈ A ∧ Aᶜ.Finite := by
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
  refine ⟨hv, fun q => ?_, hnb, fun t ht hU U hU0 => ?_, ?_⟩
  · constructor
    · intro hq
      rcases Ultrafilter.le_cofinite_or_eq_pure q with h | ⟨a, ha⟩
      · exact Or.inr h
      refine Or.inl ?_
      by_cases ha0 : a = 0
      · rw [ha, ha0]
      have h1 : ({a}ᶜ : Set ℤ) ∈ vicU (null e M) :=
        (hv _).2 ⟨fun h => ha0 (mem_singleton_iff.1 h).symm, by rw [compl_compl]; exact finite_singleton a⟩
      have h2 : ({a}ᶜ : Set ℤ) ∈ q := hq h1
      rw [ha, Ultrafilter.mem_pure] at h2
      exact absurd rfl h2
    · rintro (rfl | h) A hA
      · exact (hv A).1 hA |>.1
      · exact h (show Aᶜ.Finite from ((hv A).1 hA).2)
  · letI := t
    haveI := ht
    obtain ⟨W, hW, hWU⟩ := exists_nhds_zero_half hU0
    have cof : ∀ V ∈ 𝓝 (0 : ℤ), Vᶜ.Finite := fun V hV =>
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
  · have h1 : e 1 ∉ M := fun h => one_ne_zero (h0 1 h)
    obtain ⟨q, hq1, hq2⟩ : ∃ q : Ultrafilter ℤ, (q : Filter ℤ) ≤ cofinite ∧ lam e q = e 1 := by
      have hne : (comap e (𝓝 (e 1)) ⊓ cofinite).NeBot := by
        refine inf_neBot_iff.2 fun {s} hs {t} ht => ?_
        obtain ⟨u, hu, hus⟩ := mem_comap.1 hs
        have hfin : tᶜ.Finite := ht
        have h2 : (u ∩ range e).Infinite := by
          intro hf
          haveI : Infinite bZ := Infinite.of_injective e e_inj
          haveI := neBot_nhdsNE (e 1)
          obtain ⟨W, hWu, hWo, h1W⟩ := mem_nhds_iff.1 hu
          have hf' : ((W ∩ range e) \ {e 1}).Finite := (hf.subset (inter_subset_inter_left _ hWu)).subset sdiff_subset
          have hW' : IsOpen (W \ ((W ∩ range e) \ {e 1})) := hWo.sdiff hf'.isClosed
          have h1W' : e 1 ∈ W \ ((W ∩ range e) \ {e 1}) := ⟨h1W, fun h => h.2 rfl⟩
          have h3 : (W \ ((W ∩ range e) \ {e 1})) ∩ {e 1}ᶜ ∈ 𝓝[≠] (e 1) :=
            inter_mem (mem_nhdsWithin_of_mem_nhds (hW'.mem_nhds h1W')) self_mem_nhdsWithin
          obtain ⟨y, hy⟩ := Filter.nonempty_of_mem h3
          have h4 : IsOpen ((W \ ((W ∩ range e) \ {e 1})) \ {e 1}) := hW'.sdiff isClosed_singleton
          obtain ⟨w, hw, a, ha⟩ := mem_closure_iff.1 (dense_e y) _ h4 ⟨hy.1, hy.2⟩
          exact hw.1.2 ⟨⟨hw.1.1, a, ha⟩, hw.2⟩
        have h5 : ((u ∩ range e) \ (e '' tᶜ)).Nonempty := (h2.sdiff (hfin.image e)).nonempty
        obtain ⟨_, ⟨hyu, a, rfl⟩, hyt⟩ := h5
        refine ⟨a, hus hyu, ?_⟩
        by_contra hat
        exact hyt ⟨a, hat, rfl⟩
      haveI := hne
      refine ⟨Ultrafilter.of (comap e (𝓝 (e 1)) ⊓ cofinite), (Ultrafilter.of_le _).trans inf_le_right, ?_⟩
      exact lam_eq e (tendsto_comap.mono_left ((Ultrafilter.of_le _).trans inf_le_left))
    refine ⟨q, fun A hA => hq1 (show Aᶜ.Finite from ((hv A).1 hA).2), fun h => h1 ?_⟩
    have : lam e q ∈ M := h
    rwa [hq2] at this

/-! ### The subgroup cannot be smaller -/

/-- For a sequence growing at least by the factor `10`, with a fixed sign, disjoint sets of terms have disjoint
closures in `bZ`, and these closures miss `0`. -/
theorem separate (m : ℕ → ℕ) (m0 : 1 ≤ m 0) (mg : ∀ i, 10 * m i ≤ m (i + 1)) (σ : ℤ) (hσ : σ * σ = 1)
    (A B : Set ℕ) (h : Disjoint A B) :
    Disjoint (closure (e '' ((fun i => σ * (m i : ℤ)) '' A)))
      (closure (e '' ((fun i => σ * (m i : ℤ)) '' B))) ∧
      (0 : bZ) ∉ closure (e '' ((fun i => σ * (m i : ℤ)) '' A)) := by
  classical
  have mpos : ∀ i, (0 : ℝ) < m i := by
    intro i
    have : 1 ≤ m i := by
      induction i with
      | zero => exact m0
      | succ n ih => have := mg n; omega
    exact_mod_cast this
  set c : ℕ → ℝ := fun i => if i ∈ A then 1 / 2 else 0 with hc
  -- nested intervals
  set a : ℕ → ℝ := fun n => Nat.rec (c 0 / m 0)
    (fun i x => ((⌈(m (i + 1) : ℝ) * x - c (i + 1)⌉ : ℤ) + c (i + 1)) / m (i + 1)) n with ha
  have asucc : ∀ i, a (i + 1) = ((⌈(m (i + 1) : ℝ) * a i - c (i + 1)⌉ : ℤ) + c (i + 1)) / m (i + 1) :=
    fun _ => rfl
  have mono : ∀ i, a i ≤ a (i + 1) := by
    intro i
    rw [asucc, le_div_iff₀ (mpos (i + 1))]
    have := Int.le_ceil ((m (i + 1) : ℝ) * a i - c (i + 1))
    linarith
  have anti : ∀ i, a (i + 1) + 1 / (5 * m (i + 1)) ≤ a i + 1 / (5 * m i) := by
    intro i
    have hM := mpos (i + 1)
    have hm := mpos i
    have h1 := (Int.ceil_lt_add_one ((m (i + 1) : ℝ) * a i - c (i + 1))).le
    have h2 : a (i + 1) + 1 / (5 * m (i + 1)) ≤ a i + (6 / 5) / m (i + 1) := by
      have e1 : a (i + 1) + 1 / (5 * m (i + 1)) =
          (((⌈(m (i + 1) : ℝ) * a i - c (i + 1)⌉ : ℤ) : ℝ) + c (i + 1) + 1 / 5) / m (i + 1) := by
        rw [asucc]
        field_simp
      have e2 : a i + (6 / 5) / m (i + 1) = ((m (i + 1) : ℝ) * a i + 6 / 5) / m (i + 1) := by
        field_simp
      rw [e1, e2, div_le_div_iff_of_pos_right hM]
      linarith
    have h3 : (6 / 5 : ℝ) / m (i + 1) ≤ 1 / (5 * m i) := by
      have h4 : (10 : ℝ) * m i ≤ m (i + 1) := by exact_mod_cast mg i
      rw [div_le_div_iff₀ hM (by positivity)]
      linarith
    linarith
  have amono : Monotone a := monotone_nat_of_le_succ mono
  have banti : Antitone fun i => a i + 1 / (5 * (m i : ℝ)) := antitone_nat_of_succ_le anti
  have ab : ∀ i j, a i ≤ a j + 1 / (5 * (m j : ℝ)) := by
    intro i j
    have h1 : a i ≤ a (max i j) := amono (le_max_left _ _)
    have h2 := banti (le_max_right i j)
    have h3 : (0 : ℝ) ≤ 1 / (5 * (m (max i j) : ℝ)) := by positivity
    simp only at h2
    linarith
  have bdd : BddAbove (range a) := ⟨a 0 + 1 / (5 * (m 0 : ℝ)), by
    rintro _ ⟨i, rfl⟩
    exact ab i 0⟩
  set θ : ℝ := ⨆ i, a i with hθ
  have lo : ∀ j, a j ≤ θ := fun j => le_ciSup bdd j
  have hi : ∀ j, θ ≤ a j + 1 / (5 * (m j : ℝ)) := fun j => ciSup_le fun i => ab i j
  have intpart : ∀ j, ∃ k : ℤ, (m j : ℝ) * a j = k + c j := by
    intro j
    cases j with
    | zero =>
      refine ⟨0, ?_⟩
      have : a 0 = c 0 / m 0 := rfl
      rw [this, mul_div_cancel₀ _ (mpos 0).ne']
      simp
    | succ i =>
      refine ⟨⌈(m (i + 1) : ℝ) * a i - c (i + 1)⌉, ?_⟩
      rw [asucc, mul_div_cancel₀ _ (mpos (i + 1)).ne']
  have place : ∀ j, ∃ k : ℤ, (m j : ℝ) * θ - k ∈ Icc (c j) (c j + 1 / 5) := by
    intro j
    obtain ⟨k, hk⟩ := intpart j
    have h1 := mul_le_mul_of_nonneg_left (lo j) (mpos j).le
    have h2 := mul_le_mul_of_nonneg_left (hi j) (mpos j).le
    have h3 : (m j : ℝ) * (a j + 1 / (5 * (m j : ℝ))) = (m j : ℝ) * a j + 1 / 5 := by
      have := (mpos j).ne'
      field_simp
    rw [h3] at h2
    exact ⟨k, by linarith, by linarith⟩
  set t : UnitAddCircle := (((σ : ℝ) * θ : ℝ) : UnitAddCircle) with ht
  set ev : bZ → UnitAddCircle := fun x => (x : UnitAddCircle → UnitAddCircle) t with hev
  have evc : Continuous ev := (continuous_apply t).comp continuous_subtype_val
  set q : ℝ → UnitAddCircle := fun x => (x : UnitAddCircle) with hq
  have qc : Continuous q := AddCircle.continuous_mk' (1 : ℝ)
  set P : Set UnitAddCircle := q '' Icc (1 / 2 : ℝ) (7 / 10) with hP
  set Q : Set UnitAddCircle := q '' Icc (0 : ℝ) (1 / 5) with hQ
  have Pc : IsClosed P := (isCompact_Icc.image qc).isClosed
  have Qc : IsClosed Q := (isCompact_Icc.image qc).isClosed
  have PQ : Disjoint P Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
    have h1 : ((x - y : ℝ) : UnitAddCircle) = 0 := by
      rw [AddCircle.coe_sub]
      exact sub_eq_zero.2 hxy.symm
    obtain ⟨n, hn⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h1
    rw [zsmul_eq_mul, mul_one] at hn
    have h2 : (0 : ℝ) < n := by rw [hn]; linarith [hx.1, hy.2]
    have h3 : (n : ℝ) < 1 := by rw [hn]; linarith [hx.2, hy.1]
    have h4 : 0 < n := by exact_mod_cast h2
    have h5 : n < 1 := by exact_mod_cast h3
    omega
  have val : ∀ j : ℕ, ∃ r ∈ Icc (c j) (c j + 1 / 5), ev (e (σ * (m j : ℤ))) = q r := by
    intro j
    obtain ⟨k, hk⟩ := place j
    refine ⟨(m j : ℝ) * θ - k, hk, ?_⟩
    show (σ * (m j : ℤ)) • t = q ((m j : ℝ) * θ - k)
    have hs : (σ : ℝ) * σ = 1 := by exact_mod_cast hσ
    have h1 : ((σ * (m j : ℤ) : ℤ) : ℝ) * ((σ : ℝ) * θ) = (m j : ℝ) * θ := by
      push_cast
      linear_combination ((m j : ℝ) * θ) * hs
    rw [ht, ← AddCircle.coe_zsmul, zsmul_eq_mul, h1]
    show (((m j : ℝ) * θ : ℝ) : UnitAddCircle) = (((m j : ℝ) * θ - k : ℝ) : UnitAddCircle)
    rw [AddCircle.coe_sub]
    have : ((k : ℝ) : UnitAddCircle) = 0 := (AddCircle.coe_eq_zero_iff (1 : ℝ)).2 ⟨k, by simp⟩
    rw [this, sub_zero]
  have subP : closure (e '' ((fun i => σ * (m i : ℤ)) '' A)) ⊆ ev ⁻¹' P := by
    refine closure_minimal ?_ (Pc.preimage evc)
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    obtain ⟨r, hr, hv⟩ := val j
    have hcj : c j = 1 / 2 := by simp only [hc, if_pos hj]
    rw [hcj] at hr
    rw [mem_preimage, hv]
    exact mem_image_of_mem q ⟨hr.1, by linarith [hr.2]⟩
  have subQ : closure (e '' ((fun i => σ * (m i : ℤ)) '' B)) ⊆ ev ⁻¹' Q := by
    refine closure_minimal ?_ (Qc.preimage evc)
    rintro _ ⟨_, ⟨j, hj, rfl⟩, rfl⟩
    obtain ⟨r, hr, hv⟩ := val j
    have hcj : c j = 0 := by simp only [hc, if_neg (Set.disjoint_right.1 h hj)]
    rw [hcj, zero_add] at hr
    rw [mem_preimage, hv]
    exact mem_image_of_mem q hr
  refine ⟨(PQ.preimage ev).mono subP subQ, fun h0 => ?_⟩
  have h1 : ev 0 ∈ P := subP h0
  have h2 : ev 0 ∈ Q := ⟨0, ⟨le_rfl, by norm_num⟩, rfl⟩
  exact Set.disjoint_left.1 PQ h1 h2

theorem continuum_le_inter (M : AddSubgroup bZ) (h0 : ∀ n : ℤ, e n ∈ M → n = 0)
    (hM : ∀ W : Set ℤ, W.Infinite → ∃ m ∈ M, m ∈ closure (e '' W)) (W : Set ℤ) (hW : W.Infinite) :
    𝔠 ≤ #{x : bZ | x ∈ M ∧ x ∈ closure (e '' W)} := by
  classical
  -- a sign for which `W` has infinitely many elements
  obtain ⟨σ, hσ, hT⟩ : ∃ σ : ℤ, σ * σ = 1 ∧ {k : ℕ | σ * (k : ℤ) ∈ W}.Infinite := by
    by_contra h
    have h1 : {k : ℕ | (1 : ℤ) * (k : ℤ) ∈ W}.Finite := not_infinite.1 fun hi => h ⟨1, by norm_num, hi⟩
    have h2 : {k : ℕ | (-1 : ℤ) * (k : ℤ) ∈ W}.Finite := not_infinite.1 fun hi => h ⟨-1, by norm_num, hi⟩
    refine hW (((h1.image fun k : ℕ => (k : ℤ)).union (h2.image fun k : ℕ => -(k : ℤ))).subset fun w hw => ?_)
    rcases Int.eq_nat_or_neg w with ⟨k, rfl | rfl⟩
    · exact Or.inl ⟨k, by simpa using hw, rfl⟩
    · exact Or.inr ⟨k, by simpa using hw, rfl⟩
  set T : Set ℕ := {k : ℕ | σ * (k : ℤ) ∈ W} with hTdef
  choose next hnT hnlt using fun a : ℕ => hT.exists_gt a
  set μ : ℕ → ℕ := fun n => Nat.rec (next 0) (fun _ x => next (10 * x)) n with hμ
  have μsucc : ∀ i, μ (i + 1) = next (10 * μ i) := fun _ => rfl
  have μT : ∀ i, μ i ∈ T := by
    intro i
    cases i with
    | zero => exact hnT 0
    | succ i => exact hnT _
  have μ0 : 1 ≤ μ 0 := hnlt 0
  have μg : ∀ i, 10 * μ i ≤ μ (i + 1) := fun i => (hnlt _).le
  have μpos : ∀ i, 1 ≤ μ i := by
    intro i
    induction i with
    | zero => exact μ0
    | succ n ih => have := μg n; omega
  set pw : ℕ → ℤ := fun i => σ * (μ i : ℤ) with hpw
  have pwW : ∀ i, pw i ∈ W := fun i => μT i
  have σ0 : σ ≠ 0 := fun h => by simp [h] at hσ
  have pwi : Function.Injective pw := by
    have sm : StrictMono μ := strictMono_nat_of_lt_succ fun i => by
      have := μg i
      have := μpos i
      omega
    intro x y hxy
    have h1 : (μ x : ℤ) = (μ y : ℤ) := mul_left_cancel₀ σ0 hxy
    exact sm.injective (by exact_mod_cast h1)
  have sep := separate μ μ0 μg σ hσ
  -- continuum many infinite sets of numbers with finite pairwise intersections
  set code : (ℕ → Bool) → ℕ → ℕ := fun f n => Encodable.encode ((List.range n).map f) with hcode
  set A : (ℕ → Bool) → Set ℕ := fun f => range (code f) with hA
  have len : ∀ f g n k, code f n = code g k → n = k ∧ ∀ i < n, f i = g i := by
    intro f g n k h
    have h1 : (List.range n).map f = (List.range k).map g := Encodable.encode_injective h
    have h2 : n = k := by
      have := congrArg List.length h1
      simpa using this
    subst h2
    refine ⟨rfl, fun i hi => ?_⟩
    exact List.map_inj_left.1 h1 i (List.mem_range.2 hi)
  have Ainf : ∀ f, (A f).Infinite := fun f =>
    infinite_range_of_injective fun n k h => (len f f n k h).1
  have Afin : ∀ f g, f ≠ g → (A f ∩ A g).Finite := by
    intro f g hfg
    obtain ⟨i, hi⟩ := Function.ne_iff.1 hfg
    refine ((finite_Iic i).image (code f)).subset ?_
    rintro x ⟨⟨n, rfl⟩, ⟨k, hk⟩⟩
    refine ⟨n, ?_, rfl⟩
    by_contra hn
    exact hi ((len f g n k hk.symm).2 i (not_le.1 hn))
  have pick : ∀ f : ℕ → Bool, ∃ m ∈ M, m ∈ closure (e '' (pw '' A f)) := fun f =>
    hM _ ((Ainf f).image pwi.injOn)
  choose m hmM hmc using pick
  have notZ : ∀ f, ∀ n : ℤ, m f ≠ e n := by
    intro f n h
    have h1 : n = 0 := h0 n (h ▸ hmM f)
    have h2 : m f = 0 := by rw [h, h1, map_zero]
    exact (sep (A f) ∅ (disjoint_empty _)).2 (h2 ▸ hmc f)
  have minj : Function.Injective m := by
    intro f g hfg
    by_contra hne
    set F := A f ∩ A g with hF
    have split : e '' (pw '' A f) = e '' (pw '' F) ∪ e '' (pw '' (A f \ F)) := by
      rw [← image_union, ← image_union, union_sdiff_cancel (show F ⊆ A f from inter_subset_left)]
    have h1 := hmc f
    rw [split, closure_union] at h1
    rcases h1 with h1 | h1
    · rw [(((Afin f g hne).image pw).image e).isClosed.closure_eq] at h1
      obtain ⟨n, -, hn⟩ := h1
      exact notZ f n hn.symm
    · have hd : Disjoint (A f \ F) (A g) :=
        Set.disjoint_left.2 fun x hx hxg => hx.2 ⟨hx.1, hxg⟩
      have h2 := hmc g
      rw [← hfg] at h2
      exact Set.disjoint_left.1 (sep _ _ hd).1 h1 h2
  have inW : ∀ f, m f ∈ closure (e '' W) := fun f =>
    closure_mono (image_mono (image_subset_iff.2 fun i _ => pwW i)) (hmc f)
  have h1 : #(ℕ → Bool) ≤ #{x : bZ | x ∈ M ∧ x ∈ closure (e '' W)} :=
    mk_le_of_injective (f := fun f => (⟨m f, hmM f, inW f⟩ : {x : bZ | x ∈ M ∧ x ∈ closure (e '' W)}))
      fun f g h => minj (congrArg Subtype.val h)
  have h2 : #(ℕ → Bool) = 𝔠 := by simp
  rwa [h2] at h1

theorem continuum_le_card (M : AddSubgroup bZ) (h0 : ∀ n : ℤ, e n ∈ M → n = 0)
    (hM : ∀ W : Set ℤ, W.Infinite → ∃ m ∈ M, m ∈ closure (e '' W)) : 𝔠 ≤ #M :=
  le_trans (continuum_le_inter M h0 hM univ infinite_univ) (mk_le_mk_of_subset (t := (M : Set bZ)) fun _ hx => hx.1)

end UncountSix
end PG
