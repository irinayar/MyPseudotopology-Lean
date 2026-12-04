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

end UncountSix
end PG
