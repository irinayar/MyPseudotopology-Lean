import LeanCheck.PGFourSubgroupIdeal

/- CoreflectionPGone v5. Mathlib orders finer topologies first. -/
open Filter Set Topology
noncomputable section
namespace PG.V5
open PG.NoCoreAll (InK)
open PG.SubIdeal (opening opening_nhds opening_inK)

section General
variable {G : Type*} [AddCommGroup G] [t : TopologicalSpace G] [IsTopologicalAddGroup G]

def HasLeast (t : TopologicalSpace G) (J : Set (Set G)) : Prop :=
  ∃ τ : TopologicalSpace G, InK t J τ ∧ ∀ σ : TopologicalSpace G, InK t J σ → σ ≤ τ

def Represented (t : TopologicalSpace G) (J : Set (Set G)) : Prop :=
  ∃ τ : TopologicalSpace G, @IsTopologicalAddGroup G τ _ ∧
    ∀ F : Filter G, ∀ x : G, @xi G t J F x ↔ F.NeBot ∧ F ≤ @nhds G τ x

omit [IsTopologicalAddGroup G] in
theorem represented_least {J : Set (Set G)} (h : Represented t J) : HasLeast t J := by
  obtain ⟨τ, hg, he⟩ := h
  refine ⟨τ, ⟨hg, fun x => (he _ x).2 ⟨@nhds_neBot G τ x, le_rfl⟩⟩, ?_⟩
  intro σ hs
  exact le_of_nhds_le_nhds fun x => ((he _ x).1 (hs.2 x)).2

private theorem translate_preimage (x : G) {W : Set G} (hW : W ∈ @nhds G t 0) :
    (fun z => -x + z) ⁻¹' W ∈ @nhds G t x := by
  have hc : Continuous (fun z : G => -x + z) := continuous_const.add continuous_id
  exact (hc.tendsto' x 0 (neg_add_cancel x)) hW

/-- Every bounded convergent filter at x is captured by a topology opening
a subgroup containing the translate of its bounded member by -x. -/
theorem dichotomy {J : Set (Set G)} (hJ : AdmIdeal J)
    (hs : ∀ A ∈ J, ∃ H : AddSubgroup G, (H : Set G) ∈ J ∧ A ⊆ H) :
    HasLeast t J ↔ Represented t J := by
  refine ⟨?_, represented_least⟩
  rintro ⟨τ, ht, hmin⟩
  refine ⟨τ, ht.1, ?_⟩
  intro F x
  constructor
  · rintro ⟨hne, hl, A, hA, hAF⟩
    obtain ⟨H, hH, ha⟩ := hs _ (hJ.add _ (hJ.single (-x)) _ hA)
    refine ⟨hne, le_trans ?_ (nhds_mono (hmin _ (opening_inK (t := t) hJ H hH)))⟩
    intro S hS
    obtain ⟨W, hW, hsub⟩ := (opening_nhds (t := t) H x S).1 hS
    have hpre := translate_preimage (t := t) x hW
    apply mem_of_superset (inter_mem (hl hpre) hAF)
    intro z hz
    apply hsub
    exact ⟨-x + z, ⟨hz.1, ha ⟨-x, rfl, z, hz.2, rfl⟩⟩, add_neg_cancel_left x z⟩
  · rintro ⟨hne, hl⟩
    obtain ⟨_, hb, A, hA, hAt⟩ := ht.2 x
    exact ⟨hne, hl.trans hb, A, hA, hl hAt⟩
end General

namespace Weight
abbrev B := ℕ →₀ ZMod 2
def incl : B →+ (ℕ → ZMod 2) := Finsupp.coeFnAddHom
@[instance_reducible] def base : TopologicalSpace B := TopologicalSpace.induced incl inferInstance
def J : Set (Set B) := {A | ∃ r : ℕ, ∀ x ∈ A, x.support.card ≤ r}
def e (n : ℕ) : B := Finsupp.single n 1

theorem inducing : @IsInducing B (ℕ → ZMod 2) base inferInstance incl := by
  let tB : TopologicalSpace B := base
  exact (show IsInducing incl from ⟨rfl⟩)
theorem group_base : @IsTopologicalAddGroup B base _ := by
  let tB := base
  exact IsInducing.isTopologicalAddGroup incl inducing
theorem hausdorff : @T2Space B base := by
  let tB := base
  have hem : IsEmbedding incl := ⟨inducing, by
    intro x y h
    exact Finsupp.ext fun i => congrFun h i⟩
  exact hem.t2Space

theorem e_lim : Tendsto e atTop (@nhds B base 0) := by
  let tB := base
  apply inducing.tendsto_nhds_iff.mpr
  apply tendsto_pi_nhds.mpr
  intro i
  apply Filter.EventuallyEq.tendsto
  filter_upwards [eventually_gt_atTop i] with n hn
  change (Finsupp.single n (1 : ZMod 2)) i = 0
  rw [Finsupp.single_apply, ite_eq_right (ne_of_gt hn)]

theorem e_ne (n : ℕ) : e n ≠ 0 := by
  intro h
  have hh := congrArg (fun f : B => f n) h
  simp [e] at hh

theorem not_isolated : ({0} : Set B) ∉ @nhds B base 0 := by
  intro h
  obtain ⟨n, hn⟩ := Filter.eventually_atTop.mp (show ∀ᶠ n in atTop, e n ∈ ({0} : Set B) from e_lim h)
  exact e_ne n (hn n le_rfl)

theorem many (τ : TopologicalSpace B) (hg : @IsTopologicalAddGroup B τ _)
    (hf : @nhds B τ 0 ≤ @nhds B base 0) (hn : ({0} : Set B) ∉ @nhds B τ 0)
    (n : ℕ) : ∀ U ∈ @nhds B τ 0, ∃ x ∈ U, n ≤ x.support.card := by
  let tB : TopologicalSpace B := τ
  let : IsTopologicalAddGroup B := hg
  induction n with
  | zero => exact fun U hU => ⟨0, mem_of_mem_nhds hU, Nat.zero_le _⟩
  | succ n ih =>
    intro U hU
    obtain ⟨V, hv, hz, hvv⟩ := exists_open_nhds_zero_add_subset hU
    have hV := hv.mem_nhds hz
    obtain ⟨x, hx, hc⟩ := ih V hV
    have hcyl : (⋂ i ∈ (x.support : Set ℕ), {y : B | y i = 0}) ∈ @nhds B base 0 := by
      apply (Filter.biInter_mem x.support.finite_toSet).2
      intro i _
      let tB : TopologicalSpace B := base
      have hcont := (continuous_apply i).comp inducing.continuous
      exact (hcont.tendsto 0) ((isOpen_discrete ({0} : Set (ZMod 2))).mem_nhds (by rfl))
    obtain ⟨y, hy, hne⟩ : ∃ y ∈ V ∩ (⋂ i ∈ (x.support : Set ℕ), {z : B | z i = 0}), y ≠ 0 := by
      by_contra! h
      exact hn (mem_of_superset (inter_mem hV (hf hcyl)) fun z hz' => h z hz')
    have hd : Disjoint x.support y.support := by
      refine Finset.disjoint_left.mpr fun i hi hj => Finsupp.mem_support_iff.mp hj ?_
      exact Set.mem_iInter₂.mp hy.2 i hi
    refine ⟨x + y, hvv ⟨x, hx, y, hy.1, rfl⟩, ?_⟩
    rw [Finsupp.support_add_eq hd, Finset.card_union_of_disjoint hd]
    have hpos : 0 < y.support.card := Finset.card_pos.mpr (by
      by_contra hh
      exact hne (Finsupp.ext fun i => Finsupp.notMem_support_iff.mp fun hi => hh ⟨i, hi⟩))
    omega

theorem admissible : AdmIdeal J where
  sub := by
    rintro A ⟨r,h⟩ C hc
    exact ⟨r, fun x hx => h x (hc hx)⟩
  union := by
    rintro A ⟨r,h⟩ C ⟨s,k⟩
    exact ⟨max r s, fun x hx => hx.elim (fun a => (h x a).trans (le_max_left _ _))
      (fun b => (k x b).trans (le_max_right _ _))⟩
  single := fun x => ⟨x.support.card, by simp⟩
  proper := by
    rintro ⟨r,h⟩
    obtain ⟨x,hx,hc⟩ := many base group_base le_rfl not_isolated (r+1) univ univ_mem
    exact (Nat.not_succ_le_self r) (hc.trans (h x hx))
  add := by
    rintro A ⟨r,h⟩ C ⟨s,k⟩
    refine ⟨r+s, ?_⟩
    rintro _ ⟨x,hx,y,hy,rfl⟩
    exact (Finset.card_le_card Finsupp.support_add).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add (h x hx) (k y hy)))
  neg := by
    rintro A ⟨r,h⟩
    refine ⟨r, ?_⟩
    rintro _ ⟨x,hx,rfl⟩
    simpa using h x hx

theorem only_discrete (τ : TopologicalSpace B) (h : InK base J τ) : τ = ⊥ := by
  obtain ⟨_,hf,U,⟨r,hr⟩,hu⟩ := h.2 0
  have hz : ({0} : Set B) ∈ @nhds B τ 0 := by
    by_contra hn
    obtain ⟨x,hx,hc⟩ := many τ h.1 hf hn (r+1) U hu
    exact (Nat.not_succ_le_self r) (hc.trans (hr x hx))
  let tB : TopologicalSpace B := τ
  let : IsTopologicalAddGroup B := h.1
  have hopen : IsOpen ({0} : Set B) := isOpen_iff_mem_nhds.mpr (by
    rintro x rfl
    exact hz)
  exact (discreteTopology_iff_isOpen_singleton_zero.mpr hopen).eq_bot

theorem discrete_in : InK base J ⊥ := by
  let tB : TopologicalSpace B := ⊥
  let : DiscreteTopology B := ⟨rfl⟩
  refine ⟨inferInstance, fun x => ?_⟩
  rw [nhds_discrete B]
  let tB : TopologicalSpace B := base
  exact xi_pure admissible x

theorem converges : @xi B base J (map e atTop) 0 := by
  refine ⟨inferInstance, e_lim, range e, ⟨1, ?_⟩, Filter.range_mem_map⟩
  rintro _ ⟨n,rfl⟩
  simp [e]

theorem counterexample : HasLeast base J ∧ ¬ Represented base J := by
  refine ⟨⟨⊥, discrete_in, fun τ ht => le_of_eq (only_discrete τ ht)⟩, ?_⟩
  rintro ⟨τ,hg,he⟩
  have ht : InK base J τ := ⟨hg, fun x => (he _ x).2 ⟨@nhds_neBot B τ x, le_rfl⟩⟩
  have hl := ((he _ _).1 converges).2
  rw [only_discrete τ ht] at hl
  let tB : TopologicalSpace B := ⊥
  let : DiscreteTopology B := ⟨rfl⟩
  have hz := hl ((isOpen_discrete ({0} : Set B)).mem_nhds (show (0 : B) ∈ ({0} : Set B) from rfl))
  obtain ⟨n,hn⟩ := Filter.eventually_atTop.mp (show ∀ᶠ n in atTop, e n ∈ ({0} : Set B) from hz)
  exact e_ne n (hn n le_rfl)
end Weight
end PG.V5

#print axioms PG.V5.dichotomy
#print axioms PG.V5.Weight.group_base
#print axioms PG.V5.Weight.hausdorff
#print axioms PG.V5.Weight.admissible
#print axioms PG.V5.Weight.converges
#print axioms PG.V5.Weight.only_discrete
#print axioms PG.V5.Weight.counterexample

