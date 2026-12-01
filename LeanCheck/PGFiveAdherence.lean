import Mathlib
import LeanCheck.PGFiveRankOne

/-!
# PGfive: prescribed adherences on the terms of a lacunary sequence (Lean check)

* `adherence` : for countably many different free ultrafilters and integers there is a countable dense
  subgroup `M` of the Bohr compactification of `ℤ` whose adherence on sets of terms is computed exactly;
* `long_chains` : for a suitable such `M` the iterates of the adherence do not stop before any given
  countable ordinal.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology
open PG PG.BelowFive PG.OneBohrFive

namespace PG
namespace RankOneFive

theorem n_injective : Function.Injective fun k => (n k : ℤ) := by
  intro a b h
  have h1 : n a = n b := by
    simp only at h
    exact_mod_cast h
  exact Nat.mul_self_inj.1 (Nat.pow_right_injective (by norm_num : 2 ≤ 4) h1)

theorem adherence (p : ℕ → Ultrafilter ℕ) (pinj : Function.Injective p)
    (pt : ∀ j, (p j : Filter ℕ) ≤ atTop) (x : ℕ → ℤ) :
    ∃ M : AddSubgroup bZ, (M : Set bZ).Countable ∧ Dense (M : Set bZ) ∧ (∀ g : ℤ, e g ∈ M → g = 0) ∧
      ∀ I : Set ℕ, D M ((fun k => (n k : ℤ)) '' I)
        = (fun k => (n k : ℤ)) '' I ∪ {g | ∃ j, g = x j ∧ I ∈ p j} := by
  classical
  obtain ⟨h, hdense, hind⟩ := exists_h
  let v : ℕ → bZ := fun j => L (p j) - e (x j)
  let φ : (ℕ →₀ ℤ) × ℤ →+ bZ :=
    (Finsupp.liftAddHom fun j => zmultiplesHom bZ (v j)).coprod (zmultiplesHom bZ h)
  have φapp : ∀ (c : ℕ →₀ ℤ) (d : ℤ), φ (c, d) = (c.sum fun j y => y • v j) + d • h := fun _ _ => rfl
  let M : AddSubgroup bZ := φ.range
  have Mv : ∀ j, v j ∈ M := by
    intro j
    refine ⟨(Finsupp.single j 1, 0), ?_⟩
    rw [φapp, Finsupp.sum_single_index (h := fun i (y : ℤ) => y • v i) (by exact zero_smul ℤ (v j)), one_smul,
      zero_smul, add_zero]
  have Mh : ∀ d : ℤ, d • h ∈ M := by
    intro d
    refine ⟨(0, d), ?_⟩
    rw [φapp, Finsupp.sum_zero_index, zero_add]
  have atk : ∀ (c : ℕ →₀ ℤ) (d : ℤ), ev (kap : UnitAddCircle) (φ (c, d))
      = d • ev (kap : UnitAddCircle) h - (c.sum fun j y => y * x j) • (kap : UnitAddCircle) := by
    intro c d
    have h1 : ev (kap : UnitAddCircle) (c.sum fun j y => y • v j)
        = -((c.sum fun j y => y * x j) • (kap : UnitAddCircle)) := by
      rw [Finsupp.sum, Finsupp.sum, map_sum, Finset.sum_smul, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h2 : ev (kap : UnitAddCircle) (v j) = -(x j • (kap : UnitAddCircle)) := by
        have h3 : ev (kap : UnitAddCircle) (L (p j)) = 0 := L_kap _ (pt j)
        simp only [v]
        rw [map_sub, h3, ev_e, zero_sub]
      rw [map_zsmul, h2, smul_neg, mul_smul]
    rw [φapp, map_add, map_zsmul, h1]
    abel
  have Cfsum : ∀ c : ℕ →₀ ℤ, ((Finsupp.mapDomain p c).sum fun r y => y • L r)
      = φ (c, 0) + e (c.sum fun j y => y * x j) := by
    intro c
    have h1 : ((Finsupp.mapDomain p c).sum fun r y => y • L r) = c.sum fun j y => y • L (p j) :=
      Finsupp.sum_mapDomain_index (h := fun r (y : ℤ) => y • L r) (fun r => zero_smul ℤ (L r))
        (fun r a b => add_smul a b (L r))
    have h2 : (c.sum fun j y => y • L (p j)) = (c.sum fun j y => y • v j) + e (c.sum fun j y => y * x j) := by
      rw [Finsupp.sum, Finsupp.sum, Finsupp.sum, map_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h3 : e (c j * x j) = c j • e (x j) := by
        rw [← map_zsmul, smul_eq_mul]
      rw [h3, ← smul_add]
      simp only [v, sub_add_cancel]
    rw [h1, h2, φapp, zero_smul, add_zero]
  have Cfp : ∀ (c : ℕ →₀ ℤ) j, Finsupp.mapDomain p c (p j) = c j := fun c j =>
    Finsupp.mapDomain_apply_of_injective pinj c j
  have Cffree : ∀ c : ℕ →₀ ℤ, ∀ r ∈ (Finsupp.mapDomain p c).support, (r : Filter ℕ) ≤ atTop := by
    intro c r hr
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hr)
    exact pt j
  have trace : ∀ (c : ℕ →₀ ℤ) (d g : ℤ), φ (c, d) = e g → φ (c, d) = 0 := by
    intro c d g hg
    have h1 := congrArg (ev (kap : UnitAddCircle)) hg
    rw [atk, ev_e, sub_eq_iff_eq_add, ← add_smul] at h1
    have d0 : d = 0 := hind d _ h1
    subst d0
    have h2 : ((Finsupp.mapDomain p c).sum fun r y => y • L r) = e (g + c.sum fun j y => y * x j) := by
      rw [Cfsum, hg, map_add]
    have h3 := (indep _ (Cffree c) _ h2).2
    have c0 : c = 0 := by
      ext j
      have := Cfp c j
      rw [h3] at this
      exact this.symm
    rw [φapp, c0, Finsupp.sum_zero_index, zero_smul, add_zero]
  have hG : ∀ g : ℤ, e g ∈ M → g = 0 := by
    intro g hg
    obtain ⟨⟨c, d⟩, hx⟩ := hg
    have h1 := trace c d g hx
    rw [hx] at h1
    exact e_injective (by rw [h1, map_zero])
  have Md : Dense (M : Set bZ) := by
    refine Dense.mono ?_ hdense
    rintro _ ⟨d, rfl⟩
    exact Mh d
  refine ⟨M, countable_range _, Md, hG, fun I => Subset.antisymm ?_ ?_⟩
  · rintro g ⟨m, hm, hcl⟩
    let F : ℕ → bZ := fun k => e (n k : ℤ)
    have hF : e '' ((fun k => (n k : ℤ)) '' I) = F '' I := image_image _ _ _
    rw [hF] at hcl
    have hne : (comap F (𝓝 (e g - m)) ⊓ 𝓟 I).NeBot := by
      refine inf_principal_neBot_iff.2 fun V hV => ?_
      obtain ⟨W, hW, hWV⟩ := mem_comap.1 hV
      obtain ⟨_, hzW, k, hk, rfl⟩ := mem_closure_iff_nhds.1 hcl W hW
      exact ⟨k, hWV hzW, hk⟩
    haveI := hne
    set s : Ultrafilter ℕ := Ultrafilter.of (comap F (𝓝 (e g - m)) ⊓ 𝓟 I) with hs
    have ht : Tendsto F (s : Filter ℕ) (𝓝 (e g - m)) :=
      tendsto_comap.mono_left (le_trans (Ultrafilter.of_le _) inf_le_left)
    have sI : I ∈ s := Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
    rcases Ultrafilter.le_cofinite_or_eq_pure s with hc | ⟨k, hk⟩
    · right
      have st : (s : Filter ℕ) ≤ atTop := by rwa [Nat.cofinite_eq_atTop] at hc
      have ys : e g - m = L s := tendsto_nhds_unique ht (tendsto_L s)
      obtain ⟨⟨c, d⟩, hx⟩ := hm
      have hx' : φ (c, d) = e g - L s := by
        rw [hx, ← ys]
        abel
      have h1 := congrArg (ev (kap : UnitAddCircle)) hx'
      have h2 : ev (kap : UnitAddCircle) (L s) = 0 := L_kap _ st
      rw [atk, map_sub, h2, ev_e, sub_zero, sub_eq_iff_eq_add, ← add_smul] at h1
      have d0 : d = 0 := hind d _ h1
      subst d0
      let C : Ultrafilter ℕ →₀ ℤ := Finsupp.mapDomain p c + Finsupp.single s 1
      have h3 : (C.sum fun r y => y • L r) = e (g + c.sum fun j y => y * x j) := by
        simp only [C]
        rw [Finsupp.sum_add_index' (h := fun r (y : ℤ) => y • L r) (fun r => zero_smul ℤ (L r))
            (fun r a b => add_smul a b (L r)), Cfsum, hx',
          Finsupp.sum_single_index (h := fun r (y : ℤ) => y • L r) (by exact zero_smul ℤ (L s)), one_smul,
          map_add]
        abel
      have Cfree : ∀ r ∈ C.support, (r : Filter ℕ) ≤ atTop := by
        intro r hr
        rcases Finset.mem_union.1 (Finsupp.support_add hr) with h4 | h4
        · exact Cffree c r h4
        · have := Finset.mem_singleton.1 (Finsupp.support_single_subset h4)
          rw [this]
          exact st
      obtain ⟨g0, C0⟩ := indep C Cfree _ h3
      obtain ⟨j0, hj0⟩ : ∃ j0, p j0 = s := by
        by_contra hcon
        have h4 : C s = 0 := by rw [C0, Finsupp.coe_zero, Pi.zero_apply]
        have h5 : Finsupp.mapDomain p c s = 0 :=
          Finsupp.mapDomain_of_notMem_range _ _ (fun ⟨j, hj⟩ => hcon ⟨j, hj⟩)
        simp only [C, Finsupp.add_apply, h5, Finsupp.single_eq_same, zero_add] at h4
        exact one_ne_zero h4
      have cs : c = Finsupp.single j0 (-1) := by
        ext j
        have h4 : C (p j) = 0 := by rw [C0, Finsupp.coe_zero, Pi.zero_apply]
        simp only [C, Finsupp.add_apply, Cfp] at h4
        by_cases hj : j = j0
        · subst hj
          rw [hj0, Finsupp.single_eq_same] at h4
          rw [Finsupp.single_eq_same]
          omega
        · have h5 : p j ≠ s := fun h6 => hj (pinj (h6.trans hj0.symm))
          rw [Finsupp.single_eq_of_ne h5, add_zero] at h4
          rw [Finsupp.single_eq_of_ne hj, h4]
      rw [cs, Finsupp.sum_single_index (h := fun i (y : ℤ) => y * x i) (by exact zero_mul (x j0))] at g0
      refine ⟨j0, by omega, ?_⟩
      rw [hj0]
      exact sI
    · left
      have yk : e g - m = F k := by
        refine tendsto_nhds_unique ht ?_
        rw [hk, Ultrafilter.coe_pure]
        exact tendsto_pure_nhds F k
      have kI : k ∈ I := by
        rw [hk] at sI
        exact sI
      have h1 : e (g - (n k : ℤ)) ∈ M := by
        have : e (g - (n k : ℤ)) = m := by
          rw [map_sub, show e (n k : ℤ) = F k from rfl, ← yk]
          abel
        rw [this]
        exact hm
      have h2 := hG _ h1
      exact ⟨k, kI, by show (n k : ℤ) = g; omega⟩
  · rintro g (⟨k, hk, rfl⟩ | ⟨j, rfl, hj⟩)
    · refine ⟨0, M.zero_mem, ?_⟩
      rw [sub_zero]
      exact subset_closure ⟨_, ⟨k, hk, rfl⟩, rfl⟩
    · refine ⟨-v j, M.neg_mem (Mv j), ?_⟩
      have h1 : e (x j) - -v j = L (p j) := by
        simp only [v]
        abel
      rw [h1]
      refine mem_closure_of_tendsto (tendsto_L (p j)) (Filter.mem_of_superset hj fun k hk => ?_)
      exact ⟨_, ⟨k, hk, rfl⟩, rfl⟩

/-! ### Transfinite iterates -/

section Iterates

variable {β : Type}

/-- The `α`-th iterate: `A` together with the images under `T` of all earlier iterates. -/
noncomputable def it (T : Set β → Set β) (A : Set β) : Ordinal.{0} → Set β :=
  WellFoundedLT.fix fun α ih => A ∪ ⋃ δ : Ordinal.{0}, ⋃ h : δ < α, T (ih δ h)

theorem it_eq (T : Set β → Set β) (A : Set β) (α : Ordinal.{0}) :
    it T A α = A ∪ ⋃ δ : Ordinal.{0}, ⋃ _ : δ < α, T (it T A δ) := by
  rw [it, WellFoundedLT.fix_eq]

theorem mem_it (T : Set β → Set β) (A : Set β) (α : Ordinal.{0}) (t : β) :
    t ∈ it T A α ↔ t ∈ A ∨ ∃ δ < α, t ∈ T (it T A δ) := by
  rw [it_eq]
  simp only [mem_union, mem_iUnion, exists_prop]

theorem it_zero (T : Set β → Set β) (A : Set β) : it T A 0 = A := by
  ext t
  rw [mem_it]
  exact ⟨fun h => h.resolve_right fun ⟨δ, hδ, _⟩ => absurd hδ not_lt_zero, Or.inl⟩

theorem it_mono (T : Set β → Set β) (A : Set β) {α α' : Ordinal.{0}} (h : α ≤ α') : it T A α ⊆ it T A α' := by
  intro t ht
  rw [mem_it] at ht ⊢
  exact ht.imp_right fun ⟨δ, hδ, h1⟩ => ⟨δ, lt_of_lt_of_le hδ h, h1⟩

theorem T_subset_it (T : Set β → Set β) (A : Set β) {δ α : Ordinal.{0}} (h : δ < α) : T (it T A δ) ⊆ it T A α :=
  fun t ht => (mem_it T A α t).2 (Or.inr ⟨δ, h, ht⟩)

end Iterates

/-! ### The tree of finite sequences -/

/-- A sequence is added when `u`-many of its one-letter extensions are present. -/
def T (u : Ultrafilter ℕ) (E : Set (List ℕ)) : Set (List ℕ) := E ∪ {s | {i | (i :: s) ∈ E} ∈ u}

theorem T_mono (u : Ultrafilter ℕ) {E F : Set (List ℕ)} (h : E ⊆ F) : T u E ⊆ T u F :=
  union_subset_union h fun _ hs => Filter.mem_of_superset hs fun _ hi => h hi

theorem it_T_mono (u : Ultrafilter ℕ) {A B : Set (List ℕ)} (h : A ⊆ B) (α : Ordinal.{0}) :
    it (T u) A α ⊆ it (T u) B α := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro t ht
    rw [mem_it] at ht ⊢
    exact ht.imp (fun h1 => h h1) fun ⟨δ, hδ, h1⟩ => ⟨δ, hδ, T_mono u (ih δ hδ) h1⟩

theorem local_it (u : Ultrafilter ℕ) (A : Set (List ℕ)) (t0 : List ℕ) (α : Ordinal.{0}) :
    ∀ t, t0 <:+ t → t ∈ it (T u) A α → t ∈ it (T u) (A ∩ {t | t0 <:+ t}) α := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro t ht h
    rw [mem_it] at h ⊢
    rcases h with h | ⟨δ, hδ, h⟩
    · exact Or.inl ⟨h, ht⟩
    refine Or.inr ⟨δ, hδ, ?_⟩
    rcases h with h | h
    · exact Or.inl (ih δ hδ t ht h)
    · refine Or.inr (Filter.mem_of_superset h fun i hi => ?_)
      exact ih δ hδ _ (ht.trans (List.suffix_cons i t)) hi

theorem tree (u : Ultrafilter ℕ) (hu : (u : Filter ℕ) ≤ atTop) (α : Ordinal.{0}) (hα : (Iio α).Countable) :
    ∀ s : List ℕ, ∃ A : Set (List ℕ), (∀ t ∈ A, s <:+ t) ∧ s ∉ it (T u) A α ∧ s ∈ it (T u) A (α + 1) := by
  induction α using WellFoundedLT.induction with
  | _ α ih =>
    intro s
    have lt1 : α < α + 1 := lt_add_one α
    rcases eq_or_ne α 0 with h0 | h0
    · subst h0
      refine ⟨range fun i => i :: s, ?_, ?_, ?_⟩
      · rintro _ ⟨i, rfl⟩
        exact List.suffix_cons i s
      · rw [it_zero]
        rintro ⟨i, hi⟩
        have := congrArg List.length hi
        simp at this
      · refine T_subset_it _ _ lt1 (Or.inr ?_)
        refine Filter.univ_mem' fun i => ?_
        show (i :: s) ∈ it (T u) _ 0
        rw [it_zero]
        exact ⟨i, rfl⟩
    have ne : (Iio α).Nonempty := ⟨0, pos_iff_ne_zero.2 h0⟩
    obtain ⟨en, hen⟩ := hα.exists_eq_range ne
    let f : ℕ → Ordinal.{0} := fun i => (Finset.range (i + 1)).sup en
    have enlt : ∀ k, en k < α := fun k => by
      have : en k ∈ Iio α := by
        rw [hen]
        exact mem_range_self k
      exact this
    have flt : ∀ i, f i < α := fun i =>
      (Finset.sup_lt_iff (show (⊥ : Ordinal.{0}) < α by
        rw [Ordinal.bot_eq_zero]
        exact pos_iff_ne_zero.2 h0)).2 fun k _ => enlt k
    have fcount : ∀ i, (Iio (f i)).Countable := fun i => hα.mono (Iio_subset_Iio (flt i).le)
    choose B hB1 hB2 hB3 using fun i => ih (f i) (flt i) (fcount i) (i :: s)
    let A : Set (List ℕ) := ⋃ i, B i
    have suf : ∀ i j (t : List ℕ), (i :: s) <:+ t → (j :: s) <:+ t → i = j := by
      intro i j t h1 h2
      have h3 : (i :: s) <:+ (j :: s) := List.suffix_of_suffix_length_le h1 h2 (by simp)
      have h4 := h3.eq_of_length (by simp)
      exact (List.cons.injEq .. ▸ h4 : i = j ∧ s = s).1
    have cut : ∀ i, A ∩ {t | (i :: s) <:+ t} ⊆ B i := by
      rintro i t ⟨htA, hts⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 htA
      have := suf i j t hts (hB1 j t hj)
      rw [this]
      exact hj
    have sA : s ∉ A := by
      intro h
      obtain ⟨i, hi⟩ := mem_iUnion.1 h
      have := (hB1 i s hi).length_le
      simp at this
    refine ⟨A, ?_, ?_, ?_⟩
    · intro t ht
      obtain ⟨i, hi⟩ := mem_iUnion.1 ht
      exact (List.suffix_cons i s).trans (hB1 i t hi)
    · have key : ∀ γ : Ordinal.{0}, γ ≤ α → s ∉ it (T u) A γ := by
        intro γ
        induction γ using WellFoundedLT.induction with
        | _ γ ih2 =>
          intro hγ h
          rw [mem_it] at h
          rcases h with h | ⟨δ, hδ, h⟩
          · exact sA h
          have hδα : δ < α := lt_of_lt_of_le hδ hγ
          rcases h with h | h
          · exact ih2 δ hδ hδα.le h
          have : δ ∈ range en := by
            rw [← hen]
            exact hδα
          obtain ⟨k, hk⟩ := this
          have h2 : Ici k ∈ u := hu (Ici_mem_atTop k)
          obtain ⟨i, hi1, hi2⟩ := Ultrafilter.nonempty_of_mem (inter_mem h h2)
          have hf : δ ≤ f i := by
            rw [← hk]
            have hik : k ≤ i := hi2
            exact Finset.le_sup (f := en) (Finset.mem_range.2 (Nat.lt_succ_of_le hik))
          have h3 := local_it u A (i :: s) δ (i :: s) List.suffix_rfl hi1
          exact hB2 i (it_mono _ _ hf (it_T_mono u (cut i) δ h3))
      exact key α le_rfl
    · refine T_subset_it _ _ lt1 (Or.inr (Filter.univ_mem' fun i => ?_))
      have h1 : f i + 1 ≤ α := Order.add_one_le_of_lt (flt i)
      exact it_mono _ _ h1 (it_T_mono u (subset_iUnion B i) _ (hB3 i))

/-- A countable dense subgroup for which the iterates of the adherence do not stop before any countable
ordinal. -/
theorem long_chains : ∃ M : AddSubgroup bZ, (M : Set bZ).Countable ∧ Dense (M : Set bZ) ∧
    (∀ g : ℤ, e g ∈ M → g = 0) ∧
    ∀ α : Ordinal.{0}, (Iio α).Countable → ∃ A : Set ℤ, it (D M) A α ≠ it (D M) A (α + 1) := by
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
  obtain ⟨M, hc, hd, hG, hD⟩ := adherence p pinj pt fun j => (n j : ℤ)
  let φ : List ℕ → ℤ := fun s => (n (k s) : ℤ)
  have φinj : Function.Injective φ := fun a b h => k.injective (n_injective h)
  have step : ∀ E : Set (List ℕ), D M (φ '' E) = φ '' (T u E) := by
    intro E
    have h1 : φ '' E = (fun m => (n m : ℤ)) '' (k '' E) := (image_image (fun m => (n m : ℤ)) k E).symm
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
  have iter : ∀ (E : Set (List ℕ)) (α : Ordinal.{0}), it (D M) (φ '' E) α = φ '' (it (T u) E α) := by
    intro E α
    induction α using WellFoundedLT.induction with
    | _ α ih =>
      rw [it_eq, it_eq, image_union, image_iUnion]
      congr 1
      refine iUnion_congr fun δ => ?_
      rw [image_iUnion]
      refine iUnion_congr fun h => ?_
      rw [ih δ h, step]
  refine ⟨M, hc, hd, hG, fun α hα => ?_⟩
  obtain ⟨A, _, h1, h2⟩ := tree u hu α hα []
  refine ⟨φ '' A, fun h => h1 ?_⟩
  rw [iter, iter] at h
  rw [φinj.image_injective h]
  exact h2

end RankOneFive
end PG
