import Mathlib
import LeanCheck.PGFourWords

/-!
# PGfour: P-points on arbitrary infinite abelian groups, and the number of ultrafilters (Lean check)

Scope. `PGfour.tex`, the two parts of Theorem 4.20 and Corollary 4.21 which `PGFourWords` leaves open.

* `ppoint_group_all` : Theorem 4.20(c), sufficiency, with no countability hypothesis on `G`;
* `three_of` : Corollary 4.21 for every infinite abelian group, for one sparse sequence and one free ultrafilter
  on `ℕ` which is not a P-point;
* `continuum_many` : Corollary 4.21 with the number: there are at least `2 ^ 𝔠` such ultrafilters.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise
open PG.Strict PG.NoCoreAll PG.PPoint

namespace PG
namespace UncountFour

open WordsFour

variable {G : Type} [AddCommGroup G]

theorem sig_map (H : AddSubgroup G) (s : ℕ → Ultrafilter H) (l : List (Bool × ℕ)) :
    sig (fun n => (s n).map (Subtype.val : H → G)) l = Filter.map (Subtype.val : H → G) (sig s l) := by
  have hl : ∀ c : Bool × ℕ, letter (fun n => (s n).map (Subtype.val : H → G)) c
      = Filter.map (Subtype.val : H → G) (letter s c) := by
    intro c
    unfold letter
    split_ifs
    · rfl
    · rw [Ultrafilter.coe_map, Filter.map_map, Filter.map_map]
      rfl
  induction l with
  | nil => simp [sig]
  | cons c l ih =>
    show Filter.map₂ (· + ·) _ _ = Filter.map _ (Filter.map₂ (· + ·) _ _)
    rw [hl c, ih]
    exact (Filter.map_map₂_distrib (n := (Subtype.val : H → G)) (m := fun a b : H => a + b)
      (m' := fun a b : G => a + b) (n₁ := (Subtype.val : H → G)) (n₂ := (Subtype.val : H → G))
      (fun _ _ => rfl)).symm

theorem vic_iff (s : ℕ → Ultrafilter G) (A : Set G) : Vic s A ↔ ∀ l, A ∈ sig s l := by
  constructor
  · intro h l
    exact Filter.mem_iff_ultrafilter.2 fun q hq => h q ⟨l, hq⟩
  · rintro h q ⟨l, hl⟩
    exact hl (h l)

/-- The open sets of the modification, read through a subgroup which carries the generators. -/
theorem open_iff (H : AddSubgroup G) (s : ℕ → Ultrafilter H) (O : Set G) :
    IsOpenMod' (fun n => (s n).map (Subtype.val : H → G)) O ↔
      ∀ g : G, IsOpenMod' s {h : H | g + (h : G) ∈ O} := by
  constructor
  · intro hO g h hh
    refine (vic_iff _ _).2 fun l => ?_
    have h1 := (vic_iff _ _).1 (hO (g + (h : G)) hh) l
    rw [sig_map] at h1
    refine Filter.mem_of_superset h1 fun z hz => ?_
    have hz' : g + (h : G) + (z : G) ∈ O := hz
    show g + ((h + z : H) : G) ∈ O
    rwa [AddSubgroup.coe_add, ← add_assoc]
  · intro hO y hy
    refine (vic_iff _ _).2 fun l => ?_
    have h0 : (0 : H) ∈ {h : H | y + (h : G) ∈ O} := by simpa using hy
    have h1 := (vic_iff _ _).1 (hO y 0 h0) l
    rw [sig_map]
    refine Filter.mem_map.2 (Filter.mem_of_superset h1 fun z hz => ?_)
    have hz' : y + ((0 + z : H) : G) ∈ O := hz
    simpa using hz'

/-- A group topology on a subgroup extends to one on the group in which the subgroup is open. -/
theorem extend (H : AddSubgroup G) (tH : TopologicalSpace H) (htH : @IsTopologicalAddGroup H tH _) :
    ∃ t : TopologicalSpace G, @IsTopologicalAddGroup G t _ ∧
      ∀ O : Set G, IsOpen[t] O ↔ ∀ g : G, IsOpen[tH] {h : H | g + (h : G) ∈ O} := by
  letI : TopologicalSpace H := tH
  haveI : IsTopologicalAddGroup H := htH
  let B : AddGroupFilterBasis G := addGroupFilterBasisOfComm
    {S : Set G | ∃ V ∈ 𝓝 (0 : H), S = (Subtype.val : H → G) '' V}
    ⟨_, univ, Filter.univ_mem, rfl⟩
    (by
      rintro _ _ ⟨V, hV, rfl⟩ ⟨W, hW, rfl⟩
      exact ⟨_, ⟨V ∩ W, Filter.inter_mem hV hW, rfl⟩,
        subset_inter (image_mono inter_subset_left) (image_mono inter_subset_right)⟩)
    (by
      rintro _ ⟨V, hV, rfl⟩
      exact ⟨0, mem_of_mem_nhds hV, rfl⟩)
    (by
      rintro _ ⟨V, hV, rfl⟩
      obtain ⟨W, hW, hWW⟩ := exists_nhds_zero_half hV
      refine ⟨_, ⟨W, hW, rfl⟩, ?_⟩
      rintro _ ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
      exact ⟨a + b, hWW a ha b hb, rfl⟩)
    (by
      rintro _ ⟨V, hV, rfl⟩
      have h1 : (fun x : H => -x) ⁻¹' V ∈ 𝓝 (0 : H) := by
        have h2 : Tendsto (fun x : H => -x) (𝓝 0) (𝓝 0) := by
          simpa using (continuous_neg.tendsto (0 : H))
        exact h2 hV
      refine ⟨_, ⟨_, h1, rfl⟩, ?_⟩
      rintro _ ⟨a, ha, rfl⟩
      exact ⟨-a, ha, rfl⟩)
  refine ⟨B.topology, B.isTopologicalAddGroup, fun O => ?_⟩
  have key : ∀ y : G, O ∈ @nhds G B.topology y ↔ {h : H | y + (h : G) ∈ O} ∈ 𝓝 (0 : H) := by
    intro y
    rw [(B.nhds_hasBasis y).mem_iff]
    constructor
    · rintro ⟨_, ⟨V, hV, rfl⟩, hsub⟩
      exact Filter.mem_of_superset hV fun h hh => hsub ⟨(h : G), ⟨h, hh, rfl⟩, rfl⟩
    · intro h
      refine ⟨_, ⟨_, h, rfl⟩, ?_⟩
      rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      exact ha
  have shift : ∀ h : H, ∀ S : Set H, S ∈ 𝓝 h ↔ (fun z => h + z) ⁻¹' S ∈ 𝓝 (0 : H) := by
    intro h S
    rw [← map_add_left_nhds_zero h]
    rfl
  rw [@isOpen_iff_mem_nhds G B.topology O]
  constructor
  · intro hO g
    refine isOpen_iff_mem_nhds.2 fun h hh => (shift h _).2 ?_
    have h1 := (key _).1 (hO _ hh)
    refine Filter.mem_of_superset h1 fun z hz => ?_
    have hz' : g + (h : G) + (z : G) ∈ O := hz
    show g + ((h + z : H) : G) ∈ O
    rwa [AddSubgroup.coe_add, ← add_assoc]
  · intro hO y hy
    refine (key y).2 ((hO y).mem_nhds ?_)
    simpa using hy

/-- Theorem 4.20(c), sufficiency, for every abelian group. -/
theorem ppoint_group_all (D : Data G) (h : IsPPoint (u D)) :
    ∃ t : TopologicalSpace G, @IsTopologicalAddGroup G t _ ∧
      ∀ O : Set G, IsOpen[t] O ↔ IsOpenMod (genFam (Sel.ultraGen (range (s D)))) O := by
  classical
  set H : AddSubgroup G := (LinearMap.range (Finsupp.linearCombination ℤ (wx D))).toAddSubgroup with hH
  have hmem : ∀ m, wx D m ∈ H := fun m => ⟨Finsupp.single m 1, by simp⟩
  have hcount : Countable H := by
    have h1 : Function.Surjective (fun c : ℕ →₀ ℤ =>
        (⟨Finsupp.linearCombination ℤ (wx D) c, ⟨c, rfl⟩⟩ : H)) := by
      rintro ⟨x, c, rfl⟩
      exact ⟨c, rfl⟩
    exact h1.countable
  have hr : Set.range (Subtype.val : H → G) ∈ u D := by
    refine Ultrafilter.mem_map.2 (Filter.univ_mem' fun m => ?_)
    exact ⟨⟨wx D m, hmem m⟩, rfl⟩
  set uH : Ultrafilter H := (u D).comap Subtype.val_injective hr with huH
  have hmap : uH.map Subtype.val = u D := by
    apply Ultrafilter.coe_injective
    rw [Ultrafilter.coe_map, huH, Ultrafilter.coe_comap]
    exact Filter.map_comap_of_mem hr
  have hP : IsPPoint uH := (PG.TopFour.ppoint_map_iff uH _ Subtype.val_injective).1 (by rw [hmap]; exact h)
  have hinf : Infinite H := by
    by_contra hfin
    rw [not_infinite_iff_finite] at hfin
    obtain ⟨a, _, ha⟩ := Ultrafilter.eq_pure_of_finite_mem (f := uH) Set.finite_univ Filter.univ_mem
    exact hP.1 a ha
  obtain ⟨_⟩ := nonempty_denumerable H
  obtain ⟨tH, htH, hopen, _, _⟩ := ppoint_modification (Denumerable.eqv H).symm (fun _ : Unit => uH) (fun _ => hP)
  have hrange : Set.range (fun _ : Unit => uH) = Set.range (fun _ : ℕ => uH) := by
    rw [Set.range_const, Set.range_const]
  obtain ⟨t, ht, hT⟩ := extend H tH htH
  have hs : (fun n : ℕ => ((fun _ : ℕ => uH) n).map (Subtype.val : H → G)) = s D := by
    funext n
    exact hmap
  refine ⟨t, ht, fun O => ?_⟩
  rw [hT, ← isOpenMod'_iff, ← hs, open_iff]
  refine forall_congr' fun g => ?_
  rw [hopen, hrange, isOpenMod'_iff]

/-! ## Corollary 4.21 -/

/-- The data of a sparse sequence and a free ultrafilter on its indices. -/
noncomputable def single (y : ℕ → G) (hy : Sparse y) (R : ℕ)
    (hR : ∀ d : ℕ →₀ ℤ, (∀ i, i ≤ R → d i = 0) → (∀ i, |d i| ≤ (2 : ℕ) * 2 ^ i) → PG.NoCoreAll.val y d = 0 →
      ∀ i, d i • y i = 0)
    (w : Ultrafilter ℕ) (hw : ∀ a, w ≠ pure a) : Data G :=
  have hsingle : ∀ m : ℕ, (Finsupp.single m (1 : ℤ)).support = {m} := fun m =>
    Finsupp.support_single m one_ne_zero
  { y := y
    R := max R 1
    j := 1
    K := 1
    hKR := Nat.one_le_two_pow
    hR := fun d h1 h2 h3 => hR d (fun i hi => h1 i (le_trans hi (le_max_left _ _)))
      (fun i => by exact_mod_cast h2 i) h3
    cm := fun m => Finsupp.single m 1
    cm_ne := fun m => by rw [hsingle]; exact Finset.singleton_nonempty m
    cm_card := fun m => by rw [hsingle]; simp
    cm_bound := fun m i => by
      rw [Finsupp.single_apply]
      split_ifs <;> simp
    cm_term := fun m i hi => by
      rw [hsingle, Finset.mem_singleton] at hi
      subst hi
      simpa using hy.ne i
    w := w
    hw := hw
    hfar := fun N => by
      have h : ((Set.Iic N)ᶜ : Set ℕ) ∈ w :=
        Ultrafilter.compl_mem_iff_notMem.2 (PG.TopFour.not_mem_of_finite hw (Set.finite_Iic N))
      refine Filter.mem_of_superset h fun m hm i hi => ?_
      rw [hsingle, Finset.mem_singleton] at hi
      subst hi
      exact not_le.1 hm }

/-- The properties of Corollary 4.21 for an ultrafilter `v` on `G`. -/
def Three (v : Ultrafilter G) : Prop :=
  (∀ g : G, (pure g : Filter G) ∈ genFam (Sel.ultraGen (range (fun _ : ℕ => v))) → g = 0) ∧
  (∀ σ : TopologicalSpace G, KMem (genFam (Sel.ultraGen (range (fun _ : ℕ => v)))) σ →
    ({0} : Set G) ∈ @nhds G σ 0) ∧
  (∃ A : Set G, Vic (fun _ : ℕ => v) A ∧ ∀ O ⊆ A, (0 : G) ∈ O → ¬ IsOpenMod' (fun _ : ℕ => v) O) ∧
  ¬ ∃ t : TopologicalSpace G, @IsTopologicalAddGroup G t _ ∧
    ∀ O : Set G, IsOpen[t] O ↔ IsOpenMod (genFam (Sel.ultraGen (range (fun _ : ℕ => v)))) O

theorem three_of_data (D : Data G) (ℓ : ℕ → ℕ) (hℓ : ∀ m, ℓ m ∈ (D.cm m).support) (hinj : Set.InjOn ℓ Set.univ)
    (hnp : ¬ IsPPoint (u D)) : Three (u D) := by
  refine ⟨unique_limits D, coreflection_discrete D, strict D, ?_⟩
  rintro ⟨t, ht, hopen⟩
  obtain ⟨O, h0, hO, hno⟩ := not_ppoint_not_group D ℓ hℓ Set.univ Filter.univ_mem hinj hnp
  have hOt : IsOpen[t] O := (hopen O).2 ((isOpenMod'_iff (s D) O).1 hO)
  have hunhds : (u D : Filter G) ≤ @nhds G t 0 := by
    intro U hU
    obtain ⟨V, hVU, hVo, h0V⟩ := (@mem_nhds_iff G t 0 U).1 hU
    have hV' : IsOpenMod' (s D) V := (isOpenMod'_iff (s D) V).2 ((hopen V).1 hVo)
    have h1 := hV' 0 h0V (u D) (u_null D)
    refine Filter.mem_of_superset h1 fun z hz => hVU ?_
    simpa using hz
  exact hno t ht hunhds (@IsOpen.mem_nhds G t 0 O hOt h0)

/-- Corollary 4.21 for the terms of a sparse sequence in any abelian group; `y` is moreover one-to-one beyond
some index, so that different `w` give different ultrafilters. -/
theorem three_of (y : ℕ → G) (hy : Sparse y) :
    ∃ N : ℕ, Set.InjOn y (Set.Ioi N) ∧
      ∀ w : Ultrafilter ℕ, (∀ a, w ≠ pure a) → ¬ IsPPoint w → Three (w.map y) := by
  classical
  obtain ⟨R, hR⟩ := hy.digits 2
  have hsingle : ∀ m : ℕ, (Finsupp.single m (1 : ℤ)).support = {m} := fun m =>
    Finsupp.support_single m one_ne_zero
  have hwx : ∀ (w : Ultrafilter ℕ) (hw : ∀ a, w ≠ pure a), wx (single y hy R hR w hw) = y := by
    intro w hw
    funext m
    show PG.NoCoreAll.val y (Finsupp.single m 1) = y m
    rw [val_single, one_smul]
  have hv : (pure 0 : Ultrafilter ℕ) = pure 0 := rfl
  refine ⟨max R 1, ?_, fun w hw hnpw => ?_⟩
  · obtain ⟨w, hw, _⟩ := exists_not_ppoint
    intro m hm m' hm' h
    set D := single y hy R hR w hw with hD
    have hfar : ∀ k, max R 1 < k → k ∈ far D D.R := by
      intro k hk i hi
      have hi' : i ∈ (Finsupp.single k (1 : ℤ)).support := hi
      rw [hsingle, Finset.mem_singleton] at hi'
      subst hi'
      exact hk
    have h1 := uniq D (adm_cm D m (hfar m hm)) (adm_cm D m' (hfar m' hm')) (by
      show wx D m = wx D m'
      rw [hwx]
      exact h)
    have h2 : (Finsupp.single m (1 : ℤ)).support = (Finsupp.single m' (1 : ℤ)).support := h1
    rw [hsingle, hsingle] at h2
    exact Finset.singleton_injective h2
  · set D := single y hy R hR w hw with hD
    have hℓ : ∀ m, (fun m => m) m ∈ (D.cm m).support := fun m => by
      show m ∈ (Finsupp.single m (1 : ℤ)).support
      rw [hsingle]
      exact Finset.mem_singleton_self m
    have hinj : Set.InjOn (fun m : ℕ => m) Set.univ := Function.injective_id.injOn
    have hnp : ¬ IsPPoint (u D) := by
      obtain ⟨A, hAw, _, hAfar, hpriv⟩ := private_set D (fun m => m) hℓ Set.univ Filter.univ_mem hinj
      exact fun h => hnpw ((ppoint_u_iff D (fun m => m) hℓ A hAw hAfar hpriv).1 h)
    have hu : u D = w.map y := by
      show w.map (wx D) = w.map y
      rw [hwx]
    rw [← hu]
    exact three_of_data D (fun m => m) hℓ hinj hnp

/-! ## The number of ultrafilters -/

/-- A countable set carries `2 ^ 𝔠` free ultrafilters (an independent family of `𝔠` sets). -/
theorem many_free : ∃ Φ : Set (Set ℕ) → Ultrafilter ℕ, Function.Injective Φ ∧ ∀ S a, Φ S ≠ pure a := by
  classical
  let X := Σ n : ℕ, Set (Set (Fin n))
  let tr : (n : ℕ) → Set ℕ → Set (Fin n) := fun n a => {i | (i : ℕ) ∈ a}
  let A : Set ℕ → Set X := fun a => {p | tr p.1 a ∈ p.2}
  let B : Set (Set ℕ) → Set ℕ → Set X := fun S a => if a ∈ S then A a else (A a)ᶜ
  have inf : ∀ (S : Set (Set ℕ)) (T : Finset (Set ℕ)), (⋂ a ∈ T, B S a).Infinite := by
    intro S T
    have sepf : ∀ q : Set ℕ × Set ℕ, ∃ i : ℕ, q.1 ≠ q.2 → ¬ (i ∈ q.1 ↔ i ∈ q.2) := by
      intro q
      by_cases h : q.1 = q.2
      · exact ⟨0, fun h' => absurd h h'⟩
      · obtain ⟨i, hi⟩ := not_forall.1 (fun h' => h (Set.ext h'))
        exact ⟨i, fun _ => hi⟩
    choose f hf using sepf
    set N0 := (T ×ˢ T).sup f + 1 with hN0
    have point : ∀ M : ℕ, ∃ p ∈ ⋂ a ∈ T, B S a, M ≤ p.1 := by
      intro M
      set n := max M N0 with hn
      refine ⟨⟨n, {t | ∃ a ∈ T, a ∈ S ∧ t = tr n a}⟩, ?_, le_max_left _ _⟩
      refine Set.mem_iInter₂.2 fun a ha => ?_
      have key : tr n a ∈ {t | ∃ b ∈ T, b ∈ S ∧ t = tr n b} ↔ a ∈ S := by
        constructor
        · rintro ⟨b, hb, hbS, he⟩
          by_cases hab : a = b
          · rw [hab]; exact hbS
          · exfalso
            have h1 : f (a, b) ≤ (T ×ˢ T).sup f := Finset.le_sup (Finset.mk_mem_product ha hb)
            have h2 : f (a, b) < n := lt_of_lt_of_le (Nat.lt_succ_of_le h1) (le_max_right _ _)
            have h3 := Set.ext_iff.1 he ⟨f (a, b), h2⟩
            exact hf (a, b) hab h3
        · exact fun h => ⟨a, ha, h, rfl⟩
      show _ ∈ (if a ∈ S then A a else (A a)ᶜ)
      split_ifs with h
      · exact key.2 h
      · exact fun h' => h (key.1 h')
    intro hfin
    obtain ⟨M, hM⟩ := (hfin.image Sigma.fst).bddAbove
    obtain ⟨p, hp, hle⟩ := point (M + 1)
    have := hM ⟨p, hp, rfl⟩
    omega
  have ex : ∀ S : Set (Set ℕ), ∃ v : Ultrafilter X, (∀ a, B S a ∈ v) ∧ (v : Filter X) ≤ cofinite := by
    intro S
    let F : Finset (Set ℕ) → Filter X := fun T => cofinite ⊓ 𝓟 (⋂ a ∈ T, B S a)
    have hdir : Directed (· ≥ ·) F := by
      intro T U
      refine ⟨T ∪ U, ?_, ?_⟩
      · exact inf_le_inf_left _ (principal_mono.2 (Set.biInter_subset_biInter_left fun a ha =>
          Finset.mem_union_left _ ha))
      · exact inf_le_inf_left _ (principal_mono.2 (Set.biInter_subset_biInter_left fun a ha =>
          Finset.mem_union_right _ ha))
    have hne : (⨅ T, F T).NeBot :=
      iInf_neBot_of_directed' hdir fun T => (inf S T).cofinite_inf_principal_neBot
    haveI := hne
    refine ⟨Ultrafilter.of (⨅ T, F T), fun a => ?_, ?_⟩
    · refine Ultrafilter.of_le _ (Filter.mem_iInf_of_mem {a} (Filter.mem_inf_of_right ?_))
      refine Filter.mem_principal.2 ?_
      simp
    · exact le_trans (Ultrafilter.of_le _) (le_trans (iInf_le F ∅) inf_le_left)
  choose v hv hcof using ex
  have vinj : Function.Injective v := by
    intro S S' h
    ext a
    have h1 := hv S a
    have h2 := hv S' a
    rw [← h] at h2
    obtain ⟨p, hp1, hp2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem h1 h2)
    have h3 : p ∈ (if a ∈ S then A a else (A a)ᶜ) := hp1
    have h4 : p ∈ (if a ∈ S' then A a else (A a)ᶜ) := hp2
    constructor
    · intro ha
      by_contra ha'
      simp only [ha, ↓reduceIte] at h3
      simp only [ha', ↓reduceIte] at h4
      exact h4 h3
    · intro ha'
      by_contra ha
      simp only [ha, ↓reduceIte] at h3
      simp only [ha', ↓reduceIte] at h4
      exact h3 h4
  have vfree : ∀ S p, v S ≠ pure p := by
    intro S p h
    have h1 : ({p}ᶜ : Set X) ∈ v S := hcof S (Set.finite_singleton p).compl_mem_cofinite
    rw [h] at h1
    exact h1 rfl
  haveI : Infinite X := Infinite.of_injective (fun n => (⟨n, ∅⟩ : X)) fun a b h => congrArg Sigma.fst h
  obtain ⟨_⟩ := nonempty_denumerable X
  let e : X ≃ ℕ := Denumerable.eqv X
  have emap : Function.Injective (Ultrafilter.map e) := fun a b h => by
    have := congrArg (Ultrafilter.map e.symm) h
    simpa [Ultrafilter.map_map] using this
  refine ⟨fun S => (v S).map e, fun S S' h => vinj (emap h), fun S a h => ?_⟩
  refine vfree S (e.symm a) (emap ?_)
  rw [show Ultrafilter.map e (v S) = pure a from h, Ultrafilter.map_pure, e.apply_symm_apply]

/-- There are `2 ^ 𝔠` free ultrafilters on `ℕ` which are not P-points. -/
theorem many_not_ppoint : ∃ Φ : Set (Set ℕ) → Ultrafilter ℕ,
    Function.Injective Φ ∧ ∀ S, (∀ a, Φ S ≠ pure a) ∧ ¬ IsPPoint (Φ S) := by
  classical
  obtain ⟨Ψ, hinj, hfree⟩ := many_free
  obtain ⟨v, hv, _⟩ := exists_not_ppoint
  let pr : Ultrafilter ℕ → Ultrafilter ℕ := fun w => v.bind fun n => w.map (Nat.pair n)
  have mem : ∀ (w : Ultrafilter ℕ) (S : Set ℕ), S ∈ pr w ↔ {n | {m | Nat.pair n m ∈ S} ∈ w} ∈ v :=
    fun w S => Iff.rfl
  have nofin : ∀ (w : Ultrafilter ℕ), (∀ a, w ≠ pure a) → ∀ s : Set ℕ, s.Finite → s ∉ w :=
    fun w hw s hs => PG.TopFour.not_mem_of_finite hw hs
  refine ⟨fun S => pr (Ψ S), fun S S' h => hinj ?_, fun S => ⟨fun k h => ?_, fun hP => ?_⟩⟩
  · by_contra hne
    obtain ⟨B, hB, hB'⟩ : ∃ B : Set ℕ, B ∈ Ψ S ∧ B ∉ Ψ S' := by
      by_contra hc
      push Not at hc
      exact hne (Ultrafilter.coe_le_coe.1 (fun T hT => hc T hT)).symm
    have h1 : {k : ℕ | (Nat.unpair k).2 ∈ B} ∈ pr (Ψ S) := by
      refine (mem _ _).2 (Filter.univ_mem' fun n => ?_)
      show {m | Nat.pair n m ∈ {k : ℕ | (Nat.unpair k).2 ∈ B}} ∈ Ψ S
      simpa [Nat.unpair_pair] using hB
    have h' : pr (Ψ S) = pr (Ψ S') := h
    rw [h', mem] at h1
    obtain ⟨n, hn⟩ := Ultrafilter.nonempty_of_mem h1
    apply hB'
    have hn' : {m | Nat.pair n m ∈ {k : ℕ | (Nat.unpair k).2 ∈ B}} ∈ Ψ S' := hn
    simpa [Nat.unpair_pair] using hn'
  · have h1 : ({k} : Set ℕ) ∈ pr (Ψ S) := by
      have h' : pr (Ψ S) = pure k := h
      rw [h']
      exact rfl
    rw [mem] at h1
    obtain ⟨n, hn⟩ := Ultrafilter.nonempty_of_mem h1
    have hfin : {m | Nat.pair n m ∈ ({k} : Set ℕ)}.Finite := by
      refine (Set.finite_singleton (Nat.unpair k).2).subset fun m hm => ?_
      have hm' : Nat.pair n m = k := hm
      rw [← hm']
      simp [Nat.unpair_pair]
    exact nofin _ (hfree S) _ hfin hn
  · obtain ⟨C, hC, hCfin⟩ := hP.2 (fun k => (Nat.unpair k).1) (fun c hc => by
      rw [mem] at hc
      have h1 : ({c} : Set ℕ) ∈ v := by
        refine Filter.mem_of_superset hc fun n hn => ?_
        obtain ⟨m, hm⟩ := Ultrafilter.nonempty_of_mem hn
        have hm' : (Nat.unpair (Nat.pair n m)).1 = c := hm
        simpa [Nat.unpair_pair] using hm'
      exact PG.TopFour.not_mem_of_finite hv (Set.finite_singleton c) h1)
    rw [mem] at hC
    obtain ⟨n, hn⟩ := Ultrafilter.nonempty_of_mem hC
    have hinf : {m | Nat.pair n m ∈ C}.Infinite := fun hf => nofin _ (hfree S) _ hf hn
    have h1 : (Nat.pair n '' {m | Nat.pair n m ∈ C}).Infinite :=
      hinf.image (fun a _ b _ hab => (Nat.pair_eq_pair.1 hab).2)
    refine h1 ((hCfin n).subset ?_)
    rintro _ ⟨m, hm, rfl⟩
    exact ⟨hm, by simp [Nat.unpair_pair]⟩

/-- Corollary 4.21: every infinite abelian group carries at least `2 ^ 𝔠` such ultrafilters. -/
theorem continuum_many (G : Type) [AddCommGroup G] [Infinite G] :
    (2 : Cardinal) ^ Cardinal.continuum ≤ Cardinal.mk {v : Ultrafilter G | Three v} := by
  classical
  obtain ⟨y, hy⟩ := exists_sparse G
  obtain ⟨N, hinjy, h3⟩ := three_of y hy
  obtain ⟨Φ, hinj, hΦ⟩ := many_not_ppoint
  let F : Set (Set ℕ) → {v : Ultrafilter G | Three v} := fun S => ⟨(Φ S).map y, h3 _ (hΦ S).1 (hΦ S).2⟩
  have hF : Function.Injective F := by
    intro S S' h
    apply hinj
    have h' : (Φ S).map y = (Φ S').map y := congrArg Subtype.val h
    have big : ∀ T, Set.Ioi N ∈ Φ T := by
      intro T
      have h1 : (Set.Iic N)ᶜ ∈ Φ T :=
        Ultrafilter.compl_mem_iff_notMem.2 (PG.TopFour.not_mem_of_finite (hΦ T).1 (Set.finite_Iic N))
      rwa [Set.compl_Iic] at h1
    refine Ultrafilter.coe_le_coe.1 (fun T hT => ?_)
    have h1 : y '' (T ∩ Set.Ioi N) ∈ (Φ S').map y → T ∈ Φ S := by
      intro h2
      rw [← h'] at h2
      have h3' : y ⁻¹' (y '' (T ∩ Set.Ioi N)) ∈ Φ S := Ultrafilter.mem_map.1 h2
      refine Filter.mem_of_superset (Filter.inter_mem h3' (big S)) ?_
      rintro m ⟨⟨m', ⟨hm'T, hm'N⟩, he⟩, hmN⟩
      rwa [hinjy hm'N hmN he] at hm'T
    apply h1
    refine Ultrafilter.mem_map.2 (Filter.mem_of_superset (Filter.inter_mem hT (big S')) fun m hm => ?_)
    exact ⟨m, hm, rfl⟩
  have h1 := Cardinal.mk_le_of_injective hF
  have h2 : Cardinal.mk (Set (Set ℕ)) = (2 : Cardinal) ^ Cardinal.continuum := by
    rw [Cardinal.mk_set, Cardinal.mk_set, Cardinal.mk_nat, Cardinal.two_power_aleph0]
  rwa [h2] at h1

end UncountFour
end PG
