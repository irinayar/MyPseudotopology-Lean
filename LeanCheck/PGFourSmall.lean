import Mathlib
import LeanCheck.PGFourStrict
import LeanCheck.PGFourContinuum
import LeanCheck.PGFourDense
import LeanCheck.PGFourSubgroupIdeal
import LeanCheck.PGFourBohrSub
import LeanCheck.PGFourPretopEx
import LeanCheck.PGFourCoreflection
import LeanCheck.PGFourAllGroups
import LeanCheck.PGFourCoref

/-!
# PGfour: smaller statements and clauses (Lean check)

Scope. Statements of `PGfour.tex` which the earlier modules leave open.

* `not_nhds_of_escape`, `strict_of_large'` : the step after Proposition 4.15, from the set `A` to the strictness,
  and its use in Theorem 4.16;
* `no_seq`, `no_countable_base`, `strict_of_seq` : Corollary 4.8, with the existence of the set `B₀` of Theorem 4.7
  in every infinite set as a hypothesis, as it is quoted in the article;
* `length_example` : Remark 4.13;
* `not_countably_generated`, `not_countably_tight` : the two clauses of Proposition 5.3;
* `nocore_countably_generated`, `nocore_countable_base`, `allgroups_countably_generated`,
  `allgroups_countable_base` : the countability clauses of Theorems 5.7 and 5.9;
* `nocore_no_minimal` : Proposition 5.10(b) for the pair of Theorem 5.7;
* `rational_usual` : Corollary 5.13(b);
* `discrete_of_finite_subgroups`, `prufer_proper_finite` : Remark 5.14;
* `bohr_induced` : the topology induced by the Bohr topology on a subgroup is the Bohr topology of the subgroup
  (used in Proposition 5.19).

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise

namespace PG
namespace SmallFour

/-! ## From the set `A` to the strictness -/

section Step
attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup
open PG.Strict

variable {G : Type} [AddCommGroup G]

theorem not_nhds_of_escape (s : ℕ → Ultrafilter G)
    (hnp : ∃ p : Ultrafilter G, (∀ A, Vic s A → A ∈ p) ∧ ¬ Null s p)
    (A : Set G) (hA : ∀ x : G, x ≠ 0 → ¬ Vic s {y | x + y ∈ A}) :
    ∀ O ⊆ A, (0 : G) ∈ O → ¬ IsOpenMod' s O := by
  intro O hOA h0 hopen
  have only : ∀ y ∈ O, y = 0 := by
    intro y hy
    by_contra hne
    exact hA y hne fun q hq => Filter.mem_of_superset (hopen y hy q hq) fun z hz => hOA hz
  obtain ⟨p, hp, hpn⟩ := hnp
  have h1 : {z : G | (0 : G) + z ∈ O} ∈ p := hp _ (hopen 0 h0)
  have h2 : ({0} : Set G) ∈ p := Filter.mem_of_superset h1 fun z hz => by
    have := only _ hz
    simpa using this
  obtain ⟨a, ha, hpa⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton (0 : G)) h2
  rw [Set.mem_singleton_iff] at ha
  rw [ha] at hpa
  exact hpn (hpa ▸ null_zero s)

/-- Theorem 4.16 with its last assertion. -/
theorem strict_of_large' [Countable G] [Infinite G] (s : ℕ → Ultrafilter G)
    (hsep : ∀ x : G, x ≠ 0 → ∃ A, Vic s A ∧ ∀ a ∈ A, x + a ∉ A)
    (Δ : Set (Ultrafilter G)) (hideal : ∀ q p : Ultrafilter G, p ∈ Δ → q + p ∈ Δ)
    (hbog : ∀ p ∈ Δ, ∀ E ∈ p, PG.Groups.dsum E ∈ comap (PG.Bohr.iota (G := G)) (𝓝 0))
    (hmeet : ∃ p ∈ Δ, ∀ A, Vic s A → A ∈ p)
    (hnp : ∃ p : Ultrafilter G, (∀ A, Vic s A → A ∈ p) ∧ ¬ Null s p) :
    ∃ A, Vic s A ∧ (∀ x : G, x ≠ 0 → ¬ Vic s {y | x + y ∈ A}) ∧
      ∀ O ⊆ A, (0 : G) ∈ O → ¬ IsOpenMod' s O := by
  obtain ⟨A, hA, hesc⟩ := PG.Dense.strict_of_large s hsep Δ hideal hbog hmeet hnp
  exact ⟨A, hA, hesc, not_nhds_of_escape s hnp A hesc⟩

end Step

/-! ## Corollary 4.8 -/

section VicSeq
open PG.Sel Cardinal

variable {G : Type*} [AddCommGroup G]
variable {K : Type*} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
variable (e : G →+ K) (S : Set (Ultrafilter G)) (hS : Cardinal.mk S < continuum)
  (hH : ∀ b : G, b ≠ 0 → (pure b : Filter G) ∉ genFam (ultraGen S))
  (hex : ∀ A : Set G, A.Infinite → (0 : G) ∉ A → ∃ B0 ⊆ A, B0.Infinite ∧
    ∀ C1 ⊆ B0, ∀ C2 ⊆ B0, Disjoint C1 C2 → Disjoint (closure (e '' C1)) (closure (e '' C2)))
include hS hH hex

/-- (a): no sequence of distinct points converges in the pretopological modification. -/
theorem no_seq (b : ℕ → G) (hb : Function.Injective b) (x : G) :
    ¬ ∀ A ∈ sSup (genFam (ultraGen S)), ∀ᶠ n in atTop, b n - x ∈ A := by
  intro h
  have hinj : Function.Injective (fun n => b n - x) := fun m n hmn => hb (sub_left_injective hmn)
  set A0 : Set G := range (fun n => b n - x) \ {0} with hA0
  have hA0inf : A0.Infinite := (Set.infinite_range_of_injective hinj).sdiff (Set.finite_singleton 0)
  obtain ⟨B0, hB0A, hB0, hsep⟩ := hex A0 hA0inf (fun h0 => h0.2 rfl)
  obtain ⟨B, hBB0, hBinf, hB⟩ := PG.Continuum.vicinity_no_sequence e S hS hH B0 hB0
    (fun h0 => (hB0A h0).2 rfl) hsep
  have h1 := h Bᶜ (Filter.mem_sSup.2 hB)
  rw [← Nat.cofinite_eq_atTop, Filter.eventually_cofinite] at h1
  refine hBinf ((h1.image fun n => b n - x).subset fun z hz => ?_)
  obtain ⟨n, hn⟩ := (hB0A (hBB0 hz)).1
  exact ⟨n, fun hc => hc (by rw [show b n - x = z from hn]; exact hz), hn⟩

/-- (b): if `{0}` is not a vicinity set, the vicinity filter has no countable base. -/
theorem no_countable_base (h0 : ({0} : Set G) ∉ sSup (genFam (ultraGen S))) :
    ¬ ∃ W : ℕ → Set G, (∀ n, W n ∈ sSup (genFam (ultraGen S))) ∧
      ∀ A ∈ sSup (genFam (ultraGen S)), ∃ n, W n ⊆ A := by
  classical
  rintro ⟨W, hW, hbase⟩
  set V : Filter G := sSup (genFam (ultraGen S)) with hV
  have down : ∀ F N : Filter G, F.NeBot → F ≤ N → N ∈ genFam (ultraGen S) → F ∈ genFam (ultraGen S) :=
    fun F N hF hle hN => ⟨hF, fun U hU => hN.2 U (le_trans hU hle)⟩
  have compl : ∀ c : G, c ≠ 0 → ({c}ᶜ : Set G) ∈ V := by
    intro c hc
    refine Filter.mem_sSup.2 fun N hN => ?_
    by_contra h
    have hle : (pure c : Filter G) ≤ N := by
      intro s hs
      by_contra hcs
      exact h (Filter.mem_of_superset hs fun z hz hzc => hcs (by
        rw [Set.mem_singleton_iff] at hzc
        exact hzc ▸ hz))
    exact hH c hc (down _ _ pure_neBot hle hN)
  have infv : ∀ A ∈ V, A.Infinite := by
    intro A hA hfin
    apply h0
    have h1 : (⋂ c ∈ A \ {0}, ({c}ᶜ : Set G)) ∈ V :=
      (Filter.biInter_mem (hfin.sdiff)).2 fun c hc => compl c hc.2
    refine Filter.mem_of_superset (Filter.inter_mem hA h1) fun z hz => ?_
    by_contra hz0
    exact (Set.mem_iInter₂.1 hz.2 z ⟨hz.1, hz0⟩) rfl
  let W' : ℕ → Set G := fun n => ⋂ i ∈ Finset.range (n + 1), W i
  have hW' : ∀ n, W' n ∈ V := fun n => (Filter.biInter_finset_mem _).2 fun i _ => hW i
  have pick : ∀ (n : ℕ) (F : Finset G), ∃ z, z ∈ W' n ∧ z ∉ F := by
    intro n F
    obtain ⟨z, hz⟩ := ((infv _ (hW' n)).sdiff F.finite_toSet).nonempty
    exact ⟨z, hz.1, hz.2⟩
  choose p hp using pick
  let F : ℕ → Finset G := fun n => Nat.rec ∅ (fun k Fk => insert (p k Fk) Fk) n
  let b : ℕ → G := fun n => p n (F n)
  have Fsucc : ∀ n, F (n + 1) = insert (b n) (F n) := fun n => rfl
  have Fmono : Monotone F := monotone_nat_of_le_succ fun n => by
    rw [Fsucc]
    exact Finset.subset_insert _ _
  have binj : Function.Injective b := by
    have key : ∀ m n, m < n → b m ≠ b n := by
      intro m n hmn h
      have h1 : b m ∈ F n := Fmono (Nat.succ_le_of_lt hmn) (by rw [Fsucc]; exact Finset.mem_insert_self _ _)
      rw [h] at h1
      exact (hp n (F n)).2 h1
    intro m n h
    rcases lt_trichotomy m n with h' | h' | h'
    · exact absurd h (key m n h')
    · exact h'
    · exact absurd h.symm (key n m h')
  refine no_seq e S hS hH hex b binj 0 fun A hA => ?_
  obtain ⟨m, hm⟩ := hbase A hA
  refine Filter.eventually_atTop.2 ⟨m, fun n hn => ?_⟩
  rw [sub_zero]
  exact hm (Set.mem_iInter₂.1 (hp n (F n)).1 m (Finset.mem_range.2 (Nat.lt_succ_of_le hn)))

/-- (c): if a sequence of distinct points converges for the topological modification, then some vicinity set
contains no set which contains `0` and is open. -/
theorem strict_of_seq (b : ℕ → G) (hb : Function.Injective b) (x : G)
    (hconv : ∀ O, IsOpenMod (genFam (ultraGen S)) O → x ∈ O → ∀ᶠ n in atTop, b n ∈ O) :
    ∃ A ∈ sSup (genFam (ultraGen S)), ∀ O ⊆ A, (0 : G) ∈ O → ¬ IsOpenMod (genFam (ultraGen S)) O := by
  by_contra hno
  refine no_seq e S hS hH hex b hb x fun A hA => ?_
  obtain ⟨O, hOA, h0, hO⟩ : ∃ O, O ⊆ A ∧ (0 : G) ∈ O ∧ IsOpenMod (genFam (ultraGen S)) O := by
    by_contra h
    exact hno ⟨A, hA, fun O h1 h2 h3 => h ⟨O, h1, h2, h3⟩⟩
  have htr : IsOpenMod (genFam (ultraGen S)) {z | z - x ∈ O} := by
    intro y hy F hF hconvF
    have h1 : conv (genFam (ultraGen S)) (Filter.map (fun z => z - x) F) (y - x) := by
      unfold conv at hconvF ⊢
      rw [Filter.map_map]
      have : ((fun z => z - (y - x)) ∘ fun z => z - x) = fun z : G => z - y := by
        funext z
        simp
      rwa [this]
    exact hO (y - x) hy _ (hF.map _) h1
  refine (hconv _ htr (by simpa using h0)).mono fun n hn => hOA hn

end VicSeq

/-! ## Remark 4.13 -/

section Length
open PG.Strict

theorem length_example (s : ℕ → Ultrafilter (ℕ →₀ ZMod 2)) (hfree : ∀ i a, s i ≠ pure a)
    (hcoord : ∀ i k, {x : ℕ →₀ ZMod 2 | x k = 0} ∈ s i)
    (hlev : ∀ i, ∃ r, {x : ℕ →₀ ZMod 2 | x.support.card ≤ r} ∈ s i) :
    (∀ x : ℕ →₀ ZMod 2, x ≠ 0 → ∃ A, Vic s A ∧ ∀ a ∈ A, x + a ∉ A) ∧
    (∀ k, ¬ Vic s {x : ℕ →₀ ZMod 2 | x.support.card ≤ k}) ∧
    ∃ A, Vic s A ∧ (∀ x : ℕ →₀ ZMod 2, x ≠ 0 → ¬ Vic s {y | x + y ∈ A}) ∧
      ∀ O, IsOpenMod' s O → (0 : ℕ →₀ ZMod 2) ∈ O → ¬ O ⊆ A := by
  classical
  haveI : Infinite (ℕ →₀ ZMod 2) := Infinite.of_injective (fun n : ℕ => Finsupp.single n (1 : ZMod 2))
    (Finsupp.single_left_injective one_ne_zero)
  have neg_self : ∀ x : ℕ →₀ ZMod 2, -x = x := by
    intro x
    ext i
    simp [ZMod.neg_eq_self_mod_two]
  have sep : ∀ x : ℕ →₀ ZMod 2, x ≠ 0 → ∃ A, Vic s A ∧ ∀ a ∈ A, x + a ∉ A := by
    intro x hx
    obtain ⟨k, hk⟩ : ∃ k, x k ≠ 0 := by
      by_contra h
      push Not at h
      exact hx (Finsupp.ext h)
    set A : Set (ℕ →₀ ZMod 2) := {y | y k = 0} with hA
    have hsig : ∀ w, A ∈ sig s w := by
      intro w
      induction w with
      | nil =>
        show A ∈ (pure 0 : Filter (ℕ →₀ ZMod 2))
        exact Filter.mem_pure.2 (by simp [hA])
      | cons c w ih =>
        have hl : A ∈ letter s c := by
          unfold letter
          split_ifs
          · exact hcoord c.2 k
          · refine Filter.mem_map.2 (Filter.mem_of_superset (hcoord c.2 k) fun z hz => ?_)
            show (-z) k = 0
            rw [neg_self]
            exact hz
        refine Filter.mem_map₂_iff.2 ⟨A, hl, A, ih, ?_⟩
        rintro _ ⟨a, ha, b, hb, rfl⟩
        show (a + b) k = 0
        rw [Finsupp.add_apply, show a k = 0 from ha, show b k = 0 from hb, add_zero]
    refine ⟨A, fun q ⟨w, hw⟩ => hw (hsig w), fun a ha h => hk ?_⟩
    have h' : (x + a) k = 0 := h
    rwa [Finsupp.add_apply, show a k = 0 from ha, add_zero] at h'
  have unb : ∀ k, ¬ Vic s {x : ℕ →₀ ZMod 2 | x.support.card ≤ k} := by
    intro k hk
    obtain ⟨r, hr⟩ := hlev 0
    obtain ⟨j, hj⟩ : ∃ j, {x : ℕ →₀ ZMod 2 | x.support.card = j} ∈ s 0 := by
      have h1 : (⋃ j ∈ Set.Iic r, {x : ℕ →₀ ZMod 2 | x.support.card = j}) ∈ s 0 :=
        Filter.mem_of_superset hr fun x hx => Set.mem_biUnion (show x.support.card ∈ Set.Iic r from hx) rfl
      obtain ⟨j, _, hj⟩ := (Ultrafilter.finite_biUnion_mem_iff (Set.finite_Iic r)).1 h1
      exact ⟨j, hj⟩
    have hj0 : j ≠ 0 := by
      rintro rfl
      have h1 : ({0} : Set (ℕ →₀ ZMod 2)) ∈ s 0 := Filter.mem_of_superset hj fun x hx => by
        have : x.support = ∅ := Finset.card_eq_zero.1 hx
        exact Finsupp.support_eq_empty.1 this
      obtain ⟨a, _, ha⟩ := Ultrafilter.eq_pure_of_finite_mem (Set.finite_singleton _) h1
      exact hfree 0 a ha
    have many : ∀ n : ℕ, ∀ A ∈ sig s (List.replicate n (true, 0)), ∀ F : Finset ℕ,
        ∃ x ∈ A, x.support.card = n * j ∧ Disjoint x.support F := by
      intro n
      induction n with
      | zero =>
        intro A hA F
        exact ⟨0, Filter.mem_pure.1 hA, by simp, by simp⟩
      | succ n ih =>
        intro A hA F
        rw [List.replicate_succ] at hA
        obtain ⟨U, hU, W, hW, hsub⟩ := Filter.mem_map₂_iff.1 hA
        have hU' : U ∈ s 0 := hU
        obtain ⟨y, hyW, hycard, hyF⟩ := ih W hW F
        have h1 : (⋂ i ∈ F ∪ y.support, {x : ℕ →₀ ZMod 2 | x i = 0}) ∈ s 0 :=
          (Filter.biInter_finset_mem _).2 fun i _ => hcoord 0 i
        obtain ⟨z, ⟨hzU, hzj⟩, hz0⟩ := Ultrafilter.nonempty_of_mem
          (Filter.inter_mem (Filter.inter_mem hU' hj) h1)
        have hz : Disjoint z.support (F ∪ y.support) := by
          refine Finset.disjoint_left.2 fun i hiz hiF => ?_
          exact Finsupp.mem_support_iff.1 hiz (Set.mem_iInter₂.1 hz0 i hiF)
        rw [Finset.disjoint_union_right] at hz
        have hsupp : (z + y).support = z.support ∪ y.support := Finsupp.support_add_eq hz.2
        refine ⟨z + y, hsub (Set.mem_image2_of_mem hzU hyW), ?_, ?_⟩
        · rw [hsupp, Finset.card_union_of_disjoint hz.2, hycard, show z.support.card = j from hzj]
          ring
        · rw [hsupp, Finset.disjoint_union_left]
          exact ⟨hz.1, hyF⟩
    set n := k + 1 with hn
    have hne : (sig s (List.replicate n (true, 0)) ⊓
        𝓟 {x : ℕ →₀ ZMod 2 | x.support.card = n * j}).NeBot := by
      refine Filter.inf_principal_neBot_iff.2 fun U hU => ?_
      obtain ⟨x, hxU, hx, _⟩ := many n U hU ∅
      exact ⟨x, hxU, hx⟩
    haveI := hne
    set q := Ultrafilter.of (sig s (List.replicate n (true, 0)) ⊓
        𝓟 {x : ℕ →₀ ZMod 2 | x.support.card = n * j}) with hq
    have h1 : (q : Filter (ℕ →₀ ZMod 2)) ≤ sig s (List.replicate n (true, 0)) :=
      le_trans (Ultrafilter.of_le _) inf_le_left
    have h2 : {x : ℕ →₀ ZMod 2 | x.support.card = n * j} ∈ q :=
      Ultrafilter.of_le _ (Filter.mem_inf_of_right (Filter.mem_principal_self _))
    have h3 := hk q ⟨_, h1⟩
    obtain ⟨x, hx1, hx2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem h2 h3)
    have h4 : x.support.card = n * j := hx1
    have h5 : x.support.card ≤ k := hx2
    have h6 : n ≤ n * j := Nat.le_mul_of_pos_right n (Nat.pos_of_ne_zero hj0)
    omega
  refine ⟨sep, unb, ?_⟩
  refine strict_of_length s (fun x => x.support.card) (by simp) (fun x => by rw [neg_self])
    (fun x y => ?_) hlev unb sep
  exact le_trans (Finset.card_le_card Finsupp.support_add) (Finset.card_union_le _ _)

end Length

/-! ## Proposition 5.3: the two clauses -/

section Sharp
variable {ι : Type*} [Uncountable ι]

section A
open PG.PretopEx PG.PretopEx.Countably

theorem not_countably_generated : ¬ ∃ B : ℕ → Set (ι →₀ ZMod 2), (∀ n, B n ∈ (I : Set (Set (ι →₀ ZMod 2)))) ∧
    ∀ A ∈ (I : Set (Set (ι →₀ ZMod 2))), ∃ n, A ⊆ B n := by
  classical
  rintro ⟨B, hB, hbase⟩
  choose C hC hsupp using hB
  obtain ⟨i, hi⟩ : ∃ i : ι, i ∉ ⋃ n, C n := by
    by_contra h
    push Not at h
    have h1 : (Set.univ : Set ι).Countable := (Set.countable_iUnion hC).mono fun i _ => h i
    exact not_countable (Set.countable_univ_iff.1 h1)
  have hmem : ({Finsupp.single i 1} : Set (ι →₀ ZMod 2)) ∈ (I : Set (Set (ι →₀ ZMod 2))) := by
    refine ⟨{i}, Set.countable_singleton i, fun x hx => ?_⟩
    rw [Set.mem_singleton_iff] at hx
    subst hx
    intro k hk
    have := Finsupp.support_single_subset hk
    simpa using this
  obtain ⟨n, hn⟩ := hbase _ hmem
  have h1 := hsupp n _ (hn rfl)
  have h2 : i ∈ (Finsupp.single i (1 : ZMod 2)).support := by
    rw [Finsupp.mem_support_iff, Finsupp.single_eq_same]
    exact one_ne_zero
  exact hi (Set.mem_iUnion.2 ⟨n, h1 h2⟩)

end A

section B
open PG.PretopEx PG.PretopEx.Bounded

theorem not_countably_tight : (0 : ι →₀ ZMod 2) ∈ closure {x : ι →₀ ZMod 2 | x ≠ 0} ∧
    ∀ D ⊆ {x : ι →₀ ZMod 2 | x ≠ 0}, D.Countable → (0 : ι →₀ ZMod 2) ∉ closure D := by
  classical
  constructor
  · refine mem_closure_iff_nhds.2 fun s hs => ?_
    obtain ⟨C, hC, hsub⟩ := (mem_nhds_zero s).1 hs
    obtain ⟨i, hi⟩ : ∃ i : ι, i ∉ C := by
      by_contra h
      push Not at h
      have h1 : (Set.univ : Set ι).Countable := hC.mono fun i _ => h i
      exact not_countable (Set.countable_univ_iff.1 h1)
    refine ⟨Finsupp.single i 1, hsub fun k hk => ?_, ?_⟩
    · have hki : k ≠ i := fun h => hi (h ▸ hk)
      rw [Finsupp.single_eq_of_ne hki]
    · show Finsupp.single i (1 : ZMod 2) ≠ 0
      rw [Ne, Finsupp.single_eq_zero]
      exact one_ne_zero
  · intro D hD hc h
    set C : Set ι := ⋃ x ∈ D, (x.support : Set ι) with hCdef
    have hC : C.Countable := hc.biUnion fun x _ => x.support.countable_toSet
    obtain ⟨x, hxV, hxD⟩ := mem_closure_iff_nhds.1 h (vanish C) ((mem_nhds_zero _).2 ⟨C, hC, subset_rfl⟩)
    refine hD hxD (Finsupp.ext fun k => ?_)
    by_contra hk
    have hk' : k ∈ x.support := Finsupp.mem_support_iff.2 hk
    exact hk (hxV k (Set.mem_biUnion hxD hk'))

end B
end Sharp

/-! ## Theorems 5.7 and 5.9: countability; Proposition 5.10(b) -/

theorem nocore_countably_generated : ∃ B : ℕ → Set ℤ, (∀ n, B n ∈ PG.NoCore.I) ∧
    ∀ C ∈ PG.NoCore.I, ∃ n, C ⊆ B n := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (Finset ℤ × ℕ × ℕ)
  refine ⟨fun n => ((f n).1 : Set ℤ) + PG.NoCore.A (f n).2.1 (f n).2.2,
    fun n => ⟨_, (f n).1.finite_toSet, _, _, subset_rfl⟩, ?_⟩
  rintro C ⟨F, hF, m, r, hsub⟩
  obtain ⟨n, hn⟩ := hf (hF.toFinset, m, r)
  refine ⟨n, ?_⟩
  show C ⊆ ((f n).1 : Set ℤ) + PG.NoCore.A (f n).2.1 (f n).2.2
  rw [hn]
  simpa using hsub

theorem nocore_countable_base (x : ℤ) : (@nhds ℤ PG.NoCore.adic x).IsCountablyGenerated :=
  (PG.NoCore.adic_nhds x).isCountablyGenerated

theorem allgroups_countably_generated {G : Type*} [AddCommGroup G] [Countable G] (y : ℕ → G) :
    ∃ B : ℕ → Set G, (∀ n, B n ∈ PG.NoCoreAll.I y) ∧ ∀ C ∈ PG.NoCoreAll.I y, ∃ n, C ⊆ B n := by
  obtain ⟨f, hf⟩ := exists_surjective_nat (Finset G × ℕ × ℕ)
  refine ⟨fun n => ((f n).1 : Set G) + PG.NoCoreAll.A y (f n).2.1 (f n).2.2,
    fun n => ⟨_, (f n).1.finite_toSet, _, _, subset_rfl⟩, ?_⟩
  rintro C ⟨F, hF, m, r, hsub⟩
  obtain ⟨n, hn⟩ := hf (hF.toFinset, m, r)
  refine ⟨n, ?_⟩
  show C ⊆ ((f n).1 : Set G) + PG.NoCoreAll.A y (f n).2.1 (f n).2.2
  rw [hn]
  simpa using hsub

theorem allgroups_countable_base {G : Type*} [AddCommGroup G] (y : ℕ → G) (J : Set ℕ) (x : G) :
    (@nhds G (PG.NoCoreAll.top y J) x).IsCountablyGenerated :=
  (PG.NoCoreAll.top_nhds J x).isCountablyGenerated

/-- Proposition 5.10(b) for the pair of Theorem 5.7: `𝒦` has no minimal member. -/
theorem nocore_no_minimal : ¬ ∃ σ : TopologicalSpace ℤ,
    PG.NoCoreAll.InK PG.NoCore.adic PG.NoCore.I σ ∧
      ∀ τ : TopologicalSpace ℤ, PG.NoCoreAll.InK PG.NoCore.adic PG.NoCore.I τ → σ ≤ τ → τ ≤ σ := by
  rintro ⟨σ, hσ, hmin⟩
  have hC : NullFamily (PG.idealNull PG.NoCore.adic PG.NoCore.I) := by
    letI : TopologicalSpace ℤ := PG.NoCore.adic
    haveI : IsTopologicalAddGroup ℤ := PG.NoCore.adic_group
    haveI : T2Space ℤ := PG.NoCore.adic_t2
    exact PG.nullFamily_idealNull PG.NoCore.admissible
  have bridge : ∀ τ : TopologicalSpace ℤ, @IsTopologicalAddGroup ℤ τ _ →
      (KMem (PG.idealNull PG.NoCore.adic PG.NoCore.I) τ ↔
        ∀ x : ℤ, @xi ℤ PG.NoCore.adic PG.NoCore.I (@nhds ℤ τ x) x) := fun τ hτ =>
    PG.CorefFour.kmem_pair PG.NoCore.adic PG.NoCore.adic_group PG.NoCore.adic_t2 PG.NoCore.admissible hC hτ
  have h0 := (bridge σ hσ.1).2 hσ.2
  have hco := PG.CorefFour.coarsest_of_minimal hC h0 fun t ht hle =>
    hmin t ⟨ht.1, (bridge t ht.1).1 ht⟩ hle
  exact PG.NoCore.no_coarsest ⟨σ, hσ.1, hσ.2, fun τ hτ hconv => hco τ ((bridge τ hτ).2 hconv)⟩

/-! ## Corollary 5.13(b) and Remark 5.14 -/

section Discrete
open PG.NoCoreAll (InK)

variable {G : Type*} [AddCommGroup G]

theorem bot_group : @IsTopologicalAddGroup G ⊥ _ := by
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  infer_instance

theorem bot_inK (β : TopologicalSpace G) {J : Set (Set G)} (hJ : AdmIdeal J) : InK β J ⊥ := by
  refine ⟨bot_group, fun x => ?_⟩
  letI : TopologicalSpace G := ⊥
  haveI : DiscreteTopology G := ⟨rfl⟩
  rw [nhds_discrete]
  letI : TopologicalSpace G := β
  exact ⟨pure_neBot, pure_le_nhds x, {x}, hJ.single x, rfl⟩

theorem eq_bot_of_zero (τ : TopologicalSpace G) (hτ : @IsTopologicalAddGroup G τ _)
    (h : ({0} : Set G) ∈ @nhds G τ 0) : τ = ⊥ := by
  letI := τ
  haveI := hτ
  haveI : DiscreteTopology G := discreteTopology_of_isOpen_singleton_zero (by
    rw [isOpen_iff_mem_nhds]
    intro a ha
    rw [Set.mem_singleton_iff] at ha
    rwa [ha])
  exact DiscreteTopology.eq_bot

/-- Remark 5.14: if every proper subgroup is finite and the ideal is generated by subgroups, then the only member
of `𝒦` is the discrete topology. -/
theorem discrete_of_finite_subgroups (β : TopologicalSpace G) (hβ : @IsTopologicalAddGroup G β _)
    (ht2 : @T2Space G β) {J : Set (Set G)} (hJ : AdmIdeal J)
    (hsub : ∀ A ∈ J, ∃ H : AddSubgroup G, (H : Set G) ∈ J ∧ A ⊆ H)
    (hfin : ∀ H : AddSubgroup G, H ≠ ⊤ → (H : Set G).Finite) :
    InK β J ⊥ ∧ ∀ τ : TopologicalSpace G, InK β J τ → τ = ⊥ := by
  refine ⟨bot_inK β hJ, fun τ hτ => eq_bot_of_zero τ hτ.1 ?_⟩
  obtain ⟨_, hle, A, hAJ, hA⟩ := hτ.2 0
  obtain ⟨H, hHJ, hAH⟩ := hsub A hAJ
  have hHtop : H ≠ ⊤ := by
    intro h
    rw [h, AddSubgroup.coe_top] at hHJ
    exact hJ.proper hHJ
  have hW : (((H : Set G) \ {0})ᶜ : Set G) ∈ @nhds G β 0 := by
    letI := β
    haveI := ht2
    have hcl : IsClosed ((H : Set G) \ {0}) := ((hfin H hHtop).diff).isClosed
    exact hcl.isOpen_compl.mem_nhds fun h => h.2 rfl
  refine Filter.mem_of_superset (Filter.inter_mem (hle hW) hA) fun z hz => ?_
  by_contra h0
  exact hz.1 ⟨hAH hz.2, h0⟩

/-- The usual topology of the rationals, named so that no other topology can take its place in a statement. -/
@[instance_reducible] def usualQ : TopologicalSpace ℚ := PseudoMetricSpace.toUniformSpace.toTopologicalSpace

/-- Corollary 5.13(b). -/
theorem rational_usual : InK usualQ PG.SubIdeal.RatEx.J ⊥ ∧
    ∀ τ : TopologicalSpace ℚ, InK usualQ PG.SubIdeal.RatEx.J τ → τ = ⊥ := by
  have hg : @IsTopologicalAddGroup ℚ usualQ _ := by
    unfold usualQ
    infer_instance
  refine ⟨bot_inK _ PG.SubIdeal.RatEx.admissible, fun τ hτ => eq_bot_of_zero τ hτ.1 ?_⟩
  obtain ⟨_, hle, A, ⟨c, hAc⟩, hA⟩ := hτ.2 0
  by_cases hc : c = 0
  · refine Filter.mem_of_superset hA fun z hz => ?_
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hAc hz)
    rw [hc, smul_zero] at hk
    exact hk.symm
  · have hW : Metric.ball (0 : ℚ) |(c : ℝ)| ∈ @nhds ℚ usualQ 0 :=
      Metric.ball_mem_nhds _ (abs_pos.2 (Rat.cast_ne_zero.2 hc))
    refine Filter.mem_of_superset (Filter.inter_mem (hle hW) hA) fun z hz => ?_
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.1 (hAc hz.2)
    have h1 : dist z (0 : ℚ) < |(c : ℝ)| := hz.1
    rw [Rat.dist_eq, Rat.cast_zero, sub_zero, ← hk, zsmul_eq_mul, Rat.cast_mul, Rat.cast_intCast,
      abs_mul] at h1
    have hcpos : (0 : ℝ) < |(c : ℝ)| := abs_pos.2 (Rat.cast_ne_zero.2 hc)
    have h2 : |(k : ℝ)| < 1 := by
      by_contra h
      exact absurd h1 (not_lt.2 (le_mul_of_one_le_left hcpos.le (not_lt.1 h)))
    have h3 : k = 0 := by
      have : |k| < 1 := by exact_mod_cast h2
      exact Int.abs_lt_one_iff.1 this
    rw [h3, zero_smul] at hk
    exact hk.symm

end Discrete

/-! ## Prüfer groups -/

section Prufer
variable (p : ℕ) [Fact p.Prime]

/-- The Prüfer group: the `p`-power torsion of `ℚ/ℤ`. -/
def Prufer : AddSubgroup (AddCircle (1 : ℚ)) where
  carrier := {x | ∃ k : ℕ, p ^ k • x = 0}
  zero_mem' := ⟨0, smul_zero _⟩
  add_mem' := by
    rintro a b ⟨k, hk⟩ ⟨l, hl⟩
    refine ⟨k + l, ?_⟩
    rw [smul_add, pow_add]
    nth_rewrite 1 [mul_comm]
    rw [mul_smul, hk, smul_zero, mul_smul, hl, smul_zero, add_zero]
  neg_mem' := by
    rintro a ⟨k, hk⟩
    exact ⟨k, by rw [smul_neg, hk, neg_zero]⟩

/-- In `ℚ/ℤ`, an element of order dividing that of `h` is a multiple of `h`. -/
theorem mem_zmultiples_of_order (h x : AddCircle (1 : ℚ)) (hh : 0 < addOrderOf h) (hx : addOrderOf h • x = 0) :
    x ∈ AddSubgroup.zmultiples h := by
  haveI : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
  set N := addOrderOf h with hN
  obtain ⟨m, _, hcop, hm⟩ := (AddCircle.addOrderOf_eq_pos_iff (p := (1 : ℚ)) hh).1 hN.symm
  have gen : (((1 : ℚ) / N : ℚ) : AddCircle (1 : ℚ)) ∈ AddSubgroup.zmultiples h := by
    refine AddSubgroup.mem_zmultiples_iff.2 ⟨Nat.gcdA m N, ?_⟩
    have bez : (1 : ℤ) = m * Nat.gcdA m N + N * Nat.gcdB m N := by
      have := Nat.gcd_eq_gcd_ab m N
      rw [show Nat.gcd m N = 1 from hcop] at this
      exact_mod_cast this
    rw [← hm, ← AddCircle.coe_zsmul, eq_comm, ← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
    refine ⟨Nat.gcdB m N, ?_⟩
    have hN0 : (N : ℚ) ≠ 0 := by exact_mod_cast hh.ne'
    have bezq : (1 : ℚ) = m * (Nat.gcdA m N : ℚ) + N * (Nat.gcdB m N : ℚ) := by exact_mod_cast bez
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one, mul_one]
    field_simp
    linear_combination (-1 : ℚ) * bezq
  have hd : 0 < addOrderOf x := addOrderOf_pos_iff.2 (isOfFinAddOrder_iff_nsmul_eq_zero.2 ⟨N, hh, hx⟩)
  have hdvd : addOrderOf x ∣ N := addOrderOf_dvd_of_nsmul_eq_zero hx
  obtain ⟨j, _, _, hj⟩ := (AddCircle.addOrderOf_eq_pos_iff (p := (1 : ℚ)) hd).1 rfl
  obtain ⟨t, ht⟩ := hdvd
  have hxe : x = (j * t) • (((1 : ℚ) / N : ℚ) : AddCircle (1 : ℚ)) := by
    rw [← hj, ← AddCircle.coe_nsmul]
    congr 1
    have h1 : (addOrderOf x : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
    have h2 : (t : ℚ) ≠ 0 := by
      have : t ≠ 0 := fun h0 => by
        rw [h0, mul_zero] at ht
        omega
      exact_mod_cast this
    have h3 : (N : ℚ) = addOrderOf x * t := by exact_mod_cast ht
    rw [h3, nsmul_eq_mul, Nat.cast_mul]
    field_simp
  rw [hxe]
  exact AddSubgroup.nsmul_mem _ gen _

theorem prufer_proper_finite (H : AddSubgroup (Prufer p)) (hH : H ≠ ⊤) : (H : Set (Prufer p)).Finite := by
  haveI : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
  have hp : p.Prime := Fact.out
  obtain ⟨x, hx⟩ : ∃ x : Prufer p, x ∉ H := by
    by_contra h
    push Not at h
    exact hH ((AddSubgroup.eq_top_iff' H).2 h)
  obtain ⟨k, hk⟩ := x.2
  have bound : ∀ h ∈ H, p ^ k • (h : Prufer p).1 = 0 := by
    intro h hh
    obtain ⟨l, hl⟩ := h.2
    obtain ⟨m, _, hm⟩ := (Nat.dvd_prime_pow hp).1 (addOrderOf_dvd_of_nsmul_eq_zero hl)
    by_cases hmk : m ≤ k
    · refine addOrderOf_dvd_iff_nsmul_eq_zero.1 ?_
      rw [hm]
      exact pow_dvd_pow p hmk
    · exfalso
      have h1 : addOrderOf h.1 • x.1 = 0 := by
        refine addOrderOf_dvd_iff_nsmul_eq_zero.1 ?_
        refine dvd_trans (addOrderOf_dvd_of_nsmul_eq_zero hk) ?_
        rw [hm]
        exact pow_dvd_pow p (le_of_not_ge hmk)
      have h2 := mem_zmultiples_of_order h.1 x.1 (by rw [hm]; exact pow_pos hp.pos m) h1
      obtain ⟨z, hz⟩ := AddSubgroup.mem_zmultiples_iff.1 h2
      have : x = z • h := Subtype.ext (by rw [AddSubgroup.coe_zsmul]; exact hz.symm)
      exact hx (this ▸ AddSubgroup.zsmul_mem H hh z)
  have h1 : {u : AddCircle (1 : ℚ) | p ^ k • u = 0}.Finite :=
    AddCircle.finite_torsion (p := (1 : ℚ)) (pow_pos hp.pos k)
  refine (h1.preimage (f := (Subtype.val : Prufer p → AddCircle (1 : ℚ))) Subtype.val_injective.injOn).subset
    fun h hh => bound h hh

end Prufer

/-! ## The Bohr topology of a subgroup -/

section BohrInduced
open PG.BohrSub PG.Bohr

theorem bohr_induced {G : Type} [AddCommGroup G] (H : AddSubgroup G) :
    TopologicalSpace.induced (Subtype.val : H → G) (bohr G) = bohr H := by
  have hcomp : TopologicalSpace.induced (Subtype.val : H → G) (bohr G)
      = TopologicalSpace.induced (fun h : H => iota (G := G) h.1) inferInstance := induced_compose
  rw [hcomp]
  refine le_antisymm ?_ ?_
  · letI : TopologicalSpace H := TopologicalSpace.induced (fun h : H => iota (G := G) h.1) inferInstance
    refine continuous_iff_le_induced.1 (continuous_pi fun ψ => ?_)
    obtain ⟨χ, hχ⟩ := Module.Baer.extension_property (Module.Baer.of_divisible (A := UnitAddCircle))
      H.subtype.toIntLinearMap Subtype.val_injective ψ.toIntLinearMap
    have he : (fun h : H => iota (G := H) h ψ) = fun h : H => iota (G := G) h.1 χ.toAddMonoidHom := by
      funext h
      exact (LinearMap.congr_fun hχ h).symm
    rw [he]
    exact (continuous_apply (A := fun _ : G →+ UnitAddCircle => UnitAddCircle) χ.toAddMonoidHom).comp
      continuous_induced_dom
  · let r : Circles H → Circles G := fun a χ => a (χ.comp H.subtype)
    have hr : Continuous r := continuous_pi fun χ => continuous_apply _
    have he : (fun h : H => iota (G := G) h.1) = r ∘ iota (G := H) := rfl
    show TopologicalSpace.induced (iota (G := H)) inferInstance ≤ _
    rw [he, ← induced_compose]
    exact induced_mono (continuous_iff_le_induced.1 hr)

end BohrInduced

end SmallFour
end PG
