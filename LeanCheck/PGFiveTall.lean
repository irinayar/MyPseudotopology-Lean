import Mathlib
import LeanCheck.PGXi
import LeanCheck.PGFourDirected
import LeanCheck.PGFourCoref

/-!
# PGfive: when the vicinity filter is the neighbourhood filter (Lean check)

Setting. `β` is a Hausdorff first countable group topology of `G` and `I` an admissible ideal; `xi I` is the PG
of the pair.

* `vicinity_eq_iff_tall` : the vicinity filter of `0` is the `β`-neighbourhood filter exactly when every sequence
  of nonzero points converging to `0` has infinitely many terms in one member of `I`;
* `open_iff`, `receives_iff`, `pretop_iff` : in that case the topological modification is `β`, `β` is the finest
  group topology receiving the convergent filters, and the PG is pretopological exactly when some member of `I`
  is a neighbourhood of `0`;
* `compact_admissible`, `compact_tall`, `compact_not_pretop` : for countable `G` and non-discrete `β`, the subsets
  of compact sets form an admissible ideal which satisfies the condition, and the PG is not pretopological;
* `compact_discrete` : its coreflection class consists of the discrete topology alone.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise
open PG PG.NoCoreAll

namespace PG
namespace TallFive

variable {G : Type} [AddCommGroup G] [β : TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G]

/-- Every sequence of nonzero points converging to `0` has infinitely many terms in a member of `I`. -/
def Tall (I : Set (Set G)) : Prop :=
  ∀ x : ℕ → G, Tendsto x atTop (𝓝 0) → (∀ n, x n ≠ 0) → ∃ A ∈ I, {n | x n ∈ A}.Infinite

theorem vicinity_eq_iff_tall [FirstCountableTopology G] {I : Set (Set G)} (hI : AdmIdeal I) :
    Vxi I (0 : G) = 𝓝 0 ↔ Tall I := by
  have le : Vxi I (0 : G) ≤ 𝓝 0 := sSup_le fun F hF => hF.2.1
  constructor
  · intro h x hx hne
    by_contra hno
    have hS : (range x)ᶜ ∈ Vxi I (0 : G) := by
      refine mem_Vxi.2 fun F hF => ?_
      obtain ⟨_, hle, A, hA, hAF⟩ := hF
      have hfin : {n | x n ∈ A}.Finite := by
        by_contra hinf
        exact hno ⟨A, hA, hinf⟩
      have h0 : (x '' {n | x n ∈ A})ᶜ ∈ 𝓝 (0 : G) := by
        refine (hfin.image x).isClosed.isOpen_compl.mem_nhds ?_
        rintro ⟨n, _, hn⟩
        exact hne n hn
      refine Filter.mem_of_superset (inter_mem (hle h0) hAF) fun z hz => ?_
      rintro ⟨n, rfl⟩
      exact hz.1 ⟨n, hz.2, rfl⟩
    rw [h] at hS
    obtain ⟨n, hn⟩ := (hx.eventually_mem hS).exists
    exact hn ⟨n, rfl⟩
  · intro htall
    refine le_antisymm le fun S hS => ?_
    by_contra hnot
    have hne : (𝓝 (0 : G) ⊓ 𝓟 Sᶜ).NeBot := by
      refine inf_principal_neBot_iff.2 fun U hU => ?_
      by_contra h
      exact hnot (Filter.mem_of_superset hU fun z hz => by
        by_contra hzS
        exact h ⟨z, hz, hzS⟩)
    haveI := hne
    obtain ⟨x, hx⟩ := exists_seq_tendsto (𝓝 (0 : G) ⊓ 𝓟 Sᶜ)
    rw [tendsto_inf, tendsto_principal] at hx
    obtain ⟨N, hN⟩ := eventually_atTop.1 hx.2
    have h0S : (0 : G) ∈ S := (mem_Vxi.1 hS) (pure 0) (xi_pure hI 0)
    set y : ℕ → G := fun n => x (n + N) with hy
    have hy0 : Tendsto y atTop (𝓝 0) := hx.1.comp (tendsto_add_atTop_nat N)
    have hyS : ∀ n, y n ∉ S := fun n => hN (n + N) (Nat.le_add_left N n)
    obtain ⟨A, hA, hinf⟩ := htall y hy0 fun n h => hyS n (h ▸ h0S)
    have hne' : (𝓝 (0 : G) ⊓ 𝓟 (A ∩ Sᶜ)).NeBot := by
      refine inf_principal_neBot_iff.2 fun U hU => ?_
      obtain ⟨M, hM⟩ := eventually_atTop.1 (hy0.eventually_mem hU)
      obtain ⟨n, hnA, hn⟩ := hinf.exists_gt M
      exact ⟨y n, hM n hn.le, hnA, hyS n⟩
    have hxi : xi I (𝓝 (0 : G) ⊓ 𝓟 (A ∩ Sᶜ)) 0 :=
      ⟨hne', inf_le_left, A ∩ Sᶜ, hI.sub A hA _ inter_subset_left, mem_inf_of_right (mem_principal_self _)⟩
    have h1 := (mem_Vxi.1 hS) _ hxi
    have h2 : A ∩ Sᶜ ∈ 𝓝 (0 : G) ⊓ 𝓟 (A ∩ Sᶜ) := mem_inf_of_right (mem_principal_self _)
    obtain ⟨z, hzS, hz⟩ := hne'.nonempty_of_mem (inter_mem h1 h2)
    exact hz.2 hzS

/-- When the vicinity filter is the neighbourhood filter, the modification is `β`. -/
theorem open_iff {I : Set (Set G)} (hI : AdmIdeal I) (h : Vxi I (0 : G) = 𝓝 0) (U : Set G) :
    IsOpenXi I U ↔ IsOpen U := by
  constructor
  · intro hU
    refine isOpen_iff_mem_nhds.2 fun x hx => ?_
    have h1 : U ∈ Vxi I x := mem_Vxi.2 fun F hF => hU x hx F hF
    rw [Vxi_eq_map hI, h] at h1
    have h2 : Filter.map (fun y : G => y + x) (𝓝 0) = 𝓝 x := by
      rw [show (fun y : G => y + x) = fun y => x + y by
        funext y
        abel, map_add_left_nhds, add_zero]
    rwa [h2] at h1
  · exact isOpen_isOpenXi

theorem receives_iff {I : Set (Set G)} (hI : AdmIdeal I) (h : Vxi I (0 : G) = 𝓝 0) (t : TopologicalSpace G)
    (ht : @IsTopologicalAddGroup G t _) :
    (∀ (F : Filter G) (x : G), @xi G β I F x → F ≤ @nhds G t x) ↔ β ≤ t := by
  have usual : @IsTopologicalAddGroup G β _ := by assumption
  constructor
  · intro hrec
    refine PG.CorefFour.le_of_nhds_zero_le usual ht ?_
    have h1 : @Vxi G β I 0 ≤ @nhds G t 0 := sSup_le fun F hF => hrec F 0 hF
    exact le_trans (le_of_eq h.symm) h1
  · intro hle F x hF
    exact le_trans hF.2.1 (nhds_mono hle)

theorem pretop_iff {I : Set (Set G)} (h : Vxi I (0 : G) = 𝓝 0) :
    xi I (Vxi I (0 : G)) 0 ↔ ∃ A ∈ I, A ∈ 𝓝 (0 : G) := by
  rw [h]
  exact ⟨fun hx => hx.2.2, fun hx => ⟨nhds_neBot, le_rfl, hx⟩⟩

/-! ## The ideal of the subsets of compact sets -/

/-- The subsets of compact sets. -/
def Kc (G : Type) [TopologicalSpace G] : Set (Set G) := {A | ∃ K : Set G, IsCompact K ∧ A ⊆ K}

theorem discrete_of_countable_lc [Countable G] [LocallyCompactSpace G] : DiscreteTopology G := by
  obtain ⟨x, y, hy⟩ : ∃ x : G, (interior ({x} : Set G)).Nonempty :=
    nonempty_interior_of_iUnion_of_closed (fun x : G => isClosed_singleton) (iUnion_of_singleton G)
  have hxy : y = x := Set.mem_singleton_iff.1 (interior_subset hy)
  have hopen : IsOpen ({x} : Set G) := by
    have h1 : interior ({x} : Set G) = {x} :=
      Subset.antisymm interior_subset (by
        intro z hz
        rw [Set.mem_singleton_iff] at hz
        have hy' : x ∈ interior ({x} : Set G) := by
          have := hy
          rwa [hxy] at this
        rw [hz]
        exact hy')
    rw [← h1]
    exact isOpen_interior
  refine discreteTopology_of_isOpen_singleton_zero ?_
  have h2 : (fun z : G => z + x) ⁻¹' {x} = {0} := by
    ext z
    simp
  rw [← h2]
  exact hopen.preimage (continuous_add_const x)

theorem no_compact_nhds [Countable G] (hnd : (𝓝[≠] (0 : G)).NeBot) (K : Set G) (hK : IsCompact K)
    (h : K ∈ 𝓝 (0 : G)) : False := by
  haveI : LocallyCompactSpace G := hK.locallyCompactSpace_of_mem_nhds_of_addGroup h
  haveI : DiscreteTopology G := discrete_of_countable_lc
  have h1 : ({0} : Set G) ∈ 𝓝 (0 : G) := (isOpen_discrete _).mem_nhds rfl
  obtain ⟨z, hz, hz'⟩ := hnd.nonempty_of_mem (inter_mem (mem_nhdsWithin_of_mem_nhds h1) self_mem_nhdsWithin)
  exact hz' hz

theorem compact_admissible [Countable G] (hnd : (𝓝[≠] (0 : G)).NeBot) : AdmIdeal (Kc G) where
  sub := fun A ⟨K, hK, hAK⟩ B hB => ⟨K, hK, hB.trans hAK⟩
  union := fun A ⟨K, hK, hAK⟩ B ⟨L, hL, hBL⟩ => ⟨K ∪ L, hK.union hL, union_subset_union hAK hBL⟩
  single := fun x => ⟨{x}, isCompact_singleton, subset_rfl⟩
  proper := by
    rintro ⟨K, hK, h⟩
    exact no_compact_nhds hnd K hK (Filter.mem_of_superset univ_mem h)
  add := fun A ⟨K, hK, hAK⟩ B ⟨L, hL, hBL⟩ => ⟨K + L, hK.add hL, add_subset_add hAK hBL⟩
  neg := fun A ⟨K, hK, hAK⟩ =>
    ⟨(fun x : G => -x) '' K, hK.image continuous_neg, image_mono hAK⟩

theorem compact_tall : Tall (Kc G) := by
  intro x hx _
  refine ⟨range x, ⟨insert 0 (range x), hx.isCompact_insert_range, subset_insert _ _⟩, ?_⟩
  have : {n | x n ∈ range x} = univ := eq_univ_of_forall fun n => ⟨n, rfl⟩
  rw [this]
  exact infinite_univ

theorem compact_not_pretop [Countable G] [FirstCountableTopology G] (hnd : (𝓝[≠] (0 : G)).NeBot) :
    Vxi (Kc G) (0 : G) = 𝓝 0 ∧ ¬ xi (Kc G) (Vxi (Kc G) (0 : G)) 0 := by
  have h : Vxi (Kc G) (0 : G) = 𝓝 0 := (vicinity_eq_iff_tall (compact_admissible hnd)).2 compact_tall
  refine ⟨h, fun hx => ?_⟩
  obtain ⟨A, ⟨K, hK, hAK⟩, hA⟩ := (pretop_iff h).1 hx
  exact no_compact_nhds hnd K hK (Filter.mem_of_superset hA hAK)

/-! ## The coreflection of that PG is discrete -/

theorem closed_half (W : Set G) (hW : W ∈ 𝓝 (0 : G)) :
    ∃ D ∈ 𝓝 (0 : G), IsClosed D ∧ (∀ x ∈ D, -x ∈ D) ∧ D + D ⊆ W := by
  obtain ⟨V, hV, hVV⟩ := exists_nhds_zero_half hW
  obtain ⟨C, hC, hCc, hCV⟩ := exists_mem_nhds_isClosed_subset hV
  have hneg : (fun x : G => -x) ⁻¹' C ∈ 𝓝 (0 : G) := by
    have h : Tendsto (fun x : G => -x) (𝓝 0) (𝓝 0) := by simpa using (continuous_neg.tendsto (0 : G))
    exact h hC
  refine ⟨C ∩ (fun x : G => -x) ⁻¹' C, inter_mem hC hneg, hCc.inter (hCc.preimage continuous_neg), ?_, ?_⟩
  · intro x hx
    exact ⟨hx.2, by simpa using hx.1⟩
  · rintro _ ⟨a, ha, b, hb, rfl⟩
    exact hVV a (hCV ha.1) b (hCV hb.1)

/-- Sums of the chosen terms with indices in `S` among `m, …, m + k - 1`. -/
def sm (v : ℕ → G) (S : Set ℕ) [DecidablePred (· ∈ S)] : ℕ → ℕ → G
  | _, 0 => 0
  | m, k + 1 => (if m ∈ S then v m else 0) + sm v S (m + 1) k

theorem sm_add (v : ℕ → G) (S : Set ℕ) [DecidablePred (· ∈ S)] (a b : ℕ) :
    ∀ m, sm v S m (a + b) = sm v S m a + sm v S (m + a) b := by
  induction a with
  | zero =>
    intro m
    simp [sm]
  | succ a ih =>
    intro m
    rw [Nat.succ_add]
    show (if m ∈ S then v m else 0) + sm v S (m + 1) (a + b) = _
    rw [ih (m + 1), show m + 1 + a = m + (a + 1) by omega]
    show _ = (if m ∈ S then v m else 0) + sm v S (m + 1) a + sm v S (m + (a + 1)) b
    rw [add_assoc]

theorem compact_discrete [Countable G] [FirstCountableTopology G] (σ : TopologicalSpace G)
    (hσ : InK β (@Kc G β) σ) : σ = ⊥ := by
  classical
  letI := β
  obtain ⟨hσg, hconv⟩ := hσ
  obtain ⟨_, hle, A, ⟨K, hK, hAK⟩, hA⟩ := hconv 0
  have hU : K ∈ @nhds G σ 0 := Filter.mem_of_superset hA hAK
  by_contra hne
  have nontriv : ∀ W ∈ @nhds G σ 0, ∃ z ∈ W, z ≠ 0 := by
    intro W hW
    by_contra h
    apply hne
    have h0 : ({0} : Set G) ∈ @nhds G σ 0 := by
      refine Filter.mem_of_superset hW fun z hz => ?_
      by_contra hz0
      exact h ⟨z, hz, hz0⟩
    letI := σ
    haveI := hσg
    haveI : DiscreteTopology G := discreteTopology_of_isOpen_singleton_zero (by
      rw [isOpen_iff_mem_nhds]
      intro a ha
      rw [Set.mem_singleton_iff] at ha
      rwa [ha])
    exact DiscreteTopology.eq_bot
  have halfσ : ∀ W ∈ @nhds G σ 0, ∃ V ∈ @nhds G σ 0, ∀ a ∈ V, ∀ b ∈ V, a + b ∈ W := by
    intro W hW
    letI := σ
    haveI := hσg
    exact exists_nhds_zero_half hW
  choose half hhalf hsum using halfσ
  let V : ℕ → {W : Set G // W ∈ @nhds G σ 0} := fun n =>
    Nat.rec ⟨half K hU, hhalf K hU⟩ (fun _ W => ⟨half W.1 W.2, hhalf W.1 W.2⟩) n
  have Vsum : ∀ n, ∀ a ∈ (V (n + 1)).1, ∀ b ∈ (V (n + 1)).1, a + b ∈ (V n).1 := fun n =>
    hsum (V n).1 (V n).2
  have V0 : ∀ n, (0 : G) ∈ (V n).1 := fun n => @mem_of_mem_nhds G σ 0 _ (V n).2
  have V0K : (V 0).1 ⊆ K := by
    intro z hz
    have h1 := hsum K hU z hz 0 (V0 0)
    rwa [add_zero] at h1
  have step : ∀ (i : ℕ) (E : {W : Set G // W ∈ 𝓝 (0 : G)}), ∃ (v : G) (D : Set G)
      (E' : {W : Set G // W ∈ 𝓝 (0 : G)}), v ∈ E.1 ∧ v ∈ (V (i + 1)).1 ∧ IsClosed D ∧ (∀ x ∈ D, -x ∈ D) ∧
        (0 : G) ∈ D ∧ D + D ⊆ E.1 ∧ v ∉ D + D ∧ E'.1 + E'.1 ⊆ D := by
    intro i E
    obtain ⟨v, hv, hv0⟩ := nontriv (E.1 ∩ (V (i + 1)).1) (inter_mem (hle E.2) (V (i + 1)).2)
    have hW : E.1 ∩ {v}ᶜ ∈ 𝓝 (0 : G) := inter_mem E.2 (compl_singleton_mem_nhds (Ne.symm hv0))
    obtain ⟨D, hD, hDc, hDs, hDD⟩ := closed_half _ hW
    obtain ⟨E', hE', _, _, hEE⟩ := closed_half D hD
    refine ⟨v, D, ⟨E', hE'⟩, hv.1, hv.2, hDc, hDs, mem_of_mem_nhds hD, hDD.trans inter_subset_left,
      fun h => (hDD h).2 rfl, hEE⟩
  choose v D next hvE hvV hDc hDs hD0 hDD hvD hnext using step
  let E : ℕ → {W : Set G // W ∈ 𝓝 (0 : G)} := fun n => Nat.rec ⟨univ, univ_mem⟩ (fun k Ek => next k Ek) n
  let w : ℕ → G := fun i => v i (E i)
  let Dw : ℕ → Set G := fun i => D i (E i)
  have E0 : ∀ i, (0 : G) ∈ (E i).1 := fun i => mem_of_mem_nhds (E i).2
  have Esum : ∀ i, (E (i + 1)).1 + (E (i + 1)).1 ⊆ Dw i := fun i => hnext i (E i)
  have Dsub : ∀ i, Dw i ⊆ (E i).1 := fun i z hz =>
    hDD i (E i) ⟨z, hz, 0, hD0 i (E i), add_zero z⟩
  have tail : ∀ (S : Set ℕ) (k m : ℕ), sm w S m k ∈ (E m).1 + (E m).1 := by
    intro S k
    induction k with
    | zero =>
      intro m
      exact ⟨0, E0 m, 0, E0 m, add_zero 0⟩
    | succ k ih =>
      intro m
      refine ⟨if m ∈ S then w m else 0, ?_, sm w S (m + 1) k, Dsub m (Esum m (ih (m + 1))), rfl⟩
      split_ifs
      · exact hvE m (E m)
      · exact E0 m
  have inside : ∀ (S : Set ℕ) (k m : ℕ), sm w S m k ∈ (V m).1 := by
    intro S k
    induction k with
    | zero =>
      intro m
      exact V0 m
    | succ k ih =>
      intro m
      refine Vsum m _ ?_ _ (ih (m + 1))
      split_ifs
      · exact hvV m (E m)
      · exact V0 (m + 1)
  have lim : ∀ S : Set ℕ, ∃ a ∈ K, ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun n => sm w S 0 (φ n)) atTop (𝓝 a) := by
    intro S
    obtain ⟨a, ha, φ, hφ, h⟩ := hK.tendsto_subseq (x := fun n => sm w S 0 n) fun n => V0K (inside S n 0)
    exact ⟨a, ha, φ, hφ, h⟩
  choose f _ φ hφ hf using lim
  have split : ∀ (S : Set ℕ) (i : ℕ), ∃ t : Set G, t = Dw i ∧
      f S - (sm w S 0 i + if i ∈ S then w i else 0) ∈ Dw i := by
    intro S i
    refine ⟨Dw i, rfl, ?_⟩
    have h1 : Tendsto (fun n => sm w S 0 (φ S n) - (sm w S 0 i + if i ∈ S then w i else 0)) atTop
        (𝓝 (f S - (sm w S 0 i + if i ∈ S then w i else 0))) := (hf S).sub_const _
    refine (hDc i (E i)).mem_of_tendsto h1 ?_
    refine eventually_atTop.2 ⟨i + 1, fun n hn => ?_⟩
    have hbig : i + 1 ≤ φ S n := le_trans hn ((hφ S).id_le n)
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hbig
    have h2 : sm w S 0 (φ S n) = (sm w S 0 i + if i ∈ S then w i else 0) + sm w S (i + 1) k := by
      rw [hk, sm_add, sm_add w S i 1 0]
      simp [sm]
    show sm w S 0 (φ S n) - (sm w S 0 i + if i ∈ S then w i else 0) ∈ Dw i
    rw [h2, add_sub_cancel_left]
    exact Esum i (tail S k (i + 1))
  have prefix_eq : ∀ (S T : Set ℕ) (k m : ℕ), (∀ j, j < m + k → (j ∈ S ↔ j ∈ T)) → sm w S m k = sm w T m k := by
    intro S T k
    induction k with
    | zero =>
      intro m _
      rfl
    | succ k ih =>
      intro m h
      show (if m ∈ S then w m else 0) + sm w S (m + 1) k = (if m ∈ T then w m else 0) + sm w T (m + 1) k
      rw [ih (m + 1) fun j hj => h j (by omega)]
      have := h m (by omega)
      by_cases hm : m ∈ S
      · rw [if_pos hm, if_pos (this.1 hm)]
      · rw [if_neg hm, if_neg (mt this.2 hm)]
  have key : ∀ (S T : Set ℕ) (i : ℕ), (∀ j, j < i → (j ∈ S ↔ j ∈ T)) → i ∈ S → i ∉ T → f S ≠ f T := by
    intro S T i hag hiS hiT he
    obtain ⟨_, _, h1⟩ := split S i
    obtain ⟨_, _, h2⟩ := split T i
    have hp : sm w S 0 i = sm w T 0 i := prefix_eq S T i 0 fun j hj => hag j (by omega)
    rw [if_pos hiS] at h1
    rw [if_neg hiT, add_zero, ← hp, ← he] at h2
    refine hvD i (E i) ⟨f S - sm w S 0 i, h2, -(f S - (sm w S 0 i + w i)), hDs i (E i) _ h1, ?_⟩
    show f S - sm w S 0 i + -(f S - (sm w S 0 i + w i)) = w i
    abel
  have inj : Function.Injective f := by
    intro S T he
    by_contra hST
    have hex : ∃ i, ¬ (i ∈ S ↔ i ∈ T) := by
      by_contra h
      push Not at h
      exact hST (Set.ext h)
    set i := Nat.find hex with hi
    have hag : ∀ j, j < i → (j ∈ S ↔ j ∈ T) := fun j hj => not_not.1 (Nat.find_min hex hj)
    have hdiff := Nat.find_spec hex
    by_cases hiS : i ∈ S
    · have hiT : i ∉ T := fun h => hdiff ⟨fun _ => h, fun _ => hiS⟩
      exact key S T i hag hiS hiT he
    · have hiT : i ∈ T := by
        by_contra h
        exact hdiff ⟨fun h' => absurd h' hiS, fun h' => absurd h' h⟩
      exact key T S i (fun j hj => (hag j hj).symm) hiT hiS he.symm
  obtain ⟨g, hg⟩ := Countable.exists_injective_nat G
  exact Function.cantor_injective (fun S => g (f S)) fun S T h => inj (hg h)

end TallFive
end PG
