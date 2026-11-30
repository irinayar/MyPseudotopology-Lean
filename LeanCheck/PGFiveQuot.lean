import Mathlib
import LeanCheck.PGFourQuotSeq

/-!
# PGfive: quotients (Lean check)

Setting of `PGFourQuotient`: the final quotient of the PG of a topology and an ideal by a closed subgroup `N`, and
the PG of the quotient topology and the image ideal.

* `eq_of_precompact` : the two agree when every member of the ideal lies in a compact set;
* `Metric.admissible`, `Metric.differ`, `Metric.lifts` : a countable group with a metrizable topology and an ideal,
  where every convergent sequence of the quotient has a subsequence which lifts but the two PGs differ (the ideal is not countably
  generated);
* `Bohr.admissible`, `Bohr.differ`, `Bohr.lifts`, `Bohr.countably_generated` : the same with a countably generated
  ideal and a topology which has no nontrivial convergent sequences in the quotient.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise
open PG PG.Quot

namespace PG
namespace QuotFive

noncomputable section

/-! ## Ideals of sets that lie in compact sets -/

theorem eq_of_precompact {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    (N : AddSubgroup G) (hN : IsClosed (N : Set G)) {I : Set (Set G)} (hI : AdmIdeal I)
    (hc : ∀ A ∈ I, ∃ K : Set G, IsCompact K ∧ A ⊆ K) :
    quotC N (nullXi I) = nullTarget N I := by
  haveI : IsClosed (N : Set G) := hN
  refine eq_of_lift hI fun W hW A hA hAW => ?_
  set q : G → G ⧸ N := QuotientAddGroup.mk with hq
  have hne : (comap q (W : Filter (G ⧸ N)) ⊓ 𝓟 A).NeBot := by
    refine inf_principal_neBot_iff.2 fun U hU => ?_
    obtain ⟨T, hT, hTU⟩ := mem_comap.1 hU
    obtain ⟨z, hzT, a, ha, haz⟩ := Ultrafilter.nonempty_of_mem (inter_mem (show T ∈ W from hT) hAW)
    exact ⟨a, hTU (by show q a ∈ T; rw [haz]; exact hzT), ha⟩
  haveI := hne
  set u : Ultrafilter G := Ultrafilter.of (comap q (W : Filter (G ⧸ N)) ⊓ 𝓟 A) with hu
  have huA : A ∈ u := Ultrafilter.of_le _ (mem_inf_of_right (mem_principal_self _))
  have huW : u.map q = W := by
    refine Ultrafilter.coe_le_coe.1 ?_
    exact map_le_iff_le_comap.2 (le_trans (Ultrafilter.of_le _) inf_le_left)
  obtain ⟨K, hK, hAK⟩ := hc A hA
  obtain ⟨k, _, hk⟩ := hK.ultrafilter_le_nhds u (le_principal_iff.2 (Filter.mem_of_superset huA hAK))
  have hqk : q k = 0 := by
    have h1 : Tendsto q (u : Filter G) (𝓝 (q k)) := (continuous_quotient_mk'.tendsto k).comp
      (show Tendsto id (u : Filter G) (𝓝 k) from hk)
    have h2 : Tendsto q (u : Filter G) (𝓝 0) := by
      have : Filter.map q (u : Filter G) ≤ 𝓝 0 := by
        rw [← Ultrafilter.coe_map, huW]
        exact hW
      exact this
    exact tendsto_nhds_unique h1 h2
  have hkN : k ∈ N := (QuotientAddGroup.eq_zero_iff _).1 hqk
  set B : Set G := Set.image2 (· + ·) A {-k} with hB
  have hBI : B ∈ I := hI.add A hA _ (hI.single (-k))
  refine lift_of_mem hBI fun U hU => ?_
  have h1 : {x : G | x - k ∈ U} ∈ u := by
    have h2 : Tendsto (fun x : G => x - k) (u : Filter G) (𝓝 0) := by
      have h3 : Tendsto (fun x : G => x - k) (𝓝 k) (𝓝 0) := by
        have := (continuous_sub_right k).tendsto k
        rwa [sub_self] at this
      exact h3.mono_left hk
    exact h2 hU
  have h4 : q '' ({x : G | x - k ∈ U} ∩ A) ∈ W := by
    rw [← huW]
    exact Ultrafilter.mem_map.2 (Filter.mem_of_superset (inter_mem h1 huA) fun x hx => ⟨x, hx, rfl⟩)
  refine Filter.mem_of_superset h4 ?_
  rintro _ ⟨x, ⟨hxU, hxA⟩, rfl⟩
  refine ⟨x - k, ⟨hxU, x, hxA, -k, rfl, (sub_eq_add_neg x k).symm⟩, ?_⟩
  show q (x - k) = q x
  rw [hq]
  show ((x - k : G) : G ⧸ N) = (x : G ⧸ N)
  rw [QuotientAddGroup.mk_sub, (QuotientAddGroup.eq_zero_iff _).2 hkN, sub_zero]

/-! ## Elements of `⊕ ℤ/2` -/

abbrev V := ℕ →₀ ZMod 2

noncomputable def e (n : ℕ) : V := Finsupp.single n 1

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a
  decide

theorem add_self_V {ι : Type} (x : ι →₀ ZMod 2) : x + x = 0 := by
  ext i
  rw [Finsupp.add_apply, Finsupp.zero_apply]
  exact CharTwo.add_self_eq_zero _

theorem eq_sum_support (x : V) : x = ∑ n ∈ x.support, e n := by
  conv_lhs => rw [← Finsupp.sum_single x]
  refine Finset.sum_congr rfl fun n hn => ?_
  rcases zmod2_cases (x n) with h | h
  · exact absurd h (Finsupp.mem_support_iff.1 hn)
  · rw [h]
    rfl

/-- A discrete copy of `⊕ ℤ/2`. -/
def Disc (ι : Type) := ι →₀ ZMod 2

noncomputable instance (ι : Type) : AddCommGroup (Disc ι) := inferInstanceAs (AddCommGroup (ι →₀ ZMod 2))
instance (ι : Type) : TopologicalSpace (Disc ι) := ⊥
instance (ι : Type) : DiscreteTopology (Disc ι) := ⟨rfl⟩

def toD {ι : Type} (x : ι →₀ ZMod 2) : Disc ι := x
def ofD {ι : Type} (x : Disc ι) : ι →₀ ZMod 2 := x

theorem ofD_add {ι : Type} (x y : Disc ι) : ofD (x + y) = ofD x + ofD y := rfl
theorem ofD_zero {ι : Type} : ofD (0 : Disc ι) = 0 := rfl
theorem disc_add_self {ι : Type} (x : Disc ι) : x + x = 0 := add_self_V (ofD x)

/-! ## A metrizable topology -/

namespace Metric

open PG.PretopEx.Countably

/-- The sets of numbers with a convergent sum of reciprocals. -/
def Small (P : Set ℕ) : Prop := Summable (P.indicator fun n : ℕ => (1 : ℝ) / (n + 1))

theorem small_mono {P Q : Set ℕ} (h : P ⊆ Q) (hQ : Small Q) : Small P := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hQ
  · exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · exact Set.indicator_le_indicator_of_subset h (fun _ => by positivity) _

theorem small_finite {P : Set ℕ} (h : P.Finite) : Small P := by
  refine summable_of_ne_finset_zero (s := h.toFinset) fun n hn => ?_
  exact Set.indicator_of_notMem (fun hp => hn (h.mem_toFinset.2 hp)) _

theorem small_union {P Q : Set ℕ} (hP : Small P) (hQ : Small Q) : Small (P ∪ Q) := by
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) (Summable.add hP hQ)
  · exact Set.indicator_nonneg (fun _ _ => by positivity) _
  · have h0 : (0 : ℝ) ≤ 1 / (n + 1) := by positivity
    by_cases h1 : n ∈ P
    · rw [Set.indicator_of_mem (mem_union_left _ h1), Set.indicator_of_mem h1]
      exact le_add_of_nonneg_right (Set.indicator_nonneg (fun _ _ => by positivity) _)
    · by_cases h2 : n ∈ Q
      · rw [Set.indicator_of_mem (mem_union_right _ h2), Set.indicator_of_mem h2,
          Set.indicator_of_notMem h1, zero_add]
      · rw [Set.indicator_of_notMem (by simp [h1, h2]), Set.indicator_of_notMem h1,
          Set.indicator_of_notMem h2, add_zero]

theorem not_small_univ : ¬ Small univ := by
  intro h
  unfold Small at h
  rw [Set.indicator_univ] at h
  have h1 : Summable fun n : ℕ => (1 : ℝ) / n := by
    refine (summable_nat_add_iff 1).1 ?_
    simpa using h
  exact Real.not_summable_one_div_natCast h1

abbrev G := V × Disc ℕ

/-- The generators: the points `(eₙ, eₙ)`, and the points `(eₙ, 0)` with `n ∈ P`. -/
def gens (P : Set ℕ) : Set G :=
  range (fun n => ((e n, toD (e n)) : G)) ∪ (fun n => ((e n, 0) : G)) '' P

def S (P : Set ℕ) : ℕ → Set G
  | 0 => {0}
  | k + 1 => S P k ∪ (S P k + gens P)

def I : Set (Set G) := {B | ∃ F : Set G, F.Finite ∧ ∃ P : Set ℕ, Small P ∧ ∃ k, B ⊆ F + S P k}

theorem S_mono_k (P : Set ℕ) : Monotone (S P) := monotone_nat_of_le_succ fun _ => subset_union_left

theorem zero_mem_S (P : Set ℕ) (k : ℕ) : (0 : G) ∈ S P k := S_mono_k P (Nat.zero_le k) rfl

theorem gens_mono {P Q : Set ℕ} (h : P ⊆ Q) : gens P ⊆ gens Q :=
  union_subset_union_right _ (image_mono h)

theorem S_mono_P {P Q : Set ℕ} (h : P ⊆ Q) : ∀ k, S P k ⊆ S Q k
  | 0 => subset_rfl
  | k + 1 => union_subset_union (S_mono_P h k) (add_subset_add (S_mono_P h k) (gens_mono h))

theorem S_add (P : Set ℕ) (m : ℕ) : ∀ n, S P m + S P n ⊆ S P (m + n)
  | 0 => by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hb' : b = 0 := hb
    show a + b ∈ S P m
    rw [hb', add_zero]
    exact ha
  | n + 1 => by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rcases hb with hb | ⟨c, hc, g, hg, rfl⟩
    · exact S_mono_k P (Nat.le_succ _) (S_add P m n ⟨a, ha, b, hb, rfl⟩)
    · show a + (c + g) ∈ S P (m + n + 1)
      rw [← add_assoc]
      exact Or.inr ⟨a + c, S_add P m n ⟨a, ha, c, hc, rfl⟩, g, hg, rfl⟩

theorem neg_eq (x : G) : -x = x := by
  have h : x + x = 0 := Prod.ext (add_self_V x.1) (disc_add_self x.2)
  exact neg_eq_of_add_eq_zero_left h

/-- On `S P k` the difference of the two coordinates lives on `P`, and the first has at most `k` points. -/
theorem S_diff (P : Set ℕ) : ∀ k, ∀ z ∈ S P k, (∀ n, z.1 n ≠ ofD z.2 n → n ∈ P) ∧ z.1.support.card ≤ k := by
  intro k
  induction k with
  | zero =>
    intro z hz
    have hz' : z = 0 := hz
    subst hz'
    exact ⟨fun n h => absurd rfl h, by simp⟩
  | succ k ih =>
    rintro z (hz | ⟨c, hc, g, hg, rfl⟩)
    · exact ⟨(ih z hz).1, le_trans (ih z hz).2 (Nat.le_succ k)⟩
    · obtain ⟨h1, h2⟩ := ih c hc
      have hg1 : (∀ n, g.1 n ≠ ofD g.2 n → n ∈ P) ∧ g.1.support.card ≤ 1 := by
        rcases hg with ⟨m, rfl⟩ | ⟨m, hm, rfl⟩
        · exact ⟨fun n h => absurd rfl h, le_trans (Finset.card_le_card Finsupp.support_single_subset) (by simp)⟩
        · refine ⟨fun n h => ?_, le_trans (Finset.card_le_card Finsupp.support_single_subset) (by simp)⟩
          have h' : (Finsupp.single m (1 : ZMod 2)) n ≠ 0 := h
          rw [Finsupp.single_apply] at h'
          split_ifs at h' with hmn
          · exact hmn ▸ hm
          · exact absurd rfl h'
      refine ⟨fun n h => ?_, ?_⟩
      · by_contra hn
        have a1 : c.1 n = ofD c.2 n := by
          by_contra h'
          exact hn (h1 n h')
        have a2 : g.1 n = ofD g.2 n := by
          by_contra h'
          exact hn (hg1.1 n h')
        apply h
        show (c.1 + g.1) n = (ofD c.2 + ofD g.2) n
        rw [Finsupp.add_apply, Finsupp.add_apply, a1, a2]
      · show (c.1 + g.1).support.card ≤ k + 1
        exact le_trans (Finset.card_le_card Finsupp.support_add)
          (le_trans (Finset.card_union_le _ _) (Nat.add_le_add h2 hg1.2))

theorem admissible : AdmIdeal I where
  sub := fun A ⟨F, hF, P, hP, k, h⟩ B hB => ⟨F, hF, P, hP, k, hB.trans h⟩
  union := by
    rintro A ⟨F, hF, P, hP, k, h⟩ B ⟨F', hF', Q, hQ, l, h'⟩
    refine ⟨F ∪ F', hF.union hF', P ∪ Q, small_union hP hQ, max k l, union_subset ?_ ?_⟩
    · exact h.trans (add_subset_add subset_union_left
        ((S_mono_P subset_union_left k).trans (S_mono_k _ (le_max_left _ _))))
    · exact h'.trans (add_subset_add subset_union_right
        ((S_mono_P subset_union_right l).trans (S_mono_k _ (le_max_right _ _))))
  single := fun x => ⟨{x}, finite_singleton x, ∅, small_finite finite_empty, 0, by
    rintro y rfl
    exact ⟨y, rfl, 0, rfl, add_zero y⟩⟩
  proper := by
    rintro ⟨F, hF, P, _, k, h⟩
    classical
    set M : ℕ := hF.toFinset.sup (fun f => f.1.support.card) with hM
    set x : V := ∑ n ∈ Finset.range (M + k + 1), e n with hx
    have hxapp : ∀ n, n < M + k + 1 → x n = 1 := by
      intro n hn
      rw [hx, Finsupp.finsetSum_apply, Finset.sum_eq_single n]
      · exact Finsupp.single_eq_same
      · intro m _ hm
        exact Finsupp.single_eq_of_ne (Ne.symm hm)
      · intro hn'
        exact absurd (Finset.mem_range.2 hn) hn'
    obtain ⟨f, hf, s, hs, hfs⟩ := h (mem_univ ((x, 0) : G))
    have h1 : x = f.1 + s.1 := (congrArg Prod.fst hfs).symm
    have h2 : Finset.range (M + k + 1) ⊆ f.1.support ∪ s.1.support := by
      intro n hn
      have : x n ≠ 0 := by
        rw [hxapp n (Finset.mem_range.1 hn)]
        exact one_ne_zero
      rw [h1] at this
      exact Finsupp.support_add (Finsupp.mem_support_iff.2 this)
    have h3 := le_trans (Finset.card_le_card h2) (Finset.card_union_le _ _)
    rw [Finset.card_range] at h3
    have h4 : f.1.support.card ≤ M := Finset.le_sup (f := fun f : G => f.1.support.card) (hF.mem_toFinset.2 hf)
    have h5 := (S_diff P k s hs).2
    omega
  add := by
    rintro A ⟨F, hF, P, hP, k, h⟩ B ⟨F', hF', Q, hQ, l, h'⟩
    refine ⟨F + F', hF.add hF', P ∪ Q, small_union hP hQ, k + l, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨f, hf, s, hs, rfl⟩ := h ha
    obtain ⟨g, hg, t, ht, rfl⟩ := h' hb
    refine ⟨f + g, ⟨f, hf, g, hg, rfl⟩, s + t, S_add _ k l
      ⟨s, S_mono_P subset_union_left k hs, t, S_mono_P subset_union_right l ht, rfl⟩, ?_⟩
    show f + g + (s + t) = f + s + (g + t)
    abel
  neg := by
    intro A hA
    have : (fun x : G => -x) '' A = A := by
      rw [show (fun x : G => -x) = id from funext neg_eq, image_id]
    rwa [this]

/-- The subgroup that is divided out: the second factor. -/
def N : AddSubgroup G := (AddMonoidHom.fst V (Disc ℕ)).ker

theorem N_closed : IsClosed (N : Set G) := by
  have h : (N : Set G) = Prod.fst ⁻¹' {0} := rfl
  rw [h]
  exact isClosed_singleton.preimage continuous_fst

theorem mk_eq_iff (a b : G) : (a : G ⧸ N) = b ↔ a.1 = b.1 := by
  rw [QuotientAddGroup.eq]
  show (-a + b).1 = 0 ↔ a.1 = b.1
  rw [Prod.fst_add, Prod.fst_neg, neg_add_eq_zero]

noncomputable def down : G ⧸ N →+ V :=
  QuotientAddGroup.lift N (AddMonoidHom.fst V (Disc ℕ)) le_rfl

theorem down_mk (a : G) : down (a : G ⧸ N) = a.1 := rfl

theorem down_continuous : Continuous (down : G ⧸ N → V) :=
  (QuotientAddGroup.isQuotientMap_mk N).continuous_iff.2 continuous_fst

theorem tendsto_zero_iff (x : ℕ → V) :
    Tendsto x atTop (𝓝 0) ↔ ∀ m, ∀ᶠ i in atTop, x i m = 0 := by
  constructor
  · intro h m
    exact h.eventually (show ∀ᶠ y in 𝓝 (0 : V), y m = 0 from
      (mem_nhds_zero _).2 ⟨{m}, fun y hy => hy m (Finset.mem_singleton_self m)⟩)
  · intro h s hs
    obtain ⟨E, hE⟩ := (mem_nhds_zero _).1 hs
    have : ∀ᶠ i in atTop, ∀ m ∈ E, x i m = 0 := (Finset.eventually_all E).2 fun m _ => h m
    exact this.mono fun i hi => hE (x i) hi

theorem e_tendsto : Tendsto e atTop (𝓝 0) := by
  refine (tendsto_zero_iff e).2 fun m => eventually_atTop.2 ⟨m + 1, fun i hi => ?_⟩
  exact Finsupp.single_eq_of_ne (by omega)

theorem differ : PG.quotC N (nullXi I) ≠ nullTarget N I := by
  intro heq
  set A : Set G := range (fun n => ((e n, toD (e n)) : G)) with hA
  have hAI : A ∈ I := by
    refine ⟨{0}, finite_singleton 0, ∅, small_finite finite_empty, 1, ?_⟩
    rintro _ ⟨n, rfl⟩
    refine ⟨0, rfl, (e n, toD (e n)), ?_, zero_add _⟩
    exact Or.inr ⟨0, rfl, _, Or.inl ⟨n, rfl⟩, zero_add _⟩
  have hU : Prod.snd ⁻¹' {0} ∈ 𝓝 (0 : G) :=
    ((isOpen_discrete _).preimage continuous_snd).mem_nhds rfl
  obtain ⟨s, hs, W, hW, hsub⟩ :=
    (quotient_eq_iff admissible).1 heq A hAI (fun _ => Prod.snd ⁻¹' {0}) (fun _ _ => hU)
  have hunion : (⋃ B ∈ s, B) ∈ I := by
    classical
    clear hsub
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact ⟨∅, finite_empty, ∅, small_finite finite_empty, 0, empty_subset _⟩
    | insert B t _ ih =>
      rw [Finset.set_biUnion_insert]
      exact admissible.union _ (hs B (Finset.mem_insert_self _ _)) _
        (ih fun C hC => hs C (Finset.mem_insert_of_mem hC))
  obtain ⟨F, hF, P, hP, k, hFk⟩ := hunion
  have hb : Tendsto (fun n => ((e n, 0) : G)) atTop (𝓝 0) := e_tendsto.prodMk_nhds tendsto_const_nhds
  have hq : ∀ᶠ n in atTop, (QuotientAddGroup.mk ((e n, 0) : G) : G ⧸ N) ∈ W :=
    (tendsto_mk_zero.comp hb).eventually_mem hW
  obtain ⟨n0, hn0⟩ := eventually_atTop.1 hq
  set R : Set ℕ := ⋃ f ∈ F, ((f.1 - ofD f.2 : V).support : Set ℕ) with hR
  have hRfin : R.Finite := hF.biUnion fun f _ => (f.1 - ofD f.2 : V).support.finite_toSet
  have hcover : (univ : Set ℕ) ⊆ Iio n0 ∪ (P ∪ R) := by
    intro n _
    by_cases hn : n < n0
    · exact Or.inl hn
    refine Or.inr ?_
    have h1 : (QuotientAddGroup.mk ((e n, 0) : G) : G ⧸ N)
        ∈ W ∩ (QuotientAddGroup.mk : G → G ⧸ N) '' A := by
      refine ⟨hn0 n (not_lt.1 hn), (e n, toD (e n)), ⟨n, rfl⟩, ?_⟩
      exact (mk_eq_iff _ _).2 rfl
    obtain ⟨B, hB, z, ⟨hz2, hzB⟩, hz⟩ := mem_iUnion₂.1 (hsub h1)
    have hz1 : z.1 = e n := (mk_eq_iff _ _).1 hz
    have hz2' : ofD z.2 = 0 := by
      have : z.2 = 0 := hz2
      rw [this, ofD_zero]
    obtain ⟨f, hf, t, ht, hft⟩ := hFk (mem_iUnion₂.2 ⟨B, hB, hzB⟩)
    by_contra hno
    have hnP : n ∉ P := fun h => hno (Or.inl h)
    have hnR : (f.1 - ofD f.2 : V) n = 0 := by
      by_contra h
      exact hno (Or.inr (mem_biUnion hf (Finsupp.mem_support_iff.2 h)))
    have htn : t.1 n = ofD t.2 n := by
      by_contra h
      exact hnP ((S_diff P k t ht).1 n h)
    have e1 : f.1 + t.1 = e n := by
      rw [← hz1, ← hft]
      rfl
    have e2 : ofD f.2 + ofD t.2 = 0 := by
      rw [← hz2', ← hft]
      rfl
    have e1' := DFunLike.congr_fun e1 n
    have e2' := DFunLike.congr_fun e2 n
    rw [Finsupp.add_apply, show e n n = 1 from Finsupp.single_eq_same] at e1'
    rw [Finsupp.add_apply, Finsupp.zero_apply] at e2'
    rw [Finsupp.sub_apply, sub_eq_zero] at hnR
    rw [hnR, htn, e2'] at e1'
    exact zero_ne_one e1'
  exact not_small_univ (small_mono hcover
    (small_union (small_finite (finite_Iio n0)) (small_union hP (small_finite hRfin))))

/-- Every sequence in the image of a member of the ideal which converges to `0` in the quotient has a subsequence
that lifts. -/
theorem lifts (A : Set G) (hA : A ∈ I) (h : ℕ → G ⧸ N)
    (hhA : ∀ i, h i ∈ (QuotientAddGroup.mk : G → G ⧸ N) '' A) (hh : Tendsto h atTop (𝓝 0)) :
    ∃ B ∈ I, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : ℕ → G, (∀ k, a k ∈ B) ∧
      (∀ k, (QuotientAddGroup.mk (a k) : G ⧸ N) = h (φ k)) ∧ Tendsto a atTop (𝓝 0) := by
  classical
  obtain ⟨F, hF, P, _, k, hFk⟩ := hA
  set M : ℕ := hF.toFinset.sup (fun f => f.1.support.card) with hM
  set x : ℕ → V := fun i => down (h i) with hx
  have hcard : ∀ i, (x i).support.card ≤ M + k := by
    intro i
    obtain ⟨z, hz, hzh⟩ := hhA i
    obtain ⟨f, hf, s, hs, rfl⟩ := hFk hz
    have h1 : x i = f.1 + s.1 := by
      show down (h i) = _
      rw [← hzh]
      rfl
    rw [h1]
    refine le_trans (Finset.card_le_card Finsupp.support_add)
      (le_trans (Finset.card_union_le _ _) (Nat.add_le_add ?_ (S_diff P k s hs).2))
    exact Finset.le_sup (f := fun f : G => f.1.support.card) (hF.mem_toFinset.2 hf)
  have hx0 : Tendsto x atTop (𝓝 0) := by
    have := (down_continuous.tendsto 0).comp hh
    rwa [map_zero] at this
  have hev : ∀ j, ∀ᶠ i in atTop, ∀ m ∈ Finset.range (2 ^ j), x i m = 0 := fun j =>
    (Finset.eventually_all _).2 fun m _ => (tendsto_zero_iff x).1 hx0 m
  obtain ⟨φ, hφ, hmem⟩ := extraction_forall_of_eventually' (fun j =>
    eventually_atTop.1 (hev j))
  set Q : Set ℕ := ⋃ j, ((x (φ j)).support : Set ℕ) with hQ
  have hQsmall : Small Q := by
    refine summable_of_sum_le (c := ((M + k : ℕ) : ℝ) * 2)
      (fun n => Set.indicator_nonneg (fun _ _ => by positivity) _) fun T => ?_
    have hT : ∃ J, ∀ n ∈ T, n ∈ Q → ∃ j ∈ Finset.range J, n ∈ (x (φ j)).support := by
      have each : ∀ n, ∃ j, n ∈ Q → n ∈ (x (φ j)).support := by
        intro n
        by_cases hn : n ∈ Q
        · obtain ⟨j, hj⟩ := mem_iUnion.1 hn
          exact ⟨j, fun _ => hj⟩
        · exact ⟨0, fun h => absurd h hn⟩
      choose g hg using each
      exact ⟨T.sup g + 1, fun n hn hnQ =>
        ⟨g n, Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hn)), hg n hnQ⟩⟩
    obtain ⟨J, hJ⟩ := hT
    set w : ℕ → ℝ := fun n => (1 : ℝ) / (n + 1) with hw
    have w0 : ∀ n, 0 ≤ w n := fun n => by
      rw [hw]
      positivity
    have h1 : ∑ n ∈ T, Q.indicator w n ≤ ∑ j ∈ Finset.range J, ∑ n ∈ (x (φ j)).support, w n := by
      have h2 : ∑ n ∈ T, Q.indicator w n
          ≤ ∑ n ∈ T, ∑ j ∈ Finset.range J, (if n ∈ (x (φ j)).support then w n else 0) := by
        refine Finset.sum_le_sum fun n hn => ?_
        have nonneg : ∀ j ∈ Finset.range J, 0 ≤ (if n ∈ (x (φ j)).support then w n else 0) := by
          intro j _
          split_ifs
          · exact w0 n
          · exact le_rfl
        by_cases hnQ : n ∈ Q
        · obtain ⟨j, hj, hnj⟩ := hJ n hn hnQ
          rw [Set.indicator_of_mem hnQ]
          refine le_trans (le_of_eq ?_) (Finset.single_le_sum nonneg hj)
          rw [if_pos hnj]
        · rw [Set.indicator_of_notMem hnQ]
          exact Finset.sum_nonneg nonneg
      refine le_trans h2 ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [← Finset.sum_filter]
      exact Finset.sum_le_sum_of_subset_of_nonneg (fun n hn => (Finset.mem_filter.1 hn).2) fun n _ _ => w0 n
    have h3 : ∀ j, ∑ n ∈ (x (φ j)).support, w n ≤ ((M + k : ℕ) : ℝ) * (1 / 2) ^ j := by
      intro j
      have h4 : ∀ n ∈ (x (φ j)).support, w n ≤ (1 / 2 : ℝ) ^ j := by
        intro n hn
        have h5 : 2 ^ j ≤ n := by
          by_contra h
          exact Finsupp.mem_support_iff.1 hn (hmem j n (Finset.mem_range.2 (not_le.1 h)))
        have h6 : ((2 : ℝ) ^ j) ≤ (n : ℝ) + 1 := by
          have : ((2 ^ j : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast h5
          push_cast at this
          linarith
        rw [hw, one_div_pow]
        exact one_div_le_one_div_of_le (by positivity) h6
      refine le_trans (Finset.sum_le_sum h4) ?_
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard (φ j)) (by positivity)
    refine le_trans h1 (le_trans (Finset.sum_le_sum fun j _ => h3 j) ?_)
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (sum_geometric_two_le J) (by positivity)
  have mem : ∀ s : Finset ℕ, (↑s : Set ℕ) ⊆ Q → ((∑ n ∈ s, e n, 0) : G) ∈ S Q s.card := by
    intro s
    induction s using Finset.induction with
    | empty =>
      intro _
      rw [Finset.sum_empty]
      exact zero_mem_S Q _
    | insert m t hm ih =>
      intro hsub
      rw [Finset.sum_insert hm, Finset.card_insert_of_notMem hm]
      have h1 := ih fun n hn => hsub (Finset.mem_insert_of_mem hn)
      refine Or.inr ⟨_, h1, (e m, 0), Or.inr ⟨m, hsub (Finset.mem_insert_self _ _), rfl⟩, ?_⟩
      exact Prod.ext (add_comm _ _) (add_zero _)
  refine ⟨S Q (M + k), ⟨{0}, finite_singleton 0, Q, hQsmall, M + k, fun z hz => ⟨0, rfl, z, hz, zero_add z⟩⟩,
    φ, hφ, fun j => (x (φ j), 0), fun j => ?_, fun j => ?_, ?_⟩
  · have h1 := mem (x (φ j)).support (subset_iUnion (fun j => ((x (φ j)).support : Set ℕ)) j)
    rw [← eq_sum_support] at h1
    exact S_mono_k Q (hcard (φ j)) h1
  · obtain ⟨z, _, hzh⟩ := hhA (φ j)
    rw [← hzh]
    refine (mk_eq_iff _ _).2 ?_
    show x (φ j) = z.1
    show down (h (φ j)) = z.1
    rw [← hzh]
    rfl
  · exact (hx0.comp hφ.tendsto_atTop).prodMk_nhds tendsto_const_nhds

end Metric

/-! ## A topology without convergent sequences -/

namespace Bohr

/-- `⊕ ℤ/2` with the topology of all its characters. -/
def HB := ℕ →₀ ZMod 2

noncomputable instance : AddCommGroup HB := inferInstanceAs (AddCommGroup V)
noncomputable instance : Module (ZMod 2) HB := inferInstanceAs (Module (ZMod 2) V)

def toB (x : V) : HB := x
def ofB (x : HB) : V := x

noncomputable def iota : HB →+ ((HB →+ ZMod 2) → ZMod 2) where
  toFun x := fun χ => χ x
  map_zero' := by
    funext χ
    simp
  map_add' x y := by
    funext χ
    simp

noncomputable instance : TopologicalSpace HB := TopologicalSpace.induced iota inferInstance

instance : IsTopologicalAddGroup HB := isTopologicalAddGroup_induced iota

theorem iota_injective : Function.Injective iota := by
  intro x y h
  refine (show ofB x = ofB y → x = y from id) (Finsupp.ext fun n => ?_)
  let χ : HB →+ ZMod 2 :=
    { toFun := fun z => ofB z n
      map_zero' := rfl
      map_add' := fun a b => rfl }
  exact congrFun h χ

instance : T2Space HB :=
  (Topology.IsEmbedding.mk (Topology.IsInducing.mk rfl) iota_injective).t2Space

theorem mem_nhds_zero (s : Set HB) :
    s ∈ 𝓝 (0 : HB) ↔ ∃ E : Finset (HB →+ ZMod 2), ∀ x : HB, (∀ χ ∈ E, χ x = 0) → x ∈ s := by
  classical
  rw [nhds_induced, Filter.mem_comap]
  constructor
  · rintro ⟨t, ht, hts⟩
    rw [map_zero, nhds_pi, Filter.mem_pi] at ht
    obtain ⟨J, hJ, u, hu, hsub⟩ := ht
    refine ⟨hJ.toFinset, fun x hx => hts (hsub fun χ hχ => ?_)⟩
    have h0 : iota x χ = 0 := hx χ (hJ.mem_toFinset.2 hχ)
    rw [h0]
    exact mem_of_mem_nhds (hu χ)
  · rintro ⟨E, hE⟩
    refine ⟨(E : Set (HB →+ ZMod 2)).pi fun _ => {0}, ?_, fun x hx => hE x fun χ hχ => hx χ hχ⟩
    rw [map_zero]
    refine set_pi_mem_nhds E.finite_toSet fun χ _ => ?_
    exact (isOpen_discrete _).mem_nhds rfl

abbrev J := {p : ℕ × ℕ // p.1 < p.2}
abbrev G := HB × Disc J

noncomputable def pt (p : J) : HB := toB (e p.1.1 + e p.1.2)

noncomputable def gen : Set G := range fun p : J => ((pt p, toD (Finsupp.single p 1)) : G)

noncomputable def D : ℕ → Set G
  | 0 => {0}
  | m + 1 => D m ∪ (D m + gen)

noncomputable def I : Set (Set G) := {B | ∃ F : Set G, F.Finite ∧ ∃ m, B ⊆ F + D m}

theorem D_mono : Monotone D := monotone_nat_of_le_succ fun _ => subset_union_left

theorem zero_mem_D (m : ℕ) : (0 : G) ∈ D m := D_mono (Nat.zero_le m) rfl

theorem D_add (m : ℕ) : ∀ n, D m + D n ⊆ D (m + n)
  | 0 => by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    have hb' : b = 0 := hb
    show a + b ∈ D m
    rw [hb', add_zero]
    exact ha
  | n + 1 => by
    rintro _ ⟨a, ha, b, hb, rfl⟩
    rcases hb with hb | ⟨c, hc, g, hg, rfl⟩
    · exact D_mono (Nat.le_succ _) (D_add m n ⟨a, ha, b, hb, rfl⟩)
    · show a + (c + g) ∈ D (m + n + 1)
      rw [← add_assoc]
      exact Or.inr ⟨a + c, D_add m n ⟨a, ha, c, hc, rfl⟩, g, hg, rfl⟩

noncomputable def phi : (J →₀ ZMod 2) →ₗ[ZMod 2] V := Finsupp.linearCombination (ZMod 2) fun p => ofB (pt p)

theorem D_graph : ∀ m, ∀ z ∈ D m, ofB z.1 = phi (ofD z.2) ∧ (ofB z.1).support.card ≤ 2 * m := by
  intro m
  induction m with
  | zero =>
    intro z hz
    have hz' : z = 0 := hz
    subst hz'
    refine ⟨?_, by simp [ofB]; rfl⟩
    show (0 : V) = phi 0
    rw [map_zero]
  | succ m ih =>
    rintro z (hz | ⟨c, hc, g, ⟨p, rfl⟩, rfl⟩)
    · exact ⟨(ih z hz).1, le_trans (ih z hz).2 (by omega)⟩
    · obtain ⟨h1, h2⟩ := ih c hc
      refine ⟨?_, ?_⟩
      · show ofB c.1 + ofB (pt p) = phi (ofD c.2 + Finsupp.single p 1)
        refine Eq.trans ?_ (phi.map_add (ofD c.2) (Finsupp.single p (1 : ZMod 2))).symm
        congr 1
        unfold phi
        rw [Finsupp.linearCombination_single, one_smul]
      · show (ofB c.1 + ofB (pt p)).support.card ≤ 2 * (m + 1)
        have h3 : (ofB (pt p)).support.card ≤ 2 := by
          show (e p.1.1 + e p.1.2).support.card ≤ 2
          refine le_trans (Finset.card_le_card Finsupp.support_add) (le_trans (Finset.card_union_le _ _) ?_)
          exact Nat.add_le_add
            (le_trans (Finset.card_le_card Finsupp.support_single_subset) (le_of_eq (Finset.card_singleton _)))
            (le_trans (Finset.card_le_card Finsupp.support_single_subset) (le_of_eq (Finset.card_singleton _)))
        have h4 := le_trans (Finset.card_le_card (Finsupp.support_add (g₁ := ofB c.1) (g₂ := ofB (pt p))))
          (Finset.card_union_le _ _)
        omega

theorem neg_eq (x : G) : -x = x := by
  have h : x + x = 0 := Prod.ext (add_self_V (ofB x.1)) (disc_add_self x.2)
  exact neg_eq_of_add_eq_zero_left h

theorem admissible : AdmIdeal I where
  sub := fun A ⟨F, hF, m, h⟩ B hB => ⟨F, hF, m, hB.trans h⟩
  union := by
    rintro A ⟨F, hF, k, h⟩ B ⟨F', hF', l, h'⟩
    refine ⟨F ∪ F', hF.union hF', max k l, union_subset ?_ ?_⟩
    · exact h.trans (add_subset_add subset_union_left (D_mono (le_max_left _ _)))
    · exact h'.trans (add_subset_add subset_union_right (D_mono (le_max_right _ _)))
  single := fun x => ⟨{x}, finite_singleton x, 0, by
    rintro y rfl
    exact ⟨y, rfl, 0, rfl, add_zero y⟩⟩
  proper := by
    rintro ⟨F, hF, m, h⟩
    classical
    set M : ℕ := hF.toFinset.sup (fun f => (ofB f.1).support.card) with hM
    set x : V := ∑ n ∈ Finset.range (M + 2 * m + 1), e n with hx
    have hxapp : ∀ n, n < M + 2 * m + 1 → x n = 1 := by
      intro n hn
      rw [hx, Finsupp.finsetSum_apply, Finset.sum_eq_single n]
      · exact Finsupp.single_eq_same
      · intro k _ hk
        exact Finsupp.single_eq_of_ne (Ne.symm hk)
      · intro hn'
        exact absurd (Finset.mem_range.2 hn) hn'
    obtain ⟨f, hf, s, hs, hfs⟩ := h (mem_univ ((toB x, 0) : G))
    have h1 : x = ofB f.1 + ofB s.1 := (congrArg (fun z : G => ofB z.1) hfs).symm
    have h2 : Finset.range (M + 2 * m + 1) ⊆ (ofB f.1).support ∪ (ofB s.1).support := by
      intro n hn
      have : x n ≠ 0 := by
        rw [hxapp n (Finset.mem_range.1 hn)]
        exact one_ne_zero
      rw [h1] at this
      exact Finsupp.support_add (Finsupp.mem_support_iff.2 this)
    have h3 := le_trans (Finset.card_le_card h2) (Finset.card_union_le _ _)
    rw [Finset.card_range] at h3
    have h4 : (ofB f.1).support.card ≤ M :=
      Finset.le_sup (f := fun f : G => (ofB f.1).support.card) (hF.mem_toFinset.2 hf)
    have h5 := (D_graph m s hs).2
    omega
  add := by
    rintro A ⟨F, hF, k, h⟩ B ⟨F', hF', l, h'⟩
    refine ⟨F + F', hF.add hF', k + l, ?_⟩
    rintro _ ⟨a, ha, b, hb, rfl⟩
    obtain ⟨f, hf, s, hs, rfl⟩ := h ha
    obtain ⟨g, hg, t, ht, rfl⟩ := h' hb
    refine ⟨f + g, ⟨f, hf, g, hg, rfl⟩, s + t, D_add k l ⟨s, hs, t, ht, rfl⟩, ?_⟩
    show f + g + (s + t) = f + s + (g + t)
    abel
  neg := by
    intro A hA
    have : (fun x : G => -x) '' A = A := by
      rw [show (fun x : G => -x) = id from funext neg_eq, image_id]
    rwa [this]

/-- The ideal is countably generated. -/
theorem countably_generated : ∃ E : ℕ → Set G, (∀ n, E n ∈ I) ∧ ∀ B ∈ I, ∃ n, B ⊆ E n := by
  classical
  haveI : Countable HB := inferInstanceAs (Countable V)
  haveI : Countable (Disc J) := inferInstanceAs (Countable (J →₀ ZMod 2))
  obtain ⟨f, hf⟩ := exists_surjective_nat (Finset G × ℕ)
  refine ⟨fun n => ((f n).1 : Set G) + D (f n).2, fun n => ⟨_, (f n).1.finite_toSet, _, subset_rfl⟩, ?_⟩
  rintro B ⟨F, hF, m, h⟩
  obtain ⟨n, hn⟩ := hf (hF.toFinset, m)
  refine ⟨n, ?_⟩
  show B ⊆ ((f n).1 : Set G) + D (f n).2
  rw [hn]
  simpa using h

def N : AddSubgroup G := (AddMonoidHom.fst HB (Disc J)).ker

theorem N_closed : IsClosed (N : Set G) := by
  have h : (N : Set G) = Prod.fst ⁻¹' {0} := rfl
  rw [h]
  exact isClosed_singleton.preimage continuous_fst

theorem mk_eq_iff (a b : G) : (a : G ⧸ N) = b ↔ a.1 = b.1 := by
  rw [QuotientAddGroup.eq]
  show (-a + b).1 = 0 ↔ a.1 = b.1
  rw [Prod.fst_add, Prod.fst_neg, neg_add_eq_zero]

noncomputable def down : G ⧸ N →+ HB :=
  QuotientAddGroup.lift N (AddMonoidHom.fst HB (Disc J)) le_rfl

theorem down_continuous : Continuous (down : G ⧸ N → HB) :=
  (QuotientAddGroup.isQuotientMap_mk N).continuous_iff.2 continuous_fst

theorem differ : PG.quotC N (nullXi I) ≠ nullTarget N I := by
  classical
  intro heq
  have hAI : gen ∈ I := by
    refine ⟨{0}, finite_singleton 0, 1, fun z hz => ⟨0, rfl, z, ?_, zero_add z⟩⟩
    exact Or.inr ⟨0, rfl, z, hz, zero_add z⟩
  have hU : Prod.snd ⁻¹' {0} ∈ 𝓝 (0 : G) :=
    ((isOpen_discrete _).preimage continuous_snd).mem_nhds rfl
  obtain ⟨s, hs, W, hW, hsub⟩ :=
    (quotient_eq_iff admissible).1 heq gen hAI (fun _ => Prod.snd ⁻¹' {0}) (fun _ _ => hU)
  have hunion : (⋃ B ∈ s, B) ∈ I := by
    clear hsub
    induction s using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, iUnion_of_empty, iUnion_empty]
      exact ⟨∅, finite_empty, 0, empty_subset _⟩
    | insert B t _ ih =>
      rw [Finset.set_biUnion_insert]
      exact admissible.union _ (hs B (Finset.mem_insert_self _ _)) _
        (ih fun C hC => hs C (Finset.mem_insert_of_mem hC))
  obtain ⟨F, hF, m, hFm⟩ := hunion
  set X : Set V := (fun f : G => ofB f.1 + phi (ofD f.2)) '' F with hX
  have hXfin : X.Finite := hF.image _
  have hW' : (fun x : HB => (QuotientAddGroup.mk ((x, 0) : G) : G ⧸ N)) ⁻¹' W ∈ 𝓝 (0 : HB) := by
    have h1 : Tendsto (fun x : HB => ((x, 0) : G)) (𝓝 0) (𝓝 0) :=
      tendsto_id.prodMk_nhds tendsto_const_nhds
    exact (tendsto_mk_zero.comp h1) hW
  obtain ⟨E, hE⟩ := (mem_nhds_zero _).1 hW'
  obtain ⟨v, hv⟩ : ∃ v : E → ZMod 2, {n : ℕ | (fun χ : E => χ.1 (toB (e n))) = v}.Infinite := by
    by_contra h
    push Not at h
    have h1 : (⋃ v : E → ZMod 2, {n : ℕ | (fun χ : E => χ.1 (toB (e n))) = v}).Finite :=
      Set.finite_iUnion h
    exact infinite_univ (h1.subset fun n _ => mem_iUnion.2 ⟨_, rfl⟩)
  obtain ⟨n0, hn0⟩ := hv.nonempty
  have hinf : ({n | (fun χ : E => χ.1 (toB (e n))) = v} ∩ Ioi n0).Infinite := by
    refine (hv.sdiff (finite_Iic n0)).mono fun n hn => ⟨hn.1, ?_⟩
    exact not_le.1 (show ¬ n ≤ n0 from hn.2)
  have inX : ∀ n ∈ {n | (fun χ : E => χ.1 (toB (e n))) = v} ∩ Ioi n0, e n0 + e n ∈ X := by
    rintro n ⟨hnv, hn⟩
    set p : J := ⟨(n0, n), hn⟩ with hp
    have hnear : pt p ∈ (fun x : HB => (QuotientAddGroup.mk ((x, 0) : G) : G ⧸ N)) ⁻¹' W := by
      refine hE _ fun χ hχ => ?_
      have h1 : χ (toB (e n0)) = v ⟨χ, hχ⟩ := congrFun hn0 ⟨χ, hχ⟩
      have h2 : χ (toB (e n)) = v ⟨χ, hχ⟩ := congrFun hnv ⟨χ, hχ⟩
      show χ (toB (e n0) + toB (e n)) = 0
      rw [map_add, h1, h2]
      exact CharTwo.add_self_eq_zero _
    have h1 : (QuotientAddGroup.mk ((pt p, 0) : G) : G ⧸ N)
        ∈ W ∩ (QuotientAddGroup.mk : G → G ⧸ N) '' gen := by
      refine ⟨hnear, (pt p, toD (Finsupp.single p 1)), ⟨p, rfl⟩, ?_⟩
      exact (mk_eq_iff _ _).2 rfl
    obtain ⟨B, hB, z, ⟨hz2, hzB⟩, hz⟩ := mem_iUnion₂.1 (hsub h1)
    have hz1 : z.1 = pt p := (mk_eq_iff _ _).1 hz
    have hz2' : z.2 = 0 := hz2
    obtain ⟨f, hf, t, ht, hft⟩ := hFm (mem_iUnion₂.2 ⟨B, hB, hzB⟩)
    refine ⟨f, hf, ?_⟩
    have e1 : ofB f.1 + ofB t.1 = e n0 + e n := by
      have := congrArg (fun z : G => ofB z.1) hft
      simp only at this
      rw [hz1] at this
      exact this
    have e2 : f.2 + t.2 = 0 := by
      have := congrArg Prod.snd hft
      rw [hz2'] at this
      exact this
    have e3 : t.2 = f.2 := by
      have := neg_eq_of_add_eq_zero_right e2
      rw [← this]
      exact neg_eq_of_add_eq_zero_left (disc_add_self f.2)
    show ofB f.1 + phi (ofD f.2) = e n0 + e n
    rw [← e3, ← (D_graph m t ht).1]
    exact e1
  have hinj : Set.InjOn (fun n => e n0 + e n) ({n | (fun χ : E => χ.1 (toB (e n))) = v} ∩ Ioi n0) := by
    intro a _ b _ hab
    have h1 : e a = e b := add_left_cancel hab
    exact Finsupp.single_left_injective one_ne_zero h1
  exact (hinf.image hinj) (hXfin.subset (by
    rintro _ ⟨n, hn, rfl⟩
    exact inX n hn))

/-- A sequence converging to `0` for the topology of all characters is eventually `0`. -/
theorem eventually_zero (x : ℕ → HB) (h : Tendsto x atTop (𝓝 0)) : ∀ᶠ i in atTop, x i = 0 := by
  classical
  by_contra hno
  have hfreq : ∃ᶠ i in atTop, x i ≠ 0 := not_eventually.1 hno
  have avoid : ∀ (s : Finset HB), (0 : HB) ∉ s → ∀ᶠ i in atTop, x i ∉ s := by
    intro s hs
    have : (↑s : Set HB)ᶜ ∈ 𝓝 (0 : HB) :=
      s.finite_toSet.isClosed.isOpen_compl.mem_nhds hs
    exact h this
  have pick : ∀ (s : Finset HB), ∃ i, x i ∉ Submodule.span (ZMod 2) (s : Set HB) := by
    intro s
    have hfin : (Submodule.span (ZMod 2) (s : Set HB) : Set HB).Finite := by
      haveI : Module.Finite (ZMod 2) (Submodule.span (ZMod 2) (s : Set HB)) :=
        Module.Finite.span_of_finite (ZMod 2) s.finite_toSet
      haveI : Finite (Submodule.span (ZMod 2) (s : Set HB)) := Module.finite_of_finite (ZMod 2)
      exact Set.toFinite _
    have h1 := avoid (hfin.toFinset.erase 0) (Finset.notMem_erase _ _)
    obtain ⟨i, hi0, hi⟩ := (hfreq.and_eventually h1).exists
    exact ⟨i, fun hmem => hi (Finset.mem_erase.2 ⟨hi0, hfin.mem_toFinset.2 hmem⟩)⟩
  choose g hg using pick
  let s : ℕ → Finset HB := fun n => Nat.rec ∅ (fun _ sk => insert (x (g sk)) sk) n
  let y : ℕ → HB := fun n => x (g (s n))
  have ssucc : ∀ n, s (n + 1) = insert (y n) (s n) := fun n => rfl
  have hrange : ∀ n, y '' Iio n = SetLike.coe (s n) := by
    intro n
    induction n with
    | zero =>
      have : Iio (0 : ℕ) = ∅ := by
        ext
        simp
      rw [this, image_empty]
      exact Finset.coe_empty.symm
    | succ n ih =>
      have : Iio (n + 1) = insert n (Iio n) := by
        ext k
        simp only [mem_Iio, mem_insert_iff]
        omega
      rw [this, image_insert_eq, ih, ssucc, Finset.coe_insert]
  have hli : LinearIndependent (ZMod 2) y := by
    have : ∀ n, LinearIndependent (ZMod 2) (fun i : Fin n => y i) := by
      intro n
      induction n with
      | zero => exact linearIndependent_empty_type
      | succ n ih =>
        rw [linearIndependent_finSucc']
        refine ⟨ih, ?_⟩
        have h1 : range (Fin.init fun i : Fin (n + 1) => y i) = y '' Iio n := by
          ext z
          constructor
          · rintro ⟨i, rfl⟩
            exact ⟨i, i.2, rfl⟩
          · rintro ⟨k, hk, rfl⟩
            exact ⟨⟨k, hk⟩, rfl⟩
        rw [h1, hrange]
        exact hg (s n)
    refine linearIndependent_iff'.2 fun t c ht i hi => ?_
    obtain ⟨n, hn⟩ := t.bddAbove
    have h2 : LinearIndepOn (ZMod 2) y (Iio (n + 1)) := by
      have h3 := (this (n + 1))
      have h4 : (fun i : Fin (n + 1) => y i) = (fun k : Iio (n + 1) => y k) ∘ fun i => ⟨i.1, i.2⟩ := rfl
      rw [h4] at h3
      exact (linearIndependent_equiv' (Fin.equivSubtype.trans (Equiv.subtypeEquivRight fun _ => Iff.rfl)) rfl).1 h3
    exact linearIndepOn_iff'.1 h2 t c (fun k hk => Nat.lt_succ_of_le (hn hk)) ht i hi
  obtain ⟨χ, hχ⟩ : ∃ χ : HB →ₗ[ZMod 2] ZMod 2, ∀ n, χ (y n) = 1 := by
    let b := Module.Basis.span hli
    let χ0 : Submodule.span (ZMod 2) (range y) →ₗ[ZMod 2] ZMod 2 := b.constr (ZMod 2) fun _ => 1
    obtain ⟨χ, hχ⟩ := χ0.exists_extend
    refine ⟨χ, fun n => ?_⟩
    have h1 : χ (b n : HB) = χ0 (b n) := LinearMap.congr_fun hχ (b n)
    have h2 : (b n : HB) = y n := congrArg Subtype.val (Module.Basis.span_apply hli n)
    rw [← h2, h1]
    exact b.constr_basis (ZMod 2) _ n
  have hker : ∀ᶠ i in atTop, χ (x i) = 0 := by
    have hn : {z : HB | χ z = 0} ∈ 𝓝 (0 : HB) :=
      (mem_nhds_zero _).2 ⟨{χ.toAddMonoidHom}, fun z hz => hz _ (Finset.mem_singleton_self _)⟩
    exact h hn
  obtain ⟨M, hM⟩ := eventually_atTop.1 hker
  have yinj : Function.Injective y := hli.injective
  have ginj : Function.Injective fun n => g (s n) := fun a b hab => yinj (congrArg x hab)
  obtain ⟨n, hn⟩ : ∃ n, M ≤ g (s n) := by
    by_contra hc
    push Not at hc
    have h1 : (range fun n => g (s n)).Finite := (finite_Iio M).subset (by
      rintro _ ⟨n, rfl⟩
      exact hc n)
    exact (infinite_range_of_injective ginj) h1
  have h1 : χ (y n) = 0 := hM _ hn
  rw [hχ n] at h1
  exact one_ne_zero h1

/-- Every sequence in the image of a member of the ideal which converges to `0` in the quotient has a subsequence
that lifts. -/
theorem lifts (h : ℕ → G ⧸ N) (hh : Tendsto h atTop (𝓝 0)) :
    ∃ B ∈ I, ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ a : ℕ → G, (∀ k, a k ∈ B) ∧
      (∀ k, (QuotientAddGroup.mk (a k) : G ⧸ N) = h (φ k)) ∧ Tendsto a atTop (𝓝 0) := by
  have h1 : Tendsto (fun i => down (h i)) atTop (𝓝 0) := by
    have := (down_continuous.tendsto 0).comp hh
    rwa [map_zero] at this
  obtain ⟨M, hM⟩ := eventually_atTop.1 (eventually_zero _ h1)
  refine ⟨{0}, admissible.single 0, fun k => M + k, fun a b hab => Nat.add_lt_add_left hab M,
    fun _ => 0, fun _ => rfl, fun k => ?_, tendsto_const_nhds⟩
  have h2 := hM (M + k) (Nat.le_add_right _ _)
  obtain ⟨z, hz⟩ := QuotientAddGroup.mk_surjective (h (M + k))
  rw [← hz]
  refine (mk_eq_iff _ _).2 ?_
  rw [← hz] at h2
  exact h2.symm

end Bohr

end

end QuotFive
end PG
