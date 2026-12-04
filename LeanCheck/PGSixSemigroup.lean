import Mathlib
import LeanCheck.PGFiveBelow

/-!
# PGsix: the ultrafilters finer than the vicinity filter (Lean check)

The vicinity filter `V` at `0` of a PG is the filter of the common members of the ultrafilters that converge to `0`.

For any filter `V` whose members contain `0` (every PG):

* `nbhds_iff_uniform` : every member of `V` contains a set which contains `0` and is open exactly when for every
  `A ∈ V` there is `B ∈ V` with `A - x ∈ V` for all `x ∈ B`;
* `semigroup_of_nbhds` : in that case the ultrafilters finer than `V` are closed under the sum of `βG`.

For a set `N` of ultrafilters closed under sums: `add_mem_finer` : `q + r` is finer than `V` for `q` finer than `V`
and `r ∈ N`.

For `ξ_M` (`C` compact Hausdorff, `c : G →+ C`, `N` the ultrafilters with limit in `M`):

* `lam_add`, `mem_vicU_iff` : limits of sums; the members of the vicinity filter;
* `finiteIndex` : if `H = {g | c g ∈ M}` has finite index and no coset `c g + closure (c '' H)` with `c g ∉ M`
  meets `M`, then the vicinity filter is the filter of the sets containing `H`, the ultrafilters finer than it are
  closed under sums and `H` is open;
* `not_semigroup_metrizable` : if `C` is metrizable, `c` is injective with dense image, `M` meets `c '' G` only
  in `0` and the closure of `M` is not contained in `M + c '' G`, there are `p` converging to `0` and `q` finer
  than the vicinity filter with `p + q` not finer than it;
* `not_semigroup_metrizable_small` : this holds when `M` is infinite of cardinality less than the continuum.

The necessity of the coset condition and the non-metrizable case use Haar measure and are not formalized.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

set_option autoImplicit false

open Filter Set Topology Pointwise
open PG PG.BelowFive

attribute [local instance] Ultrafilter.add

namespace PG
namespace SemiSix

variable {G : Type} [AddCommGroup G]

theorem mem_add_iff (q r : Ultrafilter G) (A : Set G) : A ∈ q + r ↔ {x | {y | x + y ∈ A} ∈ r} ∈ q :=
  Ultrafilter.eventually_add q r (fun z => z ∈ A)

/-- `U` is open for the topological modification of the translation invariant PG with vicinity filter `V` at `0`. -/
def IsOpenV (V : Filter G) (U : Set G) : Prop := ∀ x ∈ U, {y | x + y ∈ U} ∈ V

/-- `A` is a neighbourhood of `0` for the topological modification. -/
def IsNbhd (V : Filter G) (A : Set G) : Prop := ∃ U ⊆ A, (0 : G) ∈ U ∧ IsOpenV V U

theorem mem_of_isNbhd {V : Filter G} {A : Set G} (h : IsNbhd V A) : A ∈ V := by
  obtain ⟨U, hUA, h0, hU⟩ := h
  refine mem_of_superset (hU 0 h0) fun y hy => hUA ?_
  simpa using hy

theorem nbhds_iff_uniform (V : Filter G) (h0 : ∀ A ∈ V, (0 : G) ∈ A) :
    (∀ A ∈ V, IsNbhd V A) ↔ ∀ A ∈ V, ∃ B ∈ V, ∀ x ∈ B, {y | x + y ∈ A} ∈ V := by
  constructor
  · intro h A hA
    obtain ⟨U, hUA, hU0, hU⟩ := h A hA
    refine ⟨U, mem_of_isNbhd ⟨U, Subset.rfl, hU0, hU⟩, fun x hx => ?_⟩
    exact mem_of_superset (hU x hx) fun y hy => hUA hy
  · intro h A hA
    refine ⟨{x | x ∈ A ∧ {y | x + y ∈ A} ∈ V}, fun x hx => hx.1, ⟨h0 A hA, by simpa using hA⟩, ?_⟩
    rintro x ⟨-, hx⟩
    obtain ⟨D, hD, hDx⟩ := h _ hx
    refine mem_of_superset (inter_mem hD hx) fun y hy => ⟨hy.2, ?_⟩
    refine mem_of_superset (hDx y hy.1) fun z hz => ?_
    simp only [mem_ofPred_eq] at hz ⊢
    rwa [add_assoc]

theorem semigroup_of_nbhds {V : Filter G} (h : ∀ A ∈ V, IsNbhd V A) (q r : Ultrafilter G)
    (hq : (q : Filter G) ≤ V) (hr : (r : Filter G) ≤ V) : ((q + r : Ultrafilter G) : Filter G) ≤ V := by
  intro A hA
  obtain ⟨U, hUA, h0, hU⟩ := h A hA
  rw [Ultrafilter.mem_coe, mem_add_iff]
  have hUV : U ∈ V := mem_of_isNbhd ⟨U, Subset.rfl, h0, hU⟩
  refine mem_of_superset (hq hUV) fun x hx => ?_
  exact mem_of_superset (hr (hU x hx)) fun y hy => hUA hy

/-- The vicinity filter of a set of ultrafilters. -/
def vicU (N : Set (Ultrafilter G)) : Filter G := ⨆ r ∈ N, (r : Filter G)

theorem mem_vicU {N : Set (Ultrafilter G)} {A : Set G} : A ∈ vicU N ↔ ∀ r ∈ N, A ∈ r := by
  simp [vicU, mem_iSup]

theorem le_vicU {N : Set (Ultrafilter G)} {r : Ultrafilter G} (h : r ∈ N) : (r : Filter G) ≤ vicU N :=
  fun _ hA => mem_vicU.1 hA r h

theorem add_mem_finer {N : Set (Ultrafilter G)} (hN : ∀ s ∈ N, ∀ r ∈ N, s + r ∈ N) (q r : Ultrafilter G)
    (hq : (q : Filter G) ≤ vicU N) (hr : r ∈ N) : ((q + r : Ultrafilter G) : Filter G) ≤ vicU N := by
  intro A hA
  rw [Ultrafilter.mem_coe, mem_add_iff]
  refine hq (mem_vicU.2 fun s hs => ?_)
  rw [← mem_add_iff]
  exact mem_vicU.1 hA _ (hN s hs r hr)

/-! ### The PG of a subgroup of a compactification -/

variable {C : Type} [AddCommGroup C] [TopologicalSpace C] [IsTopologicalAddGroup C] [CompactSpace C] [T2Space C]
variable (c : G →+ C) (M : AddSubgroup C)

/-- The ultrafilters that converge to `0` for `ξ_M`. -/
def null : Set (Ultrafilter G) := {r | lam c r ∈ M}

theorem lam_add (q r : Ultrafilter G) : lam c (q + r) = lam c q + lam c r := by
  refine lam_eq c fun O hO => ?_
  have h1 : Tendsto (fun p : C × C => p.1 + p.2) (𝓝 (lam c q, lam c r)) (𝓝 (lam c q + lam c r)) :=
    continuous_add.tendsto _
  have h2 := h1 hO
  rw [mem_map, mem_nhds_prod_iff] at h2
  obtain ⟨U, hU, W, hW, hUW⟩ := h2
  rw [mem_map, Ultrafilter.mem_coe, mem_add_iff]
  refine mem_of_superset (tendsto_lam c q hU) fun x hx => ?_
  refine mem_of_superset (tendsto_lam c r hW) fun y hy => ?_
  show c (x + y) ∈ O
  rw [map_add]
  exact hUW (Set.mk_mem_prod hx hy)

theorem null_add : ∀ s ∈ null c M, ∀ r ∈ null c M, s + r ∈ null c M := by
  intro s hs r hr
  show lam c (s + r) ∈ M
  rw [lam_add]
  exact M.add_mem hs hr

theorem pure_zero_null : (pure 0 : Ultrafilter G) ∈ null c M := by
  show lam c (pure 0) ∈ M
  rw [lam_pure, map_zero]
  exact M.zero_mem

theorem zero_mem_of_mem_vicU : ∀ A ∈ vicU (null c M), (0 : G) ∈ A := fun _ hA =>
  Ultrafilter.mem_pure.1 (mem_vicU.1 hA _ (pure_zero_null c M))

theorem mem_vicU_iff (A : Set G) : A ∈ vicU (null c M) ↔ ∀ m ∈ M, m ∉ closure (c '' Aᶜ) := by
  rw [mem_vicU]
  constructor
  · intro h m hm hcl
    have hne : (comap c (𝓝 m) ⊓ 𝓟 Aᶜ).NeBot := by
      refine inf_principal_neBot_iff.2 fun s hs => ?_
      obtain ⟨t, ht, hts⟩ := mem_comap.1 hs
      obtain ⟨y, hyt, x, hx, hxy⟩ := mem_closure_iff_nhds.1 hcl t ht
      exact ⟨x, hts (show c x ∈ t by rwa [hxy]), hx⟩
    haveI := hne
    set r := Ultrafilter.of (comap c (𝓝 m) ⊓ 𝓟 Aᶜ) with hr
    have hle : (r : Filter G) ≤ comap c (𝓝 m) ⊓ 𝓟 Aᶜ := Ultrafilter.of_le _
    have hlam : lam c r = m := lam_eq c (tendsto_comap.mono_left (hle.trans inf_le_left))
    have h1 : A ∈ r := h r (show lam c r ∈ M by rwa [hlam])
    have h2 : Aᶜ ∈ r := hle.trans inf_le_right (mem_principal_self _)
    exact (Ultrafilter.compl_mem_iff_notMem.1 h2) h1
  · intro h r hr
    by_contra hA
    have h2 : Aᶜ ∈ r := Ultrafilter.compl_mem_iff_notMem.2 hA
    refine h _ hr (mem_closure_of_tendsto (tendsto_lam c r) ?_)
    exact mem_of_superset h2 fun x hx => mem_image_of_mem c hx

/-! ### Finite index -/

/-- The elements of `G` which lie in `M`. -/
def Hsub : AddSubgroup G := M.comap c

theorem finiteIndex_null [Finite (G ⧸ Hsub c M)]
    (hcos : ∀ g : G, c g ∉ M → ∀ d ∈ closure (c '' (Hsub c M : Set G)), c g + d ∉ M)
    (r : Ultrafilter G) (hr : r ∈ null c M) : (Hsub c M : Set G) ∈ r := by
  set H := Hsub c M with hH
  have h1 : ∃ z : G ⧸ H, r.map (QuotientAddGroup.mk : G → G ⧸ H) = pure z :=
    Ultrafilter.eq_pure_of_finite _
  obtain ⟨z, hz⟩ := h1
  obtain ⟨g, rfl⟩ := QuotientAddGroup.mk_surjective z
  have h2 : {x : G | (QuotientAddGroup.mk x : G ⧸ H) = QuotientAddGroup.mk g} ∈ r := by
    have : ({QuotientAddGroup.mk g} : Set (G ⧸ H)) ∈ r.map (QuotientAddGroup.mk : G → G ⧸ H) := by
      rw [hz]
      exact Ultrafilter.mem_pure.2 rfl
    exact this
  have h3 : ∀ x : G, (QuotientAddGroup.mk x : G ⧸ H) = QuotientAddGroup.mk g → -g + x ∈ H := fun x hx =>
    QuotientAddGroup.eq.1 hx.symm
  have h4 : lam c r - c g ∈ closure (c '' (H : Set G)) := by
    have t : Tendsto (fun x => c x - c g) (r : Filter G) (𝓝 (lam c r - c g)) := (tendsto_lam c r).sub_const _
    refine mem_closure_of_tendsto t (mem_of_superset h2 fun x hx => ?_)
    refine ⟨-g + x, h3 x hx, ?_⟩
    rw [map_add, map_neg]
    abel
  have h5 : c g ∈ M := by
    by_contra h
    refine hcos g h _ h4 ?_
    rw [add_sub_cancel]
    exact hr
  have h6 : g ∈ H := h5
  refine mem_of_superset h2 fun x hx => ?_
  have h7 := H.add_mem h6 (h3 x hx)
  rwa [add_neg_cancel_left] at h7

theorem finiteIndex [Finite (G ⧸ Hsub c M)]
    (hcos : ∀ g : G, c g ∉ M → ∀ d ∈ closure (c '' (Hsub c M : Set G)), c g + d ∉ M) :
    vicU (null c M) = 𝓟 (Hsub c M : Set G) ∧
      (∀ q r : Ultrafilter G, (q : Filter G) ≤ vicU (null c M) → (r : Filter G) ≤ vicU (null c M) →
        ((q + r : Ultrafilter G) : Filter G) ≤ vicU (null c M)) ∧
      IsOpenV (vicU (null c M)) (Hsub c M : Set G) := by
  have hv : vicU (null c M) = 𝓟 (Hsub c M : Set G) := by
    ext A
    rw [mem_vicU, mem_principal]
    constructor
    · intro h x hx
      have hp : (pure x : Ultrafilter G) ∈ null c M := by
        show lam c (pure x) ∈ M
        rw [lam_pure]
        exact hx
      exact Ultrafilter.mem_pure.1 (h _ hp)
    · intro h r hr
      exact mem_of_superset (finiteIndex_null c M hcos r hr) h
  have hopen : IsOpenV (vicU (null c M)) (Hsub c M : Set G) := by
    intro x hx
    rw [hv, mem_principal]
    exact fun y hy => (Hsub c M).add_mem hx hy
  refine ⟨hv, fun q r hq hr => ?_, hopen⟩
  refine semigroup_of_nbhds (fun A hA => ?_) q r hq hr
  rw [hv, mem_principal] at hA
  exact ⟨_, hA, (Hsub c M).zero_mem, hopen⟩

/-! ### A countably infinite subgroup of a metrizable compactification -/

/-- A compact Hausdorff group in which one point is open is finite. -/
theorem neBot_nhdsNE {K : Type} [AddCommGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
    [Infinite K] (z : K) : (𝓝[≠] z).NeBot := by
  refine neBot_iff.2 fun h => ?_
  have hz : IsOpen ({z} : Set K) := (isOpen_singleton_iff_punctured_nhds z).2 h
  have hall : ∀ x : K, IsOpen ({x} : Set K) := by
    intro x
    have h1 := hz.preimage (continuous_add_const (z - x))
    have h2 : (fun y => y + (z - x)) ⁻¹' ({z} : Set K) = {x} := by
      ext y
      simp only [mem_preimage, mem_singleton_iff]
      constructor
      · intro hy
        have : y + (z - x) - (z - x) = z - (z - x) := by rw [hy]
        simpa using this
      · intro hy
        rw [hy]
        abel
    rwa [h2] at h1
  haveI : DiscreteTopology K := discreteTopology_iff_isOpen_singleton.2 hall
  haveI : Finite K := finite_of_compact_of_discrete
  exact not_finite K

/-- An injective sequence in `S` that converges to a point of which every neighbourhood has infinitely many points
of `S`. -/
theorem exists_inj_seq {X : Type} [TopologicalSpace X] [FirstCountableTopology X] (z : X) (S : Set X)
    (h : ∀ U ∈ 𝓝 z, (U ∩ S).Infinite) :
    ∃ f : ℕ → X, Function.Injective f ∧ (∀ n, f n ∈ S) ∧ Tendsto f atTop (𝓝 z) := by
  classical
  obtain ⟨U, hU⟩ := (𝓝 z).exists_antitone_basis
  have step : ∀ s : Finset (ℕ × X), (∀ a ∈ s, a.2 ∈ U a.1 ∧ a.2 ∈ S) →
      ∃ b : ℕ × X, (b.2 ∈ U b.1 ∧ b.2 ∈ S) ∧ ∀ a ∈ s, a.1 < b.1 ∧ a.2 ≠ b.2 := by
    intro s _
    set n := s.sup Prod.fst + 1 with hn
    have hinf := h (U n) (hU.1.mem_of_mem trivial)
    obtain ⟨x, hx, hxs⟩ := hinf.exists_notMem_finset (s.image Prod.snd)
    refine ⟨(n, x), ⟨hx.1, hx.2⟩, fun a ha => ⟨Nat.lt_succ_of_le (Finset.le_sup ha), fun hax => hxs ?_⟩⟩
    exact Finset.mem_image.2 ⟨a, ha, hax⟩
  obtain ⟨f, hf, hr⟩ := exists_seq_of_forall_finset_exists
    (fun a : ℕ × X => a.2 ∈ U a.1 ∧ a.2 ∈ S) (fun a b => a.1 < b.1 ∧ a.2 ≠ b.2) step
  have mono : StrictMono fun n => (f n).1 := fun m n hmn => (hr m n hmn).1
  refine ⟨fun n => (f n).2, ?_, fun n => (hf n).2, ?_⟩
  · intro m n hmn
    rcases lt_trichotomy m n with h1 | h1 | h1
    · exact absurd hmn (hr m n h1).2
    · exact h1
    · exact absurd hmn.symm (hr n m h1).2
  · refine hU.tendsto fun n => ?_
    exact hU.antitone (mono.id_le n) (hf n).1

theorem not_semigroup_metrizable [Countable G] [TopologicalSpace.MetrizableSpace C]
    (hc : Function.Injective c) (hd : DenseRange c)
    (hne : ¬ closure (M : Set C) ⊆ (M : Set C) + range c)
    (hM : ∀ g : G, c g ∈ M → g = 0) :
    ∃ p ∈ null c M, ∃ q : Ultrafilter G, (q : Filter G) ≤ vicU (null c M) ∧
      ¬ ((p + q : Ultrafilter G) : Filter G) ≤ vicU (null c M) := by
  classical
  letI : MetricSpace C := TopologicalSpace.metrizableSpaceMetric C
  have hMi : (M : Set C).Infinite := fun hfin => hne (by
    rw [hfin.isClosed.closure_eq]
    exact fun m hm => ⟨m, hm, 0, ⟨0, map_zero c⟩, add_zero m⟩)
  haveI : Infinite C := Set.infinite_univ_iff.1 (hMi.mono (subset_univ _))
  -- infinitely many points of `c '' G` near every point
  have dense_inf : ∀ z : C, ∀ U ∈ 𝓝 z, (U ∩ range c).Infinite := by
    intro z U hU hfin
    haveI := neBot_nhdsNE z
    obtain ⟨W, hWU, hWo, hzW⟩ := mem_nhds_iff.1 hU
    have hfin' : ((W ∩ range c) \ {z}).Finite := (hfin.subset (inter_subset_inter_left _ hWU)).subset sdiff_subset
    have hW' : IsOpen (W \ ((W ∩ range c) \ {z})) := hWo.sdiff hfin'.isClosed
    have hzW' : z ∈ W \ ((W ∩ range c) \ {z}) := ⟨hzW, fun h => h.2 rfl⟩
    have h1 : (W \ ((W ∩ range c) \ {z})) ∩ {z}ᶜ ∈ 𝓝[≠] z :=
      inter_mem (mem_nhdsWithin_of_mem_nhds (hW'.mem_nhds hzW')) self_mem_nhdsWithin
    obtain ⟨y, hy⟩ := Filter.nonempty_of_mem h1
    have h2 : IsOpen ((W \ ((W ∩ range c) \ {z})) \ {z}) := hW'.sdiff isClosed_singleton
    obtain ⟨w, hw, x, hx⟩ := mem_closure_iff.1 (hd y) _ h2 ⟨hy.1, hy.2⟩
    exact hw.1.2 ⟨⟨hw.1.1, x, hx⟩, hw.2⟩
  -- the point `h` of the closure of `M`
  obtain ⟨h, hcl, hhS⟩ := not_subset.1 hne
  obtain ⟨hi, hiM, hit⟩ := mem_closure_iff_seq_limit.1 hcl
  -- the sequence `a`
  have ha : ∃ a : ℕ → G, Function.Injective a ∧ (∀ j, a j ≠ 0) ∧ Tendsto (fun j => c (a j)) atTop (𝓝 0) := by
    obtain ⟨f, finj, fS, ft⟩ := exists_inj_seq (0 : C) (range c \ {0}) (fun U hU => by
      have := (dense_inf 0 U hU).sdiff (finite_singleton (0 : C))
      rwa [inter_sdiff_assoc] at this)
    choose a haf using fun n => (fS n).1
    refine ⟨a, fun m n hmn => finj (by rw [← haf m, ← haf n, hmn]), fun j h0 => ?_, ?_⟩
    · refine (fS j).2 ?_
      rw [mem_singleton_iff, ← haf j, h0, map_zero]
    · exact ft.congr fun n => (haf n).symm
  obtain ⟨a, ainj, a0, at0⟩ := ha
  -- the sequences `b i`
  have hb : ∀ i : ℕ, ∃ b : ℕ → G, Function.Injective b ∧ (∀ k, ∀ j ≤ i, b k ≠ -a j) ∧
      (∀ k, dist (c (b k)) (hi i) < 1 / ((i : ℝ) + 1)) ∧ Tendsto (fun k => c (b k)) atTop (𝓝 (hi i)) := by
    intro i
    set F : Set C := (fun j => c (-a j)) '' Iic i with hF
    have Ff : F.Finite := (finite_Iic i).image _
    have hball : Metric.ball (hi i) (1 / ((i : ℝ) + 1)) ∈ 𝓝 (hi i) := Metric.ball_mem_nhds _ (by positivity)
    obtain ⟨f, finj, fS, ft⟩ := exists_inj_seq (hi i)
      ((range c ∩ Metric.ball (hi i) (1 / ((i : ℝ) + 1))) \ F) (fun U hU => by
        have h1 := (dense_inf (hi i) _ (inter_mem hU hball)).sdiff Ff
        refine h1.mono ?_
        rintro y ⟨⟨⟨hyU, hyb⟩, hyr⟩, hyF⟩
        exact ⟨hyU, ⟨hyr, hyb⟩, hyF⟩)
    choose b hbf using fun n => (fS n).1.1
    refine ⟨b, fun m n hmn => finj (by rw [← hbf m, ← hbf n, hmn]), fun k j hj hbk => ?_, fun k => ?_, ?_⟩
    · refine (fS k).2 ⟨j, hj, ?_⟩
      show c (-a j) = f k
      rw [← hbk, hbf k]
    · rw [hbf k]
      exact (fS k).1.2
    · exact ft.congr fun n => (hbf n).symm
  choose b binj bne bd bt using hb
  set Y : Set G := {y | ∃ i j k : ℕ, j ≤ i ∧ y = a j + b i k} with hY
  -- the closure of `Y` misses `M`
  have miss : ∀ m ∈ M, m ∉ closure (c '' Y) := by
    intro m hm hmcl
    obtain ⟨y, hyY, hyt⟩ := mem_closure_iff_seq_limit.1 hmcl
    choose g hgY hgy using hyY
    choose I J K hJI hg using hgY
    have ht : Tendsto (fun n => c (a (J n)) + c (b (I n) (K n))) atTop (𝓝 m) := by
      refine hyt.congr fun n => ?_
      rw [← hgy n, hg n, map_add]
    have hnot : h ∉ (M : Set C) + range c := hhS
    -- a subsequence along which `I` is constant or tends to infinity
    by_cases hI : ∃ i0, ∃ᶠ n in atTop, I n = i0
    · obtain ⟨i0, hi0⟩ := hI
      have hJ : ∃ j0, ∃ᶠ n in atTop, I n = i0 ∧ J n = j0 := by
        by_contra hcon
        push Not at hcon
        have : ∀ᶠ n in atTop, ∀ j ∈ Iic i0, I n = i0 → J n ≠ j :=
          (eventually_all_finite (finite_Iic i0)).2 fun j _ => by
            have := hcon j
            simpa [not_frequently] using this
        obtain ⟨n, hn, hn'⟩ := (hi0.and_eventually this).exists
        exact hn' (J n) (hn ▸ hJI n) hn rfl
      obtain ⟨j0, hj0⟩ := hJ
      obtain ⟨φ, φm, hφ⟩ := extraction_of_frequently_atTop hj0
      have hj0i : j0 ≤ i0 := by
        have := hJI (φ 0)
        rwa [(hφ 0).1, (hφ 0).2] at this
      have h1 : Tendsto (fun n => c (a j0) + c (b i0 (K (φ n)))) atTop (𝓝 m) := by
        refine (ht.comp φm.tendsto_atTop).congr fun n => ?_
        simp only [Function.comp_apply, (hφ n).1, (hφ n).2]
      by_cases hK : ∃ k0, ∃ᶠ n in atTop, K (φ n) = k0
      · obtain ⟨k0, hk0⟩ := hK
        obtain ⟨ψ, ψm, hψ⟩ := extraction_of_frequently_atTop hk0
        have h2 : Tendsto (fun _ : ℕ => c (a j0) + c (b i0 k0)) atTop (𝓝 m) := by
          refine (h1.comp ψm.tendsto_atTop).congr fun n => ?_
          simp only [Function.comp_apply, hψ n]
        have h3 : c (a j0 + b i0 k0) = m := by
          rw [map_add]
          exact tendsto_nhds_unique tendsto_const_nhds h2
        have h4 : a j0 + b i0 k0 = 0 := hM _ (h3 ▸ hm)
        exact bne i0 k0 j0 hj0i (eq_neg_of_add_eq_zero_right h4)
      · have hKt : Tendsto (fun n => K (φ n)) atTop atTop := by
          refine tendsto_atTop.2 fun k1 => ?_
          push Not at hK
          have : ∀ᶠ n in atTop, ∀ k ∈ Iio k1, K (φ n) ≠ k :=
            (eventually_all_finite (finite_Iio k1)).2 fun k _ => by
              simpa [not_frequently] using hK k
          refine this.mono fun n hn => ?_
          by_contra hlt
          exact hn _ (not_le.1 hlt) rfl
        have h2 : Tendsto (fun n => c (a j0) + c (b i0 (K (φ n)))) atTop (𝓝 (c (a j0) + hi i0)) :=
          ((bt i0).comp hKt).const_add _
        have h3 : m = c (a j0) + hi i0 := tendsto_nhds_unique h1 h2
        have h4 : c (a j0) ∈ M := by
          have := M.sub_mem hm (hiM i0)
          rwa [h3, add_sub_cancel_right] at this
        exact a0 j0 (hM _ h4)
    · have hIt : Tendsto I atTop atTop := by
        refine tendsto_atTop.2 fun i1 => ?_
        push Not at hI
        have : ∀ᶠ n in atTop, ∀ i ∈ Iio i1, I n ≠ i :=
          (eventually_all_finite (finite_Iio i1)).2 fun i _ => by
            simpa [not_frequently] using hI i
        refine this.mono fun n hn => ?_
        by_contra hlt
        exact hn _ (not_le.1 hlt) rfl
      have hbt : Tendsto (fun n => c (b (I n) (K n))) atTop (𝓝 h) := by
        refine (hit.comp hIt).congr_dist ?_
        have h0 : Tendsto (fun n => 1 / ((I n : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat.comp hIt
        refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) h0
        rw [Function.comp_apply, dist_comm]
        exact (bd (I n) (K n)).le
      have ha_t : Tendsto (fun n => c (a (J n))) atTop (𝓝 (m - h)) := by
        refine (ht.sub hbt).congr fun n => ?_
        rw [add_sub_cancel_right]
      by_cases hJ : ∃ j0, ∃ᶠ n in atTop, J n = j0
      · obtain ⟨j0, hj0⟩ := hJ
        obtain ⟨φ, φm, hφ⟩ := extraction_of_frequently_atTop hj0
        have h2 : Tendsto (fun _ : ℕ => c (a j0)) atTop (𝓝 (m - h)) := by
          refine (ha_t.comp φm.tendsto_atTop).congr fun n => ?_
          simp only [Function.comp_apply, hφ n]
        have h3 : c (a j0) = m - h := tendsto_nhds_unique tendsto_const_nhds h2
        refine hnot ⟨m, hm, c (-a j0), mem_range_self _, ?_⟩
        show m + c (-a j0) = h
        rw [map_neg, h3]
        abel
      · have hJt : Tendsto J atTop atTop := by
          refine tendsto_atTop.2 fun j1 => ?_
          push Not at hJ
          have : ∀ᶠ n in atTop, ∀ j ∈ Iio j1, J n ≠ j :=
            (eventually_all_finite (finite_Iio j1)).2 fun j _ => by
              simpa [not_frequently] using hJ j
          refine this.mono fun n hn => ?_
          by_contra hlt
          exact hn _ (not_le.1 hlt) rfl
        have h2 : m - h = 0 := tendsto_nhds_unique ha_t (at0.comp hJt)
        have h3 : h = m := (sub_eq_zero.1 h2).symm
        refine hnot ⟨m, hm, 0, ⟨0, map_zero c⟩, ?_⟩
        show m + 0 = h
        rw [add_zero, h3]
  have hA : Yᶜ ∈ vicU (null c M) := by
    rw [mem_vicU_iff, compl_compl]
    exact miss
  -- the ultrafilters
  set w : Ultrafilter ℕ := hyperfilter ℕ with hw
  have wle : (w : Filter ℕ) ≤ atTop := Nat.hyperfilter_le_atTop
  set p : Ultrafilter G := w.map a with hp
  have pnull : p ∈ null c M := by
    have h1 : lam c p = 0 := by
      refine lam_eq c ?_
      rw [hp, Ultrafilter.coe_map, tendsto_map'_iff]
      exact at0.mono_left wle
    show lam c p ∈ M
    rw [h1]
    exact M.zero_mem
  set r : ℕ → Ultrafilter G := fun i => w.map (b i) with hr
  have rnull : ∀ i, r i ∈ null c M := by
    intro i
    have h1 : lam c (r i) = hi i := by
      refine lam_eq c ?_
      simp only [hr, Ultrafilter.coe_map, tendsto_map'_iff]
      exact (bt i).mono_left wle
    show lam c (r i) ∈ M
    rw [h1]
    exact hiM i
  set q : Ultrafilter G := Ultrafilter.bind w r with hq
  have memq : ∀ A : Set G, A ∈ q ↔ {i | A ∈ r i} ∈ w := fun A => Filter.mem_bind'
  have qle : (q : Filter G) ≤ vicU (null c M) := by
    intro A hA'
    rw [Ultrafilter.mem_coe, memq]
    exact univ_mem' fun i => mem_vicU.1 hA' _ (rnull i)
  refine ⟨p, pnull, q, qle, fun hpq => ?_⟩
  have h1 : Yᶜ ∈ p + q := hpq hA
  rw [mem_add_iff] at h1
  have h2 : {j | {y | a j + y ∈ Yᶜ} ∈ q} ∈ w := h1
  obtain ⟨j, hj⟩ := Ultrafilter.nonempty_of_mem h2
  have h3 : {i | {y | a j + y ∈ Yᶜ} ∈ r i} ∈ w := (memq _).1 hj
  have h4 : {i | j ≤ i} ∈ w := wle (mem_atTop j)
  obtain ⟨i, hi1, hi2⟩ := Ultrafilter.nonempty_of_mem (inter_mem h3 h4)
  have h5 : {k | a j + b i k ∈ Yᶜ} ∈ w := hi1
  obtain ⟨k, hk⟩ := Ultrafilter.nonempty_of_mem h5
  exact hk ⟨i, j, k, hi2, rfl⟩

/-- The hypothesis of `not_semigroup_metrizable` holds for an infinite subgroup of cardinality less than the
continuum. -/
theorem not_semigroup_metrizable_small [Countable G] [TopologicalSpace.MetrizableSpace C]
    (hc : Function.Injective c) (hd : DenseRange c) (hMi : (M : Set C).Infinite)
    (hMs : Cardinal.mk M < Cardinal.continuum) (hM : ∀ g : G, c g ∈ M → g = 0) :
    ∃ p ∈ null c M, ∃ q : Ultrafilter G, (q : Filter G) ≤ vicU (null c M) ∧
      ¬ ((p + q : Ultrafilter G) : Filter G) ≤ vicU (null c M) := by
  refine not_semigroup_metrizable c M hc hd (fun hsub => ?_) hM
  letI : MetricSpace C := TopologicalSpace.metrizableSpaceMetric C
  set Hc := M.topologicalClosure with hHc
  have hHclosed : IsClosed (Hc : Set C) := M.isClosed_topologicalClosure
  haveI : CompactSpace Hc := isCompact_iff_compactSpace.1 hHclosed.isCompact
  haveI : Infinite Hc := (hMi.mono M.le_topologicalClosure : (Hc : Set C).Infinite).to_subtype
  have perf : Perfect (univ : Set Hc) := by
    refine ⟨isClosed_univ, fun x _ => ?_⟩
    haveI := neBot_nhdsNE x
    show (𝓝[≠] x ⊓ 𝓟 univ).NeBot
    rwa [principal_univ, inf_top_eq]
  obtain ⟨f, -, -, finj⟩ := perf.exists_nat_bool_injection univ_nonempty
  have big : Cardinal.continuum ≤ Cardinal.mk Hc := by
    have h1 := Cardinal.mk_le_of_injective finj
    simpa using h1
  have count : (range c).Countable := countable_range c
  have small : Cardinal.mk ((M : Set C) + range c : Set C) < Cardinal.continuum := by
    have h1 : Cardinal.mk ((M : Set C) + range c : Set C) ≤ Cardinal.mk M * Cardinal.mk (range c) :=
      Cardinal.mk_image2_le
    refine lt_of_le_of_lt h1 (Cardinal.mul_lt_of_lt Cardinal.aleph0_le_continuum hMs ?_)
    exact lt_of_le_of_lt count.le_aleph0 Cardinal.aleph0_lt_continuum
  have h2 : Cardinal.mk Hc ≤ Cardinal.mk ((M : Set C) + range c : Set C) := by
    refine Cardinal.mk_le_mk_of_subset (s := (Hc : Set C)) fun x hx => hsub ?_
    rwa [← M.topologicalClosure_coe]
  exact absurd (lt_of_le_of_lt (le_trans big h2) small) (lt_irrefl _)

end SemiSix
end PG
