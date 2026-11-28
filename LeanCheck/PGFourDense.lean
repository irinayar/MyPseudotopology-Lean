import Mathlib
import LeanCheck.PGFourStrict
import LeanCheck.PGFourBohr

/-!
# PGfour: strictness when the vicinity sets are large

`s 0, s 1, …` are ultrafilters on a countably infinite abelian group whose vicinity sets separate points.

* `escape_iff` : some vicinity set `A` has `A - x` not vicinity for every `x ≠ 0` iff there are ultrafilters `P x`
  finer than the vicinity sets such that every filter sum has a member that belongs to no `x + P x`;
* `strict_of_large` : let `Δ` be a set of ultrafilters with `q + p ∈ Δ` for `p ∈ Δ`, whose members `E` have
  `E + E - E - E` a Bohr neighbourhood of `0`. If some ultrafilter of `Δ` is finer than the vicinity sets and the PG is
  not pretopological, then there is a vicinity set `A` as above;
* `strict_of_dense_int` : on `ℤ` this applies to the ultrafilters all of whose members have positive upper density
  along the intervals `[-n, n]`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

open Filter Set Topology Pointwise MeasureTheory

namespace PG

namespace Dense

open Strict Sel PG.Idem PG.Words PG.Bohr PG.One PG.Groups PG.Section4Bohr

attribute [local instance] Ultrafilter.add Ultrafilter.addSemigroup

variable {G : Type} [AddCommGroup G]

/-! ### The exact criterion -/

theorem strict_of_family [Countable G] [Infinite G] (s : ℕ → Ultrafilter G)
    (hsep : ∀ x : G, x ≠ 0 → ∃ A, Vic s A ∧ ∀ a ∈ A, x + a ∉ A)
    (P : G → Ultrafilter G) (hP : ∀ x : G, x ≠ 0 → ∀ A, Vic s A → A ∈ P x)
    (hesc : ∀ w, ∃ C ∈ sig s w, ∀ x : G, x ≠ 0 → {y | x + y ∈ C} ∉ P x) :
    ∃ A, Vic s A ∧ ∀ x : G, x ≠ 0 → ¬ Vic s {y | x + y ∈ A} := by
  classical
  obtain ⟨e, he⟩ := exists_surjective_nat (List (Bool × ℕ))
  obtain ⟨x, hx⟩ := exists_surjective_nat G
  choose C hC hCp using hesc
  have hsepk : ∀ k, x k ≠ 0 → ∃ A, Vic s A ∧ ∀ a ∈ A, x k + a ∉ A := fun k hk => hsep (x k) hk
  choose! D hD hDd using hsepk
  set B : ℕ → Set G := fun k => {z | x k ≠ 0 ∧ z - x k ∈ D k ∧ ∀ n ≤ k, z ∉ C (e n)} with hB
  set A : Set G := (⋃ k, B k)ᶜ with hA
  have hAvic : Vic s A := by
    rintro q ⟨w, hw⟩
    obtain ⟨n, rfl⟩ := he w
    have h1 : C (e n) ∈ q := hw (hC (e n))
    have h2 : (⋂ k ∈ Finset.range n, {z | x k ≠ 0 → z ∈ D k}) ∈ q := by
      refine (biInter_finset_mem _).2 (fun k _ => ?_)
      by_cases hk : x k = 0
      · exact Filter.univ_mem' (fun z h => absurd hk h)
      · exact Filter.mem_of_superset (hD k hk q ⟨e n, hw⟩) (fun z hz _ => hz)
    refine Filter.mem_of_superset (Filter.inter_mem h1 h2) (fun z hz => ?_)
    rw [hA, mem_compl_iff, mem_iUnion]
    rintro ⟨k, hk0, hkD, hkC⟩
    by_cases hkn : k < n
    · have h3 : z ∈ D k := (mem_iInter₂.1 hz.2 k (Finset.mem_range.2 hkn)) hk0
      have h4 := hDd k hk0 _ hkD
      rw [add_sub_cancel] at h4
      exact h4 h3
    · exact hkC n (not_lt.1 hkn) hz.1
  refine ⟨A, hAvic, fun y hy hvic => ?_⟩
  obtain ⟨k, rfl⟩ := hx y
  have h1 : {z | x k + z ∈ B k} ∈ P (x k) := by
    have h2 : D k ∈ P (x k) := hP _ hy _ (hD k hy)
    have h3 : (⋂ n ∈ Finset.range (k + 1), {z | x k + z ∈ C (e n)}ᶜ) ∈ P (x k) :=
      (biInter_finset_mem _).2 (fun n _ => Ultrafilter.compl_mem_iff_notMem.2 (hCp (e n) (x k) hy))
    refine Filter.mem_of_superset (Filter.inter_mem h2 h3) (fun z hz => ?_)
    refine ⟨hy, ?_, fun n hn => ?_⟩
    · rw [add_sub_cancel_left]
      exact hz.1
    · exact mem_iInter₂.1 hz.2 n (Finset.mem_range.2 (Nat.lt_succ_of_le hn))
  have h4 : {z | x k + z ∈ A} ∈ P (x k) := hP _ hy _ hvic
  obtain ⟨z, hz1, hz2⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem h1 h4)
  exact hz2 (mem_iUnion.2 ⟨k, hz1⟩)

theorem escape_iff [Countable G] [Infinite G] (s : ℕ → Ultrafilter G)
    (hsep : ∀ x : G, x ≠ 0 → ∃ A, Vic s A ∧ ∀ a ∈ A, x + a ∉ A) :
    (∃ A, Vic s A ∧ ∀ x : G, x ≠ 0 → ¬ Vic s {y | x + y ∈ A}) ↔
      ∃ P : G → Ultrafilter G, (∀ x : G, x ≠ 0 → ∀ A, Vic s A → A ∈ P x) ∧
        ∀ w, ∃ C ∈ sig s w, ∀ x : G, x ≠ 0 → {y | x + y ∈ C} ∉ P x := by
  classical
  constructor
  · rintro ⟨A, hA, hx⟩
    have h : ∀ x : G, ∃ q : Ultrafilter G, x ≠ 0 → Null s q ∧ {y | x + y ∈ A} ∉ q := by
      intro x
      by_cases h0 : x = 0
      · exact ⟨pure 0, fun h => absurd h0 h⟩
      · have h1 := hx x h0
        unfold Vic at h1
        push Not at h1
        obtain ⟨q, hq, hqA⟩ := h1
        exact ⟨q, fun _ => ⟨hq, hqA⟩⟩
    choose P hP using h
    refine ⟨P, fun x h0 B hB => hB _ (hP x h0).1, fun w => ⟨A, ?_, fun x h0 => (hP x h0).2⟩⟩
    by_contra hw
    have h1 : (sig s w ⊓ 𝓟 Aᶜ).NeBot := by
      refine ⟨fun h => hw ?_⟩
      have h2 := Filter.inf_principal_eq_bot.1 h
      rwa [compl_compl] at h2
    set q : Ultrafilter G := Ultrafilter.of (sig s w ⊓ 𝓟 Aᶜ) with hq
    have hqle : (q : Filter G) ≤ sig s w ⊓ 𝓟 Aᶜ := Ultrafilter.of_le _
    have h2 : A ∈ q := hA q ⟨w, hqle.trans inf_le_left⟩
    have h3 : Aᶜ ∈ q := hqle.trans inf_le_right (mem_principal_self _)
    exact Ultrafilter.compl_mem_iff_notMem.1 h3 h2
  · rintro ⟨P, hP, hesc⟩
    exact strict_of_family s hsep P hP hesc

/-! ### Large vicinity sets -/

/-- A small neighbourhood: every translate of it meets the closed subgroup `H` in a set of measure at most `1/N`. -/
theorem small_nbhd {X : Type*} [AddCommGroup X] [TopologicalSpace X] [IsTopologicalAddGroup X] [T2Space X]
    (H : AddSubgroup X) [MeasurableSpace H] [BorelSpace H] [Infinite H] (μ : Measure H) [μ.IsAddLeftInvariant]
    [IsProbabilityMeasure μ] (N : ℕ) (hN : 0 < N) :
    ∃ O : Set X, IsOpen O ∧ (0 : X) ∈ O ∧ ∀ g : X, μ.real {h : H | (h : X) - g ∈ O} ≤ 1 / N := by
  classical
  let d : Fin N → H := fun i => Infinite.natEmbedding H i
  have hd : Function.Injective d := fun a b h => Fin.ext ((Infinite.natEmbedding H).injective h)
  set F : Set X := (fun r : Fin N × Fin N => (d r.1 : X) - d r.2) '' {r | r.1 ≠ r.2} with hF
  have hFfin : F.Finite := (Set.toFinite _).image _
  have h0F : (0 : X) ∉ F := by
    rintro ⟨r, hr, h⟩
    exact hr (hd (Subtype.ext (sub_eq_zero.1 h)))
  have hP : Fᶜ ∈ 𝓝 (0 : X) := hFfin.isClosed.isOpen_compl.mem_nhds h0F
  -- four-fold smallness
  have hcont : Continuous fun v : X × X × X × X => (v.1 - v.2.1) - (v.2.2.1 - v.2.2.2) := by fun_prop
  have h4 : (fun v : X × X × X × X => (v.1 - v.2.1) - (v.2.2.1 - v.2.2.2)) ⁻¹' Fᶜ ∈ 𝓝 ((0 : X), (0 : X), (0 : X), (0 : X)) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa using hP)
  rw [nhds_prod_eq, nhds_prod_eq, nhds_prod_eq] at h4
  obtain ⟨U1, hU1, V, hV, h5⟩ := mem_prod_iff.1 h4
  obtain ⟨U2, hU2, V', hV', h6⟩ := mem_prod_iff.1 hV
  obtain ⟨U3, hU3, U4, hU4, h7⟩ := mem_prod_iff.1 hV'
  obtain ⟨O, hO, hOo, h0O⟩ := mem_nhds_iff.1 (inter_mem (inter_mem hU1 hU2) (inter_mem hU3 hU4))
  have hO4 : ∀ a ∈ O, ∀ b ∈ O, ∀ c ∈ O, ∀ e ∈ O, (a - b) - (c - e) ∉ F := by
    intro a ha b hb c hc e he
    have h8 : ((a, b, c, e) : X × X × X × X) ∈
        (fun v : X × X × X × X => (v.1 - v.2.1) - (v.2.2.1 - v.2.2.2)) ⁻¹' Fᶜ :=
      h5 ⟨(hO ha).1.1, h6 ⟨(hO hb).1.2, h7 ⟨(hO hc).2.1, (hO he).2.2⟩⟩⟩
    exact h8
  refine ⟨O, hOo, h0O, fun g => ?_⟩
  set U : Set H := {h : H | (h : X) - g ∈ O} with hU
  rcases U.eq_empty_or_nonempty with hemp | ⟨h0, hh0⟩
  · rw [hemp]
    simp
  have hUo : IsOpen U := hOo.preimage (continuous_subtype_val.sub continuous_const)
  set W : Set H := {h : H | ∃ a ∈ U, ∃ b ∈ U, h = a - b} with hW
  have hUW : U ⊆ (fun h : H => -h0 + h) ⁻¹' W := by
    intro h hh
    exact ⟨h, hh, h0, hh0, by abel⟩
  have hWm : MeasurableSet W := by
    have : W = ⋃ b ∈ U, (fun h : H => h + b) ⁻¹' U := by
      ext h
      simp only [hW, mem_ofPred_eq, mem_iUnion, mem_preimage, exists_prop]
      constructor
      · rintro ⟨a, ha, b, hb, rfl⟩
        exact ⟨b, hb, by rwa [sub_add_cancel]⟩
      · rintro ⟨b, hb, h1⟩
        exact ⟨h + b, h1, b, hb, by abel⟩
    rw [this]
    exact (isOpen_biUnion fun b _ => hUo.preimage (continuous_add_const b)).measurableSet
  have hle : μ.real U ≤ μ.real W := by
    have h1 : μ.real U ≤ μ.real ((fun h : H => -h0 + h) ⁻¹' W) := measureReal_mono hUW (measure_ne_top μ _)
    have h2 : μ.real ((fun h : H => -h0 + h) ⁻¹' W) = μ.real W := by
      unfold Measure.real
      rw [measure_preimage_add]
    exact h1.trans_eq h2
  have hdisj : (↑(Finset.univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint
      (fun i => (fun h : H => -(d i) + h) ⁻¹' W) := by
    intro i _ j _ hij
    refine Set.disjoint_left.2 (fun h hi hj => ?_)
    obtain ⟨a, ha, b, hb, h1⟩ := hi
    obtain ⟨c, hc, e, he, h2⟩ := hj
    refine hO4 _ ha _ hb _ hc _ he ?_
    refine ⟨(j, i), Ne.symm hij, ?_⟩
    have h3 : (d j : H) - d i = (a - b) - (c - e) := by
      rw [← h1, ← h2]
      refine Subtype.ext ?_
      push_cast
      abel
    have h4 : (d j : X) - (d i : X) = ((a : X) - b) - ((c : X) - e) := by
      have h5 := congrArg (fun z : H => (z : X)) h3
      simpa only [AddSubgroupClass.coe_sub] using h5
    show (d j : X) - (d i : X) = _
    rw [h4]
    abel
  have hsum : ∑ i : Fin N, μ.real ((fun h : H => -(d i) + h) ⁻¹' W) ≤ 1 := by
    rw [← measureReal_biUnion_finset hdisj (fun i _ => hWm.preimage (measurable_const_add _))]
    exact measureReal_le_one
  have heach : ∀ i : Fin N, μ.real ((fun h : H => -(d i) + h) ⁻¹' W) = μ.real W := by
    intro i
    unfold Measure.real
    rw [measure_preimage_add]
  rw [Finset.sum_congr rfl (fun i _ => heach i), Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hsum
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  rw [le_div_iff₀ hNr, mul_comm]
  exact le_trans (mul_le_mul_of_nonneg_left hle hNr.le) hsum

/-- The set of the limits of the null ultrafilters. -/
noncomputable def limits (s : ℕ → Ultrafilter G) : AddSubgroup (Circles G) where
  carrier := {a | ∃ p : Ultrafilter G, Null s p ∧ lam p = a}
  zero_mem' := ⟨pure 0, null_zero s, by rw [lam_pure, map_zero]⟩
  add_mem' := by
    rintro a b ⟨p, ⟨v, hp⟩, rfl⟩ ⟨q, ⟨w, hq⟩, rfl⟩
    refine ⟨p + q, ⟨v ++ w, ?_⟩, lam_add p q⟩
    rw [sig_append]
    exact (add_le_map₂ p q).trans (Filter.map₂_mono hp hq)
  neg_mem' := by
    rintro a ⟨p, ⟨w, hp⟩, rfl⟩
    refine ⟨p.map (fun x => -x), ⟨w.map (fun c => (!c.1, c.2)), ?_⟩, lam_map_neg p⟩
    rw [← sig_neg, Ultrafilter.coe_map]
    exact Filter.map_mono hp

/-- All ultrafilters finer than a filter sum have the same limit. -/
theorem sig_lim (s : ℕ → Ultrafilter G) : ∀ w, ∃ a : Circles G, Lim (sig s w) a
  | [] => ⟨iota 0, by
    show Lim (pure 0) (iota 0)
    unfold Lim
    exact tendsto_pure_nhds _ _⟩
  | c :: w => by
    obtain ⟨b, hb⟩ := sig_lim s w
    have ha : ∃ a : Circles G, Lim (letter s c) a := by
      unfold letter
      split_ifs
      · exact ⟨_, lim_lam (s c.2)⟩
      · exact ⟨_, (lim_lam (s c.2)).neg⟩
    obtain ⟨a, ha⟩ := ha
    exact ⟨a + b, ha.add hb⟩

theorem countable_limits (s : ℕ → Ultrafilter G) : (limits s : Set (Circles G)).Countable := by
  choose a ha using sig_lim s
  refine (Set.countable_range a).mono ?_
  rintro b ⟨p, ⟨w, hp⟩, rfl⟩
  exact ⟨w, (lam_eq ((ha w).mono_left hp)).symm⟩

theorem strict_of_large [Countable G] [Infinite G] (s : ℕ → Ultrafilter G)
    (hsep : ∀ x : G, x ≠ 0 → ∃ A, Vic s A ∧ ∀ a ∈ A, x + a ∉ A)
    (Δ : Set (Ultrafilter G)) (hideal : ∀ q p : Ultrafilter G, p ∈ Δ → q + p ∈ Δ)
    (hbog : ∀ p ∈ Δ, ∀ E ∈ p, dsum E ∈ comap (iota (G := G)) (𝓝 0))
    (hmeet : ∃ p ∈ Δ, ∀ A, Vic s A → A ∈ p)
    (hnp : ∃ p : Ultrafilter G, (∀ A, Vic s A → A ∈ p) ∧ ¬ Null s p) :
    ∃ A, Vic s A ∧ ∀ x : G, x ≠ 0 → ¬ Vic s {y | x + y ∈ A} := by
  classical
  by_cases hnull : ∃ q ∈ Δ, Null s q
  swap
  · -- no null ultrafilter is large: one ultrafilter serves all points
    obtain ⟨p, hpΔ, hp⟩ := hmeet
    refine strict_of_family s hsep (fun _ => p) (fun _ _ => hp) (fun w => ?_)
    by_contra hno
    push Not at hno
    set X : Set G → Set G := fun C => {x | {y | x + y ∈ C} ∈ p} with hX
    have hne : ((sig s w).lift' X).NeBot := by
      refine (Filter.lift'_neBot_iff ?_).2 (fun C hC => ?_)
      · intro C C' h x hx
        exact Filter.mem_of_superset hx (fun y hy => h hy)
      · obtain ⟨x, _, hx⟩ := hno C hC
        exact ⟨x, hx⟩
    set q : Ultrafilter G := Ultrafilter.of ((sig s w).lift' X) with hq
    have hqle : (q : Filter G) ≤ (sig s w).lift' X := Ultrafilter.of_le _
    refine hnull ⟨q + p, hideal q p hpΔ, w, fun C hC => ?_⟩
    show C ∈ q + p
    rw [PG.Idem.mem_add]
    exact hqle (Filter.mem_lift' hC)
  · -- some null ultrafilter is large: the null ultrafilters are those with a limit in `limits s`
    obtain ⟨q, hqΔ, hqn⟩ := hnull
    have hbohr : comap (iota (G := G)) (𝓝 0) ∈ genFam (Sel.ultraGen (range s)) :=
      bohr_null (range s) q ((null_iff_genFam s q).1 hqn) (hbog q hqΔ)
    have hzero : ∀ r : Ultrafilter G, (r : Filter G) ≤ comap (iota (G := G)) (𝓝 0) → Null s r := by
      intro r hr
      rw [null_iff_genFam]
      exact (genFam_nullFamily _).finer _ hbohr _ hr r.neBot
    have hsat : ∀ r p : Ultrafilter G, Null s p → lam r = lam p → Null s r := by
      intro r p hp h
      have h1 : Null s (r.map (fun y => y - y) ) → True := fun _ => trivial
      -- `r` is finer than the filter sum of `p` and the Bohr filter
      have h2 : (r : Filter G) ≤ Filter.map₂ (· + ·) (p : Filter G) (comap (iota (G := G)) (𝓝 0)) := by
        intro S hS
        obtain ⟨E, hE, T, hT, hsub⟩ := Filter.mem_map₂_iff.1 hS
        obtain ⟨W, hW, hWT⟩ := mem_comap.1 hT
        obtain ⟨W', hW'o, h0', hW'⟩ := exists_open_nhds_zero_half hW
        set W'' : Set (Circles G) := W' ∩ (fun a => -a) ⁻¹' W' with hW''
        have hW''o : IsOpen W'' := hW'o.inter (hW'o.preimage continuous_neg)
        have h0'' : (0 : Circles G) ∈ W'' := ⟨h0', by show -(0 : Circles G) ∈ W'; rwa [neg_zero]⟩
        have hnb : (fun a => a - lam p) ⁻¹' W'' ∈ 𝓝 (lam p) :=
          (hW''o.preimage (continuous_sub_right _)).mem_nhds (by show lam p - lam p ∈ W''; rwa [sub_self])
        have hp1 : iota ⁻¹' ((fun a => a - lam p) ⁻¹' W'') ∈ p := (lim_lam p) hnb
        obtain ⟨e, heE, he⟩ := Ultrafilter.nonempty_of_mem (Filter.inter_mem hE hp1)
        have hr1 : iota ⁻¹' ((fun a => a - lam p) ⁻¹' W'') ∈ r := by
          have := lim_lam r
          rw [h] at this
          exact this hnb
        refine Filter.mem_of_superset hr1 (fun x hx => hsub ?_)
        refine ⟨e, heE, x - e, hWT ?_, by abel⟩
        show iota (x - e) ∈ W
        have e1 : iota (x - e) = (iota x - lam p) + -(iota e - lam p) := by
          rw [map_sub]
          abel
        rw [e1]
        exact hW' _ hx.1 _ he.2
      have h3 : Filter.map₂ (· + ·) (p : Filter G) (comap (iota (G := G)) (𝓝 0))
          ∈ genFam (Sel.ultraGen (range s)) := by
        have h4 : (p : Filter G) ∈ genFam (Sel.ultraGen (range s)) := (null_iff_genFam s p).1 hp
        exact (genFam_nullFamily (Sel.ultraGen (range s))).add _ h4 _ hbohr
      rw [null_iff_genFam]
      exact (genFam_nullFamily _).finer _ h3 _ h2 r.neBot
    set M : AddSubgroup (Circles G) := limits s with hM
    have hMc : (M : Set (Circles G)).Countable := countable_limits s
    set V : Filter G := ⨆ r ∈ {r : Ultrafilter G | Null s r}, (r : Filter G) with hV
    have hmemV : ∀ A, A ∈ V ↔ Vic s A := by
      intro A
      rw [hV]
      simp only [Filter.mem_iSup]
      exact ⟨fun h r hr => h r hr, fun h r hr => h r hr⟩
    have hT : IsClosed {p : Ultrafilter G | ∀ A, Vic s A → A ∈ p} := by
      have h1 : {p : Ultrafilter G | ∀ A, Vic s A → A ∈ p} = ⋂ A ∈ {A | Vic s A}, {p : Ultrafilter G | A ∈ p} := by
        ext p
        rw [mem_iInter₂]
        rfl
      rw [h1]
      exact isClosed_biInter (fun A _ => ultrafilter_isClosed_basic A)
    set Lm : Set (Circles G) := lam '' {p : Ultrafilter G | ∀ A, Vic s A → A ∈ p} with hLm
    have hLmc : IsClosed Lm := (hT.isCompact.image (continuous_ultrafilter_extend _)).isClosed
    set H : AddSubgroup (Circles G) := M.topologicalClosure with hH
    have hHLm : (H : Set (Circles G)) ⊆ Lm := by
      refine closure_minimal ?_ hLmc
      rintro a ⟨p, hp, rfl⟩
      exact ⟨p, fun A hA => hA p hp, rfl⟩
    -- the vicinity sets separate points only if no point of `G` lies in the closure of the limits
    have hnotin : ∀ x : G, x ≠ 0 → iota x ∉ H := by
      intro x hx0 hxH
      obtain ⟨D, hD, hd⟩ := hsep x hx0
      have hnb : ∀ k ∈ M, ∃ O : Set (Circles G), IsOpen O ∧ k ∈ O ∧ iota ⁻¹' O ⊆ D := by
        intro k hk
        obtain ⟨p, hp, rfl⟩ := hk
        by_contra hno
        push Not at hno
        have hne : (comap (iota (G := G)) (𝓝 (lam p)) ⊓ 𝓟 Dᶜ).NeBot := by
          rw [inf_principal_neBot_iff]
          intro S hS
          obtain ⟨W, hW, hWS⟩ := mem_comap.1 hS
          obtain ⟨O, hOW, hOo, hkO⟩ := mem_nhds_iff.1 hW
          obtain ⟨z, hz, hzD⟩ := Set.not_subset.1 (hno O hOo hkO)
          exact ⟨z, hWS (hOW hz), hzD⟩
        set r : Ultrafilter G := Ultrafilter.of (comap (iota (G := G)) (𝓝 (lam p)) ⊓ 𝓟 Dᶜ) with hr
        have hrle := Ultrafilter.of_le (comap (iota (G := G)) (𝓝 (lam p)) ⊓ 𝓟 Dᶜ)
        have hrl : lam r = lam p := lam_eq (tendsto_iff_comap.2 (hrle.trans inf_le_left))
        have h1 : D ∈ r := hD r (hsat r p hp hrl)
        have h2 : Dᶜ ∈ r := (hrle.trans inf_le_right) (mem_principal_self _)
        exact Ultrafilter.compl_mem_iff_notMem.1 h2 h1
      obtain ⟨O0, hO0o, h00, hO0⟩ := hnb 0 (zero_mem M)
      have hcl : iota x ∈ closure (M : Set (Circles G)) := hxH
      have h1 : {a : Circles G | iota x - a ∈ O0} ∈ 𝓝 (iota x) :=
        (hO0o.preimage (continuous_sub_left _)).mem_nhds (by show iota x - iota x ∈ O0; rwa [sub_self])
      obtain ⟨a, ha1, haM⟩ := mem_closure_iff_nhds.1 hcl _ h1
      -- `k = -a`
      obtain ⟨O1, hO1o, hk1, hO1⟩ := hnb (-a) (neg_mem haM)
      set Oz : Set (Circles G) := O0 ∩ (fun b => b - iota x) ⁻¹' O1 with hOz
      have hOzo : IsOpen Oz := hO0o.inter (hO1o.preimage (continuous_sub_right _))
      have hmem : iota x - a ∈ Oz := by
        refine ⟨ha1, ?_⟩
        show iota x - a - iota x ∈ O1
        have e1 : iota x - a - iota x = -a := by abel
        rwa [e1]
      have hcl2 : iota x - a ∈ closure (range (iota (G := G))) := by
        have h2 : (iota x - a : Circles G) ∈ Lm := by
          refine hHLm ?_
          exact sub_mem hxH (M.le_topologicalClosure haM)
        obtain ⟨p, _, hp⟩ := h2
        rw [← hp]
        exact mem_closure_of_tendsto (lim_lam p) (Filter.Eventually.of_forall (fun y => mem_range_self y))
      obtain ⟨b, hb1, y, rfl⟩ := mem_closure_iff.1 hcl2 Oz hOzo hmem
      have hyD : y ∈ D := hO0 hb1.1
      have hyx : y - x ∈ D := by
        refine hO1 ?_
        show iota (y - x) ∈ O1
        rw [map_sub]
        exact hb1.2
      refine hd (y - x) hyx ?_
      rwa [add_sub_cancel]
    by_cases hfin : (M : Set (Circles G)).Finite
    · -- finitely many limits: the PG is pretopological
      exfalso
      obtain ⟨p, hp, hpn⟩ := hnp
      have h1 : lam p ∈ M := by
        have h2 : Lm ⊆ (M : Set (Circles G)) := by
          have h3 : IsClosed {p : Ultrafilter G | lam p ∈ (M : Set (Circles G))} :=
            hfin.isClosed.preimage (continuous_ultrafilter_extend _)
          have h4 : {p : Ultrafilter G | ∀ A, Vic s A → A ∈ p} ⊆ {p : Ultrafilter G | lam p ∈ (M : Set (Circles G))} := by
            intro r hr
            by_contra hrM
            have h5 : ∀ A : Set G, A ∈ r → ∃ u : Ultrafilter G, Null s u ∧ A ∈ u := by
              intro A hA
              by_contra hno
              push Not at hno
              have h6 : Vic s Aᶜ := fun u hu => Ultrafilter.compl_mem_iff_notMem.2 (hno u hu)
              exact Ultrafilter.compl_mem_iff_notMem.1 (hr _ h6) hA
            have h7 : r ∈ closure {u : Ultrafilter G | Null s u} := by
              refine mem_closure_iff.2 (fun U hU hrU => ?_)
              obtain ⟨t, ⟨A, rfl⟩, hrt, htU⟩ := ultrafilterBasis_is_basis.exists_subset_of_mem_open hrU hU
              obtain ⟨u, hu, huA⟩ := h5 A hrt
              exact ⟨u, htU huA, hu⟩
            have h8 : closure {u : Ultrafilter G | Null s u} ⊆ {p : Ultrafilter G | lam p ∈ (M : Set (Circles G))} :=
              closure_minimal (fun u hu => ⟨u, hu, rfl⟩) h3
            exact hrM (h8 h7)
          rintro a ⟨r, hr, rfl⟩
          exact h4 hr
        exact h2 ⟨p, hp, rfl⟩
      obtain ⟨u, hu, hul⟩ := h1
      exact hpn (hsat p u hu hul.symm)
    · -- infinitely many limits
      have hMinf : (M : Set (Circles G)).Infinite := hfin
      have hHinf : Infinite H := by
        refine (Set.infinite_coe_iff (s := (H : Set (Circles G)))).2 ?_
        exact hMinf.mono M.le_topologicalClosure
      have hHcl : IsClosed (H : Set (Circles G)) := M.isClosed_topologicalClosure
      have : CompactSpace H := isCompact_iff_compactSpace.1 hHcl.isCompact
      letI : MeasurableSpace H := borel H
      have : BorelSpace H := ⟨rfl⟩
      set μ : Measure H := Measure.addHaarMeasure (⊤ : TopologicalSpace.PositiveCompacts H) with hμ
      have : IsProbabilityMeasure μ := ⟨by
        have h := Measure.addHaarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts H))
        simpa using h⟩
      have hsmall : ∀ n : ℕ, ∃ O : Set (Circles G), IsOpen O ∧ (0 : Circles G) ∈ O ∧
          ∀ g, μ.real {h : H | (h : Circles G) - g ∈ O} ≤ 1 / ((2 ^ (n + 2) : ℕ) : ℝ) := fun n =>
        small_nbhd H μ (2 ^ (n + 2)) (by positivity)
      choose O hOo h0O hOm using hsmall
      have hMne : (M : Set (Circles G)).Nonempty := ⟨0, zero_mem M⟩
      obtain ⟨k, hk⟩ := hMc.exists_eq_range hMne
      have hkM : ∀ n, k n ∈ M := fun n => by
        show k n ∈ (M : Set (Circles G))
        rw [hk]
        exact mem_range_self n
      have : Nonempty {x : G // x ≠ 0} := by
        obtain ⟨y, hy⟩ := exists_ne (0 : G)
        exact ⟨⟨y, hy⟩⟩
      obtain ⟨x, hx⟩ := exists_surjective_nat {x : G // x ≠ 0}
      -- points of `H` whose translates avoid the first neighbourhoods
      have hpick : ∀ n : ℕ, ∃ h : H, ∀ j ≤ n, iota (x n).1 + (h : Circles G) - k j ∉ O j := by
        intro n
        by_contra hno
        push Not at hno
        have hcov : (univ : Set H) ⊆ ⋃ j ∈ Finset.range (n + 1), {h : H | (h : Circles G) - (k j - iota (x n).1) ∈ O j} := by
          intro h _
          obtain ⟨j, hj, h1⟩ := hno h
          refine mem_iUnion₂.2 ⟨j, Finset.mem_range.2 (Nat.lt_succ_of_le hj), ?_⟩
          show (h : Circles G) - (k j - iota (x n).1) ∈ O j
          have e1 : (h : Circles G) - (k j - iota (x n).1) = iota (x n).1 + h - k j := by abel
          rwa [e1]
        have h1 : (1 : ℝ) ≤ ∑ j ∈ Finset.range (n + 1), 1 / ((2 ^ (j + 2) : ℕ) : ℝ) := by
          have h2 : μ.real (univ : Set H) = 1 := by simp [Measure.real]
          refine le_trans h2.symm.le (le_trans (measureReal_mono hcov (measure_ne_top μ _)) (le_trans (measureReal_biUnion_finset_le _ _) ?_))
          exact Finset.sum_le_sum (fun j _ => hOm j _)
        have h3 : ∑ j ∈ Finset.range (n + 1), 1 / ((2 ^ (j + 2) : ℕ) : ℝ) ≤ 1 / 2 := by
          have h4 : ∀ j, 1 / ((2 ^ (j + 2) : ℕ) : ℝ) = (1 / 4) * (1 / 2) ^ j := by
            intro j
            push_cast
            rw [pow_add, div_pow, one_pow]
            ring
          rw [Finset.sum_congr rfl (fun j _ => h4 j), ← Finset.mul_sum]
          have h5 := sum_geometric_two_le (n + 1)
          linarith
        linarith
      choose h hh using hpick
      -- the open sets around the limits that avoid all the chosen points
      set pt : ℕ → Circles G := fun m => iota (x m).1 + (h m : Circles G) with hpt
      have hptne : ∀ m n, pt m ≠ k n := by
        intro m n heq
        refine hnotin (x m).1 (x m).2 ?_
        have h1 : iota (x m).1 = k n - (h m : Circles G) := by
          rw [← heq]
          show iota (x m).1 = iota (x m).1 + (h m : Circles G) - h m
          rw [add_sub_cancel_right]
        rw [h1]
        exact sub_mem (M.le_topologicalClosure (hkM n)) (h m).2
      set W : ℕ → Set (Circles G) := fun n => (fun a => a - k n) ⁻¹' O n \ pt '' Iio n with hW
      have hWo : ∀ n, IsOpen (W n) := fun n =>
        ((hOo n).preimage (continuous_sub_right _)).sdiff ((finite_Iio n).image pt).isClosed
      have hkW : ∀ n, k n ∈ W n := by
        intro n
        refine ⟨by show k n - k n ∈ O n; rw [sub_self]; exact h0O n, ?_⟩
        rintro ⟨m, _, hm⟩
        exact hptne m n hm
      have hptW : ∀ m n, pt m ∉ W n := by
        intro m n hm
        by_cases hmn : m < n
        · exact hm.2 ⟨m, hmn, rfl⟩
        · exact hh m n (not_lt.1 hmn) hm.1
      -- ultrafilters finer than the vicinity sets with the chosen limits
      have hP : ∀ y : G, ∃ r : Ultrafilter G, y ≠ 0 → (∀ A, Vic s A → A ∈ r) ∧
          ∃ m, (x m).1 = y ∧ lam r = (h m : Circles G) := by
        intro y
        by_cases hy : y = 0
        · exact ⟨pure 0, fun h => absurd hy h⟩
        · obtain ⟨m, hm⟩ := hx ⟨y, hy⟩
          obtain ⟨r, hr, hrl⟩ := hHLm (h m).2
          exact ⟨r, fun _ => ⟨hr, m, congrArg Subtype.val hm, hrl⟩⟩
      choose P hPs using hP
      refine strict_of_family s hsep P (fun y hy => (hPs y hy).1) (fun w => ?_)
      obtain ⟨a, ha⟩ := sig_lim s w
      by_cases hnb : (sig s w).NeBot
      swap
      · have hb : sig s w = ⊥ := by
          by_contra h1
          exact hnb ⟨h1⟩
        refine ⟨∅, by rw [hb]; exact mem_bot, fun y _ h1 => ?_⟩
        have h2 : (∅ : Set G) ∈ (P y : Filter G) := Filter.mem_of_superset h1 (fun z hz => hz)
        exact Filter.empty_notMem (P y : Filter G) h2
      · set u : Ultrafilter G := Ultrafilter.of (sig s w) with hu
        have hule : (u : Filter G) ≤ sig s w := Ultrafilter.of_le _
        have haM : a ∈ M := ⟨u, ⟨w, hule⟩, lam_eq (ha.mono_left hule)⟩
        have haR : a ∈ range k := by
          rw [← hk]
          exact haM
        obtain ⟨n, hn⟩ := haR
        have haW : a ∈ W n := hn ▸ hkW n
        obtain ⟨T, hT1, hTc, hTW⟩ := exists_mem_nhds_isClosed_subset ((hWo n).mem_nhds haW)
        refine ⟨iota ⁻¹' T, ha hT1, fun y hy h1 => ?_⟩
        obtain ⟨_, m, hm, hrl⟩ := hPs y hy
        have h2 : Lim ((P y).map (fun z => y + z) : Filter G) (iota y + lam (P y)) := by
          have h3 : Lim (pure y : Filter G) (iota y) := by
            unfold Lim
            exact tendsto_pure_nhds _ _
          have h4 := h3.add (lim_lam (P y))
          rwa [Filter.map₂_pure_left, ← Ultrafilter.coe_map] at h4
        have h5 : iota ⁻¹' T ∈ (P y).map (fun z => y + z) := Ultrafilter.mem_map.2 h1
        have h6 : iota y + lam (P y) ∈ T := by
          refine hTc.mem_of_tendsto (h2 : Tendsto (iota (G := G)) _ _) ?_
          exact h5
        refine hptW m n (hTW ?_)
        show iota (x m).1 + (h m : Circles G) ∈ T
        rw [hm, ← hrl]
        exact h6

/-! ### The integers -/

theorem strict_of_dense_int (s : ℕ → Ultrafilter ℤ)
    (hsep : ∀ x : ℤ, x ≠ 0 → ∃ A, Vic s A ∧ ∀ a ∈ A, x + a ∉ A)
    (hmeet : ∃ p : Ultrafilter ℤ, (∀ E ∈ p, DenseF IntF E) ∧ ∀ A, Vic s A → A ∈ p)
    (hnp : ∃ p : Ultrafilter ℤ, (∀ A, Vic s A → A ∈ p) ∧ ¬ Null s p) :
    ∃ A, Vic s A ∧ ∀ x : ℤ, x ≠ 0 → ¬ Vic s {y | x + y ∈ A} := by
  refine strict_of_large s hsep {p | ∀ E ∈ p, DenseF IntF E} (fun q p hp E hE => ?_)
    (fun p hp E hE => bog_of_dense E (hp E hE)) ?_ hnp
  · rw [PG.Idem.mem_add] at hE
    obtain ⟨x, hx⟩ := Ultrafilter.nonempty_of_mem hE
    exact int_translate x E (hp _ hx)
  · obtain ⟨p, hp, hv⟩ := hmeet
    exact ⟨p, hp, hv⟩

end Dense

end PG
