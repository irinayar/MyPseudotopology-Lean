import Mathlib
import LeanCheck.PVGFiveSparseGroup
import LeanCheck.PVGFiveSparseCof

/-!
# The modification is perfectly normal for countably many coefficients (Lean check)

`s`, `S`, `Is` as in `PVGFiveSparse`; `IsA s A` is the ideal with coefficients in `A`.

* `isClosed_piece` : the sets `[-h, h] + b₁ S + … + b_k S` are closed for the Bohr topology.
* `normal_of_chain` : if an ideal has an increasing cofinal sequence of Bohr closed members that
  covers the line, then the topological modification is normal.
* `perfectlyNormal_IsA` : for a countable set `A` of coefficients the modification for `IsA s A`
  is a perfectly normal Hausdorff and hereditarily Lindelöf space (`_IsZ` for the integers).

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

open Filter Topology Set Pointwise
open scoped Classical

set_option warn.classDefReducibility false
set_option linter.style.haveILetI false

namespace PVGFive
namespace Sparse

open PVG PVG.Q95 PVG.Lac
open PVGFive.Serving (usual)

variable {s : ℕ → ℝ}

/-! ### The pieces are Bohr closed -/

/-- Indices for the elements of `S`. -/
abbrev Idx := Option (Bool × ℕ)

variable (s) in
/-- The element of `S` with a given index. -/
def val : Idx → ℝ
  | none => 0
  | some (true, n) => s n
  | some (false, n) => -s n

lemma val_mem (i : Idx) : val s i ∈ Sg s := by
  rcases i with - | ⟨b, n⟩
  · exact zero_mem_Sg
  · cases b
    · exact Or.inr (Or.inr ⟨n, rfl⟩)
    · exact s_mem n

lemma exists_val {x : ℝ} (hx : x ∈ Sg s) : ∃ i, val s i = x := by
  rcases hx with h0 | ⟨n, hn⟩ | ⟨n, hn⟩
  · exact ⟨none, h0.symm⟩
  · exact ⟨some (true, n), hn⟩
  · exact ⟨some (false, n), hn⟩

lemma mem_sumS_iff : ∀ (l : List ℝ) (y : ℝ),
    y ∈ sumS s l ↔ ∃ σ : Fin l.length → Idx, ∑ j, l.get j * val s (σ j) = y
  | [], y => by
    constructor
    · intro hy
      have h0 : y = 0 := hy
      exact ⟨Fin.elim0, by rw [h0]; exact Finset.sum_empty⟩
    · rintro ⟨σ, rfl⟩
      exact Finset.sum_empty
  | a :: l, y => by
    constructor
    · rintro ⟨u, ⟨x, hx, rfl⟩, w, hw, rfl⟩
      obtain ⟨i, hi⟩ := exists_val hx
      obtain ⟨σ, hσ⟩ := (mem_sumS_iff l w).1 hw
      refine ⟨Fin.cons i σ, ?_⟩
      show ∑ j : Fin (l.length + 1), (a :: l).get j * val s (Fin.cons (α := fun _ => Idx) i σ j)
        = a • x + w
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, smul_eq_mul]
      rw [← hi, ← hσ]
      rfl
    · rintro ⟨σ, rfl⟩
      change Fin (l.length + 1) → Idx at σ
      show ∑ j : Fin (l.length + 1), (a :: l).get j * val s (σ j) ∈ a • Sg s + sumS s l
      rw [Fin.sum_univ_succ]
      refine ⟨a • val s (σ 0), ⟨val s (σ 0), val_mem _, rfl⟩,
        ∑ j : Fin l.length, l.get j * val s (σ j.succ),
        (mem_sumS_iff l _).2 ⟨fun j => σ j.succ, rfl⟩, rfl⟩

/-- The limit of `e` along an ultrafilter on the indices. -/
lemma lim_idx (Z : Ultrafilter Idx) :
    (∃ a, Z = pure a) ∨ ∃ (ε : ℝ) (U : Ultrafilter ℕ), Free U ∧
      Tendsto (fun i => e (val s i)) (Z : Filter Idx) (𝓝 (ε • L s U)) := by
  by_cases hp : ∃ a, Z = pure a
  · exact Or.inl hp
  right
  have hfin : ∀ T : Set Idx, T.Finite → T ∉ (Z : Filter Idx) := by
    intro T hT hmem
    obtain ⟨a, -, ha⟩ := Ultrafilter.eq_pure_of_finite_mem hT hmem
    exact hp ⟨a, ha⟩
  have hcase : ∃ b : Bool, range (fun n : ℕ => (some (b, n) : Idx)) ∈ (Z : Filter Idx) := by
    by_contra hno
    push Not at hno
    have h1 := Ultrafilter.compl_mem_iff_notMem.2 (hno true)
    have h2 := Ultrafilter.compl_mem_iff_notMem.2 (hno false)
    have h3 := Ultrafilter.compl_mem_iff_notMem.2 (hfin {none} (finite_singleton _))
    obtain ⟨i, ⟨hi1, hi2⟩, hi3⟩ := Ultrafilter.nonempty_of_mem (inter_mem (inter_mem h1 h2) h3)
    rcases i with - | ⟨b, n⟩
    · exact hi3 rfl
    · cases b
      · exact hi2 ⟨n, rfl⟩
      · exact hi1 ⟨n, rfl⟩
  obtain ⟨b, hb⟩ := hcase
  have hinj : Function.Injective (fun n : ℕ => (some (b, n) : Idx)) := by
    intro m n h
    simpa using h
  set U : Ultrafilter ℕ := Ultrafilter.comap Z hinj hb with hU
  have hmap : U.map (fun n : ℕ => (some (b, n) : Idx)) = Z := by
    refine Ultrafilter.coe_injective ?_
    rw [Ultrafilter.coe_map, hU, Ultrafilter.coe_comap]
    exact map_comap_of_mem hb
  have hfree : Free U := by
    refine (show (U : Filter ℕ) ≤ cofinite from fun T hT => ?_)
    by_contra hTU
    have h1 : Tᶜᶜ.Finite → True := fun _ => trivial
    have h2 : Tᶜ.Finite := mem_cofinite.1 hT
    have h3 : Tᶜ ∈ (U : Filter ℕ) := Ultrafilter.compl_mem_iff_notMem.2 hTU
    have h4 : (fun n : ℕ => (some (b, n) : Idx)) '' Tᶜ ∈ (Z : Filter Idx) := by
      rw [← hmap, Ultrafilter.coe_map, mem_map]
      exact mem_of_superset h3 (subset_preimage_image _ _)
    exact hfin _ (h2.image _) h4
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ∀ n, val s (some (b, n)) = ε * s n := by
    cases b
    · exact ⟨-1, fun n => by simp [val]⟩
    · exact ⟨1, fun n => by simp [val]⟩
  refine ⟨ε, U, hfree, ?_⟩
  rw [← hmap, Ultrafilter.coe_map, tendsto_map'_iff]
  have h := ((continuous_smul_const ε).tendsto (L s U)).comp (tendsto_L s U)
  refine h.congr fun n => ?_
  show ε • e (s n) = e (val s (some (b, n)))
  rw [smul_e, hε]

/-- **The pieces are closed for the Bohr topology.** -/
theorem isClosed_piece (hs : Fast s) (h : ℝ) (l : List ℝ) :
    @IsClosed ℝ bohrTop (Icc (-h) h + sumS s l) := by
  classical
  refine @isClosed_of_closure_subset ℝ bohrTop _ fun x hx => ?_
  set F : ℝ × (Fin l.length → Idx) → ℝ := fun p => p.1 + ∑ j, l.get j * val s (p.2 j) with hF
  set D : Set (ℝ × (Fin l.length → Idx)) := {p | p.1 ∈ Icc (-h) h} with hD
  have hpiece : Icc (-h) h + sumS s l = F '' D := by
    ext y
    constructor
    · rintro ⟨t, ht, w, hw, rfl⟩
      obtain ⟨σ, hσ⟩ := (mem_sumS_iff l w).1 hw
      exact ⟨(t, σ), ht, by simp only [hF]; rw [hσ]⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.1, hp, _, (mem_sumS_iff l _).2 ⟨p.2, rfl⟩, rfl⟩
  rw [hpiece] at hx
  have hx' : e x ∈ closure (e '' (F '' D)) := by
    let tB : TopologicalSpace ℝ := bohrTop
    have hind : @Topology.IsInducing ℝ K tB _ e := ⟨rfl⟩
    have := hind.closure_eq_preimage_closure_image (F '' D)
    rw [this] at hx
    exact hx
  obtain ⟨W, hWmem, hWle⟩ := mem_closure_iff_ultrafilter.1 hx'
  have hne : (comap (fun p => e (F p)) (W : Filter K) ⊓ 𝓟 D).NeBot := by
    rw [inf_principal_neBot_iff]
    intro T hT
    obtain ⟨t, ht, htT⟩ := mem_comap.1 hT
    obtain ⟨z, hzt, y, ⟨p, hp, rfl⟩, rfl⟩ := Filter.nonempty_of_mem (inter_mem ht hWmem)
    exact ⟨p, htT hzt, hp⟩
  set V : Ultrafilter (ℝ × (Fin l.length → Idx)) :=
    Ultrafilter.of (comap (fun p => e (F p)) (W : Filter K) ⊓ 𝓟 D) with hV
  have hVle : (V : Filter (ℝ × (Fin l.length → Idx))) ≤
      comap (fun p => e (F p)) (W : Filter K) ⊓ 𝓟 D := Ultrafilter.of_le _
  have hDmem : D ∈ (V : Filter (ℝ × (Fin l.length → Idx))) :=
    hVle (mem_inf_of_right (mem_principal_self _))
  have htend : Tendsto (fun p => e (F p)) (V : Filter (ℝ × (Fin l.length → Idx))) (𝓝 (e x)) :=
    (tendsto_iff_comap.2 (hVle.trans inf_le_left)).mono_right hWle
  -- the interval part converges
  obtain ⟨t0, ht0, hlim0⟩ : ∃ t0 ∈ Icc (-h) h,
      Tendsto (fun p : ℝ × (Fin l.length → Idx) => p.1) (V : Filter _) (@nhds ℝ usual t0) := by
    have hmem : Icc (-h) h ∈ ((V.map Prod.fst : Ultrafilter ℝ) : Filter ℝ) := by
      rw [Ultrafilter.coe_map, mem_map]
      exact hDmem
    obtain ⟨t0, ht0, hle⟩ := (isCompact_Icc (a := -h) (b := h)).ultrafilter_le_nhds'
      (V.map Prod.fst) hmem
    exact ⟨t0, ht0, hle⟩
  -- each coordinate
  have hco : ∀ j : Fin l.length, ∃ κ : K,
      Tendsto (fun p : ℝ × (Fin l.length → Idx) => e (val s (p.2 j))) (V : Filter _) (𝓝 κ) ∧
      ((∃ a : Idx, V.map (fun p => p.2 j) = pure a ∧ κ = e (val s a)) ∨
        ∃ (ε : ℝ) (U : Ultrafilter ℕ), Free U ∧ κ = ε • L s U) := by
    intro j
    have key : ∀ κ : K, Tendsto (fun i => e (val s i))
        ((V.map (fun p => p.2 j) : Ultrafilter Idx) : Filter Idx) (𝓝 κ) →
        Tendsto (fun p : ℝ × (Fin l.length → Idx) => e (val s (p.2 j))) (V : Filter _) (𝓝 κ) := by
      intro κ hκ
      rw [Ultrafilter.coe_map, tendsto_map'_iff] at hκ
      exact hκ
    rcases lim_idx (s := s) (V.map (fun p => p.2 j)) with ⟨a, ha⟩ | ⟨ε, U, hU, ht⟩
    · refine ⟨e (val s a), key _ ?_, Or.inl ⟨a, ha, rfl⟩⟩
      rw [ha, Ultrafilter.coe_pure]
      exact (tendsto_pure_pure _ a).mono_right (pure_le_nhds _)
    · exact ⟨_, key _ ht, Or.inr ⟨ε, U, hU, rfl⟩⟩
  choose κ hκ hcase using hco
  set J1 : Finset (Fin l.length) :=
    Finset.univ.filter (fun j => ∃ a : Idx, V.map (fun p => p.2 j) = pure a ∧ κ j = e (val s a))
    with hJ1
  set J2 : Finset (Fin l.length) :=
    Finset.univ.filter (fun j => ¬ ∃ a : Idx, V.map (fun p => p.2 j) = pure a ∧ κ j = e (val s a))
    with hJ2
  have h1 : ∀ j, ∃ a : Idx, j ∈ J1 → V.map (fun p => p.2 j) = pure a ∧ κ j = e (val s a) := by
    intro j
    by_cases hj : j ∈ J1
    · obtain ⟨a, ha⟩ := (Finset.mem_filter.1 hj).2
      exact ⟨a, fun _ => ha⟩
    · exact ⟨none, fun h => absurd h hj⟩
  choose a ha using h1
  have h2 : ∀ j, ∃ (ε : ℝ) (U : Ultrafilter ℕ), j ∈ J2 → Free U ∧ κ j = ε • L s U := by
    intro j
    by_cases hj : j ∈ J2
    · rcases hcase j with h3 | ⟨ε, U, hU, hk⟩
      · exact absurd h3 (Finset.mem_filter.1 hj).2
      · exact ⟨ε, U, fun _ => ⟨hU, hk⟩⟩
    · exact ⟨0, Ultrafilter.of cofinite, fun h => absurd h hj⟩
  choose ε U hεU using h2
  -- the limit of `e (F p)`
  have hlim : e x = e t0 + ∑ j, l.get j • κ j := by
    have h3 : Tendsto (fun p => e (F p)) (V : Filter (ℝ × (Fin l.length → Idx)))
        (𝓝 (e t0 + ∑ j, l.get j • κ j)) := by
      have h4 : (fun p => e (F p)) = fun p : ℝ × (Fin l.length → Idx) =>
          e p.1 + ∑ j, l.get j • e (val s (p.2 j)) := by
        funext p
        have h5 := map_sum eHom (fun j => l.get j * val s (p.2 j)) Finset.univ
        simp only [eHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h5
        simp only [hF]
        rw [e_add, h5]
        simp only [smul_e]
      rw [h4]
      refine Tendsto.add ((continuous_e.tendsto t0).comp hlim0)
        (tendsto_finsetSum _ fun j _ => ?_)
      exact ((continuous_smul_const (l.get j)).tendsto (κ j)).comp (hκ j)
    exact tendsto_nhds_unique htend h3
  set c : ℝ := t0 + ∑ j ∈ J1, l.get j * val s (a j) with hc
  have hec : e c = e t0 + ∑ j ∈ J1, l.get j • κ j := by
    have h5 := map_sum eHom (fun j => l.get j * val s (a j)) J1
    simp only [eHom, AddMonoidHom.coe_mk, ZeroHom.coe_mk] at h5
    rw [hc, e_add, h5]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(ha j hj).2, smul_e]
  have hsplit : ∑ j, l.get j • κ j = ∑ j ∈ J1, l.get j • κ j + ∑ j ∈ J2, l.get j • κ j := by
    rw [hJ1, hJ2]
    exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hfree2 : ∑ j ∈ J2, (l.get j * ε j) • L s (U j) = e (x - c) := by
    have h5 : ∑ j ∈ J2, (l.get j * ε j) • L s (U j) = ∑ j ∈ J2, l.get j • κ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [(hεU j hj).2, mul_smul]
    rw [h5, e_sub, hlim, hec, hsplit]
    abel
  set T : Finset (Ultrafilter ℕ) := J2.image U with hT
  set γ : Ultrafilter ℕ → ℝ := fun u => ∑ j ∈ J2.filter (fun j => U j = u), l.get j * ε j with hγ
  have hgroup : ∑ u ∈ T, γ u • L s u = ∑ j ∈ J2, (l.get j * ε j) • L s (U j) := by
    rw [← Finset.sum_fiberwise_of_maps_to (g := U) (t := T)
      (fun j hj => Finset.mem_image_of_mem _ hj)]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hγ]
    have h0 : ∀ y : K, (0 : ℝ) • y = 0 := fun y => zero_smul ℝ y
    have hadd : ∀ (b c : ℝ) (y : K), (b + c) • y = b • y + c • y := fun b c y => add_smul b c y
    have hsm : ∀ (t : Finset (Fin l.length)) (f : Fin l.length → ℝ) (y : K),
        (∑ i ∈ t, f i) • y = ∑ i ∈ t, f i • y := by
      intro t f y
      induction t using Finset.induction with
      | empty => rw [Finset.sum_empty, Finset.sum_empty]; exact h0 y
      | insert b t hb ih => rw [Finset.sum_insert hb, Finset.sum_insert hb, hadd, ih]
    rw [hsm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [(Finset.mem_filter.1 hj).2]
  have hzero := independence_finset s hs.ne hs.absRatio T
    (fun u hu => by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
      exact (hεU j hj).1) γ (x - c) (hgroup.trans hfree2)
  have hsum0 : ∑ u ∈ T, γ u • L s u = 0 := by
    refine Finset.sum_eq_zero fun u hu => ?_
    rw [hzero u hu]
    have h0 : ∀ y : K, (0 : ℝ) • y = 0 := fun y => zero_smul ℝ y
    exact h0 _
  have hxc : x = c := by
    have h6 : e (x - c) = e 0 := by
      rw [← hfree2, ← hgroup, hsum0, e_zero]
    exact sub_eq_zero.1 (e_injective' h6)
  rw [hpiece]
  refine ⟨(t0, fun j => if j ∈ J1 then a j else none), ht0, ?_⟩
  rw [hxc, hc]
  simp only [hF]
  congr 1
  rw [← Finset.sum_subset (Finset.subset_univ J1)]
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [if_pos hj]
  · intro j _ hj
    rw [if_neg hj]
    simp [val]

/-! ### Normality -/

/-- The line with the Bohr topology, as a type of its own. -/
def BR : Type := ℝ

instance : TopologicalSpace BR := bohrTop

/-- If an ideal has an increasing cofinal sequence of Bohr closed members that covers the line,
then the topological modification is normal. -/
theorem normal_of_chain {I : Set (Set ℝ)} (P : ℕ → Set ℝ) (hP : ∀ m, @IsClosed ℝ bohrTop (P m))
    (hmono : Monotone P) (hmem : ∀ m, P m ∈ I) (hcof : ∀ J ∈ I, ∃ m, J ⊆ P m)
    (hcov : ∀ x, ∃ m, x ∈ P m) : @NormalSpace ℝ (tmod I) := by
  classical
  have hBreg : RegularSpace BR := by
    have hg : @IsTopologicalAddGroup ℝ bohrTop _ := bohr_isTopologicalAddGroup
    show @RegularSpace ℝ bohrTop
    exact @IsTopologicalAddGroup.regularSpace ℝ bohrTop _ hg
  have hBlin : LindelofSpace BR := by
    have hc : @Continuous ℝ ℝ usual bohrTop id :=
      continuous_id_iff_le.2 PVGFive.Serving.usual_le_bohr
    have h := @IsLindelof.image ℝ ℝ usual bohrTop univ id (@isLindelof_univ ℝ usual _) hc
    rw [image_id] at h
    show @LindelofSpace ℝ bohrTop
    exact @LindelofSpace.mk ℝ bohrTop h
  have hBn : NormalSpace BR := inferInstance
  -- a closed set of the modification has Bohr closed traces
  have htr : ∀ F : Set ℝ, @IsClosed ℝ (tmod I) F → ∀ m, @IsClosed ℝ bohrTop (P m ∩ F) := by
    intro F hF m
    have hU : @IsOpen ℝ (tmod I) Fᶜ := (@isOpen_compl_iff ℝ F (tmod I)).2 hF
    have hcl := (open_iff I Fᶜ).1 hU (P m) (hmem m)
    have hd : P m \ Fᶜ = P m ∩ F := by
      ext z
      simp
    rw [hd] at hcl
    let tB : TopologicalSpace ℝ := bohrTop
    refine isClosed_of_closure_subset fun z hz => ?_
    refine ⟨(hP m).closure_subset_iff.2 inter_subset_left hz, ?_⟩
    by_contra hzF
    have : z ∈ closure (P m ∩ F) ∩ Fᶜ := ⟨hz, hzF⟩
    rw [hcl] at this
    exact this
  refine @NormalSpace.mk ℝ (tmod I) fun F G hF hG hd => ?_
  have hFt : ∀ m, @IsClosed BR instTopologicalSpaceBR (P m ∩ F) := fun m => htr F hF m
  have hGt : ∀ m, @IsClosed BR instTopologicalSpaceBR (P m ∩ G) := fun m => htr G hG m
  let good : ℕ → C(BR, ℝ) → Prop := fun m g =>
    (∀ x ∈ P m ∩ F, g x = 0) ∧ ∀ x ∈ P m ∩ G, g x = 1
  have base : ∃ g, good 0 g := by
    have hd0 : Disjoint (P 0 ∩ F) (P 0 ∩ G) := hd.mono inter_subset_right inter_subset_right
    obtain ⟨g, h0, h1, -⟩ := @exists_continuous_zero_one_of_isClosed BR instTopologicalSpaceBR hBn
      (P 0 ∩ F) (P 0 ∩ G) (hFt 0) (hGt 0) hd0
    exact ⟨g, fun x hx => h0 hx, fun x hx => h1 hx⟩
  have step : ∀ m (g : C(BR, ℝ)), good m g →
      ∃ g' : C(BR, ℝ), good (m + 1) g' ∧ ∀ x ∈ P m, g' x = g x := by
    intro m g hg
    let A : Set BR := (P m : Set ℝ)
    let B : Set BR := (P (m + 1) ∩ F : Set ℝ)
    let C : Set BR := (P (m + 1) ∩ G : Set ℝ)
    let f : BR → ℝ := fun x => if x ∈ A then g x else if x ∈ B then 0 else 1
    have hAc : IsClosed A := hP m
    have hfA : ∀ x ∈ A, f x = g x := fun x hx => by simp only [f, if_pos hx]
    have hfB : ∀ x ∈ B, f x = 0 := by
      intro x hx
      by_cases hxA : x ∈ A
      · rw [hfA x hxA]
        exact hg.1 x ⟨hxA, hx.2⟩
      · simp only [f, if_neg hxA, if_pos hx]
    have hfC : ∀ x ∈ C, f x = 1 := by
      intro x hx
      by_cases hxA : x ∈ A
      · rw [hfA x hxA]
        exact hg.2 x ⟨hxA, hx.2⟩
      · have hxB : x ∉ B := fun h => Set.disjoint_left.1 hd h.2 hx.2
        simp only [f, if_neg hxA, if_neg hxB]
    have hcont : ContinuousOn f (A ∪ B ∪ C) := by
      refine ContinuousOn.union_of_isClosed (ContinuousOn.union_of_isClosed ?_ ?_ hAc (hFt _))
        ?_ (hAc.union (hFt _)) (hGt _)
      · exact g.continuous.continuousOn.congr fun x hx => hfA x hx
      · exact continuousOn_const.congr fun x hx => hfB x hx
      · exact continuousOn_const.congr fun x hx => hfC x hx
    have hQ : IsClosed (A ∪ B ∪ C) := (hAc.union (hFt _)).union (hGt _)
    obtain ⟨g', hg'⟩ := ContinuousMap.exists_restrict_eq hQ
      ⟨(A ∪ B ∪ C).domRestrict f, continuousOn_iff_continuous_domRestrict.1 hcont⟩
    have hval : ∀ x ∈ A ∪ B ∪ C, g' x = f x := by
      intro x hx
      exact DFunLike.congr_fun hg' ⟨x, hx⟩
    refine ⟨g', ⟨fun x hx => ?_, fun x hx => ?_⟩, fun x hx => ?_⟩
    · rw [hval x (Or.inl (Or.inr hx))]
      exact hfB x hx
    · rw [hval x (Or.inr hx)]
      exact hfC x hx
    · rw [hval x (Or.inl (Or.inl hx))]
      exact hfA x hx
  choose nxt hnxt hagree using step
  obtain ⟨g0, hg0⟩ := base
  let seq : (m : ℕ) → {g : C(BR, ℝ) // good m g} :=
    fun m => Nat.rec (motive := fun m => {g : C(BR, ℝ) // good m g}) ⟨g0, hg0⟩
      (fun m g => ⟨nxt m g.1 g.2, hnxt m g.1 g.2⟩) m
  have hsucc : ∀ m, ∀ x ∈ P m, (seq (m + 1)).1 x = (seq m).1 x :=
    fun m x hx => hagree m (seq m).1 (seq m).2 x hx
  have hconst : ∀ m n, m ≤ n → ∀ x ∈ P m, (seq n).1 x = (seq m).1 x := by
    intro m n hmn x hx
    induction n, hmn using Nat.le_induction with
    | base => rfl
    | succ n hmn ih => rw [hsucc n x (hmono hmn hx), ih]
  let f : ℝ → ℝ := fun x => (seq (Nat.find (hcov x))).1 x
  have hf : ∀ m, ∀ x ∈ P m, f x = (seq m).1 x := by
    intro m x hx
    exact (hconst _ m (Nat.find_min' (hcov x) hx) x (Nat.find_spec (hcov x))).symm
  have hfc : @Continuous ℝ ℝ (tmod I) usual f := by
    refine (@continuous_def ℝ ℝ (tmod I) usual _).2 fun O hO => ?_
    refine (open_iff I _).2 fun J hJ => ?_
    obtain ⟨m, hm⟩ := hcof J hJ
    set C : Set ℝ := P m ∩ (fun x => (seq m).1 x) ⁻¹' Oᶜ with hC
    have hCc : @IsClosed ℝ bohrTop C := by
      have h1 : IsClosed (((seq m).1 : BR → ℝ) ⁻¹' Oᶜ) :=
        (hO.isClosed_compl).preimage (seq m).1.continuous
      exact @IsClosed.inter ℝ (P m) _ bohrTop (hP m) h1
    have hsub : J \ f ⁻¹' O ⊆ C := by
      rintro x ⟨hxJ, hxO⟩
      refine ⟨hm hxJ, ?_⟩
      show (seq m).1 x ∉ O
      rw [← hf m x (hm hxJ)]
      exact hxO
    rw [Set.eq_empty_iff_forall_notMem]
    rintro z ⟨hz, hzO⟩
    have hzC : z ∈ C := (@IsClosed.closure_subset_iff ℝ bohrTop _ _ hCc).2 hsub hz
    refine hzC.2 ?_
    show (seq m).1 z ∈ O
    rw [← hf m z hzC.1]
    exact hzO
  have hf0 : ∀ x ∈ F, f x = 0 := fun x hx =>
    (seq (Nat.find (hcov x))).2.1 x ⟨Nat.find_spec (hcov x), hx⟩
  have hf1 : ∀ x ∈ G, f x = 1 := fun x hx =>
    (seq (Nat.find (hcov x))).2.2 x ⟨Nat.find_spec (hcov x), hx⟩
  refine ⟨f ⁻¹' Iio (1 / 2), f ⁻¹' Ioi (1 / 2),
    (@continuous_def ℝ ℝ (tmod I) usual _).1 hfc _ isOpen_Iio,
    (@continuous_def ℝ ℝ (tmod I) usual _).1 hfc _ isOpen_Ioi, ?_, ?_, ?_⟩
  · intro x hx
    show f x < 1 / 2
    rw [hf0 x hx]
    norm_num
  · intro x hx
    show 1 / 2 < f x
    rw [hf1 x hx]
    norm_num
  · refine Set.disjoint_left.2 fun x hx hx' => ?_
    have h1 : f x < 1 / 2 := hx
    have h2 : 1 / 2 < f x := hx'
    linarith

/-! ### Countably many coefficients -/

lemma isClosed_biUnion_chain (hs : Fast s) {A : Set ℝ} (hA : A.Countable) (hne : A.Nonempty) :
    ∃ P : ℕ → Set ℝ, (∀ m, @IsClosed ℝ bohrTop (P m)) ∧ Monotone P ∧ (∀ m, P m ∈ IsA s A) ∧
      (∀ J ∈ IsA s A, ∃ m, J ⊆ P m) ∧ ∀ x, ∃ m, x ∈ P m := by
  have : Countable A := hA.to_subtype
  have : Nonempty A := hne.to_subtype
  obtain ⟨code, hcode⟩ := exists_surjective_nat (ℕ × List A)
  let Q : ℕ → Set ℝ := fun i =>
    Icc (-((code i).1 : ℝ)) (code i).1 + sumS s ((code i).2.map Subtype.val)
  let P : ℕ → Set ℝ := fun m => ⋃ i ∈ Finset.range (m + 1), Q i
  have hQc : ∀ i, @IsClosed ℝ bohrTop (Q i) := fun i => isClosed_piece hs _ _
  have hQm : ∀ i, Q i ∈ IsA s A := by
    intro i
    refine ⟨(code i).1, (code i).2.map Subtype.val, fun a ha => ?_, subset_rfl⟩
    obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
    exact b.2
  have hunion : ∀ J1 ∈ IsA s A, ∀ J2 ∈ IsA s A, J1 ∪ J2 ∈ IsA s A := by
    rintro J1 ⟨h1, l1, hl1, hA1⟩ J2 ⟨h2, l2, hl2, hA2⟩
    refine ⟨max h1 h2, l1 ++ l2, fun a ha => ?_, union_subset (hA1.trans ?_) (hA2.trans ?_)⟩
    · rcases List.mem_append.1 ha with h | h
      · exact hl1 a h
      · exact hl2 a h
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      refine ⟨x, ⟨le_trans (neg_le_neg (le_max_left _ _)) hx.1, hx.2.trans (le_max_left _ _)⟩, y,
        ?_, rfl⟩
      rw [sumS_append]
      exact ⟨y, hy, 0, zero_mem_sumS l2, add_zero y⟩
    · rintro _ ⟨x, hx, y, hy, rfl⟩
      refine ⟨x, ⟨le_trans (neg_le_neg (le_max_right _ _)) hx.1, hx.2.trans (le_max_right _ _)⟩, y,
        ?_, rfl⟩
      rw [sumS_append]
      exact ⟨0, zero_mem_sumS l1, y, hy, zero_add y⟩
  have hsub : ∀ i m, i ≤ m → Q i ⊆ P m := fun i m h =>
    subset_biUnion_of_mem (u := Q) (Finset.mem_range.2 (Nat.lt_succ_of_le h))
  refine ⟨P, fun m => ?_, fun m n hmn => ?_, fun m => ?_, fun J hJ => ?_, fun x => ?_⟩
  · let tB : TopologicalSpace ℝ := bohrTop
    exact isClosed_biUnion_finset fun i _ => hQc i
  · exact iUnion₂_subset fun i hi => hsub i n (by
      have := Finset.mem_range.1 hi
      omega)
  · induction m with
    | zero => simpa [P] using hQm 0
    | succ m ih =>
      have h1 : P (m + 1) = Q (m + 1) ∪ P m := by
        show (⋃ i ∈ Finset.range (m + 1 + 1), Q i) = Q (m + 1) ∪ P m
        rw [Finset.range_add_one, Finset.set_biUnion_insert]
      rw [h1]
      exact hunion _ (hQm _) _ ih
  · obtain ⟨h, l, hl, hJsub⟩ := hJ
    have hlist : ∃ l' : List A, l'.map Subtype.val = l :=
      ⟨l.pmap Subtype.mk hl, by simp [List.map_pmap]⟩
    obtain ⟨l', hl'⟩ := hlist
    obtain ⟨i, hi⟩ := hcode (⌈h⌉₊, l')
    refine ⟨i, hJsub.trans (subset_trans ?_ (hsub i i le_rfl))⟩
    have hQi : Q i = Icc (-(⌈h⌉₊ : ℝ)) ⌈h⌉₊ + sumS s l := by
      simp only [Q, hi, hl']
    rw [hQi]
    have hc := Nat.le_ceil h
    exact add_subset_add (Icc_subset_Icc (neg_le_neg hc) hc) subset_rfl
  · obtain ⟨a, ha⟩ := hne
    obtain ⟨i, hi⟩ := hcode (⌈|x|⌉₊, [])
    refine ⟨i, hsub i i le_rfl ?_⟩
    have hQi : Q i = Icc (-(⌈|x|⌉₊ : ℝ)) ⌈|x|⌉₊ + sumS s [] := by
      simp only [Q, hi, List.map_nil]
    rw [hQi]
    refine ⟨x, ?_, 0, rfl, add_zero x⟩
    exact abs_le.1 (Nat.le_ceil _)

lemma Icc_mem_IsA (A : Set ℝ) (x : ℝ) : Icc (x - 1) (x + 1) ∈ IsA s A := by
  refine ⟨|x| + 1, [], by simp, fun y hy => ?_⟩
  refine ⟨y, ?_, 0, rfl, add_zero y⟩
  have h1 := neg_abs_le x
  have h2 := le_abs_self x
  exact ⟨by linarith [hy.1], by linarith [hy.2]⟩

/-- **For countably many coefficients the modification is a perfectly normal Hausdorff and
hereditarily Lindelöf space.** -/
theorem perfectlyNormal_IsA (hs : Fast s) {A : Set ℝ} (hA : A.Countable) (hne : A.Nonempty) :
    @PerfectlyNormalSpace ℝ (tmod (IsA s A)) ∧ @T2Space ℝ (tmod (IsA s A)) ∧
      @HereditarilyLindelofSpace ℝ (tmod (IsA s A)) := by
  obtain ⟨P, hP, hmono, hmem, hcof, hcov⟩ := isClosed_biUnion_chain hs hA hne
  have hn : @NormalSpace ℝ (tmod (IsA s A)) := normal_of_chain P hP hmono hmem hcof hcov
  have hT2 : @T2Space ℝ (tmod (IsA s A)) := by
    have hc : @Continuous ℝ ℝ (tmod (IsA s A)) bohrTop id :=
      continuous_id_iff_le.2 (tmod_le_bohr _)
    exact @T2Space.of_injective_continuous ℝ ℝ (tmod (IsA s A)) bohrTop bohr_t2 id
      Function.injective_id hc
  have hHL : @HereditarilyLindelofSpace ℝ (tmod (IsA s A)) := by
    have hc : @Continuous ℝ ℝ usual (tmod (IsA s A)) id :=
      continuous_id_iff_le.2 (usual_le_tmod (Icc_mem_IsA A))
    refine @HereditarilyLindelofSpace.mk ℝ (tmod (IsA s A)) fun t _ => ?_
    have h := @IsLindelof.image ℝ ℝ usual (tmod (IsA s A)) t id
      (@HereditarilyLindelofSpace.isLindelof ℝ usual _ t) hc
    rwa [image_id] at h
  refine ⟨?_, hT2, hHL⟩
  let tm : TopologicalSpace ℝ := tmod (IsA s A)
  have := hn
  have := hT2
  have := hHL
  refine ⟨fun F hF => ?_⟩
  -- every open set is a countable union of closed sets
  have hU : IsOpen Fᶜ := hF.isOpen_compl
  have hV : ∀ x ∈ Fᶜ, ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ closure V ⊆ Fᶜ := by
    intro x hx
    obtain ⟨C, hC, hCc, hCsub⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hx)
    obtain ⟨V, hVC, hVo, hxV⟩ := mem_nhds_iff.1 hC
    exact ⟨V, hVo, hxV, (closure_minimal hVC hCc).trans hCsub⟩
  choose V hVo hxV hcl using hV
  have hL : IsLindelof Fᶜ := HereditarilyLindelofSpace.isLindelof _
  have hcover : Fᶜ ⊆ ⋃ x : (Fᶜ : Set ℝ), V x.1 x.2 :=
    fun x hx => mem_iUnion.2 ⟨⟨x, hx⟩, hxV x hx⟩
  obtain ⟨r, hr, hrsub⟩ := hL.elim_countable_subcover (fun x : (Fᶜ : Set ℝ) => V x.1 x.2)
    (fun x => hVo x.1 x.2) hcover
  have hFeq : F = ⋂ x ∈ r, (closure (V x.1 x.2))ᶜ := by
    ext y
    constructor
    · intro hy
      refine mem_iInter₂.2 fun x _ h => ?_
      exact hcl x.1 x.2 h hy
    · intro hy
      by_contra hyF
      obtain ⟨x, hxr, hyV⟩ := mem_iUnion₂.1 (hrsub hyF)
      exact mem_iInter₂.1 hy x hxr (subset_closure hyV)
  rw [hFeq]
  exact IsGδ.biInter hr fun x _ => isClosed_closure.isOpen_compl.isGδ

lemma IsZ_eq_IsA : IsZ s = IsA s (range (fun k : ℤ => (k : ℝ))) := by
  ext J
  constructor
  · rintro ⟨h, l, hl, hJ⟩
    refine ⟨h, l, fun a ha => ?_, hJ⟩
    obtain ⟨k, hk⟩ := hl a ha
    exact ⟨k, hk.symm⟩
  · rintro ⟨h, l, hl, hJ⟩
    refine ⟨h, l, fun a ha => ?_, hJ⟩
    obtain ⟨k, hk⟩ := hl a ha
    exact ⟨k, hk.symm⟩

theorem perfectlyNormal_IsZ (hs : Fast s) :
    @PerfectlyNormalSpace ℝ (tmod (IsZ s)) ∧ @T2Space ℝ (tmod (IsZ s)) ∧
      @HereditarilyLindelofSpace ℝ (tmod (IsZ s)) := by
  rw [IsZ_eq_IsA]
  exact perfectlyNormal_IsA hs (countable_range _) (range_nonempty _)

end Sparse
end PVGFive

