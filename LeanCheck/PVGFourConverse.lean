import LeanCheck.PVGFourSplitting

/-!
# PVGfour: the converse of the splitting theorem, at the level of sets

`I` and `J` are families of subsets of `ℝ` closed under finite unions, `I` also under
translations. If every ultrafilter that tends to `0` in the Bohr compactification contains a
set `A + B` with `A ∈ I`, `B ∈ J`, then some such set is all of `ℝ`.

* `bohr_cover`: finitely many translates of a Bohr neighbourhood of `0` cover `ℝ`.
* `sum_of_splits`: the statement above.

The statements on ideals and pseudotopologies are not formalized.
-/

namespace PVGFour

open Filter Topology

/-- Finitely many translates of a Bohr neighbourhood of `0` cover the line. -/
lemma bohr_cover {W : Set K} (hW : W ∈ 𝓝 (0 : K)) :
    ∃ s : Finset ℝ, ∀ t : ℝ, ∃ x ∈ s, e (t - x) ∈ W := by
  obtain ⟨V, hVW, hVo, hV0⟩ := mem_nhds_iff.1 hW
  have hS : IsCompact (closure (Set.range e)) := isClosed_closure.isCompact
  have hopen : ∀ x : ℝ, IsOpen {z : K | z - e x ∈ V} := fun x =>
    hVo.preimage (continuous_id.sub continuous_const)
  have hcover : closure (Set.range e) ⊆ ⋃ x : ℝ, {z : K | z - e x ∈ V} := by
    intro z hz
    have h1 : {y : K | z - y ∈ V} ∈ 𝓝 z := by
      refine (hVo.preimage (continuous_const.sub continuous_id)).mem_nhds ?_
      simpa using hV0
    obtain ⟨y, hy, x, hx⟩ := mem_closure_iff_nhds.1 hz _ h1
    refine Set.mem_iUnion.2 ⟨x, ?_⟩
    show z - e x ∈ V
    rw [hx]
    exact hy
  obtain ⟨s, hs⟩ := hS.elim_finite_subcover _ hopen hcover
  refine ⟨s, fun t => ?_⟩
  have h2 := hs (subset_closure ⟨t, rfl⟩)
  obtain ⟨x, hx, h3⟩ := Set.mem_iUnion₂.1 h2
  refine ⟨x, hx, hVW ?_⟩
  rw [e_sub]
  exact h3

/-- If every ultrafilter that tends to `0` contains a set `A + B`, then some `A + B` is `ℝ`. -/
theorem sum_of_splits (I J : Set (Set ℝ)) (hI0 : (∅ : Set ℝ) ∈ I) (hJ0 : (∅ : Set ℝ) ∈ J)
    (hIu : ∀ A ∈ I, ∀ A' ∈ I, A ∪ A' ∈ I) (hJu : ∀ B ∈ J, ∀ B' ∈ J, B ∪ B' ∈ J)
    (hIt : ∀ A ∈ I, ∀ x : ℝ, (fun a => x + a) '' A ∈ I)
    (h : ∀ U : Ultrafilter ℝ, Tendsto e U (𝓝 0) →
      ∃ A ∈ I, ∃ B ∈ J, {x | ∃ a ∈ A, ∃ b ∈ B, x = a + b} ∈ U) :
    ∃ A ∈ I, ∃ B ∈ J, ∀ x : ℝ, ∃ a ∈ A, ∃ b ∈ B, x = a + b := by
  classical
  by_contra hcon
  set sumSet : Set ℝ → Set ℝ → Set ℝ := fun A B => {x | ∃ a ∈ A, ∃ b ∈ B, x = a + b} with hsumSet
  -- no Bohr neighbourhood lies in a set `A + B`
  have hnot : ∀ W ∈ 𝓝 (0 : K), ∀ A ∈ I, ∀ B ∈ J, ¬ e ⁻¹' W ⊆ sumSet A B := by
    intro W hW A hA B hB hsub
    obtain ⟨s, hs⟩ := bohr_cover hW
    have hU : ∀ s : Finset ℝ, (⋃ x ∈ s, (fun a => x + a) '' A) ∈ I := by
      intro s
      induction s using Finset.induction_on with
      | empty => simpa using hI0
      | insert x s _ ih =>
        rw [Finset.set_biUnion_insert]
        exact hIu _ (hIt A hA x) _ ih
    refine hcon ⟨_, hU s, B, hB, fun t => ?_⟩
    obtain ⟨x, hx, hxW⟩ := hs t
    obtain ⟨a, ha, b, hb, hab⟩ := hsub (show t - x ∈ e ⁻¹' W from hxW)
    refine ⟨x + a, Set.mem_biUnion hx ⟨a, ha, rfl⟩, b, hb, ?_⟩
    linarith
  -- an ultrafilter that tends to `0` and avoids all sets `A + B`
  set ι : Type := {A : Set ℝ // A ∈ I} × {B : Set ℝ // B ∈ J} with hι
  have hne : Nonempty ι := ⟨(⟨∅, hI0⟩, ⟨∅, hJ0⟩)⟩
  set G : ι → Filter ℝ := fun p => comap e (𝓝 0) ⊓ 𝓟 (sumSet p.1.1 p.2.1)ᶜ with hG
  have hGne : ∀ p, (G p).NeBot := by
    intro p
    refine inf_principal_neBot_iff.2 fun U hU => ?_
    obtain ⟨W, hW, hWU⟩ := mem_comap.1 hU
    obtain ⟨x, hx, hxn⟩ := Set.not_subset.1 (hnot W hW _ p.1.2 _ p.2.2)
    exact ⟨x, hWU hx, hxn⟩
  have hdir : Directed (· ≥ ·) G := by
    intro p q
    refine ⟨(⟨p.1.1 ∪ q.1.1, hIu _ p.1.2 _ q.1.2⟩, ⟨p.2.1 ∪ q.2.1, hJu _ p.2.2 _ q.2.2⟩), ?_, ?_⟩
    · refine inf_le_inf_left _ (principal_mono.2 (Set.compl_subset_compl.2 ?_))
      rintro x ⟨a, ha, b, hb, hx⟩
      exact ⟨a, Or.inl ha, b, Or.inl hb, hx⟩
    · refine inf_le_inf_left _ (principal_mono.2 (Set.compl_subset_compl.2 ?_))
      rintro x ⟨a, ha, b, hb, hx⟩
      exact ⟨a, Or.inr ha, b, Or.inr hb, hx⟩
  have hinf : (⨅ p, G p).NeBot := iInf_neBot_of_directed' hdir hGne
  set U : Ultrafilter ℝ := Ultrafilter.of (⨅ p, G p) with hUdef
  have hle : ∀ p, (U : Filter ℝ) ≤ G p := fun p =>
    le_trans (Ultrafilter.of_le _) (iInf_le _ _)
  have hUe : Tendsto e U (𝓝 0) :=
    tendsto_iff_comap.2 (le_trans (hle (Classical.arbitrary ι)) inf_le_left)
  obtain ⟨A, hA, B, hB, hmem⟩ := h U hUe
  have hcompl : (sumSet A B)ᶜ ∈ (U : Filter ℝ) :=
    le_principal_iff.1 (le_trans (hle (⟨A, hA⟩, ⟨B, hB⟩)) inf_le_right)
  obtain ⟨x, hx1, hx2⟩ := Filter.nonempty_of_mem (inter_mem hmem hcompl)
  exact hx2 hx1

end PVGFour

#print axioms PVGFour.sum_of_splits
