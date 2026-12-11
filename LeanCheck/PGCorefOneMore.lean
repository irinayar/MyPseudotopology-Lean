import Mathlib
import LeanCheck.PGCorefOne
import LeanCheck.PGFourMinimax

/-!
# Additions to the Lean formalization of CoreflectionPGone (after the audit of 2026-12-10)

* `metrizable_of_countable_base` : a Hausdorff group topology in which `0` has a countable neighbourhood base is
  metrizable (Birkhoff--Kakutani, through the uniformity of the group in Mathlib).
* `every_infinite_group_metrizable` : Theorem 3.3 of the article with *metrizability* stated explicitly: on every
  infinite abelian group there are a metrizable group topology and an admissible ideal whose PG has no coreflection.
* `nonminimax_unique_limits` : Corollary 6.2 with unique limits stated explicitly (not only the pure-null form).

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article requires
mathematical review.
-/

open Filter Set Topology

namespace PG
namespace CorefOneMore

/-- A Hausdorff abelian group topology with a countable neighbourhood base at `0` is metrizable. The topology `β`
is named explicitly (no instance on `G` is used). -/
theorem metrizable_of_countable_base {G : Type*} [AddCommGroup G] (β : TopologicalSpace G)
    (hβ : @IsTopologicalAddGroup G β _) (ht2 : @T2Space G β)
    (hc : (@nhds G β 0).IsCountablyGenerated) : @TopologicalSpace.MetrizableSpace G β := by
  let _ : TopologicalSpace G := β
  have : IsTopologicalAddGroup G := hβ
  have : T2Space G := ht2
  have : (𝓝 (0 : G)).IsCountablyGenerated := hc
  let _ : UniformSpace G := IsTopologicalAddGroup.rightUniformSpace G
  have : IsUniformAddGroup G := isUniformAddGroup_of_addCommGroup
  have : (uniformity G).IsCountablyGenerated := IsUniformAddGroup.uniformity_countably_generated
  exact UniformSpace.metrizableSpace

/-- **Theorem 3.3 of the article**, with metrizability stated: on every infinite abelian group there are a metrizable
Hausdorff group topology `β` and an admissible ideal `J` such that the PG of `β` and `J` has no coreflection into
the topological groups. -/
theorem every_infinite_group_metrizable (G : Type) [AddCommGroup G] [Infinite G] :
    ∃ (β : TopologicalSpace G) (J : Set (Set G)), @IsTopologicalAddGroup G β _ ∧ @T2Space G β ∧
      @TopologicalSpace.MetrizableSpace G β ∧ AdmIdeal J ∧
      NullFamily (idealNull β J) ∧ ¬ PG.CorefFour.HasCoref (idealNull β J) := by
  obtain ⟨y, hy⟩ := PG.NoCoreAll.exists_sparse G
  have hβ := PG.NoCoreAll.top_group (y := y) Set.univ
  have ht2 := PG.NoCoreAll.top_t2 hy
  have hJ := PG.NoCoreAll.admissible hy
  have hno := PG.NoCoreAll.no_coarsest hy
  have hc : NullFamily (idealNull (PG.NoCoreAll.top y Set.univ) (PG.NoCoreAll.I y)) := by
    let _ : TopologicalSpace G := PG.NoCoreAll.top y Set.univ
    have : IsTopologicalAddGroup G := hβ
    have : T2Space G := ht2
    exact nullFamily_idealNull hJ
  have hmet : @TopologicalSpace.MetrizableSpace G (PG.NoCoreAll.top y Set.univ) :=
    metrizable_of_countable_base _ hβ ht2 (PG.NoCoreAll.top_nhds (y := y) Set.univ 0).isCountablyGenerated
  refine ⟨PG.NoCoreAll.top y Set.univ, PG.NoCoreAll.I y, hβ, ht2, hmet, hJ, hc, fun h => hno ?_⟩
  obtain ⟨t₀, h0, hmin⟩ := (PG.CorefFour.hasCoref_iff hc).1 h
  refine ⟨t₀, h0.1, (PG.CorefFour.kmem_pair _ hβ ht2 hJ hc h0.1).1 h0, fun τ hτ hconv => ?_⟩
  exact hmin τ ((PG.CorefFour.kmem_pair _ hβ ht2 hJ hc hτ).2 hconv)

/-- **Corollary 6.2 of the article** with unique limits stated explicitly: on an abelian group that is not minimax
some free ultrafilter `u` has a PG with unique limits and no coreflection into the topological groups. -/
theorem nonminimax_unique_limits {G : Type} [AddCommGroup G] (h : ¬ PG.MinimaxFour.Minimax G) :
    ∃ u : Ultrafilter G, (∀ a, u ≠ pure a) ∧
      (∀ (F : Filter G) (x y : G), PG.conv (genFam (PG.Sel.ultraGen {u})) F x →
        PG.conv (genFam (PG.Sel.ultraGen {u})) F y → x = y) ∧
      ¬ PG.CorefFour.HasCoref (genFam (PG.Sel.ultraGen {u})) := by
  obtain ⟨u, hfree, hp, hno⟩ := PG.MinimaxFour.nonminimax_no_coreflection h
  exact ⟨u, hfree, PG.CorefOne.unique_limits_of_pure_null (genFam_nullFamily _) hp, hno⟩

end CorefOneMore
end PG
