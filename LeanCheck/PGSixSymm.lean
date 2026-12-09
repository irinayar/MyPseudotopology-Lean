import Mathlib
import LeanCheck.PGSixCross

/-!
# PGsix: symmetry of `E` (Lean check of the first part of `cor:boundedgaps`)

If `V_E` is the vicinity filter of a pseudotopological group convergence, then `E \ (-E)` is finite:
negation preserves convergence to `0`, so every ultrafilter converging to `0` contains `{0} ∪ (-E)`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

set_option autoImplicit false

open Set Filter

namespace PG
namespace SymmSix

variable {G : Type*} [AddCommGroup G]

/-- If `V_E` is the vicinity filter, then `E` and `-E` differ only by a finite set. -/
theorem diff_neg_finite {Conv : Filter G → G → Prop} (hC : IsPGConv Conv) {E : Set G}
    (hE : (0 : G) ∉ E) (hV : CrossSix.IsVicinityOf Conv E) : (E \ -E).Finite := by
  have hA : ∀ U : Ultrafilter G, Conv (U : Filter G) 0 → insert 0 (-E) ∈ U := by
    intro U hU
    have hneg : Conv (Filter.map (fun z : G => -z) (U : Filter G)) 0 := by
      simpa using hC.neg _ 0 hU
    have hmem : (fun z : G => -z) ⁻¹' insert 0 E ∈ U :=
      Ultrafilter.mem_map.mp (CrossSix.mem_of_vic hV (mem_insert 0 E) (CrossSix.finite_diff_insert E)
        (Ultrafilter.map (fun z : G => -z) U) (by rw [Ultrafilter.coe_map]; exact hneg))
    refine Filter.mem_of_superset (Ultrafilter.mem_coe.mpr hmem) ?_
    intro x hx
    rcases hx with hx | hx
    · left; simpa using hx
    · right; simpa using hx
  obtain ⟨-, hfin⟩ := (hV (insert 0 (-E))).2 hA
  refine hfin.subset ?_
  intro x hx
  refine ⟨hx.1, ?_⟩
  rintro (h | h)
  · exact hE (h ▸ hx.1)
  · exact hx.2 h

end SymmSix
end PG
