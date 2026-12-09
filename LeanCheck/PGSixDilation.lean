import Mathlib
import LeanCheck.PGSixCross

/-!
# PGsix: dilation invariance (Lean check of `prop:dilation`)

If `V_E` is the vicinity filter of a pseudotopological group convergence on an abelian group `G`,
then for every integer `d` the set `{x ∈ E | d • x ∉ E ∪ {0}}` is finite.

The proof: the image of a filter converging to `0` under `x ↦ n • x` converges to `0` (induction on
`n`: the image under `(n+1) • ·` is finer than the sum filter of the images under `n • ·` and the
identity); the image under `x ↦ -(n • x)` converges to `0` by the negation property; then `E ∪ {0}`,
a member of `V_E`, lies in every such image of an ultrafilter converging to `0`, so its preimage under
`d • ·` lies in every ultrafilter converging to `0` and therefore in `V_E`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

set_option autoImplicit false

open Set Filter

namespace PG
namespace DilationSix

variable {G : Type*} [AddCommGroup G] {Conv : Filter G → G → Prop}

/-- Natural multiples preserve convergence to `0`. -/
theorem nsmul_conv (hC : IsPGConv Conv) (n : ℕ) :
    ∀ F : Filter G, Conv F 0 → Conv (Filter.map (fun x => n • x) F) 0 := by
  induction n with
  | zero =>
    intro F hF
    have : F.NeBot := hC.ne F 0 hF
    have : Filter.map (fun x : G => (0 : ℕ) • x) F = pure 0 := by
      simp only [zero_smul]
      exact Filter.map_const
    rw [this]
    exact hC.p1 0
  | succ n ih =>
    intro F hF
    have : F.NeBot := hC.ne F 0 hF
    have h0 := hC.add _ _ 0 0 (ih F hF) hF
    rw [add_zero] at h0
    refine hC.p2 _ _ 0 h0 ?_ inferInstance
    intro s hs
    obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_map₂_iff.1 hs
    rw [Filter.mem_map] at hA ⊢
    refine Filter.mem_of_superset (Filter.inter_mem hA hB) ?_
    intro x hx
    have := hAB (Set.mem_image2_of_mem hx.1 hx.2)
    simpa [succ_nsmul] using this

/-- Integer multiples preserve convergence to `0`. -/
theorem zsmul_conv (hC : IsPGConv Conv) (d : ℤ) :
    ∀ F : Filter G, Conv F 0 → Conv (Filter.map (fun x => d • x) F) 0 := by
  intro F hF
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg d
  · simpa using nsmul_conv hC n F hF
  · have h := hC.neg _ 0 (nsmul_conv hC n F hF)
    rw [neg_zero] at h
    have e : (fun x : G => (-(n : ℤ)) • x) = (fun z : G => -z) ∘ (fun x : G => n • x) := by
      funext x; simp
    rw [e, ← Filter.map_map]
    exact h

/-- **Proposition `prop:dilation`.** -/
theorem dilation_finite (hC : IsPGConv Conv) {E : Set G} (hV : CrossSix.IsVicinityOf Conv E)
    (d : ℤ) : {x | x ∈ E ∧ d • x ∉ insert (0 : G) E}.Finite := by
  have key : ∀ U : Ultrafilter G, Conv (U : Filter G) 0 →
      (fun x => d • x) ⁻¹' insert (0 : G) E ∈ U := by
    intro U hU
    have hdU : Conv ((Ultrafilter.map (fun x => d • x) U : Ultrafilter G) : Filter G) 0 := by
      rw [Ultrafilter.coe_map]; exact zsmul_conv hC d U hU
    have hmem := CrossSix.mem_of_vic hV (mem_insert 0 E) (CrossSix.finite_diff_insert E) _ hdU
    exact Ultrafilter.mem_map.mp hmem
  obtain ⟨-, hfin⟩ := (hV ((fun x => d • x) ⁻¹' insert (0 : G) E)).2 key
  exact hfin.subset fun x hx => ⟨hx.1, hx.2⟩

end DilationSix
end PG
