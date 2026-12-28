import LeanCheck.PGEightBinaryNec

/-!
# PGeight, Theorem `thm:binarysupport`: `E_S` is infinite

For `S ⊆ {1,2,3,…}` nonempty, `E_S = {x : |supp x| ∈ S}` is infinite: for `s ∈ S`, `s ≥ 1`, the
vectors with support `{n, n+1, …, n+s-1}` are pairwise distinct (the least element of the
support is `n`). This is the last claim of the theorem not formalized in `PGEightBinary`,
`PGEightBinarySuff` and `PGEightBinaryNec`.
-/

namespace PG
namespace EightBinaryInfinite

open PG.EightHoles PG.EightGraph PG.EightBinary

theorem binary_infinite (S : Set ℕ) (hS0 : 0 ∉ S) (hne : S.Nonempty) :
    {x : V | x.support.card ∈ S}.Infinite := by
  obtain ⟨s, hs⟩ := hne
  have hs1 : 1 ≤ s := Nat.one_le_iff_ne_zero.2 fun h => hS0 (h ▸ hs)
  let f : ℕ → V := fun n => vec (Finset.Ico n (n + s))
  have hinj : Function.Injective f := by
    intro n m h
    have h' := congrArg Finsupp.support h
    simp only [f, support_vec] at h'
    have hn : n ∈ Finset.Ico m (m + s) := h' ▸ Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
    have hm : m ∈ Finset.Ico n (n + s) := h'.symm ▸ Finset.mem_Ico.2 ⟨le_rfl, by omega⟩
    rw [Finset.mem_Ico] at hn hm
    omega
  refine Set.infinite_of_injective_forall_mem hinj fun n => ?_
  show (vec (Finset.Ico n (n + s))).support.card ∈ S
  rw [support_vec, Nat.card_Ico, Nat.add_sub_cancel_left]
  exact hs

end EightBinaryInfinite
end PG
