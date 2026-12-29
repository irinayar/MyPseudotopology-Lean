import Mathlib
import LeanCheck.PGNineTFUnionIndex
import LeanCheck.PGNineTFDilation

/-!
# PGnine, Remark after `prop:tfunionindex`: translation-finiteness is not closed under sums

`sum_not_tf`: the set `A` of first points of the pieces of `Φ(W_0)` (powers of `4`) and `-A`
have all iterates translation-finite, but `A - A = A + (-A)` is not translation-finite.
-/

namespace PG
namespace NineTFSum
open PG.EightIterFail PG.NineTFValues PG.NineTFUnionIndex PG.NineTFDilation

theorem sum_not_tf :
    ∃ A : Set ℤ, (∀ j, TF (gaps^[j] A)) ∧ (∀ j, TF (gaps^[j] ((fun x => -1 * x) '' A))) ∧
      ¬ TF {z | ∃ a ∈ A, ∃ b ∈ A, z = a - b} := by
  have hW0 : 0 ∉ W0 := by simp [W0]
  set A : Set ℤ := {z | z ∈ PhiZ W0 ∧ z.toNat ∈ P4} with hA
  have hAall : ∀ j, TF (gaps^[j] A) := tf_all_iter W0 hW0 A (fun z hz => hz.1)
      (fun z hz z' hz' => ⟨fun _ => hz'.2, fun _ => hz.2⟩)
  have hinj : Function.Injective (fun k : ℕ => ((4 ^ (Nat.pair 1 k) : ℕ) : ℤ)) := by
    intro k k' h
    simp only [Nat.cast_inj] at h
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 4) h
    have h2 := congrArg Nat.unpair this
    simp only [Nat.unpair_pair] at h2
    exact (Prod.mk.inj h2).2
  have hAinf : A.Infinite := by
    refine (Set.infinite_range_of_injective hinj).mono ?_
    rintro _ ⟨k, rfl⟩
    refine ⟨⟨_, ⟨1, by simp [W0], k, Or.inl rfl⟩, rfl⟩, ?_⟩
    simp only [Int.toNat_natCast]
    exact ⟨Nat.pair 1 k, rfl⟩
  refine ⟨A, hAall, fun j => (tf_iter_dil_iff (by norm_num : (-1 : ℤ) ≠ 0) A j).2 (hAall j), ?_⟩
  intro h
  obtain ⟨F, hF, hfin⟩ := h A hAinf
  have hsub : (fun a : ℤ => -a) '' A ⊆ {t : ℤ | ∀ x ∈ F, x + t ∈ {z | ∃ a ∈ A, ∃ b ∈ A, z = a - b}} := by
    rintro _ ⟨a, ha, rfl⟩ x hx
    exact ⟨x, hF hx, a, ha, by ring⟩
  exact ((hAinf.image neg_injective.injOn).mono hsub) hfin

end NineTFSum
end PG
