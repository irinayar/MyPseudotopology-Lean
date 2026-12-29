import Mathlib
import LeanCheck.PGNineTFValues

/-!
# PGnine, Proposition `prop:tfdensity` (3): a sparse set of index `0`

`Bsp = {2^k + 4^n : k ≤ n}` (a set of upper Banach density `0`, the counting is not formalized) is not
translation-finite: every finite set of powers of `2` has the translates by `4^n`, `n` large.
-/

namespace PG
namespace NineTFSparse
open PG.NineTFValues

def Bsp : Set ℤ := {z | ∃ n k : ℕ, k ≤ n ∧ z = ((2 ^ k : ℕ) : ℤ) + ((4 ^ n : ℕ) : ℤ)}

theorem not_tf_sparse : ¬ TF Bsp := by
  intro h
  have hinj : Function.Injective (fun k : ℕ => ((2 ^ k : ℕ) : ℤ)) := fun a b hab =>
    Nat.pow_right_injective (le_refl 2) (Nat.cast_injective hab)
  obtain ⟨G, hG, hfin⟩ := h _ (Set.infinite_range_of_injective hinj)
  set M : ℤ := ∑ x ∈ G, |x| with hM
  have hGb : ∀ x ∈ G, ∃ k : ℕ, k ≤ M.toNat ∧ x = ((2 ^ k : ℕ) : ℤ) := by
    intro x hx
    obtain ⟨k, hk⟩ := hG hx
    refine ⟨k, ?_, hk.symm⟩
    have h1 : x ≤ M := (le_abs_self x).trans
      (Finset.single_le_sum (f := fun x => |x|) (fun _ _ => abs_nonneg _) hx)
    have h2 : k < 2 ^ k := Nat.lt_two_pow_self
    have h3 : ((2 ^ k : ℕ) : ℤ) ≤ M := le_of_eq_of_le hk h1
    have h4 : (k : ℤ) < ((2 ^ k : ℕ) : ℤ) := by exact_mod_cast h2
    omega
  have hinj4 : Function.Injective (fun n : ℕ => ((4 ^ (n + M.toNat) : ℕ) : ℤ)) := fun a b hab => by
    have := Nat.pow_right_injective (by norm_num : 2 ≤ 4) (Nat.cast_injective hab)
    simpa using this
  apply Set.infinite_range_of_injective hinj4
  refine hfin.subset ?_
  rintro _ ⟨n, rfl⟩ x hx
  obtain ⟨k, hk, rfl⟩ := hGb x hx
  exact ⟨n + M.toNat, k, by omega, rfl⟩

end NineTFSparse
end PG
