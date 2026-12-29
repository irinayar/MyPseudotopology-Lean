import Mathlib
import LeanCheck.PGNineTFIdeal
import LeanCheck.PGNineTFInvariance

/-!
# PGnine, Proposition `prop:tfdensity` (1): piecewise syndetic sets have index `0`

`not_tf_thick`: a set containing arbitrarily long intervals of integers is not translation-finite.
`not_tf_piecewise_syndetic`: if finitely many translates of `B` together contain arbitrarily long
intervals (`B` is piecewise syndetic), then `B` is not translation-finite, i.e. `τ(B) = 0`.
-/

namespace PG
namespace NineTFPiecewise
open PG.NineTFValues PG.NineTFIdeal PG.NineTFInvariance

theorem tf_finset_union (F : Finset ℤ) (S : ℤ → Set ℤ) (h : ∀ f ∈ F, TF (S f)) :
    TF (⋃ f ∈ F, S f) := by
  induction F using Finset.induction_on with
  | empty => simpa using tf_finite (F := (∅ : Set ℤ)) Set.finite_empty
  | insert a F ha ih =>
    rw [Finset.set_biUnion_insert]
    exact tf_union (h a (Finset.mem_insert_self a F))
      (ih (fun f hf => h f (Finset.mem_insert_of_mem hf)))

theorem not_tf_thick (T : Set ℤ) (h : ∀ n : ℕ, ∃ a : ℤ, ∀ i : ℕ, i ≤ n → a + i ∈ T) :
    ¬ TF T := by
  intro hT
  obtain ⟨G, hG, hfin⟩ := hT (Set.range (fun k : ℕ => (k : ℤ)))
    (Set.infinite_range_of_injective Nat.cast_injective)
  set M : ℤ := ∑ x ∈ G, |x| with hM
  have hGb : ∀ x ∈ G, 0 ≤ x ∧ x ≤ M := by
    intro x hx
    obtain ⟨k, hk⟩ := hG hx
    refine ⟨by rw [← hk]; positivity, ?_⟩
    calc x ≤ |x| := le_abs_self x
      _ ≤ M := Finset.single_le_sum (f := fun x => |x|) (fun _ _ => abs_nonneg _) hx
  set K : ℤ := ∑ t ∈ hfin.toFinset, |t| with hK
  have hKb : ∀ t, (∀ x ∈ G, x + t ∈ T) → |t| ≤ K := fun t ht =>
    Finset.single_le_sum (f := fun t => |t|) (fun _ _ => abs_nonneg _) (hfin.mem_toFinset.2 ht)
  have hK0 : 0 ≤ K := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  have hM0 : 0 ≤ M := Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  obtain ⟨a, ha⟩ := h ((2 * K).toNat + M.toNat + 2)
  by_cases hneg : a ≤ -(K + 1)
  · have := hKb a (by
      intro x hx
      obtain ⟨h0, h1⟩ := hGb x hx
      have hi := ha x.toNat (by omega)
      have : (x.toNat : ℤ) = x := Int.toNat_of_nonneg h0
      rw [this] at hi
      rwa [add_comm])
    have := neg_le_abs a
    omega
  · have key := hKb (a + ((2 * K).toNat : ℤ) + 2) (by
      intro x hx
      obtain ⟨h0, h1⟩ := hGb x hx
      have hi := ha (x.toNat + (2 * K).toNat + 2) (by omega)
      have e : x + (a + ((2 * K).toNat : ℤ) + 2) =
          a + ((x.toNat + (2 * K).toNat + 2 : ℕ) : ℤ) := by
        push_cast
        rw [Int.toNat_of_nonneg h0]
        ring
      rw [e]; exact hi)
    have h2 := le_abs_self (a + ((2 * K).toNat : ℤ) + 2)
    omega

theorem not_tf_piecewise_syndetic (B : Set ℤ) (F : Finset ℤ)
    (h : ∀ n : ℕ, ∃ a : ℤ, ∀ i : ℕ, i ≤ n → ∃ f ∈ F, a + i - f ∈ B) : ¬ TF B := by
  intro hB
  have hT : TF (⋃ f ∈ F, shift B f) := tf_finset_union F _ (fun f _ => tf_shift B f hB)
  refine not_tf_thick _ (fun n => ?_) hT
  obtain ⟨a, ha⟩ := h n
  refine ⟨a, fun i hi => ?_⟩
  obtain ⟨f, hf, hb⟩ := ha i hi
  simp only [Set.mem_iUnion]
  exact ⟨f, hf, hb⟩

end NineTFPiecewise
end PG
