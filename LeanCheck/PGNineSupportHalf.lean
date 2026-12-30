import Mathlib

/-!
# PGnine, Remark `rem:weightedsupport` (2): half of a Boolean subgroup uses a coordinate

If a finite set `V` of `ℤ/2`-valued functions is closed under addition and some `u ∈ V`
has `u s = 1`, then exactly half of `V` has `s` in its support: the translation `v ↦ v + u`
exchanges `{v s = 0}` and `{v s = 1}`.
-/

namespace PG
namespace NineSupportHalf

theorem zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by
  revert a; decide

theorem card_one_eq_card_zero {S : Type*} (V : Finset (S → ZMod 2))
    (hadd : ∀ v ∈ V, ∀ w ∈ V, v + w ∈ V) (s : S) (u : S → ZMod 2) (hu : u ∈ V)
    (hus : u s = 1) :
    (V.filter (fun v => v s = 1)).card = (V.filter (fun v => v s = 0)).card := by
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  have h11 : (1 : ZMod 2) + 1 = 0 := by decide
  have huu : u + u = 0 := by
    funext x
    exact h2 (u x)
  refine Finset.card_bij' (fun v _ => v + u) (fun v _ => v + u) ?_ ?_ ?_ ?_
  · intro v hv
    simp only [Finset.mem_filter] at hv ⊢
    refine ⟨hadd v hv.1 u hu, ?_⟩
    rw [Pi.add_apply, hv.2, hus, h11]
  · intro v hv
    simp only [Finset.mem_filter] at hv ⊢
    refine ⟨hadd v hv.1 u hu, ?_⟩
    rw [Pi.add_apply, hv.2, hus, zero_add]
  · intro v _
    rw [add_assoc, huu, add_zero]
  · intro v _
    rw [add_assoc, huu, add_zero]

/-- Consequently `2 · #{v ∈ V : v s = 1} = #V`. -/
theorem two_mul_card_one {S : Type*} (V : Finset (S → ZMod 2))
    (hadd : ∀ v ∈ V, ∀ w ∈ V, v + w ∈ V) (s : S) (u : S → ZMod 2) (hu : u ∈ V)
    (hus : u s = 1) :
    2 * (V.filter (fun v => v s = 1)).card = V.card := by
  have h := card_one_eq_card_zero V hadd s u hu hus
  have hsplit := Finset.card_filter_add_card_filter_not (s := V) (fun v => v s = 1)
  have hneg : V.filter (fun v => ¬ v s = 1) = V.filter (fun v => v s = 0) := by
    apply Finset.filter_congr
    intro v _
    rcases zmod2_cases (v s) with h0 | h0
    · rw [h0]; decide
    · rw [h0]; decide
  rw [hneg, ← h] at hsplit
  omega

end NineSupportHalf
end PG
