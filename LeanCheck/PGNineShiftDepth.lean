import Mathlib
import LeanCheck.PGNineMixedUnions
import LeanCheck.PGNineTFDilation

/-!
# PGnine, Lemma `lem:shiftdepth`: bounded forward shifts of depth sets

For a multiplicatively closed `B ⊆ ℤ \ {0}`:
* `mul_iter_subset`: `b R^t(B) ⊆ R^t(B)` for `b ∈ B`;
* `mul_iter_shift`: `d R^k(B) ⊆ R^{k+t}(B)` for `d ∈ R^t(B)`;
* `tf_shift_depth`: if `R^t(B) ≠ ∅` for `t ≤ m`, every `k ∈ K` has some `k + t ∈ J` with `t ≤ m`,
  and `U_J(B)` is translation-finite, then so is `U_K(B)`.
-/

namespace PG
namespace NineShiftDepth
open PG.EightIterFail PG.NineTFValues PG.NineTFIdeal PG.NineUnions PG.NineTFInvariance
open PG.NineTFDilation PG.NineMixedUnions

variable {B : Set ℤ}

theorem zero_not_mem_iter (h0 : (0 : ℤ) ∉ B) (t : ℕ) : (0 : ℤ) ∉ gaps^[t] B := by
  cases t with
  | zero => simpa using h0
  | succ t =>
    rw [Function.iterate_succ_apply']
    intro h
    exact h.1 rfl

theorem mul_iter_subset (hB : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ B) (h0 : (0 : ℤ) ∉ B)
    {b : ℤ} (hb : b ∈ B) (t : ℕ) : (fun x => b * x) '' (gaps^[t] B) ⊆ gaps^[t] B := by
  have hb0 : b ≠ 0 := fun h => h0 (h ▸ hb)
  rw [← iter_dil hb0]
  apply iter_mono
  rintro _ ⟨x, hx, rfl⟩
  exact hB b hb x hx

theorem mul_iter_shift (hB : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ B) (h0 : (0 : ℤ) ∉ B)
    {t : ℕ} {d : ℤ} (hd : d ∈ gaps^[t] B) (k : ℕ) :
    (fun x => d * x) '' (gaps^[k] B) ⊆ gaps^[k + t] B := by
  have hd0 : d ≠ 0 := fun h => zero_not_mem_iter h0 t (h ▸ hd)
  rw [← iter_dil hd0, Function.iterate_add_apply]
  apply iter_mono
  rintro _ ⟨b, hb, rfl⟩
  have := mul_iter_subset hB h0 hb t ⟨d, hd, rfl⟩
  simpa [mul_comm] using this

theorem tf_shift_depth (hB : ∀ a ∈ B, ∀ b ∈ B, a * b ∈ B) (h0 : (0 : ℤ) ∉ B)
    (J K : Set ℕ) (m : ℕ) (hne : ∀ t ≤ m, (gaps^[t] B).Nonempty)
    (hcov : ∀ k ∈ K, ∃ t ≤ m, k + t ∈ J) (hJ : TF (U B J)) : TF (U B K) := by
  have hV : ∀ t ≤ m, TF (U B {k | k + t ∈ J}) := by
    intro t ht
    obtain ⟨d, hd⟩ := hne t ht
    have hd0 : d ≠ 0 := fun h => zero_not_mem_iter h0 t (h ▸ hd)
    apply tf_of_dil hd0
    refine tf_subset ?_ hJ
    rintro _ ⟨x, hx, rfl⟩
    simp only [U, Set.mem_iUnion, Set.mem_ofPred_eq] at hx ⊢
    obtain ⟨k, hk, hx⟩ := hx
    exact ⟨k + t, hk, mul_iter_shift hB h0 hd k ⟨x, hx, rfl⟩⟩
  refine tf_subset ?_ (tf_biUnion (fun t => U B {k | k + t ∈ J}) m hV)
  intro z hz
  simp only [U, Set.mem_iUnion] at hz
  obtain ⟨k, hk, hz⟩ := hz
  obtain ⟨t, ht, hkt⟩ := hcov k hk
  simp only [U, Set.mem_iUnion, Finset.mem_range, Set.mem_ofPred_eq]
  exact ⟨t, Nat.lt_succ_of_le ht, k, hkt, hz⟩

end NineShiftDepth
end PG
