import Mathlib

/-!
# PGeight, Theorem `thm:iterfail`: elementary steps

* `gaps S`: the recurring gaps of `S ⊆ ℤ`, the `d ≠ 0` with `t ∈ S` and `t + d ∈ S` for
  infinitely many `t`.
* `diff_subset_gaps`: if `X` is infinite and every difference of distinct points of `X` lies in
  `S`, the same holds for `gaps S`; so it holds for every iterate (`diff_subset_gaps_iter`).
* `not_tf_of_diff`: then every finite subset of `X` has infinitely many translates in `S`.
* `tf_of_bounded`: if no set with more than `N` elements has infinitely many translates in `B`,
  every infinite `X` has a finite subset with only finitely many translates in `B`.
-/

namespace PG
namespace EightIterFail

/-- The recurring gaps of `S`. -/
def gaps (S : Set ℤ) : Set ℤ := {d | d ≠ 0 ∧ {t : ℤ | t ∈ S ∧ t + d ∈ S}.Infinite}

theorem diff_subset_gaps (S X : Set ℤ) (hX : X.Infinite)
    (hS : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → u - v ∈ S) :
    ∀ u ∈ X, ∀ v ∈ X, u ≠ v → u - v ∈ gaps S := by
  intro u hu v hv huv
  refine ⟨sub_ne_zero.2 huv, ?_⟩
  have hinf : (X \ {u, v}).Infinite := hX.sdiff (Set.toFinite _)
  have himg : ((fun x : ℤ => v - x) '' (X \ {u, v})).Infinite :=
    hinf.image (fun a _ b _ h => by simpa using h)
  refine himg.mono ?_
  rintro _ ⟨x, ⟨hxX, hxuv⟩, rfl⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hxuv
  refine ⟨hS v hv x hxX (Ne.symm hxuv.2), ?_⟩
  have := hS u hu x hxX (Ne.symm hxuv.1)
  simpa [sub_add_sub_cancel'] using this

theorem diff_subset_gaps_iter (S X : Set ℤ) (hX : X.Infinite)
    (hS : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → u - v ∈ S) (j : ℕ) :
    ∀ u ∈ X, ∀ v ∈ X, u ≠ v → u - v ∈ gaps^[j] S := by
  induction j with
  | zero => simpa using hS
  | succ j ih =>
    rw [Function.iterate_succ_apply']
    exact diff_subset_gaps _ X hX ih

theorem not_tf_of_diff (S X : Set ℤ) (hX : X.Infinite)
    (hS : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → u - v ∈ S) (F : Finset ℤ) (hF : ↑F ⊆ X) :
    {t : ℤ | ∀ x ∈ F, x + t ∈ S}.Infinite := by
  have hinf : (X \ ↑F).Infinite := hX.sdiff (Finset.finite_toSet F)
  have himg : ((fun x : ℤ => -x) '' (X \ ↑F)).Infinite :=
    hinf.image (fun a _ b _ h => neg_injective h)
  refine himg.mono ?_
  rintro _ ⟨x, ⟨hxX, hxF⟩, rfl⟩ f hf
  have hne : f ≠ x := fun h => hxF (h ▸ hf)
  simpa [sub_eq_add_neg] using hS f (hF hf) x hxX hne

theorem tf_of_bounded (B : Set ℤ) (N : ℕ)
    (hB : ∀ S : Finset ℤ, N < S.card → {t : ℤ | ∀ x ∈ S, x + t ∈ B}.Finite)
    (X : Set ℤ) (hX : X.Infinite) :
    ∃ F : Finset ℤ, ↑F ⊆ X ∧ F.Nonempty ∧ {t : ℤ | ∀ x ∈ F, x + t ∈ B}.Finite := by
  obtain ⟨F, hFX, hcard⟩ := hX.exists_subset_card_eq (N + 1)
  refine ⟨F, hFX, ?_, hB F (by omega)⟩
  rw [← Finset.card_pos]
  omega

end EightIterFail
end PG
