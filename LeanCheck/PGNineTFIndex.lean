import Mathlib
import LeanCheck.PGEightIterFail

/-!
# PGnine, Proposition `prop:tfindex`: translation-finiteness is lost for good

With `gaps S` the recurring gaps of `S ⊆ ℤ` (from `PGEightIterFail`):

* `pair_gap`: if `{u, v}` (`u ≠ v`) has infinitely many translates in `S`, then `v - u` is a
  recurring gap of `S`.
* `not_tf_up`: if every finite subset of an infinite `X` has infinitely many translates in `S`,
  the same holds in every iterate `gaps^[j] S`.
* `tf_down`: so if every infinite `X` has a finite subset with only finitely many translates in
  `gaps^[j] S` (translation-finiteness), the same holds for `S`.
-/

namespace PG
namespace NineTFIndex
open PG.EightIterFail

theorem pair_gap (S : Set ℤ) (u v : ℤ) (huv : u ≠ v)
    (h : {t : ℤ | ∀ x ∈ ({u, v} : Finset ℤ), x + t ∈ S}.Infinite) : v - u ∈ gaps S := by
  refine ⟨sub_ne_zero.2 (Ne.symm huv), ?_⟩
  have himg : ((fun t : ℤ => u + t) '' {t : ℤ | ∀ x ∈ ({u, v} : Finset ℤ), x + t ∈ S}).Infinite :=
    h.image (fun a _ b _ hab => by simpa using hab)
  refine himg.mono ?_
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨ht u (by simp), ?_⟩
  have := ht v (by simp)
  have e : u + t + (v - u) = v + t := by ring
  rw [e]
  exact this

theorem not_tf_up (S X : Set ℤ) (hX : X.Infinite)
    (hS : ∀ F : Finset ℤ, ↑F ⊆ X → {t : ℤ | ∀ x ∈ F, x + t ∈ S}.Infinite) (j : ℕ) :
    ∀ F : Finset ℤ, ↑F ⊆ X → {t : ℤ | ∀ x ∈ F, x + t ∈ gaps^[j] S}.Infinite := by
  cases j with
  | zero => simpa using hS
  | succ j =>
    have hd : ∀ u ∈ X, ∀ v ∈ X, u ≠ v → u - v ∈ gaps S := by
      intro u hu v hv huv
      have hF : (↑({v, u} : Finset ℤ) : Set ℤ) ⊆ X := by
        intro x hx
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at hx
        rcases hx with rfl | rfl
        · exact hv
        · exact hu
      exact pair_gap S v u (Ne.symm huv) (hS _ hF)
    have hit := diff_subset_gaps_iter (gaps S) X hX hd j
    intro F hF
    rw [Function.iterate_succ_apply]
    exact not_tf_of_diff _ _ hX hit F hF

theorem tf_down (S : Set ℤ) (j : ℕ)
    (htf : ∀ X : Set ℤ, X.Infinite →
      ∃ F : Finset ℤ, ↑F ⊆ X ∧ {t : ℤ | ∀ x ∈ F, x + t ∈ gaps^[j] S}.Finite) :
    ∀ X : Set ℤ, X.Infinite → ∃ F : Finset ℤ, ↑F ⊆ X ∧ {t : ℤ | ∀ x ∈ F, x + t ∈ S}.Finite := by
  intro X hX
  by_contra hno
  push Not at hno
  obtain ⟨F, hF, hfin⟩ := htf X hX
  exact not_tf_up S X hX (fun G hG => hno G hG) j F hF hfin

end NineTFIndex
end PG
