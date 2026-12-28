import Mathlib

/-!
# PGeight, Theorem `thm:noUniformK`: the elementary steps

* `translation_finite_of_congruent`: if every recurrent finite set `S` with `|S| ≥ 2` lies in one
  class modulo `2^|S|`, then every infinite `X ⊆ ℤ` contains a finite set that is not recurrent
  (translation-finiteness). Here "recurrent" is an arbitrary predicate on finite sets.
* `no_common_root`: polynomials differing by a nonzero constant have no common root.
* `block_congr`: if all offsets `h ∈ J` are congruent to `h₀` modulo `M`, then
  `a ∏ (n+h)^{e_h} ≡ a (n+h₀)^{∑ e_h} (mod M)`.

Not formalized: Maynard's prime clusters, Matveev's bound, the block lemma and the construction.
-/

namespace PG
namespace EightNoUniformK

open Polynomial

theorem translation_finite_of_congruent (Rec : Finset ℤ → Prop)
    (hc : ∀ S : Finset ℤ, Rec S → 2 ≤ S.card → ∀ x ∈ S, ∀ y ∈ S, (2 : ℤ) ^ S.card ∣ x - y)
    (X : Set ℤ) (hX : X.Infinite) : ∃ F : Finset ℤ, ↑F ⊆ X ∧ F.Nonempty ∧ ¬ Rec F := by
  classical
  obtain ⟨x, hx, y, hy, hxy⟩ := hX.nontrivial
  set r := (x - y).natAbs + 2 with hr
  obtain ⟨F, hFX, hsub, hcard⟩ : ∃ F : Finset ℤ, ↑F ⊆ X ∧ {x, y} ⊆ F ∧ F.card = r := by
    obtain ⟨T, hTX, hTc⟩ := (hX.sdiff (Set.toFinite ({x, y} : Set ℤ))).exists_subset_card_eq (r - 2)
    refine ⟨{x, y} ∪ T, ?_, Finset.subset_union_left, ?_⟩
    · intro z hz
      simp only [Finset.coe_union, Finset.coe_insert, Finset.coe_singleton, Set.mem_union,
        Set.mem_insert_iff, Set.mem_singleton_iff] at hz
      rcases hz with (rfl | rfl) | hz
      · exact hx
      · exact hy
      · exact (hTX hz).1
    · have hdisj : Disjoint ({x, y} : Finset ℤ) T := by
        rw [Finset.disjoint_left]
        intro z hz hzT
        have := (hTX hzT).2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl <;> simp at this
      rw [Finset.card_union_of_disjoint hdisj, hTc, Finset.card_pair hxy]
      omega
  refine ⟨F, hFX, ⟨x, hsub (by simp)⟩, fun hR => ?_⟩
  have hd := hc F hR (by omega) x (hsub (by simp)) y (hsub (by simp))
  rw [hcard] at hd
  have hne : x - y ≠ 0 := sub_ne_zero.2 hxy
  have hle := Int.natAbs_le_of_dvd_ne_zero hd hne
  have hlt : (x - y).natAbs < 2 ^ r := by
    calc (x - y).natAbs < r := by omega
      _ < 2 ^ r := Nat.lt_two_pow_self
  rw [Int.natAbs_pow] at hle
  simp at hle
  omega

theorem no_common_root (W V : ℤ[X]) (δ : ℤ) (hδ : δ ≠ 0) (h : W - V = C δ) (x : ℤ)
    (hW : W.eval x = 0) (hV : V.eval x = 0) : False := by
  have := congrArg (eval x) h
  simp [hW, hV] at this
  exact hδ this.symm

theorem block_congr (M : ℕ) (a n h₀ : ℤ) (J : Finset ℤ) (e : ℤ → ℕ)
    (hJ : ∀ h ∈ J, h ≡ h₀ [ZMOD M]) :
    a * ∏ h ∈ J, (n + h) ^ e h ≡ a * (n + h₀) ^ (∑ h ∈ J, e h) [ZMOD M] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  congr 1
  rw [← Finset.prod_pow_eq_pow_sum]
  refine Finset.prod_congr rfl fun h hh => ?_
  rw [(ZMod.intCast_eq_intCast_iff _ _ _).2 (hJ h hh)]

end EightNoUniformK
end PG
