import Mathlib
import LeanCheck.PGEightIterFail

/-!
# PGnine, Theorem `thm:gapfail`: elementary steps

With `gaps S` the recurring gaps of `S ⊆ ℤ` (from `PGEightIterFail`):

* `gaps_neg`: the recurring gaps are symmetric.
* `exists_gap`: if infinitely many `t ∈ S` have `t + L a d ∈ S` for some `a` in `1..b`, then
  one such `L a d` is a recurring gap (pigeonhole over the finitely many `a`).
* `diff_mem_gaps`: if `L a(d) d` is a recurring gap for every `d ≥ 1` and `a` is constant, equal
  to `c`, on the differences of an infinite set `Y` of naturals, then every difference of
  distinct points of `X = L c Y` is a recurring gap.
* `not_tf_iter`: then every finite subset of `X` has infinitely many translates in every iterate
  `gaps^[j+1] S`; so no iterate is translation-finite.

Ramsey's theorem (which produces `Y`), the prime input and the block lemma are not formalized.
-/

namespace PG
namespace NineGapFail
open PG.EightIterFail

theorem gaps_neg (S : Set ℤ) (d : ℤ) (hd : d ∈ gaps S) : -d ∈ gaps S := by
  refine ⟨neg_ne_zero.2 hd.1, ?_⟩
  have himg : ((fun t : ℤ => t + d) '' {t : ℤ | t ∈ S ∧ t + d ∈ S}).Infinite :=
    hd.2.image (fun a _ b _ h => by simpa using h)
  refine himg.mono ?_
  rintro _ ⟨t, ⟨ht, htd⟩, rfl⟩
  exact ⟨htd, by simpa using ht⟩

theorem exists_gap (S : Set ℤ) (L d : ℤ) (b : ℕ) (hLd : L * d ≠ 0)
    (h : {t : ℤ | t ∈ S ∧ ∃ a ∈ Finset.Icc 1 b, t + L * a * d ∈ S}.Infinite) :
    ∃ a ∈ Finset.Icc 1 b, L * a * d ∈ gaps S := by
  by_contra hno
  push Not at hno
  apply h
  have hsub : {t : ℤ | t ∈ S ∧ ∃ a ∈ Finset.Icc 1 b, t + L * a * d ∈ S} ⊆
      ⋃ a ∈ (↑(Finset.Icc 1 b) : Set ℕ), {t : ℤ | t ∈ S ∧ t + L * a * d ∈ S} := by
    rintro t ⟨ht, a, ha, hta⟩
    exact Set.mem_biUnion (Finset.mem_coe.2 ha) ⟨ht, hta⟩
  refine Set.Finite.subset ((Finset.finite_toSet _).biUnion fun a ha => ?_) hsub
  have ha' := Finset.mem_coe.1 ha
  have ha0 : (a : ℤ) ≠ 0 := by
    have := (Finset.mem_Icc.1 ha').1
    exact_mod_cast (by omega : a ≠ 0)
  have hne : L * (a : ℤ) * d ≠ 0 := by
    have e : L * (a : ℤ) * d = (a : ℤ) * (L * d) := by ring
    rw [e]
    exact mul_ne_zero ha0 hLd
  by_contra hinf
  exact hno a ha' ⟨hne, hinf⟩

theorem diff_mem_gaps (S : Set ℤ) (L : ℤ) (a : ℕ → ℕ) (c : ℕ)
    (ha : ∀ d : ℕ, 1 ≤ d → L * (a d : ℤ) * (d : ℤ) ∈ gaps S)
    (Y : Set ℕ) (hY : ∀ y ∈ Y, ∀ y' ∈ Y, y < y' → a (y' - y) = c) :
    ∀ u ∈ (fun y : ℕ => L * (c : ℤ) * (y : ℤ)) '' Y,
      ∀ v ∈ (fun y : ℕ => L * (c : ℤ) * (y : ℤ)) '' Y, u ≠ v → u - v ∈ gaps S := by
  rintro _ ⟨y, hy, rfl⟩ _ ⟨y', hy', rfl⟩ hne
  rcases lt_trichotomy y y' with h | h | h
  · have h1 := ha (y' - y) (by omega)
    rw [hY y hy y' hy' h] at h1
    have h2 := gaps_neg S _ h1
    convert h2 using 1
    push_cast [Nat.cast_sub h.le]
    ring
  · subst h
    exact absurd rfl hne
  · have h1 := ha (y - y') (by omega)
    rw [hY y' hy' y hy h] at h1
    convert h1 using 1
    push_cast [Nat.cast_sub h.le]
    ring

theorem not_tf_iter (S : Set ℤ) (L : ℤ) (hL : L ≠ 0) (a : ℕ → ℕ) (c : ℕ) (hc : c ≠ 0)
    (ha : ∀ d : ℕ, 1 ≤ d → L * (a d : ℤ) * (d : ℤ) ∈ gaps S)
    (Y : Set ℕ) (hYinf : Y.Infinite) (hY : ∀ y ∈ Y, ∀ y' ∈ Y, y < y' → a (y' - y) = c)
    (j : ℕ) (F : Finset ℤ)
    (hF : ↑F ⊆ (fun y : ℕ => L * (c : ℤ) * (y : ℤ)) '' Y) :
    {t : ℤ | ∀ x ∈ F, x + t ∈ gaps^[j + 1] S}.Infinite := by
  have hLc : L * (c : ℤ) ≠ 0 := mul_ne_zero hL (by exact_mod_cast hc)
  have hX : ((fun y : ℕ => L * (c : ℤ) * (y : ℤ)) '' Y).Infinite :=
    hYinf.image (fun u _ v _ h => by exact_mod_cast mul_left_cancel₀ hLc h)
  have hd := diff_mem_gaps S L a c ha Y hY
  have hit := diff_subset_gaps_iter (gaps S) _ hX hd j
  rw [Function.iterate_succ_apply]
  exact not_tf_of_diff _ _ hX hit F hF

end NineGapFail
end PG
