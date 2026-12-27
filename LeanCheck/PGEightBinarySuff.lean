import LeanCheck.PGEightBinary

/-!
# PGeight, Theorem `thm:binarysupport`: the sufficiency part

For `S ⊆ {1,2,3,...}` and `E_S = {x ∈ ⊕ ℤ/2 : |supp x| ∈ S}`:
if `S` contains every positive even integer and `S ∩ {1,3,5,...}` is one of `∅`,
`{3,5,7,...}`, `{1,3,5,...}`, then test (II) holds for `E_S` (`testII_binary_suff`).

The key new fact is `card_support_add`: `|supp (f+g)| + 2 |supp f ∩ supp g| = |supp f| + |supp g|`,
so the even-weight vectors form a subgroup (`even_card_add`).
The necessity part of Theorem `thm:binarysupport` is not formalized here.
-/

set_option autoImplicit false

namespace PG
namespace EightBinary

open PG.EightHoles PG.EightGraph

theorem support_add_eq (f g : V) :
    (f + g).support = (f.support \ g.support) ∪ (g.support \ f.support) := by
  classical
  ext c
  simp only [Finsupp.mem_support_iff, Finset.mem_union, Finset.mem_sdiff, Finsupp.add_apply]
  generalize f c = a
  generalize g c = b
  revert a b
  decide

theorem card_support_add (f g : V) :
    (f + g).support.card + 2 * (f.support ∩ g.support).card =
      f.support.card + g.support.card := by
  classical
  have hdisj : Disjoint (f.support \ g.support) (g.support \ f.support) := by
    rw [Finset.disjoint_left]
    intro c h1 h2
    exact (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [support_add_eq, Finset.card_union_of_disjoint hdisj]
  have h1 := Finset.card_sdiff_add_card_inter f.support g.support
  have h2 := Finset.card_sdiff_add_card_inter g.support f.support
  rw [Finset.inter_comm] at h2
  omega

theorem even_card_add (f g : V) :
    Even (f + g).support.card ↔ (Even f.support.card ↔ Even g.support.card) := by
  have h := card_support_add f g
  rw [← Nat.even_add, ← h, Nat.even_add]
  simp [even_two_mul]

/-- Theorem `thm:binarysupport`, sufficiency part. -/
theorem testII_binary_suff (S : Set ℕ) (hS0 : 0 ∉ S)
    (hev : ∀ n, 0 < n → Even n → n ∈ S)
    (hodd : (∀ n, Odd n → n ∉ S) ∨ (∀ n, Odd n → (n ∈ S ↔ 3 ≤ n)) ∨ (∀ n, Odd n → n ∈ S)) :
    TestII {x : V | x.support.card ∈ S} := by
  rcases hodd with h | h | h
  · -- `S` = the positive even numbers: `E ∪ {0}` is the even-weight subgroup
    have hA : ∀ x : V, x ∈ insert (0 : V) {x : V | x.support.card ∈ S} ↔
        Even x.support.card := by
      intro x
      constructor
      · rintro (rfl | hx)
        · simp
        · rcases Nat.even_or_odd x.support.card with he | ho
          · exact he
          · exact absurd hx (h _ ho)
      · intro he
        by_cases h0 : x = 0
        · exact h0 ▸ Set.mem_insert _ _
        · refine Set.mem_insert_of_mem _ (hev _ ?_ he)
          rw [Nat.pos_iff_ne_zero, Ne, Finset.card_eq_zero, Finsupp.support_eq_empty]
          exact h0
    apply testII_of_addClosed
    intro a ha b hb
    rw [hA] at ha hb ⊢
    exact (even_card_add a b).mpr (iff_of_true ha hb)
  · -- `S = {2,3,4,...}`
    have hE : {x : V | x.support.card ∈ S} = {x : V | 2 ≤ x.support.card} := by
      ext x
      simp only [Set.mem_setOf_eq]
      rcases Nat.even_or_odd x.support.card with he | ho
      · constructor
        · intro hx
          have : x.support.card ≠ 0 := fun h0 => hS0 (h0 ▸ hx)
          obtain ⟨r, hr⟩ := he
          omega
        · intro h2; exact hev _ (by omega) he
      · rw [h _ ho]
        obtain ⟨r, hr⟩ := ho
        omega
    rw [hE]
    exact testII_weight_ge_two
  · -- `S = {1,2,3,...}`: `E ∪ {0}` is everything
    apply testII_of_addClosed
    intro a _ b _
    by_cases h0 : a + b = 0
    · exact h0 ▸ Set.mem_insert _ _
    · refine Set.mem_insert_of_mem _ ?_
      have hpos : (a + b).support.card ≠ 0 := by
        rwa [Ne, Finset.card_eq_zero, Finsupp.support_eq_empty]
      rcases Nat.even_or_odd (a + b).support.card with he | ho
      · exact hev _ (Nat.pos_of_ne_zero hpos) he
      · exact h _ ho

end EightBinary
end PG
