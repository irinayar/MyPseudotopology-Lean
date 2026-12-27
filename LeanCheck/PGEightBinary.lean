import LeanCheck.PGEightGraph

/-!
# PGeight: test (I) in Boolean groups, and parts of Theorem `thm:binarysupport`

Test (I) of Theorem `thm:selectivevicinity`: for every integer `d` and every finite `F ⊆ E`,
all but finitely many `x ∈ E` have `d • x ∈ (E ∪ {0}) \ F`.

* `testI_of_two`: in a group with `x + x = 0` for all `x`, test (I) holds for every
  `E ⊆ G \ {0}` (since `d • x ∈ {0, x}`).
* `testI_graph`: test (I) for `E_Γ` (the remaining part of Theorem `thm:graphholes`).
* `testI_binary`: test (I) for `E_S = {x : |supp x| ∈ S}`, `0 ∉ S` (Theorem
  `thm:binarysupport`, first claim).
* `testII_of_addClosed`: if `E ∪ {0}` is closed under addition, test (II) holds (the cases
  `S = {1,2,3,...}` and, once `E ∪ {0}` is known to be the even-weight subgroup, `S` = even
  numbers).
* `testII_weight_ge_two`: test (II) holds for `S = {2,3,4,...}` (the case with odd part
  `{3,5,7,...}` of the sufficiency part of Theorem `thm:binarysupport`).

The necessity part of Theorem `thm:binarysupport` and the sufficiency case `S = {2,4,6,...}`
(that the even-weight vectors form a subgroup, to which `testII_of_addClosed` then applies)
are not formalized here.
-/

set_option autoImplicit false

namespace PG
namespace EightBinary

open PG.EightHoles PG.EightGraph

variable {G : Type*} [AddCommGroup G]

/-- Test (I) of Theorem `thm:selectivevicinity`. -/
def TestI (E : Set G) : Prop :=
  ∀ (d : ℤ) (F : Finset G), (F : Set G) ⊆ E →
    {x | x ∈ E ∧ d • x ∉ insert (0 : G) E \ (F : Set G)}.Finite

/-- In a group of exponent two, test (I) holds for every `E` not containing `0`. -/
theorem testI_of_two (h2 : ∀ x : G, x + x = 0) {E : Set G} (h0 : (0 : G) ∉ E) : TestI E := by
  intro d F hF
  refine F.finite_toSet.subset ?_
  rintro x ⟨hxE, hx⟩
  rcases Int.even_or_odd d with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hd : d • x = 0 := by rw [hk, add_zsmul, ← smul_add, h2, smul_zero]
    exfalso
    apply hx
    rw [hd]
    exact ⟨Set.mem_insert _ _, fun h => h0 (hF h)⟩
  · have hd : d • x = x := by
      rw [hk, add_zsmul, one_zsmul, mul_comm, mul_zsmul, two_zsmul, h2, smul_zero, zero_add]
    by_contra hxF
    exact hx (by rw [hd]; exact ⟨Set.mem_insert_of_mem _ hxE, hxF⟩)

/-- Test (I) for `E_Γ` (Theorem `thm:graphholes`). -/
theorem testI_graph (Γ : SimpleGraph ℕ) : TestI (Egr Γ) :=
  testI_of_two add_self_V (fun h => h.1 rfl)

/-- Test (I) for `E_S` (Theorem `thm:binarysupport`). -/
theorem testI_binary (S : Set ℕ) (hS : 0 ∉ S) : TestI {x : V | x.support.card ∈ S} :=
  testI_of_two add_self_V (fun h => hS (by simpa using h))

/-- If `E ∪ {0}` is closed under addition, test (II) holds. -/
theorem testII_of_addClosed {E : Set G}
    (h : ∀ a ∈ insert (0 : G) E, ∀ b ∈ insert (0 : G) E, a + b ∈ insert (0 : G) E) :
    TestII E := by
  rintro ⟨x, y, -, -, hxE, hyE, hxy⟩
  exact hxy 0 0 le_rfl (h _ (Set.mem_insert_of_mem _ (hxE 0)) _ (Set.mem_insert_of_mem _ (hyE 0)))

/-- A vector of support size one is a unit vector. -/
theorem eq_e_of_card_one {f : V} (h : f.support.card = 1) : ∃ c, f = e c := by
  obtain ⟨a, ha, hf⟩ := Finsupp.card_support_eq_one.mp h
  have h1 : f a = 1 := by
    generalize f a = t at ha
    revert t
    decide
  exact ⟨a, by rw [hf, h1]; rfl⟩

/-- Theorem `thm:binarysupport`, the case `S = {2,3,4,...}`: test (II) holds. -/
theorem testII_weight_ge_two : TestII {x : V | 2 ≤ x.support.card} := by
  classical
  rintro ⟨x, y, hx, hy, -, -, hxy⟩
  have hc : ∀ i j, i ≤ j → ∃ c, x i + y j = e c := by
    intro i j hij
    have h := hxy i j hij
    have h0 : x i + y j ≠ 0 := fun h0 => h (h0 ▸ Set.mem_insert _ _)
    have hle : (x i + y j).support.card < 2 := by
      by_contra hn
      exact h (Set.mem_insert_of_mem _ (show 2 ≤ (x i + y j).support.card by omega))
    have hpos : (x i + y j).support.card ≠ 0 := by
      rwa [Ne, Finset.card_eq_zero, Finsupp.support_eq_empty]
    exact eq_e_of_card_one (by omega)
  choose c hc' using hc
  let f : ℕ → ℕ := fun j => c 0 (j + 1) (Nat.zero_le _)
  let g : ℕ → ℕ := fun j => c 1 (j + 1) (by omega)
  have hf : ∀ j, x 0 + y (j + 1) = e (f j) := fun j => hc' 0 (j + 1) _
  have hg : ∀ j, x 1 + y (j + 1) = e (g j) := fun j => hc' 1 (j + 1) _
  have hfinj : Function.Injective f := by
    intro j j' h
    have h1 := hf j
    rw [h, ← hf j'] at h1
    have := hy (add_left_cancel h1)
    omega
  have hw : ∀ j, x 0 + x 1 = e (f j) + e (g j) := by
    intro j
    rw [← hf j, ← hg j,
      show x 0 + y (j + 1) + (x 1 + y (j + 1)) = x 0 + x 1 + (y (j + 1) + y (j + 1)) by abel,
      add_self_V, add_zero]
  have hmem : ∀ j, f j ∈ (x 0 + x 1).support := by
    intro j
    have hne : f j ≠ g j := by
      intro h
      have h1 := hw j
      rw [h, add_self_V] at h1
      have h2 := solve h1
      rw [add_zero] at h2
      exact absurd (hx h2.symm) (by norm_num)
    rw [Finsupp.mem_support_iff, hw j, pair_apply_left hne]
    exact one_ne_zero
  exact Set.infinite_range_of_injective hfinj
    ((x 0 + x 1).support.finite_toSet.subset (by rintro _ ⟨j, rfl⟩; exact hmem j))

end EightBinary
end PG
