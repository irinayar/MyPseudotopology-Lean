import Mathlib

/-!
# PGeight, Proposition `prop:periodicfinite` (a): sets periodic up to finitely many errors

`π : G →+ Q` onto a finite group, `D ⊆ Q`, `E ⊆ G` with `E \ π⁻¹ D` and
`(π⁻¹ D \ {0}) \ E` finite.

* `sub_mem_of_cross`: if the two-set cross condition holds for the signs `+, -`, then `D` is
  closed under differences (for `G` infinite and `π` onto).
* `cross_of_subgroup`: if `D` is a subgroup, the two-set cross condition holds for all signs.
* `avoid`: the recursive choice used for the converse.
* `periodic_Z6`: the examples `{0,2,4}` (passes) and `{0,1,5}` (fails) in `ZMod 6`.

Not formalized: the `k`-ary cross condition for `k ≥ 3`, and part (b) (it rests on
Corollary 5.18 of PGsix).
-/

namespace PG
namespace EightPeriodic

variable {G : Type*} [AddCommGroup G]

/-- The cross condition for two sets with signs `ε₁, ε₂`. -/
def Cross2 (E : Set G) (ε₁ ε₂ : ℤ) : Prop :=
  ∀ X₁ X₂ : Set G, X₁ ⊆ E → X₂ ⊆ E → X₁.Infinite → X₂.Infinite →
    ∃ Y₁ ⊆ X₁, ∃ Y₂ ⊆ X₂, Y₁.Infinite ∧ Y₂.Infinite ∧
      ∀ y₁ ∈ Y₁, ∀ y₂ ∈ Y₂, ε₁ • y₁ + ε₂ • y₂ ∈ insert 0 E

theorem zsmul_inj {ε : ℤ} (h : ε = 1 ∨ ε = -1) : Function.Injective (fun a : G => ε • a) := by
  rcases h with rfl | rfl
  · intro a b hab; simpa using hab
  · intro a b hab; simpa using hab

/-- Pairs of finite sets with no sum in `M`. -/
def Good (M : Set G) (ε₁ ε₂ : ℤ) (A B : Finset G) : Prop :=
  ∀ a ∈ A, ∀ b ∈ B, ε₁ • a + ε₂ • b ∉ M

theorem step [DecidableEq G] (M : Set G) (hM : M.Finite) {ε₁ ε₂ : ℤ} (h₁ : ε₁ = 1 ∨ ε₁ = -1)
    (h₂ : ε₂ = 1 ∨ ε₂ = -1) {Y₁ Y₂ : Set G} (hY₁ : Y₁.Infinite) (hY₂ : Y₂.Infinite)
    (A B : Finset G) (hg : Good M ε₁ ε₂ A B) :
    ∃ a ∈ Y₁, a ∉ A ∧ ∃ b ∈ Y₂, b ∉ B ∧ Good M ε₁ ε₂ (insert a A) (insert b B) := by
  classical
  have fin1 : ∀ b : G, {a : G | ε₁ • a + ε₂ • b ∈ M}.Finite := fun b =>
    Set.Finite.preimage ((add_left_injective (ε₂ • b)).comp (zsmul_inj h₁)).injOn hM
  have fin2 : ∀ a : G, {b : G | ε₁ • a + ε₂ • b ∈ M}.Finite := fun a =>
    Set.Finite.preimage ((add_right_injective (ε₁ • a)).comp (zsmul_inj h₂)).injOn hM
  obtain ⟨a, haY, haA⟩ := (hY₁.diff (A.finite_toSet.union
    (B.finite_toSet.biUnion fun b _ => fin1 b))).nonempty
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_coe, not_or,
    not_exists] at haA
  obtain ⟨b, hbY, hbB⟩ := (hY₂.diff (B.finite_toSet.union
    ((insert a A : Finset G).finite_toSet.biUnion fun a' _ => fin2 a'))).nonempty
  simp only [Set.mem_union, Set.mem_iUnion, Set.mem_setOf_eq, Finset.mem_coe, not_or,
    not_exists] at hbB
  refine ⟨a, haY, haA.1, b, hbY, hbB.1, ?_⟩
  intro x hx y hy
  rcases Finset.mem_insert.1 hy with rfl | hy
  · exact fun h => hbB.2 x hx h
  · rcases Finset.mem_insert.1 hx with rfl | hx
    · exact fun h => haA.2 y hy h
    · exact hg x hx y hy

theorem infinite_of_card (t : ℕ → Finset G) (ht : ∀ n, (t n).card = n) :
    (⋃ n, (↑(t n) : Set G)).Infinite := by
  intro hfin
  have hle := Finset.card_le_card (show t (hfin.toFinset.card + 1) ⊆ hfin.toFinset from
    fun x hx => hfin.mem_toFinset.2 (Set.mem_iUnion.2 ⟨_, hx⟩))
  rw [ht] at hle
  omega

/-- Two infinite sets contain infinite subsets with no signed sum in a finite set `M`. -/
theorem avoid (M : Set G) (hM : M.Finite) {ε₁ ε₂ : ℤ} (h₁ : ε₁ = 1 ∨ ε₁ = -1)
    (h₂ : ε₂ = 1 ∨ ε₂ = -1) (Y₁ Y₂ : Set G) (hY₁ : Y₁.Infinite) (hY₂ : Y₂.Infinite) :
    ∃ Z₁ ⊆ Y₁, ∃ Z₂ ⊆ Y₂, Z₁.Infinite ∧ Z₂.Infinite ∧
      ∀ z₁ ∈ Z₁, ∀ z₂ ∈ Z₂, ε₁ • z₁ + ε₂ • z₂ ∉ M := by
  classical
  let P : Finset G × Finset G → Prop := fun p => ↑p.1 ⊆ Y₁ ∧ ↑p.2 ⊆ Y₂ ∧ Good M ε₁ ε₂ p.1 p.2
  have hstep : ∀ p, P p → ∃ q, P q ∧ (∃ a ∉ p.1, q.1 = insert a p.1) ∧
      (∃ b ∉ p.2, q.2 = insert b p.2) := by
    rintro ⟨A, B⟩ ⟨hA, hB, hg⟩
    obtain ⟨a, haY, haA, b, hbY, hbB, hg'⟩ := step M hM h₁ h₂ hY₁ hY₂ A B hg
    refine ⟨(insert a A, insert b B), ⟨?_, ?_, hg'⟩, ⟨a, haA, rfl⟩, ⟨b, hbB, rfl⟩⟩
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact haY
      · exact hA hx
    · intro x hx
      rcases Finset.mem_insert.1 hx with rfl | hx
      · exact hbY
      · exact hB hx
  choose! f hfP hf1 hf2 using hstep
  let s : ℕ → Finset G × Finset G := fun n => f^[n] (∅, ∅)
  have hsucc : ∀ n, s (n + 1) = f (s n) := fun n => Function.iterate_succ_apply' _ _ _
  have hsP : ∀ n, P (s n) := by
    intro n
    induction n with
    | zero => exact ⟨by simp [s], by simp [s], by simp [s, Good]⟩
    | succ n ih => rw [hsucc]; exact hfP _ ih
  have mono1 : Monotone (fun n => (s n).1) := monotone_nat_of_le_succ fun n => by
    show (s n).1 ⊆ (s (n + 1)).1
    obtain ⟨a, -, ha⟩ := hf1 _ (hsP n)
    rw [hsucc, ha]; exact Finset.subset_insert _ _
  have mono2 : Monotone (fun n => (s n).2) := monotone_nat_of_le_succ fun n => by
    show (s n).2 ⊆ (s (n + 1)).2
    obtain ⟨b, -, hb⟩ := hf2 _ (hsP n)
    rw [hsucc, hb]; exact Finset.subset_insert _ _
  have card1 : ∀ n, (s n).1.card = n := by
    intro n
    induction n with
    | zero => simp [s]
    | succ n ih =>
      obtain ⟨a, ha, he⟩ := hf1 _ (hsP n)
      rw [hsucc, he, Finset.card_insert_of_notMem ha, ih]
  have card2 : ∀ n, (s n).2.card = n := by
    intro n
    induction n with
    | zero => simp [s]
    | succ n ih =>
      obtain ⟨b, hb, he⟩ := hf2 _ (hsP n)
      rw [hsucc, he, Finset.card_insert_of_notMem hb, ih]
  refine ⟨⋃ n, ↑(s n).1, Set.iUnion_subset fun n => (hsP n).1, ⋃ n, ↑(s n).2,
    Set.iUnion_subset fun n => (hsP n).2.1, infinite_of_card _ card1,
    infinite_of_card _ card2, ?_⟩
  intro z₁ hz₁ z₂ hz₂
  obtain ⟨n, hn⟩ := Set.mem_iUnion.1 hz₁
  obtain ⟨m, hm⟩ := Set.mem_iUnion.1 hz₂
  exact (hsP (max n m)).2.2 z₁ (mono1 (le_max_left n m) (Finset.mem_coe.1 hn))
    z₂ (mono2 (le_max_right n m) (Finset.mem_coe.1 hm))

variable {Q : Type*} [AddCommGroup Q]

/-- If `D` is a subgroup, the two-set cross condition holds for all signs. -/
theorem cross_of_subgroup (π : G →+ Q) (D : AddSubgroup Q) (E : Set G)
    (hE1 : (E \ π ⁻¹' D).Finite) (hE2 : ((π ⁻¹' D \ {0}) \ E).Finite)
    {ε₁ ε₂ : ℤ} (h₁ : ε₁ = 1 ∨ ε₁ = -1) (h₂ : ε₂ = 1 ∨ ε₂ = -1) : Cross2 E ε₁ ε₂ := by
  intro X₁ X₂ hX₁ hX₂ hi₁ hi₂
  obtain ⟨Z₁, hZ₁, Z₂, hZ₂, hz₁, hz₂, hz⟩ := avoid _ hE2 h₁ h₂ _ _ (hi₁.diff hE1) (hi₂.diff hE1)
  refine ⟨Z₁, fun x hx => (hZ₁ hx).1, Z₂, fun x hx => (hZ₂ hx).1, hz₁, hz₂, ?_⟩
  intro y₁ hy₁ y₂ hy₂
  have m₁ : π y₁ ∈ D := by
    by_contra h; exact (hZ₁ hy₁).2 ⟨hX₁ (hZ₁ hy₁).1, h⟩
  have m₂ : π y₂ ∈ D := by
    by_contra h; exact (hZ₂ hy₂).2 ⟨hX₂ (hZ₂ hy₂).1, h⟩
  have hS : π (ε₁ • y₁ + ε₂ • y₂) ∈ D := by
    rw [map_add, map_zsmul, map_zsmul]
    exact D.add_mem (D.zsmul_mem m₁ _) (D.zsmul_mem m₂ _)
  by_contra hn
  rw [Set.mem_insert_iff, not_or] at hn
  exact hz y₁ hy₁ y₂ hy₂ ⟨⟨hS, hn.1⟩, hn.2⟩

theorem fibre_infinite [Infinite G] [Finite Q] (π : G →+ Q) (hπ : Function.Surjective π)
    (a : Q) : (π ⁻¹' {a}).Infinite := by
  intro hfin
  apply Set.infinite_univ (α := G)
  have hU : (Set.univ : Set G) = ⋃ q : Q, π ⁻¹' {q} := by ext x; simp
  rw [hU]
  refine Set.finite_iUnion fun q => ?_
  obtain ⟨g, hg⟩ := hπ (q - a)
  have : π ⁻¹' {q} = (g + ·) '' (π ⁻¹' {a}) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image]
    constructor
    · intro hx; exact ⟨x - g, by simp [hx, hg], by abel⟩
    · rintro ⟨y, hy, rfl⟩; simp [hy, hg]
  rw [this]; exact hfin.image _

/-- The cross condition for the signs `+, -` forces `D` to be closed under differences. -/
theorem sub_mem_of_cross [Infinite G] [Finite Q] (π : G →+ Q) (hπ : Function.Surjective π)
    (D : Set Q) (E : Set G) (hE1 : (E \ π ⁻¹' D).Finite) (hE2 : ((π ⁻¹' D \ {0}) \ E).Finite)
    (hc : Cross2 E 1 (-1)) {a b : Q} (ha : a ∈ D) (hb : b ∈ D) : a - b ∈ D := by
  have hX : ∀ c ∈ D, (E ∩ π ⁻¹' {c}).Infinite := by
    intro c hc hfin
    apply fibre_infinite π hπ c
    refine ((hfin.union hE2).union (Set.finite_singleton (0 : G))).subset ?_
    intro x hx
    by_cases h0 : x = 0
    · exact Or.inr h0
    by_cases hxE : x ∈ E
    · exact Or.inl (Or.inl ⟨hxE, hx⟩)
    · refine Or.inl (Or.inr ⟨⟨?_, h0⟩, hxE⟩)
      simp only [Set.mem_preimage, Set.mem_singleton_iff] at hx
      simp only [Set.mem_preimage, hx]; exact hc
  obtain ⟨Y₁, hY₁, Y₂, hY₂, hi₁, hi₂, hy⟩ := hc _ _ Set.inter_subset_left Set.inter_subset_left
    (hX a ha) (hX b hb)
  obtain ⟨x, hx⟩ := hi₁.nonempty
  have hT : ((fun y => x - y) '' Y₂).Infinite := hi₂.image (sub_right_injective).injOn
  by_contra hab
  apply hT
  refine ((Set.finite_singleton (0 : G)).union hE1).subset ?_
  rintro z ⟨y, hyY, rfl⟩
  have hmem := hy x hx y hyY
  simp only [one_smul, neg_one_zsmul, ← sub_eq_add_neg] at hmem
  rcases (Set.mem_insert_iff.1 hmem) with h | h
  · exact Or.inl h
  · refine Or.inr ⟨h, ?_⟩
    have h1 := (hY₁ hx).2
    have h2 := (hY₂ hyY).2
    simp only [Set.mem_preimage, Set.mem_singleton_iff] at h1 h2 ⊢
    rw [map_sub, h1, h2]; exact hab

/-- The examples of `rem:periodicfinite` in `ZMod 6`. -/
theorem periodic_Z6 :
    (∀ a ∈ ({0, 2, 4} : Finset (ZMod 6)), ∀ b ∈ ({0, 2, 4} : Finset (ZMod 6)),
      a - b ∈ ({0, 2, 4} : Finset (ZMod 6))) ∧
    (1 : ZMod 6) - 5 ∉ ({0, 1, 5} : Finset (ZMod 6)) := by
  decide

end EightPeriodic
end PG
