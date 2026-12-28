import LeanCheck.PGEightPeriodic

/-!
# PGeight, Proposition `prop:periodicfinite` (a): the cross condition for every arity

`π : G →+ Q`, `D` a subgroup of `Q`, `E ⊆ G` with `E \ π⁻¹ D` and `(π⁻¹ D \ {0}) \ E` finite.

* `avoidK`: infinite sets `Y i` (finitely many, indexed by a nonempty finite type) contain
  infinite subsets `Z i` with no signed sum `∑ εᵢ zᵢ` in a given finite set `M`
  (the recursive choice of the proof).
* `crossK_of_subgroup`: the cross condition of Proposition 5.15 of PGsix holds for `E`
  for every finite nonempty index set and all signs.
* `subgroup_of_crossK`: the cross condition for two sets with the signs `+, -` (the case
  `ι = Fin 2`) makes `D` closed under differences, so the three statements of (a) are
  equivalent (`D` nonempty).

Not formalized: part (b) (it rests on Corollary 5.18 of PGsix).
-/

namespace PG
namespace EightPeriodicK

open PG.EightPeriodic

variable {G : Type*} [AddCommGroup G] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Families of finite sets with no signed sum in `M`. -/
def GoodK (M : Set G) (ε : ι → ℤ) (A : ι → Finset G) : Prop :=
  ∀ x : ι → G, (∀ i, x i ∈ A i) → ∑ i, ε i • x i ∉ M

theorem step1 [DecidableEq G] (M : Set G) (hM : M.Finite) (ε : ι → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (Y : ι → Set G) (hY : ∀ i, (Y i).Infinite)
    (A : ι → Finset G) (hg : GoodK M ε A) (j : ι) :
    ∃ a ∈ Y j, a ∉ A j ∧ GoodK M ε (Function.update A j (insert a (A j))) := by
  classical
  let B : ι → Finset G := Function.update A j {0}
  let Bad : Set G := ⋃ z ∈ (↑(Fintype.piFinset B) : Set (ι → G)),
    (fun m => ε j • (m - ∑ l ∈ Finset.univ.erase j, ε l • z l)) '' M
  have hBad : Bad.Finite := Set.Finite.biUnion (Finset.finite_toSet _) fun z _ => hM.image _
  obtain ⟨a, haY, haA⟩ := ((hY j).diff ((A j).finite_toSet.union hBad)).nonempty
  rw [Set.mem_union, not_or, Finset.mem_coe] at haA
  refine ⟨a, haY, haA.1, ?_⟩
  intro x hx hxM
  by_cases hxj : x j = a
  · apply haA.2
    let z : ι → G := Function.update x j 0
    have hz : z ∈ Fintype.piFinset B := by
      rw [Fintype.mem_piFinset]
      intro l
      by_cases hl : l = j
      · subst hl; simp [z, B]
      · have h := hx l
        simp only [z, B, Function.update_of_ne hl] at h ⊢
        exact h
    have hsum : ∑ i, ε i • x i = ε j • x j + ∑ l ∈ Finset.univ.erase j, ε l • z l := by
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
      congr 1
      refine Finset.sum_congr rfl fun l hl => ?_
      simp only [z, Function.update_of_ne (Finset.ne_of_mem_erase hl)]
    refine Set.mem_biUnion (Finset.mem_coe.2 hz) ⟨_, hxM, ?_⟩
    show ε j • (∑ i, ε i • x i - ∑ l ∈ Finset.univ.erase j, ε l • z l) = a
    rw [hsum, add_sub_cancel_right, smul_smul, hxj]
    rcases hε j with h | h <;> simp [h]
  · apply hg x _ hxM
    intro i
    by_cases hi : i = j
    · subst hi
      have h := hx i
      rw [Function.update_self] at h
      rcases Finset.mem_insert.1 h with h | h
      · exact absurd h hxj
      · exact h
    · have h := hx i
      rwa [Function.update_of_ne hi] at h

theorem stepT [DecidableEq G] (M : Set G) (hM : M.Finite) (ε : ι → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (Y : ι → Set G) (hY : ∀ i, (Y i).Infinite)
    (A : ι → Finset G) (hA : ∀ i, ↑(A i) ⊆ Y i) (hg : GoodK M ε A) (T : Finset ι) :
    ∃ A' : ι → Finset G, (∀ i, ↑(A' i) ⊆ Y i) ∧ GoodK M ε A' ∧
      ∀ i, (i ∈ T → ∃ a ∉ A i, A' i = insert a (A i)) ∧ (i ∉ T → A' i = A i) := by
  induction T using Finset.induction_on with
  | empty => exact ⟨A, hA, hg, fun i => ⟨fun h => absurd h (by simp), fun _ => rfl⟩⟩
  | insert j T hj ih =>
    obtain ⟨A'', hA'', hg'', h''⟩ := ih
    obtain ⟨a, haY, haA, hg'⟩ := step1 M hM ε hε Y hY A'' hg'' j
    refine ⟨Function.update A'' j (insert a (A'' j)), ?_, hg', fun i => ⟨?_, ?_⟩⟩
    · intro i
      by_cases hi : i = j
      · subst hi
        rw [Function.update_self]
        intro x hx
        rcases Finset.mem_insert.1 (Finset.mem_coe.1 hx) with rfl | hx
        · exact haY
        · exact hA'' i hx
      · rw [Function.update_of_ne hi]; exact hA'' i
    · intro hiT
      by_cases hi : i = j
      · subst hi
        have he : A'' i = A i := (h'' i).2 hj
        refine ⟨a, by rw [← he]; exact haA, ?_⟩
        rw [Function.update_self, he]
      · rw [Function.update_of_ne hi]
        exact (h'' i).1 ((Finset.mem_insert.1 hiT).resolve_left hi)
    · intro hiT
      have hi : i ≠ j := fun h => hiT (h ▸ Finset.mem_insert_self _ _)
      rw [Function.update_of_ne hi]
      exact (h'' i).2 fun h => hiT (Finset.mem_insert_of_mem h)

/-- Finitely many infinite sets contain infinite subsets with no signed sum in a finite `M`. -/
theorem avoidK [Nonempty ι] (M : Set G) (hM : M.Finite) (ε : ι → ℤ)
    (hε : ∀ i, ε i = 1 ∨ ε i = -1) (Y : ι → Set G) (hY : ∀ i, (Y i).Infinite) :
    ∃ Z : ι → Set G, (∀ i, Z i ⊆ Y i) ∧ (∀ i, (Z i).Infinite) ∧
      ∀ x : ι → G, (∀ i, x i ∈ Z i) → ∑ i, ε i • x i ∉ M := by
  classical
  let P : (ι → Finset G) → Prop := fun A => (∀ i, ↑(A i) ⊆ Y i) ∧ GoodK M ε A
  have hstep : ∀ A, P A → ∃ B, P B ∧ ∀ i, ∃ a ∉ A i, B i = insert a (A i) := by
    rintro A ⟨hA, hg⟩
    obtain ⟨B, hB, hgB, h⟩ := stepT M hM ε hε Y hY A hA hg Finset.univ
    exact ⟨B, ⟨hB, hgB⟩, fun i => (h i).1 (Finset.mem_univ i)⟩
  choose! f hfP hf using hstep
  let s : ℕ → ι → Finset G := fun n => f^[n] (fun _ => ∅)
  have hsucc : ∀ n, s (n + 1) = f (s n) := fun n => Function.iterate_succ_apply' _ _ _
  have hsP : ∀ n, P (s n) := by
    intro n
    induction n with
    | zero =>
      refine ⟨fun i => by simp [s], fun x hx => ?_⟩
      obtain ⟨i⟩ := ‹Nonempty ι›
      have h := hx i
      simp [s] at h
    | succ n ih => rw [hsucc]; exact hfP _ ih
  have mono : ∀ i, Monotone (fun n => s n i) := fun i => monotone_nat_of_le_succ fun n => by
    show s n i ⊆ s (n + 1) i
    obtain ⟨a, -, ha⟩ := hf _ (hsP n) i
    rw [hsucc, ha]; exact Finset.subset_insert _ _
  have card : ∀ i n, (s n i).card = n := by
    intro i n
    induction n with
    | zero => simp [s]
    | succ n ih =>
      obtain ⟨a, ha, he⟩ := hf _ (hsP n) i
      rw [hsucc, he, Finset.card_insert_of_notMem ha, ih]
  refine ⟨fun i => ⋃ n, ↑(s n i), fun i => Set.iUnion_subset fun n => (hsP n).1 i,
    fun i => infinite_of_card _ (card i), ?_⟩
  intro x hx
  choose n hn using fun i => Set.mem_iUnion.1 (hx i)
  let N := Finset.univ.sup n
  exact (hsP N).2 x fun i =>
    mono i (Finset.le_sup (Finset.mem_univ i)) (Finset.mem_coe.1 (hn i))

/-- The cross condition (Proposition 5.15 of PGsix) for the family indexed by `ι`. -/
def CrossK (E : Set G) (ε : ι → ℤ) : Prop :=
  ∀ X : ι → Set G, (∀ i, X i ⊆ E) → (∀ i, (X i).Infinite) →
    ∃ Z : ι → Set G, (∀ i, Z i ⊆ X i) ∧ (∀ i, (Z i).Infinite) ∧
      ∀ x : ι → G, (∀ i, x i ∈ Z i) → ∑ i, ε i • x i ∈ insert 0 E

variable {Q : Type*} [AddCommGroup Q]

/-- If `D` is a subgroup, the cross condition holds for every arity and all signs. -/
theorem crossK_of_subgroup [Nonempty ι] (π : G →+ Q) (D : AddSubgroup Q) (E : Set G)
    (hE1 : (E \ π ⁻¹' D).Finite) (hE2 : ((π ⁻¹' D \ {0}) \ E).Finite)
    (ε : ι → ℤ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) : CrossK E ε := by
  intro X hX hi
  obtain ⟨Z, hZ, hZi, hz⟩ := avoidK _ hE2 ε hε (fun i => X i \ (E \ π ⁻¹' D))
    fun i => (hi i).diff hE1
  refine ⟨Z, fun i x hx => (hZ i hx).1, hZi, ?_⟩
  intro x hx
  have m : ∀ i, π (x i) ∈ D := fun i => by
    by_contra h; exact (hZ i (hx i)).2 ⟨hX i (hZ i (hx i)).1, h⟩
  have hS : π (∑ i, ε i • x i) ∈ D := by
    rw [map_sum]
    exact D.sum_mem fun i _ => by rw [map_zsmul]; exact D.zsmul_mem (m i) _
  by_contra hn
  rw [Set.mem_insert_iff, not_or] at hn
  exact hz x hx ⟨⟨hS, hn.1⟩, hn.2⟩

/-- The case `Fin 2` with the signs `+, -` is the two-set condition `Cross2 E 1 (-1)`. -/
theorem cross2_of_crossK (E : Set G) (h : CrossK E ![(1 : ℤ), -1]) : Cross2 E 1 (-1) := by
  intro X₁ X₂ h₁ h₂ i₁ i₂
  obtain ⟨Z, hZ, hZi, hz⟩ := h ![X₁, X₂] (fun i => by fin_cases i <;> assumption)
    (fun i => by fin_cases i <;> assumption)
  refine ⟨Z 0, hZ 0, Z 1, hZ 1, hZi 0, hZi 1, fun y₁ hy₁ y₂ hy₂ => ?_⟩
  have := hz ![y₁, y₂] (fun i => by fin_cases i <;> assumption)
  simpa [Fin.sum_univ_two] using this

/-- Prop. `prop:periodicfinite` (a), converse: the `Fin 2` case with signs `+, -` forces `D`
to be closed under differences. -/
theorem subgroup_of_crossK [Infinite G] [Finite Q] (π : G →+ Q) (hπ : Function.Surjective π)
    (D : Set Q) (E : Set G) (hE1 : (E \ π ⁻¹' D).Finite) (hE2 : ((π ⁻¹' D \ {0}) \ E).Finite)
    (hc : CrossK E ![(1 : ℤ), -1]) {a b : Q} (ha : a ∈ D) (hb : b ∈ D) : a - b ∈ D :=
  sub_mem_of_cross π hπ D E hE1 hE2 (cross2_of_crossK E hc) ha hb

end EightPeriodicK
end PG
