import Mathlib.Data.Finset.Card
import Lean.Elab.Tactic.Omega

/-! # Finite coverings by levels: shared combinatorial definitions -/

namespace PVG
namespace Three

/-- A covering with at most `2^(i-r)` sets at each level `r < i ≤ c`. -/
def LevelCov (good : ℕ → Finset ℕ → Prop) (r c : ℕ) (B : Finset ℕ) : Prop :=
  ∃ E : ℕ → Finset (Finset ℕ),
    (∀ i e, e ∈ E i → r < i ∧ i ≤ c ∧ good i e) ∧
    (∀ i, (E i).card ≤ 2 ^ (i - r)) ∧
    ∀ p ∈ B, ∃ i e, e ∈ E i ∧ p ∈ e

lemma levelCov_empty (good : ℕ → Finset ℕ → Prop) (r c : ℕ) :
    LevelCov good r c ∅ := by
  exact ⟨fun _ => ∅, by simp, by simp, by simp⟩

lemma levelCov_mono {good : ℕ → Finset ℕ → Prop} {r r' c : ℕ}
    {B B' : Finset ℕ} (hr : r ≤ r') (hB : B' ⊆ B)
    (hc : LevelCov good r' c B) : LevelCov good r c B' := by
  obtain ⟨E, hgood, hcard, hcover⟩ := hc
  refine ⟨E, fun i e he => ?_, fun i => ?_, fun p hp => hcover p (hB hp)⟩
  · obtain ⟨hi, hic, hegood⟩ := hgood i e he
    exact ⟨lt_of_le_of_lt hr hi, hic, hegood⟩
  · exact (hcard i).trans (Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_left hr i))

lemma levelCov_union_step {good : ℕ → Finset ℕ → Prop} {r c : ℕ}
    {B B' : Finset ℕ} (hc : LevelCov good (r + 1) c B)
    (hc' : LevelCov good (r + 1) c B') : LevelCov good r c (B ∪ B') := by
  classical
  obtain ⟨E, hgood, hcard, hcover⟩ := hc
  obtain ⟨E', hgood', hcard', hcover'⟩ := hc'
  refine ⟨fun i => E i ∪ E' i, ?_, ?_, ?_⟩
  · intro i e he
    rcases Finset.mem_union.1 he with he | he
    · obtain ⟨hi, hic, hg⟩ := hgood i e he
      exact ⟨by omega, hic, hg⟩
    · obtain ⟨hi, hic, hg⟩ := hgood' i e he
      exact ⟨by omega, hic, hg⟩
  · intro i
    by_cases hi : r + 1 < i
    · have he : i - r = (i - (r + 1)) + 1 := by omega
      calc (E i ∪ E' i).card ≤ (E i).card + (E' i).card := Finset.card_union_le _ _
        _ ≤ 2 ^ (i - (r + 1)) + 2 ^ (i - (r + 1)) := Nat.add_le_add (hcard i) (hcard' i)
        _ = 2 ^ (i - r) := by rw [he, Nat.pow_succ]; omega
    · have he : E i = ∅ := Finset.eq_empty_of_forall_notMem fun e he => hi (hgood i e he).1
      have he' : E' i = ∅ := Finset.eq_empty_of_forall_notMem fun e he => hi (hgood' i e he).1
      simp [he, he']
  · intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · obtain ⟨i, e, he, hpe⟩ := hcover p hp
      exact ⟨i, e, Finset.mem_union_left _ he, hpe⟩
    · obtain ⟨i, e, he, hpe⟩ := hcover' p hp
      exact ⟨i, e, Finset.mem_union_right _ he, hpe⟩

/-- Two good sets fit at level `r+1`, where precisely two slots are available. -/
lemma levelCov_pair {good : ℕ → Finset ℕ → Prop} {r c : ℕ}
    {B B' : Finset ℕ} (hc : r + 1 ≤ c) (hB : good (r + 1) B)
    (hB' : good (r + 1) B') : LevelCov good r c (B ∪ B') := by
  classical
  refine ⟨fun i => if i = r + 1 then {B, B'} else ∅, ?_, ?_, ?_⟩
  · intro i e he
    by_cases hi : i = r + 1
    · subst i
      simp only [↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at he
      refine ⟨by omega, hc, ?_⟩
      rcases he with rfl | rfl
      exacts [hB, hB']
    · simp [hi] at he
  · intro i
    by_cases hi : i = r + 1
    · subst i
      simp only [↓reduceIte, Nat.add_sub_cancel_left, Nat.pow_one]
      exact Finset.card_le_two
    · simp [hi]
  · intro p hp
    rcases Finset.mem_union.1 hp with hp | hp
    · exact ⟨r + 1, B, by simp, hp⟩
    · exact ⟨r + 1, B', by simp, hp⟩


end Three
end PVG
