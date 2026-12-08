import Mathlib
import LeanCheck.PGSixCross

/-!
# PGsix: lacunary blocks of odd integers (Lean check of `prop:lacunaryblocks`)

Odd positive integers `a 0 ≤ b 0 < a 1 ≤ b 1 < ⋯` with `a (k+1) > a k + 2 * b k`. `T` is the set of
the odd integers `n` with `a k ≤ |n| ≤ b k` for some `k`, and `E = (2ℤ ∪ T) \ {0}`. For every
pseudotopological group convergence on `ℤ`, `V_E` is not its vicinity filter. The lengths of the
blocks are arbitrary.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

set_option autoImplicit false

open Set

namespace PG
namespace BlocksSix

/-- The odd integers in the blocks. -/
def T (a b : ℕ → ℤ) : Set ℤ := {n | n % 2 = 1 ∧ ∃ k, a k ≤ |n| ∧ |n| ≤ b k}

/-- `E = (2ℤ ∪ T) \ {0}`. -/
def E (a b : ℕ → ℤ) : Set ℤ := ({n | n % 2 = 0} ∪ T a b) \ {0}

section
variable {a b : ℕ → ℤ} (ha : ∀ k, a k % 2 = 1) (hb : ∀ k, b k % 2 = 1) (h0 : 0 < a 0)
  (hab : ∀ k, a k ≤ b k) (hgap : ∀ k, a k + 2 * b k < a (k + 1))
include h0 hab hgap

theorem a_pos : ∀ k, 0 < a k := by
  intro k
  induction k with
  | zero => exact h0
  | succ k ih => have := hab k; have := hgap k; omega

theorem a_strictMono : StrictMono a :=
  strictMono_nat_of_lt_succ fun k => by
    have := a_pos h0 hab hgap k; have := hab k; have := hgap k; omega

theorem b_mono : Monotone b :=
  monotone_nat_of_le_succ fun k => by
    have := a_pos h0 hab hgap k; have := hab (k + 1); have := hab k; have := hgap k; omega

/-- An integer strictly between `b k` and `a (k+1)` in absolute value is not in `T`. -/
theorem not_mem_T_of_gap {s : ℤ} (k : ℕ) (h1 : b k < |s|) (h2 : |s| < a (k + 1)) :
    s ∉ T a b := by
  rintro ⟨-, m, hm1, hm2⟩
  rcases le_or_gt m k with hmk | hmk
  · have := b_mono h0 hab hgap hmk; omega
  · have := (a_strictMono h0 hab hgap).monotone (show k + 1 ≤ m by omega); omega

include ha hb

/-- The key computation: for `j ≠ k` the sum `-(a k + b k) + a j` is not in `E ∪ {0}`. -/
theorem off_diagonal {j k : ℕ} (hjk : j ≠ k) : -(a k + b k) + a j ∉ insert 0 (E a b) := by
  have hak := ha k; have hbk := hb k; have haj := ha j
  have hodd : (-(a k + b k) + a j) % 2 = 1 := by omega
  rintro (h | ⟨h | h, -⟩)
  · rw [h] at hodd; simp at hodd
  · simp only [mem_ofPred_eq] at h; omega
  · rcases lt_or_gt_of_ne hjk with hlt | hgt
    · -- j < k
      have hajk := a_strictMono h0 hab hgap hlt
      have hneg : -(a k + b k) + a j < 0 := by have := a_pos h0 hab hgap j; have := hab k; omega
      refine not_mem_T_of_gap h0 hab hgap k ?_ ?_ h
      · rw [abs_of_neg hneg]; omega
      · rw [abs_of_neg hneg]; have := hgap k; have := a_pos h0 hab hgap j; have := a_pos h0 hab hgap k; have := hab k; omega
    · -- j > k: write j = i + 1 with k ≤ i
      obtain ⟨i, rfl⟩ : ∃ i, j = i + 1 := ⟨j - 1, by omega⟩
      have hki : k ≤ i := by omega
      have ha' := (a_strictMono h0 hab hgap).monotone hki
      have hb' := b_mono h0 hab hgap hki
      have hgi := hgap i
      have hpos : 0 < -(a k + b k) + a (i + 1) := by have := hab i; have := a_pos h0 hab hgap i; omega
      refine not_mem_T_of_gap h0 hab hgap i ?_ ?_ h
      · rw [abs_of_pos hpos]; omega
      · rw [abs_of_pos hpos]; have := a_pos h0 hab hgap k; have := hab k; omega

/-- **Proposition `prop:lacunaryblocks`.** -/
theorem lacunary_blocks {Conv : Filter ℤ → ℤ → Prop} (hC : IsPGConv Conv) :
    ¬ CrossSix.IsVicinityOf Conv (E a b) := by
  have hE0 : (0 : ℤ) ∉ E a b := fun h => h.2 rfl
  have hsm := a_strictMono h0 hab hgap
  have hX : (range fun k => -(a k + b k)).Infinite := by
    refine infinite_range_of_injective fun k l hkl => ?_
    simp only [neg_inj] at hkl
    by_contra hne
    rcases lt_or_gt_of_ne hne with h | h
    · have := hsm h; have := b_mono h0 hab hgap h.le; omega
    · have := hsm h; have := b_mono h0 hab hgap h.le; omega
  have hY : (range a).Infinite := infinite_range_of_injective hsm.injective
  have hXE : (range fun k => -(a k + b k)) ⊆ E a b := by
    rintro _ ⟨k, rfl⟩
    have := ha k; have := hb k; have := a_pos h0 hab hgap k; have := hab k
    refine ⟨Or.inl (by simp only [mem_ofPred_eq]; omega), ?_⟩
    simp only [mem_singleton_iff]; omega
  have hYE : range a ⊆ E a b := by
    rintro _ ⟨j, rfl⟩
    have hp := a_pos h0 hab hgap j
    refine ⟨Or.inr ⟨ha j, j, ?_, ?_⟩, ?_⟩
    · rw [abs_of_pos hp]
    · rw [abs_of_pos hp]; exact hab j
    · simp only [mem_singleton_iff]; omega
  refine CrossSix.one_sided hC hE0 id (fun F hF => by simpa using hF) hXE hYE hX hY ?_
  rintro _ ⟨k, rfl⟩
  refine (finite_singleton (a k)).subset ?_
  rintro _ ⟨⟨j, rfl⟩, hj⟩
  rw [mem_singleton_iff]
  by_contra hne
  have hjk : j ≠ k := fun h => hne (by rw [h])
  exact off_diagonal ha hb h0 hab hgap hjk hj

end

end BlocksSix
end PG
