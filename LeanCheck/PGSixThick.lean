import Mathlib
import LeanCheck.PGSixBlocks

/-!
# PGsix: finite modifications of `E`, and Example `ex:thickblocks` (Lean check)

* `isVicinityOf_congr`: if `E` and `E'` differ by finite sets, `V_E` and `V_{E'}` coincide, so one is
  a vicinity filter exactly when the other is.
* `thick_blocks`: `T` the odd integers `n` with `k! ≤ |n| ≤ 2 k!` for some `k ≥ 1`, `E = (2ℤ ∪ T) \ {0}`:
  `V_E` is not the vicinity filter of any pseudotopological group convergence on `ℤ`. It follows from
  `lacunary_blocks` with `a k = (k+4)! + 1`, `b k = 2 (k+4)! - 1`, after a finite modification.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

set_option autoImplicit false

open Set

namespace PG
namespace ThickSix

/-- A finite modification of `E` does not change `V_E`. -/
theorem isVicinityOf_congr {G : Type*} [AddCommGroup G] {Conv : Filter G → G → Prop} {E E' : Set G}
    (h1 : (E \ E').Finite) (h2 : (E' \ E).Finite) :
    CrossSix.IsVicinityOf Conv E ↔ CrossSix.IsVicinityOf Conv E' := by
  have key : ∀ {E E' : Set G}, (E \ E').Finite → ∀ A : Set G, (E' \ A).Finite → (E \ A).Finite :=
    fun {E E'} h A hA => (hA.union h).subset fun x hx => by
      by_cases hx' : x ∈ E'
      · exact Or.inl ⟨hx', hx.2⟩
      · exact Or.inr ⟨hx.1, hx'⟩
  constructor
  · intro hV A
    rw [← hV A]
    exact ⟨fun ⟨h0, hf⟩ => ⟨h0, key h1 A hf⟩, fun ⟨h0, hf⟩ => ⟨h0, key h2 A hf⟩⟩
  · intro hV A
    rw [← hV A]
    exact ⟨fun ⟨h0, hf⟩ => ⟨h0, key h2 A hf⟩, fun ⟨h0, hf⟩ => ⟨h0, key h1 A hf⟩⟩

/-- The odd integers in the blocks `[k!, 2 k!]`, `k ≥ 1`. -/
def Tth : Set ℤ := {n | n % 2 = 1 ∧ ∃ k : ℕ, 1 ≤ k ∧ (k.factorial : ℤ) ≤ |n| ∧ |n| ≤ 2 * k.factorial}

/-- `E = (2ℤ ∪ T) \ {0}` for the thick blocks. -/
def Eth : Set ℤ := ({n | n % 2 = 0} ∪ Tth) \ {0}

/-- The shifted blocks used with `lacunary_blocks`. -/
def a (k : ℕ) : ℤ := ((k + 4).factorial : ℤ) + 1
/-- The shifted blocks used with `lacunary_blocks`. -/
def b (k : ℕ) : ℤ := 2 * ((k + 4).factorial : ℤ) - 1

theorem fact_even (m : ℕ) : ∃ c : ℤ, ((m + 4).factorial : ℤ) = 2 * c := by
  obtain ⟨c, hc⟩ := Nat.dvd_factorial (by norm_num : 0 < 2) (by omega : 2 ≤ m + 4)
  exact ⟨c, by exact_mod_cast hc⟩

theorem fact_ge (m : ℕ) : (24 : ℤ) ≤ ((m + 4).factorial : ℤ) := by
  have h : (4 : ℕ).factorial ≤ (m + 4).factorial := Nat.factorial_le (by omega)
  have h4 : (4 : ℕ).factorial = 24 := by decide
  rw [h4] at h
  exact_mod_cast h

theorem abs_odd {n : ℤ} (hn : n % 2 = 1) : |n| % 2 = 1 := by
  rcases abs_cases n with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h] <;> omega

theorem E_sub : BlocksSix.E a b \ Eth = ∅ := by
  ext n
  simp only [mem_sdiff, mem_empty_iff_false, iff_false, not_and, not_not]
  rintro ⟨hn | ⟨hodd, k, h1, h2⟩, hn0⟩
  · exact ⟨Or.inl hn, hn0⟩
  · refine ⟨Or.inr ⟨hodd, k + 4, by omega, ?_, ?_⟩, hn0⟩
    · simp only [a] at h1; omega
    · simp only [b] at h2; omega

theorem Eth_sub : (Eth \ BlocksSix.E a b) ⊆ Icc (-12) 12 := by
  rintro n ⟨⟨hn, hn0⟩, hnot⟩
  rcases hn with hn | ⟨hodd, k, hk1, h1, h2⟩
  · exact absurd ⟨Or.inl hn, hn0⟩ hnot
  · by_cases hk : 4 ≤ k
    · exfalso
      obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
      obtain ⟨c, hc⟩ := fact_even m
      have hab := abs_odd hodd
      apply hnot
      refine ⟨Or.inr ⟨hodd, m, ?_, ?_⟩, hn0⟩
      · simp only [a]; rw [hc] at h1 ⊢; omega
      · simp only [b]; rw [hc] at h2 ⊢; omega
    · have hk3 : k ≤ 3 := by omega
      have hf : (k.factorial : ℤ) ≤ 6 := by
        have := Nat.factorial_le hk3
        have h3 : (3 : ℕ).factorial = 6 := by decide
        rw [h3] at this
        exact_mod_cast this
      have h12 : |n| ≤ 12 := by omega
      rw [abs_le] at h12
      exact ⟨by omega, by omega⟩

/-- **Example `ex:thickblocks`.** -/
theorem thick_blocks {Conv : Filter ℤ → ℤ → Prop} (hC : IsPGConv Conv) :
    ¬ CrossSix.IsVicinityOf Conv Eth := by
  rw [← isVicinityOf_congr (E := BlocksSix.E a b) (E' := Eth)
    (by rw [E_sub]; exact finite_empty) ((finite_Icc (-12 : ℤ) 12).subset Eth_sub)]
  refine BlocksSix.lacunary_blocks (a := a) (b := b) ?_ ?_ ?_ ?_ ?_ hC
  · intro k; obtain ⟨c, hc⟩ := fact_even k; simp only [a]; rw [hc]; omega
  · intro k; obtain ⟨c, hc⟩ := fact_even k; simp only [b]; rw [hc]; omega
  · simp only [a]; have := fact_ge 0; omega
  · intro k; simp only [a, b]; have := fact_ge k; omega
  · intro k
    simp only [a, b]
    have hs : (((k + 1) + 4).factorial : ℤ) = ((k + 5 : ℕ) : ℤ) * ((k + 4).factorial : ℤ) := by
      rw [show (k + 1) + 4 = (k + 4) + 1 by omega, Nat.factorial_succ]; push_cast; ring
    rw [hs]
    have := fact_ge k
    have hk : (0 : ℤ) ≤ (k : ℤ) := by positivity
    push_cast
    nlinarith

end ThickSix
end PG
