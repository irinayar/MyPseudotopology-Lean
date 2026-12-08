import Mathlib
import LeanCheck.PGSixCross

/-!
# PGsix: unbounded gaps (Lean check of `prop:unboundedgaps`)

`T` a set of odd integers, `E = (2ℤ ∪ T) \ {0}`. If there are distinct `y i ∈ T` and `d i → ∞` such
that no element of `T` lies strictly between `y i - d i` and `y i` (or strictly between `y i` and
`y i + d i`), then `V_E` is not the vicinity filter of any pseudotopological group convergence on `ℤ`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

set_option autoImplicit false

open Set Filter

namespace PG
namespace GapsSix

/-- `E = (2ℤ ∪ T) \ {0}`. -/
def E (T : Set ℤ) : Set ℤ := ({n | n % 2 = 0} ∪ T) \ {0}

/-- The common argument: `X` is the set of the multiples `s * 2 (m+1)`, `s = ±1`. -/
theorem gaps_core {Conv : Filter ℤ → ℤ → Prop} (hC : IsPGConv Conv) {T : Set ℤ}
    (hT : ∀ t ∈ T, t % 2 = 1) (s : ℤ) (hs : s = 1 ∨ s = -1) (y d : ℕ → ℤ)
    (hy : Function.Injective y) (hyT : ∀ i, y i ∈ T) (hd : Tendsto d atTop atTop)
    (hgap : ∀ i (c : ℤ), 0 < c → c < d i → y i - s * c ∉ T) :
    ¬ CrossSix.IsVicinityOf Conv (E T) := by
  have hE0 : (0 : ℤ) ∉ E T := fun h => h.2 rfl
  have hX : (range fun m : ℕ => -s * (2 * ((m : ℤ) + 1))).Infinite := by
    refine infinite_range_of_injective fun m l h => ?_
    rcases hs with rfl | rfl <;> omega
  have hY : (range y).Infinite := infinite_range_of_injective hy
  have hXE : (range fun m : ℕ => -s * (2 * ((m : ℤ) + 1))) ⊆ E T := by
    rintro _ ⟨m, rfl⟩
    refine ⟨Or.inl ?_, ?_⟩
    · simp only [mem_ofPred_eq]; rcases hs with rfl | rfl <;> omega
    · simp only [mem_singleton_iff]; rcases hs with rfl | rfl <;> omega
  have hYE : range y ⊆ E T := by
    rintro _ ⟨i, rfl⟩
    have h1 := hT _ (hyT i)
    exact ⟨Or.inr (hyT i), by simp only [mem_singleton_iff]; omega⟩
  refine CrossSix.one_sided hC hE0 id (fun F hF => by simpa using hF) hXE hYE hX hY ?_
  rintro _ ⟨m, rfl⟩
  -- eventually `d i > 2 (m + 1)`
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hd.eventually_gt_atTop (2 * ((m : ℤ) + 1)))
  refine ((finite_Iio N).image y).subset ?_
  rintro _ ⟨⟨i, rfl⟩, hi⟩
  refine ⟨i, ?_, rfl⟩
  rw [mem_Iio]
  by_contra hiN
  push Not at hiN
  have hdi := hN i hiN
  have hnot := hgap i (2 * ((m : ℤ) + 1)) (by omega) hdi
  have hodd := hT _ (hyT i)
  apply hnot
  simp only [id] at hi
  rcases hi with h | ⟨h | h, -⟩
  · exfalso; rcases hs with rfl | rfl <;> omega
  · exfalso; simp only [mem_ofPred_eq] at h; rcases hs with rfl | rfl <;> omega
  · have : y i - s * (2 * ((m : ℤ) + 1)) = -s * (2 * ((m : ℤ) + 1)) + y i := by ring
    rw [this]; exact h

/-- **Proposition `prop:unboundedgaps`**, gaps below the `y i`. -/
theorem gaps_below {Conv : Filter ℤ → ℤ → Prop} (hC : IsPGConv Conv) {T : Set ℤ}
    (hT : ∀ t ∈ T, t % 2 = 1) (y d : ℕ → ℤ) (hy : Function.Injective y) (hyT : ∀ i, y i ∈ T)
    (hd : Tendsto d atTop atTop) (hgap : ∀ i, ∀ n ∈ T, ¬ (y i - d i < n ∧ n < y i)) :
    ¬ CrossSix.IsVicinityOf Conv (E T) :=
  gaps_core hC hT 1 (Or.inl rfl) y d hy hyT hd fun i c hc hcd hmem =>
    hgap i _ hmem ⟨by omega, by omega⟩

/-- **Proposition `prop:unboundedgaps`**, gaps above the `y i`. -/
theorem gaps_above {Conv : Filter ℤ → ℤ → Prop} (hC : IsPGConv Conv) {T : Set ℤ}
    (hT : ∀ t ∈ T, t % 2 = 1) (y d : ℕ → ℤ) (hy : Function.Injective y) (hyT : ∀ i, y i ∈ T)
    (hd : Tendsto d atTop atTop) (hgap : ∀ i, ∀ n ∈ T, ¬ (y i < n ∧ n < y i + d i)) :
    ¬ CrossSix.IsVicinityOf Conv (E T) :=
  gaps_core hC hT (-1) (Or.inr rfl) y d hy hyT hd fun i c hc hcd hmem =>
    hgap i _ hmem ⟨by omega, by omega⟩

end GapsSix
end PG
