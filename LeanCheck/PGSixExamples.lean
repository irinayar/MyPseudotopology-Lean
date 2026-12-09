import Mathlib
import LeanCheck.PGSixCross
import LeanCheck.PGSixGaps

/-!
# PGsix: Examples `ex:densityone` and `ex:thuemorse` (Lean check of the failure of `V_E`)

* `density_one`: `T` the odd integers outside the intervals `±[2^k + 1 - 2k, 2^k + 1)`, `k ≥ 4`;
  `V_E` with `E = (2ℤ ∪ T) \ {0}` is not the vicinity filter of any PG convergence on `ℤ`
  (from `gaps_below` with `y i = 2^(i+4) + 1`, `d i = 2 (i+4)`).
* `thue_morse`: `T` the odd integers `n` for which the binary expansion of `|n|` has an even number
  of ones; `V_E` is not the vicinity filter of any PG convergence on `ℤ` (from `one_sided` with
  `x i = 2^(2i+2)`, `y j = 2^(2j+3) + 1`).

The properties of these sets that show that the earlier criteria do not apply (density one; symmetry,
syndeticity and Bohr density of the Thue-Morse set) are not formalized.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

set_option autoImplicit false

open Set Filter

namespace PG
namespace ExamplesSix

/-! ## Example `ex:densityone` -/

/-- The odd integers outside the intervals `±[2^k + 1 - 2k, 2^k + 1)`, `k ≥ 4`. -/
def Tdo : Set ℤ :=
  {n | n % 2 = 1 ∧ ∀ k : ℕ, 4 ≤ k → ¬ ((2 : ℤ) ^ k + 1 - 2 * k ≤ |n| ∧ |n| < (2 : ℤ) ^ k + 1)}

theorem two_mul_lt_pow (m : ℕ) : (2 : ℤ) * ((m : ℤ) + 5) < (2 : ℤ) ^ (m + 4) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    rw [pow_succ]
    push_cast
    have : (0 : ℤ) < 2 ^ (m + 4) := by positivity
    nlinarith

theorem pow_ge (k : ℕ) (hk : 4 ≤ k) : (2 : ℤ) * k + 1 < (2 : ℤ) ^ k := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 4 := ⟨k - 4, by omega⟩
  rcases m with _ | m
  · norm_num
  · have := two_mul_lt_pow m
    have h2 : (2 : ℤ) ^ (m + 1 + 4) = 2 * 2 ^ (m + 4) := by
      rw [show m + 1 + 4 = (m + 4) + 1 by omega, pow_succ]; ring
    push_cast at this ⊢
    rw [h2]
    linarith

theorem pow_mono {a b : ℕ} (h : a ≤ b) : (2 : ℤ) ^ a ≤ (2 : ℤ) ^ b :=
  pow_le_pow_right₀ (by norm_num) h

theorem density_one {Conv : Filter ℤ → ℤ → Prop} (hC : IsPGConv Conv) :
    ¬ CrossSix.IsVicinityOf Conv (GapsSix.E Tdo) := by
  refine GapsSix.gaps_below hC (fun t ht => ht.1) (fun i => (2 : ℤ) ^ (i + 4) + 1)
    (fun i => 2 * ((i : ℤ) + 4)) ?_ ?_ ?_ ?_
  · -- injective
    intro i j h
    simp only [add_left_inj] at h
    exact Nat.add_right_cancel (Nat.pow_right_injective (le_refl 2) (by exact_mod_cast h))
  · -- y i ∈ T
    intro i
    have hp : (0 : ℤ) < 2 ^ (i + 4) := by positivity
    have hev : (2 : ℤ) ^ (i + 4) = 2 * 2 ^ (i + 3) := by rw [show i + 4 = (i + 3) + 1 by omega, pow_succ]; ring
    refine ⟨by omega, fun k hk ⟨h1, h2⟩ => ?_⟩
    rw [abs_of_pos (by omega)] at h1 h2
    rcases le_or_gt k (i + 4) with hki | hki
    · have := pow_mono hki; omega
    · obtain ⟨m, rfl⟩ : ∃ m, k = i + 5 + m := ⟨k - (i + 5), by omega⟩
      -- 2^k = 2 * 2^(k-1), 2^(k-1) > 2k, and 2^(i+4) ≤ 2^(k-1)
      have e : (2 : ℤ) ^ (i + 5 + m) = 2 * 2 ^ (i + m + 4) := by
        rw [show i + 5 + m = (i + m + 4) + 1 by omega, pow_succ]; ring
      have hA := two_mul_lt_pow (i + m)
      have hP : (2 : ℤ) ^ (i + 4) ≤ 2 ^ (i + m + 4) := pow_mono (by omega)
      rw [e] at h1
      push_cast at h1 hA
      linarith
  · -- d → ∞
    refine Filter.tendsto_atTop_atTop.2 fun b => ⟨b.toNat, fun i hi => ?_⟩
    have : (b.toNat : ℤ) ≤ i := by exact_mod_cast hi
    omega
  · -- the gaps
    intro i n hn ⟨h1, h2⟩
    have hk := pow_ge (i + 4) (by omega)
    push_cast at hk
    have hpos : 0 < n := by omega
    apply hn.2 (i + 4) (by omega)
    rw [abs_of_pos hpos]
    push_cast
    constructor <;> omega

/-! ## Example `ex:thuemorse` -/

/-- The number of ones in the binary expansion of `n`. -/
def wt (n : ℕ) : ℕ := n.bitIndices.length

/-- The odd integers `n` such that `|n|` has an even number of binary ones. -/
def Ttm : Set ℤ := {n | n % 2 = 1 ∧ wt n.natAbs % 2 = 0}

theorem wt_two (b : ℕ) (hb : 0 < b) : wt (1 + 2 ^ b) = 2 := by
  have h := Nat.bitIndices_sum_map_two_pow (L := [0, b])
    (List.sortedLT_iff_pairwise.2 (by simp; omega))
  simp at h
  simp [wt, h]

theorem wt_three (a b : ℕ) (ha : 0 < a) (hab : a < b) : wt (1 + (2 ^ a + 2 ^ b)) = 3 := by
  have h := Nat.bitIndices_sum_map_two_pow (L := [0, a, b])
    (List.sortedLT_iff_pairwise.2 (by simp; omega))
  simp at h
  simp [wt, h]

theorem thue_morse {Conv : Filter ℤ → ℤ → Prop} (hC : IsPGConv Conv) :
    ¬ CrossSix.IsVicinityOf Conv (GapsSix.E Ttm) := by
  have hE0 : (0 : ℤ) ∉ GapsSix.E Ttm := fun h => h.2 rfl
  let x : ℕ → ℤ := fun i => ((2 ^ (2 * i + 2) : ℕ) : ℤ)
  let y : ℕ → ℤ := fun j => ((1 + 2 ^ (2 * j + 3) : ℕ) : ℤ)
  have hpow : Function.Injective (fun n : ℕ => 2 ^ n) := Nat.pow_right_injective (le_refl 2)
  have hx : Function.Injective x := fun i j h => by
    have := hpow (Nat.cast_injective h); omega
  have hy : Function.Injective y := fun i j h => by
    have h' : 1 + 2 ^ (2 * i + 3) = 1 + 2 ^ (2 * j + 3) := Nat.cast_injective h
    have := hpow (Nat.add_left_cancel h'); omega
  have evx : ∀ i, (2 : ℕ) ^ (2 * i + 2) = 2 * 2 ^ (2 * i + 1) := fun i => by
    rw [show 2 * i + 2 = (2 * i + 1) + 1 by omega, pow_succ]; ring
  have evy : ∀ j, (2 : ℕ) ^ (2 * j + 3) = 2 * 2 ^ (2 * j + 2) := fun j => by
    rw [show 2 * j + 3 = (2 * j + 2) + 1 by omega, pow_succ]; ring
  have hXE : range x ⊆ GapsSix.E Ttm := by
    rintro _ ⟨i, rfl⟩
    have := evx i
    have hp : 0 < 2 ^ (2 * i + 1) := by positivity
    refine ⟨Or.inl ?_, ?_⟩
    · simp only [mem_ofPred_eq, x]; omega
    · simp only [mem_singleton_iff, x]; omega
  have hYE : range y ⊆ GapsSix.E Ttm := by
    rintro _ ⟨j, rfl⟩
    have := evy j
    refine ⟨Or.inr ⟨?_, ?_⟩, ?_⟩
    · simp only [y]; omega
    · simp only [y, Int.natAbs_natCast, wt_two (2 * j + 3) (by omega)]
    · simp only [mem_singleton_iff, y]; omega
  refine CrossSix.one_sided hC hE0 id (fun F hF => by simpa using hF) hXE hYE
    (infinite_range_of_injective hx) (infinite_range_of_injective hy) ?_
  rintro _ ⟨i, rfl⟩
  refine ((Finset.range (i + 1)).finite_toSet.image y).subset ?_
  rintro _ ⟨⟨j, rfl⟩, hj⟩
  refine ⟨j, ?_, rfl⟩
  simp only [Finset.coe_range, mem_Iio]
  by_contra hji
  apply (show x i + y j ∉ insert 0 (GapsSix.E Ttm) from ?_) (by simpa using hj)
  have hsum : x i + y j = ((1 + (2 ^ (2 * i + 2) + 2 ^ (2 * j + 3)) : ℕ) : ℤ) := by
    simp only [x, y]; push_cast; ring
  have hw := wt_three (2 * i + 2) (2 * j + 3) (by omega) (by omega)
  have h1 := evx i
  have h2 := evy j
  rw [hsum]
  rintro (h | ⟨h | h, -⟩)
  · omega
  · simp only [mem_ofPred_eq] at h; omega
  · have := h.2
    rw [Int.natAbs_natCast, hw] at this
    omega

end ExamplesSix
end PG
