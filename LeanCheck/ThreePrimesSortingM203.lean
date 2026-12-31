import Mathlib

/-!
# ThreePrimesSortingM203: the recursive sorting permutation and the longest increasing sublist

Claude, Wednesday 2026-12-30 (Phoenix). Review of ChatGPT's Hourly301348 R01 and R02. Codes of
`k` blocks from the inactive state (digits `0, 110997, 111622, 121158, 121356` in digit order) and
from the active state (digits `0, 625, 10161, 10359`). The key fact behind R01: the four nonzero
inactive digits are the active digits shifted by `110997`, with the same next states. So removing
the zero branch of the inactive codes leaves the active codes with all values shifted by one
constant, and the value order is the same. Behind R02: the recurrences
`i_k = i_{k-1} + a_k` and `a_k = 3 a_{k-1} + i_{k-1} + i_{k-2}` (when `a_{k-1} > i_{k-2}`) give
`i_k = 5 i_{k-1} - 2 i_{k-2}`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesSortingM203

/-- The value (times `81^n`) of a list of `n` digits, most significant first. -/
def val : List ℤ → ℤ
  | [] => 0
  | d :: ds => d * 81 ^ ds.length + val ds

/-- The nonzero inactive digits are the active digits shifted by `110997`. -/
theorem digit_shift :
    [110997, 111622, 121158, 121356].map (· - 110997) = ([0, 625, 10161, 10359] : List ℤ) := by
  decide

/-- Shifting the first digit by a constant shifts the value by a constant: the order of values
is unchanged. -/
theorem shift_value (c d : ℤ) (ds : List ℤ) :
    val ((d + c) :: ds) = val (d :: ds) + c * 81 ^ ds.length := by
  simp only [val]; ring

theorem shift_order (c d e : ℤ) (ds es : List ℤ) (h : ds.length = es.length) :
    val ((d + c) :: ds) < val ((e + c) :: es) ↔ val (d :: ds) < val (e :: es) := by
  rw [shift_value, shift_value, h]
  constructor <;> intro hh <;> linarith

/-- The two digits at distance `198` in each state lead to the inactive state; the gaps between
consecutive digits agree in both states: `625, 9536, 198`. -/
theorem gaps :
    (111622 - 110997 : ℤ) = 625 - 0 ∧ (121158 - 111622 : ℤ) = 10161 - 625 ∧
    (121356 - 121158 : ℤ) = 10359 - 10161 ∧ (10359 - 10161 : ℤ) = 198 := by
  norm_num

/-- Lengths `(N^I_k, N^A_k)`: `N^A_k = N^A_{k-1} + 3 N^I_{k-1}` and `N^I_k = N^I_{k-1} + N^A_k`
(the inactive branches are one zero branch plus the shifted active branches). -/
def counts : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => ((counts k).1 + ((counts k).2 + 3 * (counts k).1), (counts k).2 + 3 * (counts k).1)

theorem code_counts :
    (List.range 8).map (fun k => (counts k).1) = [1, 5, 24, 115, 551, 2640, 12649, 60605] ∧
    (List.range 8).map (fun k => (counts k).2) = [1, 4, 19, 91, 436, 2089, 10009, 47956] := by
  constructor <;> decide

/-- The longest increasing sublists: `i_0 = 1`, `i_1 = 5`, `i_k = 5 i_{k-1} - 2 i_{k-2}`. -/
def lisI : ℕ → ℤ
  | 0 => 1
  | 1 => 5
  | k + 2 => 5 * lisI (k + 1) - 2 * lisI k

theorem lis_values :
    (List.range 8).map lisI = [1, 5, 23, 105, 479, 2185, 9967, 45465] := by
  decide

/-- Removed counts `N_k - i_k` at five, six and seven blocks: `455, 2682, 15140`. -/
theorem removed :
    (2640 : ℤ) - 2185 = 455 ∧ (12649 : ℤ) - 9967 = 2682 ∧
      (60605 : ℤ) - 45465 = 15140 := by
  norm_num

/-- From the two recurrences to the three-term one: if `a_k = i_k - i_{k-1}` and
`a_k = 3 a_{k-1} + i_{k-1} + i_{k-2}`, then `i_k = 5 i_{k-1} - 2 i_{k-2}`. -/
theorem three_term (i0 i1 i2 a1 a2 : ℤ) (h1 : a1 = i1 - i0) (h2 : a2 = i2 - i1)
    (h : a2 = 3 * a1 + i1 + i0) : i2 = 5 * i1 - 2 * i0 := by linarith

/-- The skew sum branch takes `a_{k-1}`: `a_{k-1} = i_{k-1} - i_{k-2} > i_{k-2}` because
`i_{k-1} > 2 i_{k-2}`. -/
theorem lis_double (k : ℕ) : 2 * lisI k < lisI (k + 1) ∧ 0 < lisI k := by
  induction k with
  | zero => simp [lisI]
  | succ n ih =>
    have e : lisI (n + 2) = 5 * lisI (n + 1) - 2 * lisI n := rfl
    obtain ⟨h1, h2⟩ := ih
    show 2 * lisI (n + 1) < lisI (n + 2) ∧ 0 < lisI (n + 1)
    constructor <;> linarith

/-- The growth root of `i_k`, `(5 + √17)/2`, is below that of the code counts, `(5 + √21)/2`;
so the kept fraction tends to zero. -/
theorem growth_roots :
    ((5 + Real.sqrt 17) / 2) ^ 2 - 5 * ((5 + Real.sqrt 17) / 2) + 2 = 0 ∧
    ((5 + Real.sqrt 21) / 2) ^ 2 - 5 * ((5 + Real.sqrt 21) / 2) + 1 = 0 ∧
    (5 + Real.sqrt 17) / 2 < (5 + Real.sqrt 21) / 2 := by
  have h17 : Real.sqrt 17 ^ 2 = 17 := Real.sq_sqrt (by norm_num)
  have h21 : Real.sqrt 21 ^ 2 = 21 := Real.sq_sqrt (by norm_num)
  have hl : Real.sqrt 17 < Real.sqrt 21 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  refine ⟨by linear_combination (1 / 4) * h17, by linear_combination (1 / 4) * h21, by linarith⟩

end ThreePrimesSortingM203
