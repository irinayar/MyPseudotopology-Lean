import Mathlib

/-!
# ThreePrimesRefinementSpectrumM192: the spectrum of refinement minima

Claude, Wednesday 2026-12-30 (Phoenix). Review of ChatGPT's Hourly300128 (30 December 2026,
01:36). Scaled by `221994 = 27 · 8222`, the excess of M190 is a base-`81` series whose digits
come from a two-state automaton: from the inactive state `0, A+B₁, A+B₂, A+B₃` (stay) and
`A` (open), from the active state `B₁, B₂, B₃` (close) and `0` (stay), with `A = 110997`,
`B = (10359, 10161, 625)`. This module checks the digits, the carry test that makes the
series injective on paths, the path counts `5, 24, 115, 551`, the collision rate, the mean
under fair random cuts and the entropy recursion.

No `sorry`, no new axiom.
-/

namespace ThreePrimesRefinementSpectrumM192

/-- The digits: `221994/2 = A` and `221994 · 3^{-j} (d_j - 1/2) = B_j`. -/
theorem digit_constants :
    (221994 : ℚ) / 2 = 110997 ∧
    (221994 : ℚ) / 3 * (2631 / 4111 - 1 / 2) = 10359 ∧
    (221994 : ℚ) / 9 * (3749 / 4111 - 1 / 2) = 10161 ∧
    (221994 : ℚ) / 27 * (2368 / 4111 - 1 / 2) = 625 ∧
    (27 * 8222 : ℚ) = 221994 := by norm_num

/-- The digits from the inactive state. -/
def inactiveDigits : List ℤ := [0, 121356, 121158, 111622, 110997]

/-- The digits from the active state. -/
def activeDigits : List ℤ := [0, 10359, 10161, 625]

/-- The carry bound: a tail of digits at most `A + B₁ = 121356` sums to less than `1517`. -/
theorem carry_bound : (121356 : ℚ) / 80 < 1517 ∧ (110997 + 10359 : ℤ) = 121356 := by norm_num

/-- The only differences of inactive digits of size below `1517` are `0, ±198, ±625`. -/
theorem inactive_small_differences :
    inactiveDigits.all (fun x => inactiveDigits.all (fun y =>
      decide (|x - y| < 1517) == decide (x - y = 0 ∨ x - y = 198 ∨ x - y = -198 ∨
        x - y = 625 ∨ x - y = -625))) = true := by decide

/-- The only differences of active digits of size below `1517` are `0, ±198, ±625`. -/
theorem active_small_differences :
    activeDigits.all (fun x => activeDigits.all (fun y =>
      decide (|x - y| < 1517) == decide (x - y = 0 ∨ x - y = 198 ∨ x - y = -198 ∨
        x - y = 625 ∨ x - y = -625))) = true := by decide

/-- A carry `198` with both paths inactive cannot return below `1517`: the next carry is at
least `5679` in size. -/
theorem carry_198 :
    inactiveDigits.all (fun x => inactiveDigits.all (fun y =>
      decide (5679 ≤ |81 * 198 + x - y|))) = true := by decide

/-- A carry `625` with the first path inactive and the second active cannot return below
`1517`: the next carry is at least `40266` in size. -/
theorem carry_625 :
    inactiveDigits.all (fun x => activeDigits.all (fun y =>
      decide (40266 ≤ |81 * 625 + x - y|))) = true := by decide

/-- The path counts: `(i, a) ↦ (4i + 3a, i + a)` from `(1, 0)`. -/
def paths : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => ((paths n).1 * 4 + (paths n).2 * 3, (paths n).1 + (paths n).2)

/-- The number of distinct minima through block `K` is `5, 24, 115, 551, 2640`. -/
theorem path_counts :
    (List.range 5).map (fun K => (paths (K + 1)).1 + (paths (K + 1)).2) =
      [5, 24, 115, 551, 2640] := by decide

/-- The counts satisfy `a_{k+2} = 5 a_{k+1} - a_k` (checked through `k = 10`). -/
theorem path_recurrence :
    (List.range 10).all (fun k =>
      (paths (k + 2)).1 + (paths (k + 2)).2 + ((paths k).1 + (paths k).2) ==
        5 * ((paths (k + 1)).1 + (paths (k + 1)).2)) = true := by decide

/-- The collision rate: `λ = (89 + √6897)/2` is a root of `λ² - 89 λ + 256`, the
characteristic polynomial of `[[85, 1], [84, 4]]`; the first two collision probabilities. -/
theorem collision_root :
    ((89 + Real.sqrt 6897) / 2) ^ 2 - 89 * ((89 + Real.sqrt 6897) / 2) + 256 = 0 := by
  have h := Real.sq_sqrt (show (0 : ℝ) ≤ 6897 by norm_num)
  nlinarith [h]

/-- The collision probabilities for one and two blocks. -/
theorem collision_values :
    ((85 : ℚ) + 1) / 256 = 43 / 128 ∧
    ((85 : ℚ) * 85 + 1 * 84 + (85 * 1 + 1 * 4)) / 256 ^ 2 = 3699 / 32768 ∧
    (8 ^ 2 + 4 ^ 2 + 2 ^ 2 + 1 ^ 2 : ℚ) = 85 ∧ (8 ^ 2 + 4 ^ 2 + 2 ^ 2 : ℚ) = 84 := by
  norm_num

/-- The mean under fair random cuts: the digit sums and the solution of
`1281 e₀ - e₁ = 950359`, `-14 e₀ + 1294 e₁ = 124766`. -/
theorem mean_system :
    (8 * 110997 + 4 * 10359 + 2 * 10161 + 625 : ℚ) = 950359 ∧
    (8 * 10359 + 4 * 10161 + 2 * 625 : ℚ) = 124766 ∧
    1281 * (38434041 / 51800 : ℚ) - 772903 / 7400 = 950359 ∧
    -14 * (38434041 / 51800 : ℚ) + 1294 * (772903 / 7400) = 124766 ∧
    (37361 / 24666 : ℚ) + 38434041 / 51800 / 221994 = 1939570249 / 1277698800 := by
  norm_num

/-- The entropy recursion: `p_k = (1 - 16^{-k})/15` solves `p_{k+1} = (1 + p_k)/16`, and the
stationary entropy per block is `15/8 - (1/15)/8 = 28/15`. -/
theorem entropy_recursion (k : ℕ) :
    (1 - (1 / 16 : ℝ) ^ (k + 1)) / 15 = (1 + (1 - (1 / 16 : ℝ) ^ k) / 15) / 16 ∧
    (15 / 8 : ℚ) - 1 / 15 / 8 = 28 / 15 ∧
    (8 / 16 * 1 + 4 / 16 * 2 + 2 / 16 * 3 + 2 * (1 / 16 * 4) : ℚ) = 15 / 8 ∧
    (8 / 16 * 1 + 4 / 16 * 2 + 2 * (2 / 16 * 3) : ℚ) = 7 / 4 := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  rw [pow_succ]; ring

end ThreePrimesRefinementSpectrumM192
