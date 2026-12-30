import Mathlib

/-!
# ThreePrimesRunsModesM198: displacement, runs, parity factors and modes

Claude, Wednesday 2026-12-30 (Phoenix). Review of ChatGPT's Hourly301152 R04, R05, R07, R08
(30 December 2026, 12:18). R04: the value rank of a code moves from its lexicographic rank by at
most `∑_{j ≤ K-2} N_j` up and by the alternating sum down. R05: value order has exactly
`∑_{j ≤ K-2} N_j` adjacent descents. R07: the even and odd local multipliers `2(λ-1)/λ` and
`2/λ`.
R08: the mode of the cost law is `2j` for the first `j` with `7j² + 9j + 2 ≥ 3K(K+1)`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesRunsModesM198

/-- The digits of each state in increasing order, with the next state (`true` = active). -/
def digits : Bool → List (ℕ × Bool)
  | false => [(0, false), (110997, true), (111622, false), (121158, false), (121356, false)]
  | true => [(0, true), (625, false), (10161, false), (10359, false)]

/-- The codes of `n` blocks in lexicographic order, with value times `81^n` and the state. -/
def lex : ℕ → List (ℕ × Bool)
  | 0 => [(0, false)]
  | n + 1 => (lex n).flatMap (fun c => (digits c.2).map (fun d => (81 * c.1 + d.1, d.2)))

/-- The number of adjacent descents of a list. -/
def descents : List ℕ → ℕ
  | a :: b :: l => (if b < a then 1 else 0) + descents (b :: l)
  | _ => 0

/-- The counts `N_n` of codes. -/
def N : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | n + 2 => 5 * N (n + 1) - N n

/-- R05: the adjacent descents of the lexicographic list equal `∑_{j ≤ K-2} N_j` for
`K = 2, 3` (all `K ≤ 7` by the program); the formula gives `1, 6, 30, 145, 696, 3336` for
`K = 2, …, 7`. -/
theorem descent_count :
    (List.range 2).all (fun i =>
      descents ((lex (i + 2)).map (·.1)) == ((List.range (i + 1)).map N).sum) = true ∧
    (List.range 6).map (fun i => ((List.range (i + 1)).map N).sum) =
      [1, 6, 30, 145, 696, 3336] := by decide

/-- R04: the alternating sums `∑_{p even, p ≤ K-2} (N_{K-1-p} - N_{K-2-p})` are
`4, 19, 95, 455, 2184, 10464` for `K = 2, …, 7` (the largest downward shifts). -/
theorem alternating_shift :
    (List.range 6).map (fun i => ((List.range (i + 1)).filter (fun p => p % 2 = 0)).map
      (fun p => N (i + 1 - p) - N (i - p)) |>.sum) = [4, 19, 95, 455, 2184, 10464] := by decide

/-- The rank of each element of a list in its sorted order (for distinct values). -/
def vrank (l : List ℕ) (v : ℕ) : ℕ := (l.filter (· < v)).length

set_option maxRecDepth 20000 in
/-- R04 directly for `K ≤ 3`: the displacement `vrank - lexrank` ranges over
`[-∑alt, ∑N]`. -/
theorem displacement_range :
    (List.range 2).all (fun i =>
      let l := (lex (i + 2)).map (·.1)
      let d := l.zipIdx.map (fun x => (vrank l x.1 : ℤ) - x.2)
      d.max? == some ([1, 6].getD i 0) && d.min? == some (-[4, 19].getD i 0)) = true := by
  decide

/-- R08: the ratio of the next even count to an odd count:
`E_{j+1} / O_j = 3 (K+j+1) / (2j+2)`. -/
theorem even_over_odd (K j : ℕ) :
    (3 ^ (j + 1) * Nat.choose (K + j + 1) (2 * j + 2)) * (2 * j + 2) =
      3 * (K + j + 1) * (3 ^ j * Nat.choose (K + j) (2 * j + 1)) := by
  have h := Nat.add_one_mul_choose_eq (K + j) (2 * j + 1)
  calc (3 ^ (j + 1) * Nat.choose (K + j + 1) (2 * j + 2)) * (2 * j + 2)
      = 3 * 3 ^ j * (Nat.choose (K + j + 1) (2 * j + 1 + 1) * (2 * j + 1 + 1)) := by ring
    _ = 3 * 3 ^ j * ((K + j + 1) * Nat.choose (K + j) (2 * j + 1)) := by rw [← h]
    _ = 3 * (K + j + 1) * (3 ^ j * Nat.choose (K + j) (2 * j + 1)) := by ring

/-- R08: for `j ≤ K` the even counts satisfy `E_{j+1} ≥ E_j` exactly when
`7j² + 9j + 2 ≤ 3K(K+1)` (the ratio is `3(K+j+1)(K-j)/((2j+2)(2j+1))`), with equality in
the one exactly when equality holds in the other. -/
theorem even_ratio_sign (K j : ℕ) (hj : j ≤ K) :
    ((2 * j + 2) * (2 * j + 1) ≤ 3 * (K + j + 1) * (K - j) ↔
      7 * j ^ 2 + 9 * j + 2 ≤ 3 * K * (K + 1)) ∧
    ((2 * j + 2) * (2 * j + 1) = 3 * (K + j + 1) * (K - j) ↔
      7 * j ^ 2 + 9 * j + 2 = 3 * K * (K + 1)) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hj
  rw [show j + d - j = d by omega]
  constructor <;> constructor <;> intro h <;> nlinarith [h]

/-- The two modes: `K = 2` (costs `2, 4`) and `K = 57` (costs `74, 76`) are the equality
cases `7j² + 9j + 2 = 3K(K+1)` for `K ≤ 60` (the program finds no other up to `K = 300`). -/
theorem tie_cases :
    (List.range 61).filter (fun K => (List.range (K + 1)).any
      (fun j => 7 * j ^ 2 + 9 * j + 2 == 3 * K * (K + 1))) = [2, 57] := by decide

/-- R07: the odd-to-even ratio `(K-j)/(2j+1)` at `2j/K = μ = 2√(3/7)` is
`(1 - √(3/7)) / (2√(3/7)) = 1/(λ-1)`, `λ = (5+√21)/2`; and the multipliers
`2(λ-1)/λ`, `2/λ` add to `2`. -/
theorem parity_ratio :
    (1 - Real.sqrt (3 / 7)) / (2 * Real.sqrt (3 / 7)) = 1 / ((5 + Real.sqrt 21) / 2 - 1) ∧
    2 * ((5 + Real.sqrt 21) / 2 - 1) / ((5 + Real.sqrt 21) / 2) + 2 / ((5 + Real.sqrt 21) / 2)
      = 2 := by
  have hs : 0 < Real.sqrt (3 / 7) := Real.sqrt_pos.mpr (by norm_num)
  have hq : Real.sqrt (3 / 7) ^ 2 = 3 / 7 := Real.sq_sqrt (by norm_num)
  have hr : Real.sqrt 21 = 7 * Real.sqrt (3 / 7) := by
    rw [show (21 : ℝ) = 7 ^ 2 * (3 / 7) by norm_num, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (by norm_num)]
  constructor
  · rw [hr, div_eq_div_iff (by positivity) (ne_of_gt (by nlinarith [hs]))]
    linear_combination (-7 / 2 : ℝ) * hq
  · field_simp
    ring

end ThreePrimesRunsModesM198
