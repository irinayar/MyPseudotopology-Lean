import Mathlib

/-!
# ThreePrimesThresholdM197: the sharp list-size threshold and three corrections to M195

Claude, Wednesday 2026-12-30 (Phoenix). Review of ChatGPT's Hourly301152 R01, R03, R06, R09
(30 December 2026, 12:18). R01: for `K ≥ 2` the least diameter of three inputs with distinct
`K`-prefixes is `5877 - T`, with infimum `87201/20` (units `81^{-K}`). R03: lexicographic order
has `I_K = ∑ N_i N_{K-i-2} (N_{K-i-1} - N_{K-i-2})` inversions. R06: the mean and variance
remainders are of order `K λ^{-2K}` and `K² λ^{-2K}`. R09: the exact cost counts.

No `sorry`, no new axiom.
-/

namespace ThreePrimesThresholdM197

/-- The union of the two last-digit rows of the two parents at distance `198`. -/
def unionRow : List ℕ :=
  [0, 16038, 110997, 111622, 121158, 121356, 127035, 127660, 137196, 137394]

/-- The union is the inactive row and its shift by `81 · 198`, sorted; its consecutive triple
spans; the least is `5877`. -/
theorem union_spans :
    (([0, 110997, 111622, 121158, 121356] ++
      [0, 110997, 111622, 121158, 121356].map (· + 81 * 198)).isPerm unionRow = true) ∧
    unionRow.Pairwise (· < ·) ∧
    (List.range 8).map (fun i => unionRow.getD (i + 2) 0 - unionRow.getD i 0) =
      [110997, 95584, 10161, 9734, 5877, 6304, 10161, 9734] := by decide

/-- The limits: `5877 - T₀ = 87201/20` (for `K ≥ 2`) and `9734 - T₀ = 164341/20`
(for `K = 1`). -/
theorem limits :
    (5877 : ℚ) - 30339 / 20 = 87201 / 20 ∧ (9734 : ℚ) - 30339 / 20 = 164341 / 20 := by
  norm_num

/-- The other cases are larger: a first difference at block `K-1` other than `198` costs at least
`81 (625 - T₁)`, a difference before block `K-1` at least `81² · 3083/60`, and a common
`(K-1)`-prefix at least `9734 - T₀`; the triple starting at the active digit `110997` costs at
least `10161 - T₁`. -/
theorem other_cases :
    (87201 / 20 : ℚ) < 81 * (625 - 8797 / 60) ∧ (87201 / 20 : ℚ) < 81 ^ 2 * (3083 / 60) ∧
      (87201 / 20 : ℚ) < 9734 - 30339 / 20 ∧ (87201 / 20 : ℚ) < 10161 - 8797 / 60 := by
  norm_num

/-- The finite horizon: `5877 - T₀ (1 - 81^{-j}) > 87201/20` for every `j`, so finite triples are
strictly wider. -/
theorem finite_strict (j : ℕ) :
    (87201 / 20 : ℚ) < 5877 - 30339 / 20 * (1 - (1 / 81) ^ j) := by
  have : (0 : ℚ) < (1 / 81) ^ j := by positivity
  nlinarith

/-- The digits of each state in increasing order, with the next state (`true` = active). -/
def digits : Bool → List (ℕ × Bool)
  | false => [(0, false), (110997, true), (111622, false), (121158, false), (121356, false)]
  | true => [(0, true), (625, false), (10161, false), (10359, false)]

/-- The codes of `n` blocks in lexicographic order, with value times `81^n` and the state. -/
def lex : ℕ → List (ℕ × Bool)
  | 0 => [(0, false)]
  | n + 1 => (lex n).flatMap (fun c => (digits c.2).map (fun d => (81 * c.1 + d.1, d.2)))

/-- The number of reversed pairs of a list. -/
def inversions : List ℕ → ℕ
  | [] => 0
  | a :: l => (l.filter (fun b => b < a)).length + inversions l

/-- The counts `N_n` of codes. -/
def N : ℕ → ℕ
  | 0 => 1
  | 1 => 5
  | n + 2 => 5 * N (n + 1) - N n

/-- ChatGPT's inversion formula. -/
def I (K : ℕ) : ℕ :=
  ((List.range (K - 1)).map (fun i => N i * N (K - i - 2) * (N (K - i - 1) - N (K - i - 2)))).sum

/-- The direct count equals the formula for `K ≤ 3`, and the formula gives
`4, 115, 2755, 63800, 1467284, 33696380` for `K = 2, …, 7`. -/
theorem inversion_count :
    (List.range 4).all (fun K => inversions ((lex K).map (·.1)) == I K) = true ∧
    (List.range 6).map (fun j => I (j + 2)) = [4, 115, 2755, 63800, 1467284, 33696380] := by
  decide

/-- The derivative of the correction factor: `d/dt [r e^{-2K f}] = (r' - 2K f' r) e^{-2K f}`;
this is the mean remainder, of order `K λ^{-2K}`. -/
theorem remainder_deriv (r f : ℝ → ℝ) (r' f' t K : ℝ) (hr : HasDerivAt r r' t)
    (hf : HasDerivAt f f' t) :
    HasDerivAt (fun s => r s * Real.exp (-2 * K * f s))
      ((r' - 2 * K * f' * r t) * Real.exp (-2 * K * f t)) t := by
  have h2 : HasDerivAt (fun s => -2 * K * f s) (-2 * K * f') t := hf.const_mul (-2 * K)
  convert hr.mul h2.exp using 1
  ring

/-- `r(0) = (1 - c)/c ≠ 0`: `c(1) = 1/2 + 5√21/42 > 1`, so both leading remainder coefficients
`-2 f'(0) r(0)` and `4 f'(0)² r(0)` are nonzero. -/
theorem c_gt_one : (1 : ℝ) < 1 / 2 + 5 * Real.sqrt 21 / 42 := by
  have h : (21 : ℝ) / 5 < Real.sqrt 21 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  linarith

/-- The cost polynomial `(1,0) M(z)^K (1,1)^T`, `M = [[1+3z², z], [3z, 1]]`, as coefficient
lists. -/
def addL (p q : List ℕ) : List ℕ :=
  (List.range (max p.length q.length)).map (fun i => p.getD i 0 + q.getD i 0)

/-- Shift by `z^k` and multiply by `s`. -/
def shiftL (p : List ℕ) (k s : ℕ) : List ℕ := List.replicate k 0 ++ p.map (s * ·)

/-- The row vector `(1,0) M^K`. -/
def rowK : ℕ → List ℕ × List ℕ
  | 0 => ([1], [0])
  | n + 1 => let v := rowK n
      (addL (addL v.1 (shiftL v.1 2 3)) (shiftL v.2 1 3), addL (shiftL v.1 1 1) v.2)

/-- The counts `w_m = 3^{⌊m/2⌋} C(K + ⌊m/2⌋, m)` for `K ≤ 8` (checked at `K = 400` by the
program). -/
theorem cost_counts :
    (List.range 9).all (fun K =>
      ((addL (rowK K).1 (rowK K).2).zipIdx.all (fun x =>
        x.1 == 3 ^ (x.2 / 2) * Nat.choose (K + x.2 / 2) x.2))) = true := by decide

/-- The Kolmogorov distance of a step distribution function at a jump `m`: both one-sided
limits count, `|F(m⁻) - G(m)|` and `|F(m) - G(m)|`. -/
theorem jump_limits (Fm Fp g : ℝ) (hg : Fp ≤ g) (hg' : g ≤ Fm) :
    max |Fm - g| |Fp - g| ≥ (Fm - Fp) / 2 := by
  rcases le_total (Fm - g) (g - Fp) with h1 | h1
  · rw [abs_of_nonpos (by linarith : Fp - g ≤ 0)]; exact le_max_of_le_right (by linarith)
  · rw [abs_of_nonneg (by linarith : 0 ≤ Fm - g)]; exact le_max_of_le_left (by linarith)

end ThreePrimesThresholdM197
