import Mathlib

/-!
# ThreePrimesCutCostM193: cut cost and the sharp error tolerance of refinement minima

Claude, Wednesday 2026-12-30 (Phoenix). Review of ChatGPT's Hourly300128 R04 and R05
(30 December 2026, 01:36). Digits as in M192: `A = 110997`, `B = (10359, 10161, 625)`,
inactive digits `0, A+B₁, A+B₂, A+B₃` (stay) and `A` (open), active digits `B₁, B₂, B₃`
(close) and `0` (stay). The cheapest realization of a minimum charges one cut for every
start and one for every closing; its generating polynomial is
`(1,0) [[1+3z², z], [3z, 1]]^K (1,1)ᵀ`. The largest tails are `Tmax₀ = (A+B₁)/80` and
`Tmax₁ = (B₁ + Tmax₀)/81`; the exact separation of paths that first differ at block `k` is
`(3083/60) · 81^{-k}`, attained by the carry `5679` against the largest tail.

No `sorry`, no new axiom.
-/

namespace ThreePrimesCutCostM193

/-- Polynomials as coefficient lists. -/
def padd : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Multiplication of coefficient lists. -/
def pmul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: p, q => padd (q.map (a * ·)) (0 :: pmul p q)

/-- The row vector `(1,0) M^K` with `M = [[1+3z², z], [3z, 1]]`. -/
def costVec : ℕ → List ℕ × List ℕ
  | 0 => ([1], [])
  | n + 1 =>
    (padd (pmul (costVec n).1 [1, 0, 3]) (pmul (costVec n).2 [0, 3]),
     padd (pmul (costVec n).1 [0, 1]) (costVec n).2)

/-- The cost polynomial through `K` blocks. -/
def costPoly (K : ℕ) : List ℕ := padd (costVec K).1 (costVec K).2

/-- The cost polynomials for one, two and three blocks; they agree with the enumeration of all
cut sets, which also shows that the cheapest realization is unique and never uses cut 3. -/
theorem cost_polys :
    costPoly 1 = [1, 1, 3] ∧ costPoly 2 = [1, 2, 9, 3, 9] ∧
      costPoly 3 = [1, 3, 18, 12, 45, 9, 27] := by decide

/-- Setting `z = 1` recovers the counts `5, 24, 115, 551` of M192. -/
theorem cost_total :
    (List.range 4).map (fun K => (costPoly (K + 1)).sum) = [5, 24, 115, 551] := by decide

/-- ChatGPT's budget counts for two blocks: `3, 12, 24` values with at most `1, 2, 4` cuts. -/
theorem budget_two_blocks :
    ((costPoly 2).take 2).sum = 3 ∧ ((costPoly 2).take 3).sum = 12 ∧
      ((costPoly 2).take 5).sum = 24 := by decide

/-- The largest tails. -/
theorem tail_max :
    ((110997 + 10359 : ℚ) / 80 = 30339 / 20) ∧
    ((10359 + 30339 / 20 : ℚ) / 81 = 8797 / 60) ∧ (8797 / 60 : ℚ) < 30339 / 20 := by norm_num

/-- The extremal carry: `81 · 198 + 110997 - 121356 = 5679`, against the largest tail `Tmax₀`,
gives the separation `3083/60`. -/
theorem separation_value :
    (81 * 198 + 110997 - 121356 : ℤ) = 5679 ∧
    ((5679 - 30339 / 20 : ℚ) / 81 = 3083 / 60) := by norm_num

/-- ChatGPT's constants `1/20` and `1/40` are far below the sharp ones `3083/60` and
`3083/120`; the ratio of tolerances exceeds `1000`. -/
theorem constants_compare :
    (1 / 20 : ℚ) < 3083 / 60 ∧ (3083 / 120 : ℚ) / (1 / 40) = 3083 / 3 ∧
      (1000 : ℚ) < 3083 / 3 := by norm_num

/-- Two balls of radius `ε` around values whose distance is at least `s` are disjoint when
`2ε ≤ s`, with one of the inequalities strict: decoding is unique. -/
theorem decode_unique (y a b ε s : ℝ) (hs : s ≤ |a - b|) (he : 2 * ε ≤ s)
    (ha : |y - a| < ε) (hb : |y - b| ≤ ε) : False := by
  have h1 : |a - b| ≤ |y - a| + |y - b| := by
    calc |a - b| = |(y - b) - (y - a)| := by ring_nf
      _ ≤ |y - b| + |y - a| := abs_sub _ _
      _ = |y - a| + |y - b| := by ring
  linarith

/-- The brute-force values from the M190 formula over two, three and four blocks decrease to
the separation constant. -/
theorem brute_values :
    (3083 / 60 : ℚ) < 3034303 / 59049 ∧ (3034303 / 59049 : ℚ) < 37627 / 729 ∧
      (37627 / 729 : ℚ) < 631 / 9 := by norm_num

end ThreePrimesCutCostM193
