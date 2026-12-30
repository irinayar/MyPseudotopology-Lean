import Mathlib

/-!
# ThreePrimesHorizonM194: endpoint, finite horizon, budgets and the fair cost law

Claude, Wednesday 2026-12-30 (Phoenix). Review of ChatGPT's Hourly300953 R01, R02, R05, R07
(30 December 2026, 10:16), which audit M193. Digits as in M192/M193, `T₀ = 30339/20`,
`T₁ = 8797/60`. R01: the sharp radius `3083/120 · 81^{-K}` is inclusive only for finite cut
sets; at closure points the midpoint ties. R02: with `h` blocks after the first difference the
exact separation is `D₀ = 198`, `D_h = (5679 - T₀ (1 - 81^{1-h}))/81`. R05: the cost
coefficients are `3^{⌊m/2⌋} · C(K + ⌊m/2⌋, m)`. R07: under fair masks the cheapest cost has
mean `14K/15 + (1 - 16^{-K})/225`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesHorizonM194

/-- After a first difference `625` the smaller digit ends active, so the margin is at least
`625 - T₁ = 28703/60 > 478`. -/
theorem margin_625 :
    (625 : ℚ) - 8797 / 60 = 28703 / 60 ∧ (478 : ℚ) < 28703 / 60 := by norm_num

/-- The finite-horizon separation `D_{n+1}`, with `n + 1` blocks after the first difference
(the losing path has `n` inactive tail blocks). -/
noncomputable def DSucc (n : ℕ) : ℝ := (5679 - 30339 / 20 * (1 - (1 / 81 : ℝ) ^ n)) / 81

/-- `D_1, D_2, D_3` and the limit `3083/60`. -/
theorem horizon_values :
    DSucc 0 = 631 / 9 ∧ DSucc 1 = 37627 / 729 ∧ DSucc 2 = 3034303 / 59049 ∧
      ((5679 : ℝ) - 30339 / 20) / 81 = 3083 / 60 := by
  unfold DSucc; norm_num

/-- Every finite-horizon separation `D_{n+1}` lies between the infinite one and `198 = D₀`. -/
theorem horizon_bounds (h : ℕ) : 3083 / 60 ≤ DSucc h ∧ DSucc h < 198 := by
  unfold DSucc
  have h0 : (0 : ℝ) ≤ (1 / 81) ^ h := by positivity
  have h1 : ((1 : ℝ) / 81) ^ h ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  constructor <;> nlinarith

/-- A disagreement one block earlier is never closer: `81 · 3083/60 > 198`. -/
theorem earlier_farther : (198 : ℚ) < 81 * (3083 / 60) := by norm_num

/-- Unique decoding with inclusive error, for strictly separated (finite) inputs. -/
theorem decode_unique_finite (y a b ε s : ℝ) (hs : s < |a - b|) (he : 2 * ε ≤ s)
    (ha : |y - a| ≤ ε) (hb : |y - b| ≤ ε) : False := by
  have h1 : |a - b| ≤ |y - a| + |y - b| := by
    calc |a - b| = |(y - b) - (y - a)| := by ring_nf
      _ ≤ |y - b| + |y - a| := abs_sub _ _
      _ = |y - a| + |y - b| := by ring
  linarith

/-- At the endpoint `|a - b| = s` (attained by infinite paths) the midpoint is within the
inclusive radius `s/2` of both: inclusive tolerance fails there. -/
theorem endpoint_tie (a b : ℝ) :
    |(a + b) / 2 - a| ≤ |a - b| / 2 ∧ |(a + b) / 2 - b| ≤ |a - b| / 2 := by
  constructor
  · rw [show (a + b) / 2 - a = -((a - b) / 2) by ring, abs_neg, abs_div]; norm_num
  · rw [show (a + b) / 2 - b = (a - b) / 2 by ring, abs_div]; norm_num

/-- Polynomials as coefficient lists (as in M193). -/
def padd : List ℕ → List ℕ → List ℕ
  | [], q => q
  | p, [] => p
  | a :: p, b :: q => (a + b) :: padd p q

/-- Multiplication of coefficient lists. -/
def pmul : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: p, q => padd (q.map (a * ·)) (0 :: pmul p q)

/-- `(1,0) [[1+3z², z], [3z, 1]]^K`. -/
def costVec : ℕ → List ℕ × List ℕ
  | 0 => ([1], [])
  | n + 1 =>
    (padd (pmul (costVec n).1 [1, 0, 3]) (pmul (costVec n).2 [0, 3]),
     padd (pmul (costVec n).1 [0, 1]) (costVec n).2)

/-- The cost polynomial through `K` blocks. -/
def costPoly (K : ℕ) : List ℕ := padd (costVec K).1 (costVec K).2

/-- ChatGPT's closed formula for the cost coefficients. -/
def closedPoly (K : ℕ) : List ℕ :=
  (List.range (2 * K + 1)).map (fun m => 3 ^ (m / 2) * Nat.choose (K + m / 2) m)

/-- The closed formula agrees with the matrix polynomial for `K = 1, …, 5`. -/
theorem budget_closed :
    (List.range 5).all (fun K => costPoly (K + 1) == closedPoly (K + 1)) = true := by decide

/-- The bijection behind the closed formula: `j` closed runs with blocks
`a₁ ≤ b₁ < a₂ ≤ … ≤ b_j` in `1..K` correspond to `2j` increasing places in `1..K+j`
(`a_i + (i-1)`, `b_i + i`); checked as counts for `K ≤ 5`, `j = 1, 2`. -/
def runLists (K j : ℕ) : ℕ :=
  (if j = 1 then K * (K + 1) / 2 else
      ((List.range K).map (fun a1 => (List.range K).map (fun b1 =>
        (List.range K).map (fun a2 => (List.range K).map (fun b2 =>
          if a1 ≤ b1 ∧ b1 < a2 ∧ a2 ≤ b2 then 1 else 0) |>.sum) |>.sum) |>.sum) |>.sum))

/-- The counts: `C(K+1, 2)` single closed runs and `C(K+2, 4)` pairs of closed runs. -/
theorem run_bijection :
    (List.range 5).all (fun K => runLists (K + 1) 1 == Nat.choose (K + 2) 2 &&
      runLists (K + 1) 2 == Nat.choose (K + 3) 4) = true := by decide

/-- The fair-mask cost law: `16^K (1,0) [[8 + 7z², z], [14z, 2]]^K`. -/
def fairVec : ℕ → List ℕ × List ℕ
  | 0 => ([1], [])
  | n + 1 =>
    (padd (pmul (fairVec n).1 [8, 0, 7]) (pmul (fairVec n).2 [0, 14]),
     padd (pmul (fairVec n).1 [0, 1]) (pmul (fairVec n).2 [2]))

/-- The fair-mask cost distributions for one to three blocks, as found by enumeration of all
masks with the M190 formula. -/
theorem fair_distributions :
    padd (fairVec 1).1 (fairVec 1).2 = [8, 1, 7] ∧
    padd (fairVec 2).1 (fairVec 2).2 = [64, 10, 126, 7, 49] ∧
    padd (fairVec 3).1 (fairVec 3).2 = [512, 84, 1596, 140, 1372, 49, 343] := by decide

/-- The mean cheapest cost: per block `15/16 - p_k/16` with `p_k = (1 - 16^{-k})/15`. -/
theorem fair_mean (K : ℕ) :
    ∑ k ∈ Finset.range K, ((15 : ℝ) / 16 - (1 - (1 / 16 : ℝ) ^ k) / 15 / 16) =
      14 * K / 15 + (1 - (1 / 16 : ℝ) ^ K) / 225 := by
  induction K with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

/-- The saving against the `2K` expected random cuts in positions `4k, …, 4k+3`. -/
theorem fair_saving (K : ℕ) :
    2 * (K : ℝ) - (14 * K / 15 + (1 - (1 / 16 : ℝ) ^ K) / 225) =
      16 * K / 15 - (1 - (1 / 16 : ℝ) ^ K) / 225 := by ring

end ThreePrimesHorizonM194
