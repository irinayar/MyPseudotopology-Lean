import Mathlib

/-!
# ThreePrimesBiasDimensionM196: biased collisions and the dimension of the fair measure

Claude, Wednesday 2026-12-30 (Phoenix). Review of ChatGPT's Hourly300953 R08 and R09
(30 December 2026, 10:16). Cuts `4, …, 4K+3` are present independently with probability `p`,
`q = 1 - p`. R08: two independent codes agree through `K` blocks with probability the first row
sum of `Q^K`, `Q = [[q² + p²S, p²q⁶], [S, q⁶]]`, `S = p²(1 + q² + q⁴)`,
and `det Q = q⁸`.
R09: under fair masks the entropy is `28/15` bits per block and the local dimension is
`28/(15 log₂ 81)`, below the support dimension `log((5+√21)/2)/log 81`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesBiasDimensionM196

/-- The collision matrix has determinant `q⁸`. -/
theorem collision_det (p q : ℝ) :
    (q ^ 2 + p ^ 2 * (p ^ 2 * (1 + q ^ 2 + q ^ 4))) * q ^ 6 -
      p ^ 2 * q ^ 6 * (p ^ 2 * (1 + q ^ 2 + q ^ 4)) = q ^ 8 := by ring

/-- At `p = 1/2`: `256 Q = [[85, 1], [84, 4]]`, determinant `256`. -/
theorem collision_half :
    (256 : ℚ) * ((1 / 2) ^ 2 +
        (1 / 2) ^ 2 * ((1 / 2) ^ 2 * (1 + (1 / 2) ^ 2 + (1 / 2) ^ 4))) = 85 ∧
      (256 : ℚ) * ((1 / 2) ^ 2 * (1 / 2) ^ 6) = 1 ∧
      (256 : ℚ) * ((1 / 2) ^ 2 * (1 + (1 / 2) ^ 2 + (1 / 2) ^ 4)) = 84 ∧
      (256 : ℚ) * (1 / 2) ^ 6 = 4 ∧ (85 : ℚ) * 4 - 1 * 84 = 256 := by norm_num

/-- The endpoints: `Q = I` at `p = 0` and `Q = [[1, 0], [1, 0]]` at `p = 1`. -/
theorem collision_endpoints :
    ((1 : ℚ) ^ 2 + 0 ^ 2 * (0 ^ 2 * (1 + 1 ^ 2 + 1 ^ 4)) = 1 ∧ (0 : ℚ) ^ 2 * 1 ^ 6 = 0 ∧
      (0 : ℚ) ^ 2 * (1 + 1 ^ 2 + 1 ^ 4) = 0) ∧
    ((0 : ℚ) ^ 2 + 1 ^ 2 * (1 ^ 2 * (1 + 0 ^ 2 + 0 ^ 4)) = 1 ∧ (1 : ℚ) ^ 2 * 0 ^ 6 = 0 ∧
      (1 : ℚ) ^ 2 * (1 + 0 ^ 2 + 0 ^ 4) = 1 ∧ (0 : ℚ) ^ 6 = 0) := by norm_num

/-- Digits with their number of fair masks (out of 16) and the next state (`true` = active). -/
def wdigits : Bool → List (ℕ × ℕ × Bool)
  | false => [(0, 8, false), (121356, 4, false), (121158, 2, false), (111622, 1, false),
      (110997, 1, true)]
  | true => [(0, 2, true), (10359, 8, false), (10161, 4, false), (625, 2, false)]

/-- Weighted codes of `n` blocks: the digit list, the number of masks, the state. -/
def wcodes : ℕ → List (List ℕ × ℕ × Bool)
  | 0 => [([], 1, false)]
  | n + 1 => (wcodes n).flatMap (fun c =>
      (wdigits c.2.2).map (fun d => (c.1 ++ [d.1], c.2.1 * d.2.1, d.2.2)))

/-- The first row sum of `(256 Q)^K` at `p = 1/2`. -/
def qrow : ℕ → ℕ × ℕ
  | 0 => (1, 0)
  | n + 1 => ((qrow n).1 * 85 + (qrow n).2 * 84, (qrow n).1 * 1 + (qrow n).2 * 4)

/-- The collision count `∑ (masks of a code)²` equals the row sum for `K ≤ 3`; the codes are
the distinct values (M192). -/
theorem collision_count :
    (List.range 4).all (fun K =>
      ((wcodes K).map (fun c => c.2.1 ^ 2)).sum == (qrow K).1 + (qrow K).2) = true ∧
    (wcodes 3).length = 115 := by decide

/-- The entropies per block, in bits: `15/8` (inactive) and `7/4` (active), and the stationary
law: active with probability `1/15`; the entropy rate is `28/15`. -/
theorem entropy_rate :
    ((8 * 1 + 4 * 2 + 2 * 3 + 1 * 4 + 1 * 4 : ℚ) / 16 = 15 / 8) ∧
      ((2 * 3 + 8 * 1 + 4 * 2 + 2 * 3 : ℚ) / 16 = 7 / 4) ∧
      ((1 / 16 : ℚ) / (1 / 16 + 14 / 16) = 1 / 15) ∧
      ((1 - 1 / 15 : ℚ) * (15 / 8) + 1 / 15 * (7 / 4) = 28 / 15) := by norm_num

/-- The exact entropy of the law of `K` blocks: `28K/15 + (2/225)(1 - 16^{-K})`
(checked against the formula of M190 for `K ≤ 3`). -/
theorem entropy_exact (K : ℕ) :
    ∑ k ∈ Finset.range K, ((1 - (1 - (1 / 16 : ℝ) ^ k) / 15) * (15 / 8) +
        (1 - (1 / 16 : ℝ) ^ k) / 15 * (7 / 4)) =
      28 * K / 15 + 2 / 225 * (1 - (1 / 16 : ℝ) ^ K) := by
  induction K with
  | zero => simp
  | succ n ih => rw [Finset.sum_range_succ, ih, pow_succ]; push_cast; ring

/-- The local dimension is below the support dimension: `2^{28/15} < 4 < (5 + √21)/2`. -/
theorem dimension_gap : (28 / 15 : ℝ) < 2 ∧ (4 : ℝ) < (5 + Real.sqrt 21) / 2 := by
  refine ⟨by norm_num, ?_⟩
  have : (3 : ℝ) < Real.sqrt 21 := by
    rw [show (3 : ℝ) = Real.sqrt 9 by
      rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq]; norm_num]
    exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- The ball squeeze in units of `81^{-k}`: a ball of radius one meets only its own
`k`-cylinder (separation `3083/60 > 2`) and contains the `(k+2)`-cylinder (diameter at most
`T₀/81² < 1`). -/
theorem ball_squeeze : (2 : ℚ) < 3083 / 60 ∧ (30339 / 20 : ℚ) / 81 ^ 2 < 1 := by norm_num

/-- The same squeeze for pairs: at radius `81^{-k}` the correlation integral lies between the
collision probabilities of `k + 2` and `k` blocks. -/
theorem pair_squeeze (x y r a b : ℝ) (ha : a < r) (hb : r < b) :
    (|x - y| ≤ a → |x - y| < r) ∧ (b ≤ |x - y| → ¬ |x - y| < r) := by
  constructor
  · intro h; linarith
  · intro h h'; linarith

/-- At `p = 1/2` the larger eigenvalue of `256 Q` is `(89 + √6897)/2`. -/
theorem collision_eigenvalue :
    let y := (89 + Real.sqrt 6897) / 2
    y ^ 2 - 89 * y + 256 = 0 := by
  intro y
  have h : Real.sqrt 6897 ^ 2 = 6897 := Real.sq_sqrt (by norm_num)
  simp only [y]; nlinarith [h]

end ThreePrimesBiasDimensionM196
