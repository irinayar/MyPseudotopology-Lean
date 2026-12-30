import Mathlib

/-!
# ThreePrimesOrderM195: one-block lookahead order, list size two, normal cost law

Claude, Wednesday 2026-12-30 (Phoenix). Review of ChatGPT's Hourly300953 R03, R04, R06
(30 December 2026, 10:16). Digits as in M192-M194: inactive `0, A+B₁, A+B₂, A+B₃` (stay)
and `A` (opens); active `0` (stays) and `B₁, B₂, B₃` (close); `A = 110997`,
`B = (10359, 10161, 625)`, largest tails `T₀ = 30339/20`, `T₁ = 8797/60`.
R03: values are compared by the first differing digit, except that a gap `198` is reversed
exactly when the smaller digit is followed by a nonzero digit and the larger one by `0`.
R04: an interval shorter than `81 s`, `s = (3083/60) 81^{-K}`, meets at most two `K`-prefixes
(the smallest span of three digits is `9734`, not `10161`). R06: the cost matrix has
determinant one; its larger eigenvalue is `exp (2 arsinh (√3 z / 2))`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesOrderM195

/-- A digit gap larger than the largest tail of the smaller digit settles the order. -/
theorem gap_settles (x y t t' T : ℝ) (hg : T < y - x) (ht : 0 ≤ t) (ht' : t' ≤ T) :
    x + t' < y + t := by linarith

/-- The constants of the lookahead at a gap `198` (in units of the next block):
a nonzero next digit against `0` overtakes; every other case keeps the order. -/
theorem lookahead_constants :
    (30339 / 20 : ℚ) < 110997 - 81 * 198 ∧ (10359 : ℚ) + 30339 / 20 < 81 * 198 ∧
      (121356 : ℕ) - 110997 = 10359 := by norm_num

/-- The two automaton states: digits with the next state (`true` = active). -/
def digitsOf : Bool → List (ℕ × Bool)
  | false => [(0, false), (121356, false), (121158, false), (111622, false), (110997, true)]
  | true => [(0, true), (10359, false), (10161, false), (625, false)]

/-- All codes of `n` blocks, digits listed from the first block on, with the final state. -/
def codes : ℕ → List (List ℕ × Bool)
  | 0 => [([], false)]
  | n + 1 => (codes n).flatMap (fun p => (digitsOf p.2).map (fun q => (p.1 ++ [q.1], q.2)))

/-- The value scaled by `81^n` (Horner). -/
def val (s : List ℕ) : ℕ := s.foldl (fun acc x => 81 * acc + x) 0

/-- The comparator with one-block lookahead, for codes of equal length. -/
def lessC : List ℕ → List ℕ → Bool
  | x :: xs, y :: ys =>
    if x = y then lessC xs ys
    else if x < y then !(y - x == 198 && xs.headD 0 != 0 && ys.headD 0 == 0)
    else (x - y == 198 && ys.headD 0 != 0 && xs.headD 0 == 0)
  | _, _ => false

/-- The comparator agrees with the order of values on all codes of three blocks
(`115 × 115` ordered pairs). -/
theorem comparator_exact :
    (codes 3).all (fun a => (codes 3).all (fun b =>
      decide (val a.1 < val b.1) == lessC a.1 b.1)) = true := by decide

/-- Plain lexicographic order is not the order of values. -/
theorem lex_fails :
    val [121356, 0] < val [121158, 110997] ∧ val [121158, 0] < val [121356, 0] := by decide

/-- The smallest span of three distinct digits is `9734` in both states. -/
theorem three_span :
    (∀ a ∈ [0, 110997, 111622, 121158, 121356], ∀ b ∈ [0, 110997, 111622, 121158, 121356],
      ∀ c ∈ [0, 110997, 111622, 121158, 121356], a < b → b < c → 9734 ≤ c - a) ∧
    (∀ a ∈ [0, 625, 10161, 10359], ∀ b ∈ [0, 625, 10161, 10359],
      ∀ c ∈ [0, 625, 10161, 10359], a < b → b < c → 9734 ≤ c - a) ∧
    (121356 : ℕ) - 111622 = 9734 ∧ (10359 : ℕ) - 625 = 9734 := by decide

/-- Three prefixes sharing the first `K - 1` blocks span more than `81 s`. -/
theorem list_two_constants :
    (81 : ℚ) * (3083 / 60) < 9734 - 30339 / 20 ∧
      (81 : ℚ) * (3083 / 60) + 198 = 87201 / 20 := by
  norm_num

/-- If any two points closer than `ℓ` share a prefix and any three points of one prefix class
with distinct finer prefixes span at least `ℓ`, an interval shorter than `ℓ` meets at most
two finer prefixes: the extreme two of three points are closer than `ℓ`. -/
theorem extreme_pair (x y z lo ℓ : ℝ) (hx : lo ≤ x) (hz : z < lo + ℓ) (hxy : x ≤ y)
    (hyz : y ≤ z) : |z - x| < ℓ ∧ |y - x| < ℓ ∧ |z - y| < ℓ := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [abs_lt] <;> constructor <;> linarith

/-- The cost matrix `[[1+3z², z], [3z, 1]]` has determinant one and trace `2 + 3z²`. -/
theorem cost_matrix_det (z : ℝ) : (1 + 3 * z ^ 2) * 1 - z * (3 * z) = 1 := by ring

/-- `exp (2u) + exp (-2u) = 2 + 4 sinh² u`. -/
theorem exp_sinh (u : ℝ) : Real.exp (2 * u) + Real.exp (-(2 * u)) = 2 + 4 * Real.sinh u ^ 2 := by
  have h1 : Real.exp (2 * u) = Real.exp u * Real.exp u := by rw [← Real.exp_add]; ring_nf
  have h2 : Real.exp (-(2 * u)) = Real.exp (-u) * Real.exp (-u) := by
    rw [← Real.exp_add]; ring_nf
  have h3 : Real.exp u * Real.exp (-u) = 1 := by rw [← Real.exp_add]; simp
  rw [Real.sinh_eq, h1, h2]; linear_combination 2 * h3

/-- With `sinh u = √3 z / 2`, `λ = exp (2u)` and `1/λ` have sum `2 + 3z²`: they are the
eigenvalues of the cost matrix. -/
theorem eigenvalue (u z : ℝ) (h : Real.sinh u = Real.sqrt 3 * z / 2) :
    Real.exp (2 * u) + Real.exp (-(2 * u)) = 2 + 3 * z ^ 2 ∧
      Real.exp (2 * u) * Real.exp (-(2 * u)) = 1 := by
  refine ⟨?_, ?_⟩
  · rw [exp_sinh, h, div_pow, mul_pow, Real.sq_sqrt (by norm_num)]; ring
  · rw [← Real.exp_add]; simp

/-- The per-block mean `f'(0) = 2x/√(1+x²)` and variance `f''(0) = 2x/(1+x²)^{3/2}` at
`x = √3/2`, through their squares: `12/7` and `192/343`. -/
theorem mean_variance_squares :
    (2 * (Real.sqrt 3 / 2)) ^ 2 / (1 + (Real.sqrt 3 / 2) ^ 2) = 12 / 7 ∧
      (2 * (Real.sqrt 3 / 2)) ^ 2 / (1 + (Real.sqrt 3 / 2) ^ 2) ^ 3 = 192 / 343 ∧
      (2 * Real.sqrt (3 / 7)) ^ 2 = 12 / 7 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, mul_pow, div_pow, h3]; norm_num
  · rw [div_pow, mul_pow, div_pow, h3]; norm_num
  · rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num

/-- Polynomials as coefficient lists (as in M193, M194). -/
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

/-- The number of distinct minima of `K` blocks. -/
def count (K : ℕ) : ℕ := (padd (costVec K).1 (costVec K).2).sum

/-- The counts `1, 5, 24, 115, …` satisfy `N_{K+2} = 5 N_{K+1} - N_K` (trace `5`, determinant
`1` at `z = 1`). -/
theorem count_recurrence :
    (List.range 6).all (fun K => count (K + 2) + count K == 5 * count (K + 1)) = true ∧
      count 3 = 115 := by decide

end ThreePrimesOrderM195
