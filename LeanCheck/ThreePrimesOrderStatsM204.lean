import Mathlib

/-!
# ThreePrimesOrderStatsM204: order statistics of the sorting permutation

Claude, Wednesday 2026-12-30 (Phoenix). Review of ChatGPT's Hourly301348 R03-R07. Codes of `k`
blocks in digit order; ranks by value. `N_0 = 1`, `N_1 = 5`, `N_k = 5 N_{k-1} - N_{k-2}`.
(R03) the longest decreasing chain, equal to the least number of increasing streams, is the
Fibonacci number `F_{k+1}` from both states. (R04) the Kendall disagreement tends to
`D = 2(λ-1)/(λ^4-5λ^2+1) = (2√21-9)/9`,
`λ = (5+√21)/2`. (R05) the sum of squared rank shifts is
`S_k = Σ_i N_i a b (a+b)`, `b = N_{k-i-2}`, `a = N_{k-i-1} - b`, and `S_k/N_k^3` tends to
`(2√21-9)/105`. (R06) the words with no inversion partner satisfy `i_k = 4 i_{k-1} - i_{k-2}`.
(R07) the decreasing triples follow from the join rule for `(size, inversions, triples)`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesOrderStatsM204

/-- The pair `(N_k, N_{k+1})`. -/
def Npair : ℕ → ℕ × ℕ
  | 0 => (1, 5)
  | k + 1 => ((Npair k).2, 5 * (Npair k).2 - (Npair k).1)

def N (k : ℕ) : ℕ := (Npair k).1

theorem N_values :
    (List.range 8).map N = [1, 5, 24, 115, 551, 2640, 12649, 60605] := by decide

/-- Total inversions (M197): `Σ_{i ≤ k-2} N_i N_{k-i-2} (N_{k-i-1} - N_{k-i-2})`. -/
def inv (k : ℕ) : ℕ :=
  ((List.range (k - 1)).map fun i => N i * N (k - i - 2) * (N (k - i - 1) - N (k - i - 2))).sum

/-- The squared rank shifts (R05). -/
def sq (k : ℕ) : ℕ :=
  ((List.range (k - 1)).map fun i =>
    N i * (N (k - i - 1) - N (k - i - 2)) * N (k - i - 2) * N (k - i - 1)).sum

/-- These are the values found by sorting exact integer values for `k ≤ 7`. -/
theorem inv_values :
    (List.range 6).map (fun j => inv (j + 2)) = [4, 115, 2755, 63800, 1467284, 33696380] := by
  decide

theorem sq_values :
    (List.range 6).map (fun j => sq (j + 2)) =
      [20, 2380, 263040, 28939960, 3183179720, 350121098880] := by
  decide

/-- R03: the longest decreasing chains from both states, `d_0 = d_1 = 1`,
`d_k = d_{k-1} + d_{k-2}`: the Fibonacci numbers. -/
def dpair : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | k + 1 => ((dpair k).2, (dpair k).1 + (dpair k).2)

theorem chain_values :
    (List.range 8).map (fun k => (dpair k).1) = [1, 1, 2, 3, 5, 8, 13, 21] := by decide

theorem chain_fib (k : ℕ) : (dpair k).1 = Nat.fib (k + 1) ∧ (dpair k).2 = Nat.fib (k + 2) := by
  induction k with
  | zero => simp [dpair]
  | succ n ih =>
    show (dpair n).2 = Nat.fib (n + 2) ∧ (dpair n).1 + (dpair n).2 = Nat.fib (n + 3)
    rw [ih.1, ih.2]
    exact ⟨rfl, (Nat.fib_add_two (n := n + 1)).symm⟩

/-- R03, the step: with `i_{k-1} = a_{k-1}` and positive lengths, the largest of the five
summand values of the active recursion is the skew join `a_{k-1} + i_{k-2}`. -/
theorem chain_step (a1 i1 i2 : ℕ) (h : i1 = a1) (hi : i2 ≤ i1) (hp : 0 < i2) :
    max (max (max a1 i1) i2) (a1 + i2) = a1 + i2 := by
  subst h; omega

/-- R06: isolated words. -/
theorem isolated_three_term (i0 i1 i2 a1 a2 : ℤ) (h1 : i1 = i0 + a1) (h2 : i2 = i1 + a2)
    (h : a2 = 2 * a1 + i1 + i0) : i2 = 4 * i1 - i0 ∧ a2 = a1 + 2 * i1 := by
  constructor <;> linarith

def isopair : ℕ → ℤ × ℤ
  | 0 => (1, 5)
  | k + 1 => ((isopair k).2, 4 * (isopair k).2 - (isopair k).1)

theorem isolated_values :
    (List.range 8).map (fun k => (isopair k).1) = [1, 5, 19, 71, 265, 989, 3691, 13775] := by
  decide

/-- R07: tuples `(size, inversions, decreasing triples)`; plain join and fully reversed join. -/
def tadd (x y : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ := (x.1 + y.1, x.2.1 + y.2.1, x.2.2 + y.2.2)

def tcross (x y : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  (x.1 + y.1, x.2.1 + y.2.1 + x.1 * y.1, x.2.2 + y.2.2 + y.1 * x.2.1 + x.1 * y.2.1)

/-- `(I_k, A_{k+1}, I_{k+1})` as tuples. -/
def tri : ℕ → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ)
  | 0 => ((1, 0, 0), (4, 0, 0), (5, 0, 0))
  | k + 1 =>
    let I0 := (tri k).1
    let A1 := (tri k).2.1
    let I1 := (tri k).2.2
    let A2 := tadd (tadd A1 I1) (tadd (tadd I0 (tcross A1 I0)) A1)
    (I1, A2, tadd I1 A2)

theorem triple_values :
    (List.range 8).map (fun k => (tri k).1) =
      [(1, 0, 0), (5, 0, 0), (24, 4, 0), (115, 115, 20), (551, 2755, 3128),
        (2640, 63800, 369360), (12649, 1467284, 41234662), (60605, 33696380, 4549575910)] := by
  decide

/-- R04 and R05, algebra for any `s` with `s^2 = 21`, `s > 0`, and `l = (5 + s)/2`. -/
theorem limits_alg (s : ℝ) (h : s ^ 2 = 21) (hs : 0 < s) :
    ((5 + s) / 2) ^ 4 - 5 * ((5 + s) / 2) ^ 2 + 1 = 18 * ((5 + s) / 2) ^ 2 ∧
    2 * ((5 + s) / 2 - 1) / (((5 + s) / 2) ^ 4 - 5 * ((5 + s) / 2) ^ 2 + 1) = (2 * s - 9) / 9 ∧
    ((5 + s) / 2 - 1) * ((5 + s) / 2) / (((5 + s) / 2) ^ 6 - 5 * ((5 + s) / 2) ^ 3 + 1) =
      (2 * s - 9) / 105 := by
  have h4 : s ^ 4 = 441 := by nlinarith [h]
  have h3 : s ^ 3 = 21 * s := by nlinarith [h]
  have h5 : s ^ 5 = 441 * s := by nlinarith [h]
  have h6 : s ^ 6 = 9261 := by nlinarith [h]
  have e4 : ((5 + s) / 2) ^ 4 - 5 * ((5 + s) / 2) ^ 2 + 1 = 45 * s + 207 := by
    ring_nf; rw [h, h3, h4]; ring
  have e6 : ((5 + s) / 2) ^ 6 - 5 * ((5 + s) / 2) ^ 3 + 1 = 1260 * s + 5775 := by
    ring_nf; rw [h, h3, h4, h5, h6]; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e4]; ring_nf; rw [h]; ring
  · rw [e4, div_eq_div_iff (by positivity) (by norm_num)]; ring_nf; rw [h]; ring
  · rw [e6, div_eq_div_iff (by positivity) (by norm_num)]; ring_nf; rw [h]; ring

theorem limits :
    2 * ((5 + Real.sqrt 21) / 2 - 1) /
        (((5 + Real.sqrt 21) / 2) ^ 4 - 5 * ((5 + Real.sqrt 21) / 2) ^ 2 + 1) =
      (2 * Real.sqrt 21 - 9) / 9 ∧
    ((5 + Real.sqrt 21) / 2 - 1) * ((5 + Real.sqrt 21) / 2) /
        (((5 + Real.sqrt 21) / 2) ^ 6 - 5 * ((5 + Real.sqrt 21) / 2) ^ 3 + 1) =
      (2 * Real.sqrt 21 - 9) / 105 ∧
    1 - 2 * ((2 * Real.sqrt 21 - 9) / 9) = (27 - 4 * Real.sqrt 21) / 9 ∧
    1 - 6 * ((2 * Real.sqrt 21 - 9) / 105) = (53 - 4 * Real.sqrt 21) / 35 := by
  have h := limits_alg (Real.sqrt 21) (Real.sq_sqrt (by norm_num))
    (Real.sqrt_pos.mpr (by norm_num))
  exact ⟨h.2.1, h.2.2, by ring, by ring⟩

end ThreePrimesOrderStatsM204
