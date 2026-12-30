import Mathlib

/-!
# ThreePrimesSpectrumM199: the spectrum of the biased cut measure

Claude, Wednesday 2026-12-30 (Phoenix). Review of ChatGPT's Hourly301248 R01, R02, R05, R06,
R08, R09 (30 December 2026, 12:52) on M196. Edges of the biased model: from the inactive state
silence `q`, closes `p², p²q, p²q²`, start `pq³`; from the active state silence `q³`, closes
`p, pq, pq²`. R01: collision constants. R02: the exact entropy transient. R05: the tilted
matrix `M_t` with determinant `q^{4t}`. R08, R09: the largest and smallest cylinders.

No `sorry`, no new axiom.
-/

namespace ThreePrimesSpectrumM199

/-- R01: the collision matrix has determinant `q⁸`. -/
theorem collision_det (p q : ℝ) :
    (q ^ 2 + p ^ 4 * (1 + q ^ 2 + q ^ 4)) * q ^ 6 - p ^ 2 * q ^ 6 * (p ^ 2 * (1 + q ^ 2 + q ^ 4))
      = q ^ 8 := by ring

/-- R01: the scale bounds. If `C_k = A a^k + (1-A) b^k` with `0 ≤ b ≤ a`, then
`C_k ≤ max(1,A) a^k` and `C_{k+3} ≥ a³ min(1,A) a^k`. -/
theorem scale_bounds (A a b : ℝ) (k : ℕ) (hb : 0 ≤ b) (hab : b ≤ a) :
    A * a ^ k + (1 - A) * b ^ k ≤ max 1 A * a ^ k ∧
    a ^ 3 * min 1 A * a ^ k ≤ A * a ^ (k + 3) + (1 - A) * b ^ (k + 3) := by
  have h1 : b ^ k ≤ a ^ k := pow_le_pow_left₀ hb hab k
  have h2 : b ^ (k + 3) ≤ a ^ (k + 3) := pow_le_pow_left₀ hb hab (k + 3)
  have h3 : 0 ≤ b ^ k := pow_nonneg hb k
  have h4 : 0 ≤ b ^ (k + 3) := pow_nonneg hb (k + 3)
  have e : a ^ (k + 3) = a ^ 3 * a ^ k := by ring
  constructor
  · rcases le_total A 1 with h | h
    · rw [max_eq_left h]; nlinarith
    · rw [max_eq_right h]; nlinarith
  · rcases le_total A 1 with h | h
    · rw [min_eq_right h]; nlinarith
    · rw [min_eq_left h]; nlinarith

/-- R02: the activity probabilities `z_{k+1} = pq³ + q⁴ z_k`, `z_0 = 0`, are
`z_k = z (1 - q^{4k})` with `z = pq³/(1 - q⁴)`. -/
theorem activity (p q : ℝ) (hq : q ^ 4 ≠ 1) (z : ℕ → ℝ) (h0 : z 0 = 0)
    (hs : ∀ k, z (k + 1) = p * q ^ 3 + q ^ 4 * z k) (k : ℕ) :
    z k = p * q ^ 3 / (1 - q ^ 4) * (1 - (q ^ 4) ^ k) := by
  have hd : (1 : ℝ) - q ^ 4 ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  induction k with
  | zero => simp [h0]
  | succ n ih =>
    rw [hs, ih, pow_succ]
    field_simp
    ring

/-- R02: summing `H + z q^{4k} (u - v)` over `k < K` gives `K H + (u-v) z (1-q^{4K})/(1-q⁴)`. -/
theorem entropy_sum (H u v z q : ℝ) (hq : q ^ 4 ≠ 1) (K : ℕ) :
    ∑ k ∈ Finset.range K, (H + z * (q ^ 4) ^ k * (u - v)) =
      K * H + (u - v) * z * (1 - (q ^ 4) ^ K) / (1 - q ^ 4) := by
  have hd : (1 : ℝ) - q ^ 4 ≠ 0 := sub_ne_zero.mpr (Ne.symm hq)
  have g := geom_sum_eq hq K
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  have : ∑ k ∈ Finset.range K, z * (q ^ 4) ^ k * (u - v) =
      z * (u - v) * ∑ k ∈ Finset.range K, (q ^ 4) ^ k := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [this, g]
  field_simp
  ring

/-- R02 at `p = 1/2` (`h = 1` bit): `u = 15/8`, `v = 7/4`, `z = 1/15`, `H = 28/15`, and the
transient coefficient `(u - v) z/(1 - q⁴) = 2/225`. -/
theorem fair_entropy :
    (1 : ℚ) * (1 + 1 / 2 * (1 + 1 / 2 + 1 / 4)) = 15 / 8 ∧
    (1 : ℚ) * (1 + 1 / 2 + 1 / 4) = 7 / 4 ∧
    (1 / 2 : ℚ) * (1 / 8) / (1 - 1 / 16) = 1 / 15 ∧
    (1 - 1 / 15 : ℚ) * (15 / 8) + 1 / 15 * (7 / 4) = 28 / 15 ∧
    (15 / 8 - 7 / 4 : ℚ) * (1 / 15) / (1 - 1 / 16) = 2 / 225 := by norm_num

/-- R05: the tilted matrix `M_t` has determinant `q^{4t}` for every real `t` (`q > 0`). -/
theorem tilted_det (p q t : ℝ) (hq : 0 < q) :
    (q ^ t + p ^ t * (p ^ t * (1 + q ^ t + q ^ (2 * t)))) * q ^ (3 * t) -
      p ^ t * q ^ (3 * t) * (p ^ t * (1 + q ^ t + q ^ (2 * t))) = q ^ (4 * t) := by
  rw [show 4 * t = t + 3 * t by ring, Real.rpow_add hq]
  ring

/-- R08: the entrance-exit product is dominated: `p²q³ ≤ max(q, p²)²`, and an unfinished
entrance
`pq³ ≤ max(q, p²)`, for `0 ≤ p` and
`0 ≤ q ≤ 1`. -/
theorem largest_bounds (p q : ℝ) (hp : 0 ≤ p) (hq : 0 ≤ q) (hq1 : q ≤ 1) :
    p ^ 2 * q ^ 3 ≤ (max q (p ^ 2)) ^ 2 ∧ p * q ^ 3 ≤ max q (p ^ 2) := by
  have hm1 : q ≤ max q (p ^ 2) := le_max_left _ _
  have hm2 : p ^ 2 ≤ max q (p ^ 2) := le_max_right _ _
  have hq3 : q ^ 3 ≤ q := by nlinarith [pow_le_one₀ hq hq1 (n := 2)]
  constructor
  · have : p ^ 2 * q ^ 3 ≤ p ^ 2 * q := mul_le_mul_of_nonneg_left hq3 (by positivity)
    nlinarith [sq_nonneg p]
  · nlinarith [mul_le_mul_of_nonneg_left hq3 hp]

/-- R09: the entrance-exit product cannot beat both loops: `p²q⁵ ≥ min(p²q², q³)²`. -/
theorem smallest_bound (p q : ℝ) (hq : 0 ≤ q) :
    (min (p ^ 2 * q ^ 2) (q ^ 3)) ^ 2 ≤ p ^ 2 * q ^ 5 := by
  have a1 := min_le_left (p ^ 2 * q ^ 2) (q ^ 3)
  have a2 := min_le_right (p ^ 2 * q ^ 2) (q ^ 3)
  have hm : 0 ≤ min (p ^ 2 * q ^ 2) (q ^ 3) := le_min (by positivity) (by positivity)
  calc (min (p ^ 2 * q ^ 2) (q ^ 3)) ^ 2
      = min (p ^ 2 * q ^ 2) (q ^ 3) * min (p ^ 2 * q ^ 2) (q ^ 3) := by ring
    _ ≤ (p ^ 2 * q ^ 2) * q ^ 3 := mul_le_mul a1 a2 hm (by positivity)
    _ = p ^ 2 * q ^ 5 := by ring

/-- The exponents of the edges at the threshold `q = p²` (mass `p^n`). -/
def ex : Bool → List (ℕ × Bool)
  | false => [(2, false), (2, false), (4, false), (6, false), (7, true)]
  | true => [(6, true), (1, false), (3, false), (5, false)]

/-- All paths of `K` blocks from the inactive state: total exponent and end state. -/
def walk : ℕ → List (ℕ × Bool)
  | 0 => [(0, false)]
  | n + 1 => (walk n).flatMap (fun c => (ex c.2).map (fun e => (c.1 + e.1, e.2)))

set_option maxRecDepth 20000 in
/-- R08 at the threshold `p = (√5-1)/2`: for `K ≤ 4` the least exponent is `2K` and exactly
`2^K` words attain it. -/
theorem threshold_words :
    (List.range 5).all (fun K =>
      ((walk K).map (·.1)).all (fun n => 2 * K ≤ n) &&
      ((walk K).filter (fun c => c.1 == 2 * K)).length == 2 ^ K) = true := by decide

end ThreePrimesSpectrumM199
