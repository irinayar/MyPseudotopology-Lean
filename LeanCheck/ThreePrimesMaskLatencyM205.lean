import Mathlib

/-!
# ThreePrimesMaskLatencyM205

Claude, Wednesday 2026-12-30 (Phoenix). Review of ChatGPT's Hourly301348 R08 (disagreement
probability under biased masks) and R09 (optimal certified comparison latency).

`Q p` is the collision matrix of M196 (rows = inactive, active), `row p i` the row vector
`(1,0) Q^i`, `dis p k` the probability that two independent `p`-random inputs are in reversed
order through `k` blocks, `reads p k` the expected number of paired reads of the optimal
certified comparator. The exact values for `k ≤ 4` were checked against a brute force over all
cut sets (program `masks.py`); here they are recomputed from the recursions.
-/

namespace ThreePrimesMaskLatencyM205

/-- `S = p^2 (1 + q^2 + q^4)` with `q = 1 - p`. -/
def S (p : ℚ) : ℚ := p ^ 2 * (1 + (1 - p) ^ 2 + (1 - p) ^ 4)

/-- The collision matrix of M196 as four entries. -/
def Q (p : ℚ) : ℚ × ℚ × ℚ × ℚ :=
  ((1 - p) ^ 2 + p ^ 2 * S p, p ^ 2 * (1 - p) ^ 6, S p, (1 - p) ^ 6)

/-- Row vector `(1,0) Q^i`. -/
def row (p : ℚ) : ℕ → ℚ × ℚ
  | 0 => (1, 0)
  | i + 1 =>
    let r := row p i
    let m := Q p
    (r.1 * m.1 + r.2 * m.2.2.1, r.1 * m.2.1 + r.2 * m.2.2.2)

/-- `v = 2pq (p^4 q, p^2 q)`. -/
def v (p : ℚ) : ℚ × ℚ :=
  (2 * p * (1 - p) * (p ^ 4 * (1 - p)), 2 * p * (1 - p) * (p ^ 2 * (1 - p)))

/-- `u = (2 p^4 q, 2 p^2 q)`. -/
def u (p : ℚ) : ℚ × ℚ := (2 * p ^ 4 * (1 - p), 2 * p ^ 2 * (1 - p))

def dot (a b : ℚ × ℚ) : ℚ := a.1 * b.1 + a.2 * b.2

/-- R08: `sum_{i ≤ k-2} (1,0) Q^i v`. -/
def dis (p : ℚ) (k : ℕ) : ℚ :=
  ((List.range (k - 1)).map (fun i => dot (row p i) (v p))).sum

/-- Tie probability `(1,0) Q^k 1`. -/
def tie (p : ℚ) (k : ℕ) : ℚ := dot (row p k) (1, 1)

/-- R09: `sum_{i<k} (1,0) Q^i 1 + sum_{i ≤ k-2} (1,0) Q^i u`. -/
def reads (p : ℚ) (k : ℕ) : ℚ :=
  ((List.range k).map (fun i => dot (row p i) (1, 1))).sum +
  ((List.range (k - 1)).map (fun i => dot (row p i) (u p))).sum

theorem row_zero (p : ℚ) : row p 0 = (1, 0) := rfl

theorem row_succ (p : ℚ) (i : ℕ) : row p (i + 1) =
    ((row p i).1 * (Q p).1 + (row p i).2 * (Q p).2.2.1,
     (row p i).1 * (Q p).2.1 + (row p i).2 * (Q p).2.2.2) := rfl

theorem range_vals : List.range 0 = [] ∧ List.range 1 = [0] ∧ List.range 2 = [0, 1] ∧
    List.range 3 = [0, 1, 2] ∧ List.range 4 = [0, 1, 2, 3] := by decide

/-- Fair masks: `256 Q = [[85,1],[84,4]]` (first lemma below), then the rows `(1,0) Q^i`. -/
theorem Q_half : Q (1 / 2) = ((85 / 256), (1 / 256), (21 / 64), (1 / 64)) := by
  norm_num [Q, S]

theorem v_half : v (1 / 2) = ((1 / 64), (1 / 16)) := by norm_num [v]

theorem u_half : u (1 / 2) = ((1 / 16), (1 / 4)) := by norm_num [u]

theorem row_half_1 : row (1 / 2) 1 = ((85 / 256), (1 / 256)) := by
  rw [row_succ, row_zero, Q_half]; norm_num

theorem row_half_2 : row (1 / 2) 2 = ((7309 / 65536), (89 / 65536)) := by
  rw [row_succ, row_half_1, Q_half]; norm_num

theorem row_half_3 : row (1 / 2) 3 = ((628741 / 16777216), (7665 / 16777216)) := by
  rw [row_succ, row_half_2, Q_half]; norm_num

theorem row_half_4 : row (1 / 2) 4 = ((54086845 / 4294967296), (659401 / 4294967296)) := by
  rw [row_succ, row_half_3, Q_half]; norm_num

theorem Q_third : Q (1 / 3) = ((3049 / 6561), (64 / 6561), (133 / 729), (64 / 729)) := by
  norm_num [Q, S]

theorem v_third : v (1 / 3) = ((8 / 2187), (8 / 243)) := by norm_num [v]

theorem u_third : u (1 / 3) = ((4 / 243), (4 / 27)) := by norm_num [u]

theorem row_third_1 : row (1 / 3) 1 = ((3049 / 6561), (64 / 6561)) := by
  rw [row_succ, row_zero, Q_third]; norm_num

theorem row_third_2 : row (1 / 3) 2 = ((9373009 / 43046721), (232000 / 43046721)) := by
  rw [row_succ, row_third_1, Q_third]; norm_num

theorem row_third_3 :
    row (1 / 3) 3 = ((28856008441 / 282429536481), (733504576 / 282429536481)) := by
  rw [row_succ, row_third_2, Q_third]; norm_num

theorem Q_tq : Q (3 / 4) = ((26209 / 65536), (9 / 65536), (2457 / 4096), (1 / 4096)) := by
  norm_num [Q, S]

theorem v_tq : v (3 / 4) = ((243 / 8192), (27 / 512)) := by norm_num [v]

theorem u_tq : u (3 / 4) = ((81 / 512), (9 / 32)) := by norm_num [u]

theorem row_tq_1 : row (3 / 4) 1 = ((26209 / 65536), (9 / 65536)) := by
  rw [row_succ, row_zero, Q_tq]; norm_num

theorem row_tq_2 : row (3 / 4) 2 = ((687265489 / 4294967296), (236025 / 4294967296)) := by
  rw [row_succ, row_tq_1, Q_tq]; norm_num

theorem row_tq_3 :
    row (3 / 4) 3 = ((18021819816001 / 281474976710656), (6189165801 / 281474976710656)) := by
  rw [row_succ, row_tq_2, Q_tq]; norm_num

/-- R08 values for fair masks, `k = 1..4` (ChatGPT's `1/64` at `k = 2`). -/
theorem dis_half :
    dis (1 / 2) 1 = 0 ∧ dis (1 / 2) 2 = 1 / 64 ∧ dis (1 / 2) 3 = 345 / 16384 ∧
    dis (1 / 2) 4 = 95985 / 4194304 := by
  simp only [dis, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dot, Nat.reduceSub,
    range_vals, row_zero, row_half_1, row_half_2, v_half]
  norm_num

/-- R09 values for fair masks, `k = 1..4` (ChatGPT's `179/128` at `k = 2`). -/
theorem reads_half :
    reads (1 / 2) 1 = 1 ∧ reads (1 / 2) 2 = 179 / 128 ∧ reads (1 / 2) 3 = 50235 / 32768 ∧
    reads (1 / 2) 4 = 13239683 / 8388608 := by
  simp only [reads, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dot, Nat.reduceSub,
    range_vals, row_zero, row_half_1, row_half_2, row_half_3, u_half]
  norm_num

/-- Tie probabilities for fair masks (M196 table), `k = 1..4`. -/
theorem tie_half :
    tie (1 / 2) 1 = 43 / 128 ∧ tie (1 / 2) 2 = 3699 / 32768 ∧
    tie (1 / 2) 3 = 318203 / 8388608 ∧ tie (1 / 2) 4 = 27373123 / 2147483648 := by
  simp only [tie, dot, row_half_1, row_half_2, row_half_3, row_half_4]; norm_num

/-- R08 values at `p = 1/3` and `p = 3/4`, `k = 2, 3, 4`. -/
theorem dis_biased :
    dis (1 / 3) 2 = 8 / 2187 ∧ dis (1 / 3) 3 = 81488 / 14348907 ∧
    dis (1 / 3) 4 = 626330840 / 94143178827 ∧
    dis (3 / 4) 2 = 243 / 8192 ∧ dis (3 / 4) 3 = 22297923 / 536870912 ∧
    dis (3 / 4) 4 = 1628424158355 / 35184372088832 := by
  simp only [dis, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dot, Nat.reduceSub,
    range_vals, row_zero, row_third_1, row_third_2, row_tq_1, row_tq_2, v_third, v_tq]
  norm_num

/-- R09 values at `p = 1/3` and `p = 3/4`, `k = 2, 3, 4`. -/
theorem reads_biased :
    reads (1 / 3) 2 = 9782 / 6561 ∧ reads (1 / 3) 3 = 74176211 / 43046721 ∧
    reads (1 / 3) 4 = 517497422360 / 282429536481 ∧
    reads (3 / 4) 2 = 51061 / 32768 ∧ reads (3 / 4) 3 = 3826034853 / 2147483648 ∧
    reads (3 / 4) 4 = 263321984118485 / 140737488355328 := by
  simp only [reads, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, dot, Nat.reduceSub,
    range_vals, row_zero, row_third_1, row_third_2, row_third_3, row_tq_1, row_tq_2, row_tq_3,
    u_third, u_tq]
  norm_num

/-- Telescoping: if `z - Q z = w` then `sum_{i<k} row_i · w = row_0 · z - row_k · z`. -/
theorem telescope (p : ℚ) (z w : ℚ × ℚ)
    (h1 : z.1 - ((Q p).1 * z.1 + (Q p).2.1 * z.2) = w.1)
    (h2 : z.2 - ((Q p).2.2.1 * z.1 + (Q p).2.2.2 * z.2) = w.2) (k : ℕ) :
    ((List.range k).map (fun i => dot (row p i) w)).sum = dot (row p 0) z - dot (row p k) z := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih]
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, row, dot]
    rw [← h1, ← h2]
    ring

/-- `det (I - Q) = 4 p^2 q (1 - pq)(1 + q + q^2)` with `q = 1 - p`. -/
theorem det_IQ (p : ℚ) :
    (1 - (Q p).1) * (1 - (Q p).2.2.2) - (Q p).2.1 * (Q p).2.2.1 =
      4 * p ^ 2 * (1 - p) * (1 - p * (1 - p)) * (1 + (1 - p) + (1 - p) ^ 2) := by
  simp only [Q, S]
  ring

/-- The resolvent vector `z = (I - Q)^{-1} v` (R08 limit); its first entry is
`p^3 q / (2 (1 - pq)(1 + q + q^2))`. -/
theorem resolvent_dis (p : ℚ) (hp : 0 < p) (hq : p < 1) :
    let q := 1 - p
    let D := 2 * (1 - p * q) * (1 + q + q ^ 2)
    let z : ℚ × ℚ := (p ^ 3 * q / D, p ^ 2 * (1 + q) * q / D)
    z.1 - ((Q p).1 * z.1 + (Q p).2.1 * z.2) = (v p).1 ∧
    z.2 - ((Q p).2.2.1 * z.1 + (Q p).2.2.2 * z.2) = (v p).2 := by
  intro q D z
  have hq0 : 0 < q := by simp only [q]; linarith
  have hD : D ≠ 0 := by
    have h1 : 0 < 1 - p * q := by nlinarith
    have h2 : 0 < 1 + q + q ^ 2 := by positivity
    simp only [D]; positivity
  have hQ : Q p = (q ^ 2 + p ^ 2 * (p ^ 2 * (1 + q ^ 2 + q ^ 4)), p ^ 2 * q ^ 6,
      p ^ 2 * (1 + q ^ 2 + q ^ 4), q ^ 6) := by simp [Q, S, q]
  have hv : v p = (2 * p * q * (p ^ 4 * q), 2 * p * q * (p ^ 2 * q)) := by simp [v, q]
  rw [hQ, hv]
  have hpq : p = 1 - q := by simp only [q]; ring
  constructor
  · simp only [z]; field_simp; simp only [D]; rw [hpq]; ring
  · simp only [z]; field_simp; simp only [D]; rw [hpq]; ring

/-- Exact limits for fair masks: reversal probability `1/42`, expected reads `269/168`;
and at `p = 1/3`: `1/133`, `6157/3192`; at `p = 3/4`: `9/182`, `2811/1456`. The reads limit
is `N(p) / (4 p q (1 - pq)(1 + q + q^2))`. -/
def readsLimit (p : ℚ) : ℚ :=
  (p ^ 7 - 6 * p ^ 6 + 14 * p ^ 5 - 16 * p ^ 4 + 2 * p ^ 3 + 14 * p ^ 2 - 14 * p + 6) /
    (4 * p * (1 - p) * (1 - p * (1 - p)) * (1 + (1 - p) + (1 - p) ^ 2))

def disLimit (p : ℚ) : ℚ :=
  p ^ 3 * (1 - p) / (2 * (1 - p * (1 - p)) * (1 + (1 - p) + (1 - p) ^ 2))

theorem limit_values :
    disLimit (1 / 2) = 1 / 42 ∧ readsLimit (1 / 2) = 269 / 168 ∧
    disLimit (1 / 3) = 1 / 133 ∧ readsLimit (1 / 3) = 6157 / 3192 ∧
    disLimit (3 / 4) = 9 / 182 ∧ readsLimit (3 / 4) = 2811 / 1456 := by
  norm_num [disLimit, readsLimit]

/-- The reads limit is `e (I-Q)^{-1} (1 + u)`: the vector `y` below solves `y - Q y = 1 + u`. -/
theorem resolvent_reads (p : ℚ) (hp : 0 < p) (hq : p < 1) :
    let E := 4 * p * (1 - p) * (1 - p * (1 - p)) * (1 + (1 - p) + (1 - p) ^ 2)
    let y : ℚ × ℚ := ((p ^ 7 - 6 * p ^ 6 + 14 * p ^ 5 - 16 * p ^ 4 + 2 * p ^ 3 + 14 * p ^ 2
        - 14 * p + 6) / E,
      -(p ^ 7 - 4 * p ^ 6 + 6 * p ^ 5 - 4 * p ^ 4 + 2 * p ^ 3 + 2 * p ^ 2 - 2 * p - 2) / E)
    y.1 - ((Q p).1 * y.1 + (Q p).2.1 * y.2) = 1 + (u p).1 ∧
    y.2 - ((Q p).2.2.1 * y.1 + (Q p).2.2.2 * y.2) = 1 + (u p).2 := by
  intro E y
  have hq0 : 0 < 1 - p := by linarith
  have hE : E ≠ 0 := by
    have h1 : 0 < 1 - p * (1 - p) := by nlinarith
    have h2 : 0 < 1 + (1 - p) + (1 - p) ^ 2 := by positivity
    simp only [E]; positivity
  constructor
  · simp only [y, Q, S, u]; field_simp; simp only [E]; ring
  · simp only [y, Q, S, u]; field_simp; simp only [E]; ring

end ThreePrimesMaskLatencyM205
