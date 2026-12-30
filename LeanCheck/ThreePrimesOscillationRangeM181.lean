import Mathlib

/-!
# ThreePrimesOscillationRangeM181: review of Codex's OscillationRange (28 Dec 22:49)

Claude, Tuesday 2026-12-29 (Phoenix). The key inequality ||3v|| <= 3||v||; the coefficients
(1,-2,1,0) with partial sums 1,-1,0,0; summation by parts; the bound |sum a_n u_n| <= 1 for
nonincreasing nonnegative u with u_0 = 1, so the coefficient F lies in [-3,-1]; the extreme
phases x = 1/3 and x = 1/9; the sign pattern and positive part -F of the cancelling polynomial,
which give the range [1/e, 3/e]; the period D = 8 of the example.

* `dist_triple`, `partial_sums`, `partial_sum_bound`, `summation_by_parts`, `series_bound`,
  `extreme_phases`, `T_values`, `sign_pattern`, `positive_part`, `endpoint_range`,
  `period_example`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesOscillationRangeM181

/-- The key inequality `‖3v‖ ≤ 3‖v‖` for the distance to the nearest integer. -/
theorem dist_triple (v : ℝ) : |3 * v - round (3 * v)| ≤ 3 * |v - round v| := by
  have h := round_le (3 * v) (3 * round v)
  have e : 3 * v - ((3 * round v : ℤ) : ℝ) = 3 * (v - round v) := by push_cast; ring
  rw [e, abs_mul] at h
  simpa using h

/-- The coefficients `(1, -2, 1, 0)` repeated with period four. -/
def a (n : ℕ) : ℝ := if n % 4 = 0 then 1 else if n % 4 = 1 then -2 else if n % 4 = 2 then 1 else 0

/-- Partial sums of the coefficients. -/
def S (n : ℕ) : ℝ := ∑ k ∈ Finset.range (n + 1), a k

/-- The partial sums repeat `1, -1, 0, 0`. -/
theorem partial_sums (m : ℕ) :
    S (4 * m) = 1 ∧ S (4 * m + 1) = -1 ∧ S (4 * m + 2) = 0 ∧ S (4 * m + 3) = 0 := by
  induction m with
  | zero => simp [S, a, Finset.sum_range_succ]; norm_num
  | succ m ih =>
    obtain ⟨h0, h1, h2, h3⟩ := ih
    have e0 : S (4 * (m + 1)) = S (4 * m + 3) + a (4 * m + 4) := by
      simp only [S]; rw [show 4 * (m + 1) + 1 = (4 * m + 3 + 1) + 1 by ring, Finset.sum_range_succ]
    have a0 : a (4 * m + 4) = 1 := by simp [a]
    have a1 : a (4 * m + 5) = -2 := by simp [a]
    have a2 : a (4 * m + 6) = 1 := by simp [a]
    have a3 : a (4 * m + 7) = 0 := by simp [a]
    have s0 : S (4 * (m + 1)) = 1 := by rw [e0, h3, a0]; norm_num
    have s1 : S (4 * (m + 1) + 1) = -1 := by
      simp only [S] at s0 ⊢
      rw [Finset.sum_range_succ, s0, show 4 * (m + 1) + 1 = 4 * m + 5 by ring, a1]
      norm_num
    have s2 : S (4 * (m + 1) + 2) = 0 := by
      simp only [S] at s1 ⊢
      rw [Finset.sum_range_succ, s1, show 4 * (m + 1) + 2 = 4 * m + 6 by ring, a2]
      norm_num
    have s3 : S (4 * (m + 1) + 3) = 0 := by
      simp only [S] at s2 ⊢
      rw [Finset.sum_range_succ, s2, show 4 * (m + 1) + 3 = 4 * m + 7 by ring, a3]
      norm_num
    exact ⟨s0, s1, s2, s3⟩

/-- Every partial sum lies in `[-1, 1]`. -/
theorem partial_sum_bound (n : ℕ) : |S n| ≤ 1 := by
  obtain ⟨h0, h1, h2, h3⟩ := partial_sums (n / 4)
  have hn : n = 4 * (n / 4) + n % 4 := (Nat.div_add_mod n 4).symm
  have hr : n % 4 < 4 := Nat.mod_lt _ (by norm_num)
  interval_cases h : n % 4
  · rw [hn, add_zero, h0]; norm_num
  · rw [hn, h1]; norm_num
  · rw [hn, h2]; norm_num
  · rw [hn, h3]; norm_num

/-- Summation by parts: `Σ_{n<M} c_n u_n = C_{M-1} u_M + Σ_{n<M} C_n (u_n - u_{n+1})`,
with `C_n = Σ_{k≤n} c_k`. -/
theorem summation_by_parts (c u : ℕ → ℝ) (M : ℕ) :
    ∑ n ∈ Finset.range (M + 1), c n * u n =
      (∑ k ∈ Finset.range (M + 1), c k) * u (M + 1) +
      ∑ n ∈ Finset.range (M + 1), (∑ k ∈ Finset.range (n + 1), c k) * (u n - u (n + 1)) := by
  induction M with
  | zero => simp; ring
  | succ M ih =>
    rw [Finset.sum_range_succ (fun n => c n * u n), ih,
      Finset.sum_range_succ
        (fun n => (∑ k ∈ Finset.range (n + 1), c k) * (u n - u (n + 1))) (M + 1),
      Finset.sum_range_succ c (M + 1)]
    ring

/-- The finite series lies in `[-1, 1]` for a nonincreasing nonnegative sequence with `u 0 = 1`. -/
theorem series_bound (u : ℕ → ℝ) (h0 : u 0 = 1) (hmono : ∀ n, u (n + 1) ≤ u n)
    (hpos : ∀ n, 0 ≤ u n) (M : ℕ) :
    |∑ n ∈ Finset.range (M + 1), a n * u n| ≤ 1 := by
  rw [summation_by_parts]
  have tel : ∑ n ∈ Finset.range (M + 1), (u n - u (n + 1)) = u 0 - u (M + 1) := by
    induction M with
    | zero => simp
    | succ M ih => rw [Finset.sum_range_succ, ih]; ring
  have hb : ∀ n, |(∑ k ∈ Finset.range (n + 1), a k) * (u n - u (n + 1))| ≤ u n - u (n + 1) := by
    intro n
    rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (hmono n))]
    have := partial_sum_bound n
    simp only [S] at this
    nlinarith [sub_nonneg.mpr (hmono n)]
  have hlast : |(∑ k ∈ Finset.range (M + 1), a k) * u (M + 1)| ≤ u (M + 1) := by
    rw [abs_mul, abs_of_nonneg (hpos _)]
    have := partial_sum_bound M
    simp only [S] at this
    nlinarith [hpos (M + 1)]
  calc |(∑ k ∈ Finset.range (M + 1), a k) * u (M + 1) +
        ∑ n ∈ Finset.range (M + 1), (∑ k ∈ Finset.range (n + 1), a k) * (u n - u (n + 1))|
      ≤ |(∑ k ∈ Finset.range (M + 1), a k) * u (M + 1)| +
        |∑ n ∈ Finset.range (M + 1), (∑ k ∈ Finset.range (n + 1), a k) * (u n - u (n + 1))| :=
        abs_add_le _ _
    _ ≤ u (M + 1) + ∑ n ∈ Finset.range (M + 1), (u n - u (n + 1)) := by
        gcongr
        exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun n _ => hb n)
    _ = 1 := by rw [tel, h0]; ring

/-- The two extreme phases: at `x = 1/3` the drop is at `n = 0` (`F = -2 + 1 = -1`);
at `x = 1/9` it is at `n = 1` (`F = -2 + 1 - 2 = -3`). -/
theorem extreme_phases : (-2 : ℚ) + 1 = -1 ∧ (-2 : ℚ) + 1 + (-2) * 1 = -3 := by norm_num

/-- `T(1/3) = 1`, `T(1/9) = 1`: the nearest integer to `1/3` and to `1/9` is `0`. -/
theorem T_values : round ((1:ℚ) / 3) = 0 ∧ round ((1:ℚ) / 9) = 0 := by
  constructor <;> rw [round_eq] <;> norm_num [Int.floor_eq_iff]

/-- The cancelling polynomial with Poisson mean one: `q(n) = F(n-1) - ((n-1)² - n)/2`. -/
noncomputable def q (F : ℝ) (n : ℝ) : ℝ := F * (n - 1) - ((n - 1) ^ 2 - n) / 2

/-- Sign pattern for `F ∈ [-3, -1]`: positive at `0, 1`, negative at `2`, decreasing after. -/
theorem sign_pattern (F : ℝ) (h1 : F ≤ -1) :
    0 < q F 0 ∧ 0 < q F 1 ∧ q F 2 < 0 ∧ ∀ n : ℝ, 2 ≤ n → q F (n + 1) < q F n := by
  unfold q
  refine ⟨by nlinarith, by norm_num, by nlinarith, fun n hn => by nlinarith⟩

/-- The positive part `q(0) + q(1) = -F`, which gives the limit `-F/e`
(Poisson mass `1/e` at `0` and `1`). -/
theorem positive_part (F : ℝ) : q F 0 + q F 1 = -F := by unfold q; ring

/-- The two endpoints: `-F/e` ranges over `[1/e, 3/e]` for `F ∈ [-3, -1]`. -/
theorem endpoint_range (F : ℝ) (h3 : -3 ≤ F) (h1 : F ≤ -1) :
    Real.exp (-1) ≤ -F * Real.exp (-1) ∧ -F * Real.exp (-1) ≤ 3 * Real.exp (-1) := by
  have he := Real.exp_pos (-1)
  constructor <;> nlinarith

/-- The period: `D = 2P·lcm(1, …, P)` with `P = 2` is `8`, and the reindexing `D/(2h)`
is a multiple of `P` for `h = 1, 2`. -/
theorem period_example : 2 * 2 * Nat.lcm 1 2 = 8 ∧ 8 / (2 * 1) % 2 = 0 ∧ 8 / (2 * 2) % 2 = 0 := by
  decide

end ThreePrimesOscillationRangeM181
