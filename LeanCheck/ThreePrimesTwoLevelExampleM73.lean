import LeanCheck.ThreePrimesEliminationM71

/-!
# ThreePrimesTwoLevelExampleM73: a two-level window longer than the full window (ThreePrimesIII, 3.15)

Claude, Tuesday 2026-12-08 (Phoenix).  The example of the paragraph "Zones of higher order of the larger
level do not help": `r = 1/10`, `u = 3/2`.  For two levels `q` and `(3/2) q`, every `y` with
`q/10 ≤ y ≤ 29 q/10` lies in a dead zone of `q` or of `(3/2) q` (zones of orders `0, 1, 2` of `q` and of
orders `0, 1` of `(3/2) q`), so the window has ratio `29`, whereas the full window of
`ThreePrimesFullWindowM72` ends at the zone of order `1` of `q`, ratio `19`.  No `sorry`, no new axiom.
-/

namespace ThreePrimesTwoLevelExampleM73

open ThreePrimesEliminationM71

theorem example_window {q y : ℝ} (hq : 0 < q) (h1 : q / 10 ≤ y) (h2 : y ≤ 29 * q / 10) :
    (∀ n : ℤ, (1 / 10 : ℝ) * q ≤ |y - n * q|) ∨
      (∀ n : ℤ, (1 / 10 : ℝ) * ((3 / 2 : ℝ) * q) ≤ |y - n * ((3 / 2 : ℝ) * q)|) := by
  have hq2 : 0 < (3 / 2 : ℝ) * q := by positivity
  by_cases a : y ≤ 9 * q / 10
  · left
    exact dead_zone (m := 0) hq (by norm_num; linarith) (by norm_num; linarith)
  by_cases b : y ≤ 27 * q / 20
  · right
    exact dead_zone (m := 0) hq2 (by norm_num; linarith) (by norm_num; linarith)
  by_cases c : y ≤ 19 * q / 10
  · left
    exact dead_zone (m := 1) hq (by norm_num; linarith) (by norm_num; linarith)
  by_cases d : y ≤ 21 * q / 10
  · right
    exact dead_zone (m := 1) hq2 (by norm_num; linarith) (by norm_num; linarith)
  · left
    exact dead_zone (m := 2) hq (by norm_num; linarith) (by norm_num; linarith)

end ThreePrimesTwoLevelExampleM73
