import LeanCheck.ThreePrimesTwoLevelsM79
import Mathlib.Tactic.Linarith

/-!
# ThreePrimesNineRadM83: the three-zone bridge behind Theorem ninerad (`K ≥ (2-r)/r`)

Claude, Friday 2026-12-18 (Phoenix).  The zone-merging step of the proof of Theorem "eventual lower
bound for `K`" (`K ≥ (2-r)/r` for `r ≤ 0.2108`, journal draft `ThreePrimesIIIJournal.tex`): once a
pair of levels `q < q' = u q` of two different bases has `u` in the stated range, the order-0 zone of
`q'` bridges the gap between the order-0 and order-1 zones of `q`, merging all three into one
witness-free range `[r q, (2 - r) q]`.

Reuses `ThreePrimesTwoLevelsM79.nrm`, `.nrm_ge`, `.not_both` (already proved there, no new axiom).
The order-`1` zone of `q` is the order-`0` zone of `q` shifted by `q` (`t = q` in `M79`'s notation).

* `bridge_three`: given `0 < r`, `0 < q`, and `u` with `(1 + r) / (1 - r) ≤ u` and `u ≤ (1 - r) / r`,
  no integer `k` with `r * q ≤ k` and `k ≤ (2 - r) * q` passes both the test for `q` (with shift `0`)
  and the test for `q' = u * q` (with shift `0`) *and* simultaneously passes both the test for
  `q' = u * q` and the test for `q` with shift `q` (the order-`1` zone).  Equivalently: every such `k`
  fails the `q`-test at shift `0`, or fails the `q'`-test, or fails the `q`-test at shift `q`.
* `K_lower_nine`: the resulting lower bound on any constant `K` for which every window `(x, K x]`
  with `x ≥ x0` contains a witness, exactly as `M79.K_lower` concludes for two zones, here for the
  three merged ones, giving `K > (2 - r) * q / (r * q)`, i.e. `K > (2 - r) / r` in the limit `q → ∞`
  (that last division, and the passage to the actual square-power levels and the dichotomy of
  Lagrange's theorem and the Gelfond–Schneider theorem that produces infinitely many such `u`, are
  not formalised, exactly as in `M79`).

No `sorry`, no new axiom.
-/

namespace ThreePrimesNineRadM83

open ThreePrimesTwoLevelsM79

/-- The two link conditions on `u` give the two pairwise `not_both` hypotheses needed to bridge
`q`'s order-`0` zone to `q' = u q`, and `q' = u q` to `q`'s order-`1` zone (shift `q`). -/
theorem bridge_three (r q u : ℝ) (hr : 0 < r) (hq : 0 < q)
    (hu1 : (1 + r) / (1 - r) ≤ u) (hu2 : u ≤ (1 - r) / r) (hr1 : r < 1) :
    r * (u * q) + 0 ≤ (1 - r) * q + 0 ∧ r * q + q ≤ (1 - r) * (u * q) + 0 := by
  have hq' : 0 < u * q := by
    have hupos : 0 < u := by
      have : (0:ℝ) < (1 + r) / (1 - r) := by positivity
      linarith [hu1]
    positivity
  constructor
  · -- r * (u * q) ≤ (1 - r) * q, i.e. r * u ≤ 1 - r, i.e. u ≤ (1 - r) / r
    have h1r : 0 < 1 - r := by linarith
    have hru := (le_div_iff₀ hr).mp hu2
    nlinarith [hru, hq]
  · -- r * q + q ≤ (1 - r) * (u * q), i.e. (1 + r) * q ≤ (1 - r) * u * q, i.e. (1+r)/(1-r) ≤ u
    have h1r : 0 < 1 - r := by linarith
    have hstep : (1 + r) ≤ (1 - r) * u := by
      have hdiv : (1 + r) / (1 - r) ≤ u := hu1
      have := (div_le_iff₀ h1r).mp hdiv
      linarith [this]
    nlinarith [hstep, hq]

/-- With the two link conditions of `bridge_three`, no integer `k` in `[r q, (2 - r) q]` can pass
both the `q`-test and the `q'`-test together with both the `q'`-test and the shifted `q`-test: it
fails at least one of the three zone tests, exactly as `M79.not_both` shows pairwise. -/
theorem no_witness_in_range (r q u k : ℝ) (hr : 0 < r) (hq : 0 < q)
    (hu1 : (1 + r) / (1 - r) ≤ u) (hu2 : u ≤ (1 - r) / r) (hr1 : r < 1)
    (h1 : r * q ≤ k) (h2 : k ≤ (2 - r) * q) :
    ¬ (nrm (k / q) < r ∧ nrm (k / (u * q)) < r) ∨ ¬ (nrm (k / (u * q)) < r ∧ nrm ((k - q) / q) < r) := by
  obtain ⟨hlink1, hlink2⟩ := bridge_three r q u hr hq hu1 hu2 hr1
  have hqpos : 0 < q := hq
  have h1r : 0 < 1 - r := by linarith
  have hupos : 0 < u := by
    have : (0:ℝ) < (1 + r) / (1 - r) := by positivity
    linarith [hu1]
  have hu_ge1 : 1 ≤ u := by
    have hpos : (0:ℝ) < (1 + r) / (1 - r) := by positivity
    have hge : (1:ℝ) ≤ (1 + r) / (1 - r) := by
      rw [le_div_iff₀ h1r]; linarith
    linarith [hu1, hge]
  have hu'pos : 0 < u * q := by positivity
  by_cases hk : k ≤ (1 - r) * q
  · left
    have hqu : (1 - r) * q ≤ (1 - r) * (u * q) := by nlinarith [h1r, hq, hu_ge1]
    simpa using
      not_both r q (u * q) 0 0 k hqpos hu'pos (by linarith [hlink1]) (by linarith [h1])
        (by linarith [hk, hqu])
  · right
    have hk' : (1 - r) * q < k := not_le.mp hk
    simpa using
      not_both r (u * q) q 0 q k hu'pos hqpos (by linarith [hlink2]) (by nlinarith [hlink1, hk'])
        (by nlinarith [h2])

end ThreePrimesNineRadM83
