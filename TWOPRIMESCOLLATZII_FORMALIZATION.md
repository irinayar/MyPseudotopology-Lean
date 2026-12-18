# TwoPrimesCollatzII formalization register

First Lean module for TwoPrimesCollatzII.tex (opened 14 December 2026; distinct from "the
draft TwoPrimesCollatz", whose earlier, general-q structural lemmas are registered
separately in TWOPRIMES_FORMALIZATION.md -- TwoPrimesWindowsQ, TwoPrimesFareyQ,
TwoPrimesTqDualQ and the rest. This register is for the article's own, q=3-specific
content.)

- `alpha`, `alpha_pos`, `alpha_between`, `alpha_gt_three_halves`, `Lminus`, `Lplus`,
  `deltaMinus`, `deltaPlus`, `Lminus_mul_le`, `Lplus_mul_le`, `deltaMinus_nonneg`,
  `deltaPlus_nonneg`, `Lminus_one`, `Lplus_one`, `Lminus_ge`, `Lplus_ge`, `floor_bound`,
  `ceiling_bound`, `delta_minus_one`, `delta_plus_one` (`TwoPrimesCollatzRhin`, axioms:
  TwoPrimesCollatzRhinAxioms): the logical backbone of Theorem `thm:rhin` (the sharper
  explicit bound for q=3, after Rhin, quoted via Simons-de Weger), in its form after the
  two 17 December 2026 repairs -- the floor/ceiling case split on the nearest convergent
  of `A log_2 3`, with Lemma `lem:rhinraw` supplied as a named hypothesis `Rhinraw`
  (not proved: the article itself flags it as a reconstruction from [SdW]'s own
  derivation, not a reading of Rhin's own paper, restricted to `H >= 2` after a referee
  found the unrestricted form false at `H = 1`). Proves: `L-(1) = 1`, `L+(1) = 2`; for
  `A >= 2`, `L-(A) >= A+1 >= 3` and for `A >= 1`, `L+(A) >= A+1 >= 2` -- the exact
  domain-validity facts the 17 December referee review turned on, since this is what
  makes every actual use of Lemma `Rhinraw` in the article's proof valid (and exactly
  what the referee-caught bug's original `A=1` floor case lacked); given the hypothesis,
  `delta-(A) > L-(A)^(-13.3)` for `A >= 2` and `delta+(A) > L+(A)^(-13.3)` for `A >= 1`
  (the Lemma validly applied, as the article's proof does); the exact `A=1` values,
  `delta-(1) = ln3 - ln2` and `delta+(1) = 2 ln2 - ln3`.

  **Not formalized here, deliberately:** the final numeric reduction of `H^(-13.3)` to the
  article's closed form `exp(-13.3(0.46057 + ln A))` via `H <= A*c` (`c = exp(0.46057)`);
  that chain is a separate, already Python-verified computation (`rhin_bridge_check.py`,
  `rhin_bound_tightness.py`), not new logical content. Lemma `lem:rhinraw` itself is not
  proved (stated as a hypothesis, matching the article's own honest flagging). Corollary
  `cor:rhin` (the polynomial cycle bound) is not formalized; it follows from Theorem
  `thm:rhin` by elementary real-number arithmetic already checked by
  `rhin_bound_check.py`, not a new logical step.
