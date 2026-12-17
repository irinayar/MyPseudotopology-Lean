# PVGsix (PVG V) supplement: the `(1,3)`-case census extension to `|t| <= 10,000,000`, and the `n = 3` closed form

These are the Python programs that produced the results in PVGsix.tex, section "One
limit of `2^n` and three of `3^m`", for the extension of the census beyond
`|t| <= 3,000,000` and the discovery and checking of the closed form for the `n = 3`
exception family. No certificate data is withheld: the programs that found every
number quoted in the article are here.

## Moduli used

- `g = 14146707990909081931` (small modulus, `(v, w) = (9, 1)` roughly -- see `census13_g.py`)
- `g' = 74578297944336277` (big modulus, `v = 10`, `w = 2` -- see `census13_big.py`)
- `g'' = 9431603708984042054694757` (prime `p = 3^24 - 3^12 + 1 = 282429005041`,
  `ord_p 2 = 35303625630 = 3^12 * 66430`, `ord_p 3 = 72`, `(v, w) = (12, 3)`)

## Files, in the order the results were found

- `census13_g.py`, `census13_big.py` -- the setup/test functions for `g` and `g'`
  (`setup13`/`test_t13`, `setup13_big`/`test_t13_big`).
- `census13_combined_10m.py` -- the full combined census driver for the `(1,3)` case,
  `|t| <= 10,000,000`: finds 442 survivors (the known 194 at `|t| <= 3,000,000`, plus
  248 new).
- `find_reps13_10m.py` -- classifies the 248 new survivors: 238 satisfy the lift lemma
  directly (`v_3(S) >= 11` and `n >= 4`); the other 10 are `n = 3` exceptions.
- `split_10m.py` -- splits the 442-survivor list into the 194 already known and the
  248 new ones.
- `test_gpp_10m.py` -- tests the 10 new `n = 3` exceptions directly against `g''`:
  all 10 excluded.
- `test_gpp_10m_independent.py` -- a second, independently structured program (pair
  sums built via `itertools.combinations_with_replacement` rather than nested loops,
  residue classes stored as lists of all members rather than a single representative)
  replaying the same 10 exclusions: matches exactly.
- `closed_form_enumeration.py` -- the closed form itself: enumerates
  `S = 3^a + 3^b + 3^c` (`a <= b <= c`, repeats allowed) with `v_3(S) >= 11` (the exact
  3-adic valuation, not the minimum exponent -- see the docstring) and `|8 - S| <=
  RANGE`. At `RANGE = 10,000,000` this gives exactly the 18 values found by the
  census above, with no extra value and none missing. At larger `RANGE` it predicts
  further candidates: 33 at 30,000,000; 55 at 100,000,000; 83 at 300,000,000; 120 at
  1,000,000,000.
- `verify_15_new_30m.py`, `verify_22_new_100m.py`, `verify_28_new_300m.py`,
  `verify_37_new_1b.py` -- test every closed-form candidate beyond the actual census
  (which has only ever been run to `|t| <= 10,000,000`) directly against `g`, `g'`
  and `g''`, in four stages reaching `|t| <= 1,000,000,000`. In every stage, every
  candidate passes `g` and `g'` (so it is a genuine survivor, were the census run
  that far) and is excluded by `g''`. None of these four scripts is a census of its
  range: each tests only the candidates the closed form itself predicts, and says
  nothing about any other, unrelated integer in that range.

- `shift_families_vs_g_gprime_gpp.py` -- a later addition: for each of the eighteen
  `n = 3` exceptions, builds three explicit CRT-based infinite families of much
  larger triples (a `g'`-only shift, a `g`-only shift, and a single combined shift
  valid for even `k` that passes both at once) and tests all three, by residue only
  -- never by computing the actual astronomically large integer `t_k` -- against
  `g`, `g'` and `g''` together. Reproduces the article's own findings: all three
  families pass `g` and `g'` as proven, and in every case tried here are *also* not
  excluded by `g''` either, confirming an explicit infinite family evades all three
  moduli at once (not a counterexample to any bounded-range theorem; these `t_k` are
  tens of millions of digits already at the smallest `k` tried).

## What is checked here and what is not

The closed form is checked exactly at the ranges above; it is not proved to
continue, and it is not shown why no `n = 3` representation outside this form can
occur. One candidate explanation for why the closed form passes `g'` -- that it is
simply outside the image of the powers of `2` modulo `3^11`, the cheap first filter
in `test_t13_big` -- was ruled out: every candidate checked lands inside that image.
The real mechanism was later found and verified directly (see `PVGsix.tex`): an
explicit Chinese-remainder-theorem period construction, proving why the family
passes `g'` and separately `g` (and, combined, both at once for even shift
parameters) -- not formalized in Lean, for the same large-exponent reason given
below. See `PVGsix.tex` for the exact wording and the article's own scope caveats,
repeated identically in each script's docstring above.

The companion Lean module `LeanCheck/PVGSixClosedForm.lean` formalizes the finite
half of the closed-form claim (the enumeration-matches-eighteen-known-values fact
at `|t| <= 10,000,000`, checked by `decide`); it does not formalize the `g`/`g'`/`g''`
exclusion tests themselves, since those moduli and pair-sum sets are far too large
for this project's `decide +kernel` method (see the remark on the branch `w >= 24`
in the article for why).
