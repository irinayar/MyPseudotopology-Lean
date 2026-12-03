# TwoPrimesIV: computational supplement

Programs and their output for the article

I. Yaroshevskaya, *Digit Changes in Several Coprime Bases: Above and at the Critical Ratio*.

## What these computations establish

* They are finite computations. They are not proofs of any statement about all large `Y`, and
  they do not show that any irrational number has infinitely many late empty intervals.
* The Lean modules of the repository are separate; these programs are not formally verified.

## Folders

| Folder | What it computes | Where in the article |
|---|---|---|
| `three_bases` | solutions at the ratio 3/2 for the bases (2,3,5), (3,5,7), (2,5,7), `2 <= Y <= 1200`; the figures for `1000 <= Y <= 1200`; the spread of `beta_1`; comparison with a search through all numerators; the worked example | the paragraphs "An example" and "A computation" |
| `check_complete` | a separate program for the table, with exact enumeration ranges and enclosed logarithms, `2 <= Y <= 1200` | completeness of the counts in the table |
| `check_up_to_400` | a second separate enumeration, `2 <= Y <= 400` | the paragraph "A computation" |
| `first_article` | the energies for D = 20, 26, 30, 40 and the example with a large D | the appendix on the first article |
| `first_article_check` | a separate check of the same appendix, with rigorous enclosures of the logarithms | the appendix on the first article |
| `matrix_total` | the sum of `alpha_j` for the published 124-dimensional matrix of `../TwoPrimes_supplement/basis124` | the appendix on the second article |
| `covering` | the first grid value which covers every target, and the window quantity `C_w` | the appendix on the first article |
| `stage_model` | the heuristic model of how many stages of digits a count could reach | the appendix on the first article |
| `exact_values` | five exact infima for the dual criterion | the appendix on the second article |
| `sampled_targets` | 300 pseudo-random targets at each of twelve heights, and how many have no witness | the appendix on the first article |
| `no_witness` | an independent check of two of those targets without a witness | the appendix on the first article |
| `top_range_one` | the exact energy of the two balls for `D = 12` at heights where one top digit range is 1 | the appendix on the first article |
| `lower_digit_sums` | the fluctuation of the four-term count of lower digit sums at pseudo-random points | the appendix on the first article |
| `model_scan` | the energy of the cluster model for `D = 20..400`, primes {2,3} and {2,7} | the appendix on the first article |
| `exact_relations` | exact relations in the published 124-dimensional matrix and the resulting radius and range | the appendix on the second article |
| `cutoff_checks` | the integer inequality at `D = 10^5, 10^10, 10^20`, which fails at `D = 100` | the appendix on the second article |
| `two_certificates` | the exact values for the counterexample on multipliers, and a lower bound for `Gamma_D` at one constructed height of the primes {2,11} | the appendices on the second and the first article |

The scripts of `sampled_targets` and `model_scan` build and call two programs of the supplement of
the first article, `../TwoPrimes_supplement/programs/witness` and
`../TwoPrimes_supplement/programs/nonres`.

`check_complete` and `check_up_to_400` were written independently of `three_bases`, with
OpenAI's Codex and ChatGPT respectively. `first_article_check` was written independently of
`first_article`, with Codex.

## Running

**`three_bases`** (.NET 9 SDK):

    dotnet run -c Release
    perl check_example.pl

`run.txt` is the output of the first command. The program numbers the bases from 0, so its
`beta_0` is the article's `beta_1`. The ranges of its enumeration are chosen in floating point,
so by itself it gives the counts only as lower bounds. In the output by blocks of `Y`, a piece
cut by a block boundary appears in both blocks, so the histogram there can count its solutions
twice; the article's figures for the spread come from the run over the whole range.

**`check_complete`** (Python 3, standard library). The program writes into a subfolder `tmp`,
which must exist:

    mkdir tmp
    python critical_iv_check.py 2 3 5 400
    python critical_iv_check.py 2 3 5 1200
    python critical_iv_check.py 3 5 7 1200
    python critical_iv_check.py 2 5 7 1200

The `.json` files are the recorded outputs. Counts are exact; the decimal values are for display.

**`check_up_to_400`** (Python 3, standard library):

    python verify.py

`output.txt` is the recorded output. The last numbers are enclosures multiplied by `10^15`.

**`first_article`** (.NET 9 SDK):

    dotnet run -c Release

`run.txt` is the output. Energies and the inequalities between integers are exact; logarithms
and the displayed ratios are in floating point.

**`first_article_check`** (Node.js; recorded with version 24). The last field of the output
records the hash of a file `target.tex` beside the script, a copy of a draft of the article which
is not published. Create any file of that name, for example an empty one, then:

    node --max-old-space-size=512 verify.cjs

The script writes `results.json`; the file here is the recorded output. On another copy the
fields `node` and `sourceSHA256` differ.

**`matrix_total`** (.NET 9 SDK):

    dotnet run -c Release -- ../../TwoPrimes_supplement/basis124/joint_gmp_float_D1000000000000000_s80_t101_h124.json

`run.txt` is the output. The comparison with 11/20 and the congruences are exact. The program
does not check that the matrix is non-singular; that is checked in `../TwoPrimes_supplement/basis124`.

**`covering`** (.NET 9 SDK; Python 3 for the maxima):

    dotnet run -c Release -- 14 2000000 0.5 full

The arguments are `D`, the largest `X`, the fraction `eta` of the targets (`|t| <= eta X`) and any
fourth word. The fourth word matters: without it the program stops counting pairs as soon as every
target is covered, so `lambda_eff` and `Cwin` in that last row are then incomplete. `run.txt` is the
output with the word `full`: `D` = 6, 8, 10, 12, 14 with the largest `X` = 2000000 and `D` = 16, 20
with 40000000 (the large runs need a few hundred megabytes). Then

    python maxima.py run.txt

gives `maxima.txt`.

**`stage_model`** (.NET 8 SDK or later with the .NET 8 runtime):

    dotnet run -c Release -- 2 3 3.45 50 50 1

The arguments are the two primes, `x`, the first and last `L` and the step. `run.txt` holds the runs
for the table. This is a heuristic model, not a bound.

**`exact_values`** (Python 3, standard library):

    python dual_table.py

`output.txt` is the output; all arithmetic is rational.

**`sampled_targets`** (.NET 8 SDK or later; bash):

    bash run.sh > run.txt

Targets are drawn with the seed 17 in `[-X/2, X/2]`. For each target the program lists every
witness with `|k| <= X`. A height with no missed target in the sample is not shown to cover all
targets.

**`no_witness`** (.NET 9 SDK):

    dotnet run -c Release -- 30 100000000000 -31330898862 38129073003 15081852751 50000000000

The candidates are generated from the digit sums of the ball of the prime 3 and every one is tested
against the definition for both primes. The last two targets are controls which do have witnesses.

**`top_range_one`** (.NET 9 SDK):

    dotnet run -c Release -- 12 36312096 3583932 39000000

Every `k` up to the height is tested against the definition. `run.txt` holds the lines of output;
the last height is not in the article.

**`lower_digit_sums`** (.NET 9 SDK; bash):

    bash run.sh > run.txt

The arguments of each case are `D`, the first prime and its level bound, the second prime and its
level bound, the number of points (2000) and the seed (1). The lower sets are those of the levels
below the bounds. Only the points with `R_0(z) > R_0(0)/2` are kept in the output. Counts are
accumulated in floating point.

**`model_scan`** (.NET 8 SDK or later; bash; Python 3):

    bash run.sh                      # about a quarter of an hour
    python -I summary.py run.txt

Floating point, with long inner sums replaced by integrals. Values of `D` which are powers of one of
the two primes are left out by `summary.py`. `summary.txt` is its output.

**`exact_relations`** (Python 3, standard library):

    python -I exact_relations.py ../../TwoPrimes_supplement/basis124/joint_gmp_float_D1000000000000000_s80_t101_h124.json

`output.txt` is the output. All comparisons are exact; the decimals are for display.

**`cutoff_checks`** (Python 3, standard library):

    python -I cutoff_checks.py

`output.txt` is the output. The inequality is tested in exact integers; the two levels are floors of
high-precision values whose distance from an integer is printed.

**`two_certificates`** (Python 3, standard library):

    python -I two_certificates.py

`output.txt` is the output. The two fractions are exact. For `Gamma_D` one lattice vector, given in the program,
stands in place of the first minimum, and the comparisons with 1.3486 and 1.35 are exact; the decimals are for
display, and the check that `D` is the integer just above `e^100` uses decimal arithmetic with 120 digits.

**`short_relations`** (Python 3, standard library):

    python -I short_relations.py 2000

`output.txt` is the output (about 3 minutes). For three sets of bases it takes the least value of
`max |r_i|` over the relations `r1*P1 + r2*P2 + r3*P3 = 0` on every stretch of constant `P_i` with
`5 < Y < 2000`, in exact integers, and checks it against an exhaustive search on the small stretches.
The jumps are ordered with 60-digit decimal logarithms and the statistics use floating point. The
figures concern finitely many heights and decide nothing about large `Y`.

**`short_relations/short_relations_second.py`** (Python 3, standard library):

    python -I short_relations_second.py 2000

`output_second.txt` is the output (about 9 minutes). A second program for the same table, by the same author: the
jumps are ordered as the integers `p^k`, the kernel basis comes from `x*P1 + y*P2 = 1`, and the lattice of rank 2
is reduced directly in the max norm. Its twelve data lines and three stretch counts agree with `output.txt` of
`short_relations`. It is not an independent repetition.

**`random_tests`** (Python 3, standard library). Random exact tests of single steps used in the proofs of
Propositions on short relations in Section 4 of the article. They try to falsify a step; they prove nothing.

    python -I shape_check.py      (divisibility steps of the proposition on the shape of a short relation)
    python -I onerel_check.py     (steps for one relation with several bases)
    python -I minima_check.py     (linear algebra in the proposition on fewer than s-2 relations)
    python -I pairs_check.py      (two disjoint pairs, and that g divides their lcm)
    python -I gcd_identity.py     (g equals the product of gcd(P_k, G_k))
    python -I dstar_check.py      (the number D* for pairwise coprime bases)

`*_output.txt` is the output of each, with fixed random seeds.

**`exact_relations/exact_relations_tests.py`** (Python 3, standard library):

    python -I exact_relations_tests.py

`exact_relations_tests_output.txt` is the output. Random exact tests which try to falsify the statements of the
appendix on exact relations and two small additions; none found a violation. They prove nothing.

**`minima_stress/minima_stress.py`** (Python 3, standard library):

    python -I minima_stress.py 120

`output.txt` is the output. It looks, for four bases and heights below 120, at the heights where the second
successive minimum of the lattice of relations is below `a*e^(Y/3)`. The minima are found by trying small
coefficients on an LLL-reduced basis, so the values are only upper bounds. At the constant `a` of the proposition
there are no such heights in this range, so the run says nothing about the proposition; it is published for
completeness.

**`four_bases`** (Python 3, standard library):

    python -I four_bases.py 600
    python -I four_bases_selftest.py

`output.txt` is the output of the first (about 7 minutes); the second compares the exact minimum with an
exhaustive search for heights up to 10 (`selftest_output.txt`). For three sets of four bases it computes the
least `max |r_i|` over the non-zero integer relations among the four powers on every stretch of constant
`P_i` with `5 < Y < 600`, exactly (LLL basis, exact Gram-Schmidt, enumeration), and gives for several `delta`
the part of the heights with `H(Y) < delta * exp(Y/3)` and the largest relative length of an interval without
such a height. Finitely many heights; nothing is decided for large `Y`.

A later check, `python -I four_bases_digits.py four_bases.py`, prints the shares of short heights to more
digits and where the last interval ending in a short height begins; output in `four_bases_digits.txt`.

**`unit_target`** (Python 3, standard library):

    python -I unit_target.py 1200 6
    python -I unit_target_selftest.py

`output_D1.txt`, `output_D2.txt`, `output_D3.txt`, `output_D6.txt` and `output_D30.txt` are the outputs for the
targets `D = 1, 2, 3, 6, 30` (about 45 seconds each); `selftest_output.txt` compares the exact minimum with an
exhaustive search for small heights. For three sets of bases it computes, exactly, the least `max |t_i|` over the
integer solutions of `t1*P1 + t2*P2 + t3*P3 = D` on every stretch of constant `P_i` with `5 < Y < 1200`, the ratio
`q = m / exp(Y/2)`, the part of the heights with `q < delta`, and for the blocks `[A, 2A]` (`A = 8, ..., 512`) the
largest and the smallest `q`. The criterion for the closed set `F` to be finite asks for a `D` with `q -> 0`.
Finitely many heights; nothing is decided for large `Y`.

**`unit_target_four`** (Python 3, standard library):

    python -I unit_target_four.py 400 6
    python -I unit_target_four_selftest.py

`output_D1.txt`, `output_D2.txt` and `output_D6.txt` are the outputs for the targets `D = 1, 2, 6` (about two
minutes each); `selftest_output.txt` compares the exact minimum with an exhaustive search for small heights
(48 cases). The same computation as `unit_target`, for the four-base sets `(2,3,5,7)`, `(3,4,5,7)`, `(2,3,7,11)`:
on every stretch of constant `P_i` with `5 < Y < 400` the least `max |t_i|` over the integer solutions of
`t1*P1 + ... + t4*P4 = D` (a lattice of rank 3), `q = m / exp(Y/3)`, the part of the heights with `q < delta`, and for
the blocks `[A, 2A]` (`A = 8, ..., 128`) the largest and the smallest `q`. Finitely many heights; nothing is
decided for large `Y`.

**`singleton_examples`** (Python 3, standard library):

    python -I singleton_examples.py

`output.txt` is its output. For two choices of the primes `p, q`, the levels `n, m`, `M = 100` and `D`, it checks in
exact integers the size conditions of the section on more top clusters of the second article, that every lower
`p`-digit range is `{0}` (so `Z = {0}`), and that the product of the three factors in the lower bound
`(1+2u/X)^-2 (1+1/(M|Z|))^-2 (1+4/(M-3))^-1` is below `1 - 5/M`. Regularity of `D` is not checked.

**`unit_target_model`** (Python 3, standard library):

    python -I random_model_unit.py 1200
    python -I tail_unit.py ../unit_target/unit_target.py 1200

`random_model_unit_output.txt` and `tail_unit_output.txt` are their outputs. The first computes, for the bases
(2,3,5), (3,5,7), (2,5,7) and `D = 1`, the part of the heights `5 < Y < 1200` with `q < delta` that a random coset of the
lattice of relations would give (the probability `1 - exp(-lambda)` that the coset meets the cube, with `lambda` the area
of the plane section of the cube divided by the covolume `|P|`), to be compared with the same numbers in
`../unit_target/output_D1.txt`. The second takes `unit_target.py` (its functions `stretches` and `least_solution`,
unchanged) and prints, for the value `q` at the start of each stretch, the part of the stretches with `q > Q` for
`Q = 1, 2, 3, 4, 6, 8` and `Q^2` times it, and the largest `q` in the blocks `[A, 2A]` against `sqrt(c N)`. Both are
comparisons with a heuristic model; nothing is proved.

    python -I compare_model.py random_model_unit_output.txt ../unit_target/output_D1.txt ../unit_target/output_D2.txt \
        ../unit_target/output_D3.txt ../unit_target/output_D6.txt ../unit_target/output_D30.txt

`compare_model_output.txt` is its output: for each `delta` the computed part of the heights with `q < delta` divided by the
model part, for the 15 cases (three triples of bases, `D = 1, 2, 3, 6, 30`), with the smallest, the largest and the mean ratio.
The model does not depend on `D`.

    python -I random_model_general.py 1200 400
    python -I compare_model.py random_model_general_output.txt ../unit_target_four/output_D1.txt \
        ../unit_target_four/output_D2.txt ../unit_target_four/output_D6.txt

`random_model_general_output.txt` is the model for three bases (the same numbers as `random_model_unit_output.txt`, from an
independent formula for the section volume: the density at 0 of a sum of uniform variables) and for four bases (rank 3,
`T = delta e^(Y/3)`, `5 < Y < 400`); `compare_model_four_output.txt` compares it with the output of `unit_target_four.py`
(9 cases). For `delta = 0.1` and `0.05` the part of the heights is so small that it is a few units of `Y` or less.

    python -I tail_four.py ../unit_target_four/unit_target_four.py 400

`tail_four_output.txt` is its output (about two minutes): for the value `q = m e^(-s/3)` at the start `s` of each stretch, four
bases and `D = 1`, the part of the stretches with `q > Q` for `Q = 0.5, 1, 1.5, 2, 3, 4`. Finitely many heights; no exponent is claimed.

    python -I holdout_unit.py ../unit_target/unit_target.py

`holdout_unit_output.txt` is its output (about four minutes): a test of the tail heuristic for three bases on the block
`[1024, 2048]`, which was not used for its constants. The predictions for the largest `q` are computed and printed first;
then the block is computed with the functions of `unit_target.py`, unchanged.

**`window_check`** (Python 3, standard library):

    python -I window_check.py ../unit_target_four/unit_target_four.py

`window_check_output.txt` is its output. On random heights for several sets of bases it checks, in exact integers, the two
facts used by the proposition on short relations in windows: a relation carried to a later height is a relation there with
the stated size, and `s-1` independent relations at a height have a product of maxima above `e^Y / ((s-1)! P)`. A sanity
check of the formulas, not a proof.

## What was run again

* The .NET programs were rerun when they were added here.
* The two Python programs are published as their authors ran them. They were run again on
  30 November 2026 with Python 3.13.17. `verify.py` gave the recorded output.
  `critical_iv_check.py` gave the recorded counts and means in all four runs. The one difference:
  in `235_400.json` the recorded `bound_widths` are long fractions, while the published program
  writes decimals.
* The Node.js script is published as its author ran it and was not run again.
* `covering`, `stage_model` and `exact_values` were run when they were added; the figures of the
  article are those of the outputs here.
* `sampled_targets`, `no_witness`, `top_range_one`, `lower_digit_sums`, `exact_relations` and
  `cutoff_checks` were run from this layout with the same results as the outputs here. For
  `model_scan` the script was run for `D = 20..40`, with the same lines as the full run, whose
  output is `run.txt`.
* `two_certificates` was run from this layout with the same output as here.
* `short_relations` was run from this layout with the output given here. A second program by the same author
  (`short_relations_second.py`) gives the same data lines; it has not been repeated with an independent program.
* `four_bases.py` and its self test were run from this layout; the output of `four_bases.py` is that of a run
  of the same file.
* `unit_target.py` and its self test were run from this layout; the outputs are those of runs of the same file.
* `unit_target_four.py` and its self test were run from this layout; the outputs are those of runs of the same file.
* `singleton_examples.py` was run from this layout; `output.txt` is the output of the same file.
* `window_check.py` was run from this layout; `window_check_output.txt` is the output of the same file.
* `random_model_unit.py`, `random_model_general.py`, `tail_unit.py`, `tail_four.py`, `holdout_unit.py` and `compare_model.py` were run from this layout; the outputs are those of runs of the same files.
* The programs in `random_tests`, `exact_relations_tests.py`, `minima_stress` and `short_relations_second.py` were
  run from this layout, with the outputs given here.

**`two_base_ratio2`** (Python 3, standard library):

    python -I change_free_intervals.py 300000

Exact search for intervals (Y,2Y] without digit changes in two coprime bases; output in `output.txt`. A finite computation only.
