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
