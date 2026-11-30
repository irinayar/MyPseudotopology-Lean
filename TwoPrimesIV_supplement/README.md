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

`check_complete` and `check_up_to_400` were written independently of `three_bases`, with
OpenAI's Codex and ChatGPT respectively.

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

The two Python programs are published as their authors ran them; their recorded outputs were
not regenerated when this folder was assembled. The two .NET programs were rerun then.
