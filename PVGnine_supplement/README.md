# Programs for "Further results on pseudotopological vector groups on the real line, VIII"

Python 3 with `numpy` and `scipy`. Run everything inside this folder. `F` stands for `../PVGeight_supplement/support_18_sites_28_classes`; the file `structures_18.json` there is the list of the 3581 matrices of Proposition 1.80(c) of the previous article. The `.txt` files are recorded outputs.

**The proof of Theorem 1.1 (no boundary law on 18 sites uses exactly 28 classes) depends on these programs.** The propositions in the sections on ordered sites and on reports do not.

## Theorem 1.1

| Step | Command | What it does | Time |
|---|---|---|---|
| 1 | `python blocks.py F/structures_18.json 9,7,5,3,1` | Finds again, with a separate program, all matrices in which no three blocks are joined pairwise, and compares with the list. A partial matrix is dropped only if an integer vector with a negative value is found. | about 30 minutes, 4 processes |
| 2 | `python sixtriples.py F` | Tests the hypotheses of the six-triple theorem in integers for the 569 matrices that were left in the previous article. Writes `open.json` (the 60 matrices left) and `excluded.json` (the 509 others, with the triples and the classes a, b). | 1 minute |
| 2 | `python finite.py` | The finite check at the end of the proof of the six-triple theorem, in integers. | seconds |
| 3 | `python five.py F` | The inequality for five sites, for three matrices. | seconds |
| 4 | `python heavysets7.py F LIST 6 out.pkl` | The search over the heavy classes for the other 57 matrices (`LIST`: numbers separated by commas). Floating-point numbers only propose vectors and multipliers. Every exclusion is confirmed in integers. | 20 minutes for the longest matrix (975), 6 processes |

Checks of step 4:

| Command | What it does |
|---|---|
| `python compare7.py F LIST 2` | Counts the heavy sets with a second enumeration (`indep.py`: no symmetry, other order, other data) and compares the numbers. |
| `python second.py F LIST 4` | Repeats the whole step with a second program: the sets of `indep.py`, another use of symmetry, other linear programs. Floating point only, so this checks the programming and is not a proof. |
| `python rank_check.py F` | Exact dimension of the eigenspace for the eigenvalue 24. |
| `python control7.py SEED SECONDS` | Planted examples with known numbers p. These numbers must satisfy every inequality that the program writes down. The last test uses that `M` is preserved by the permutations that preserve `C`. This holds for a law, because `M = 4C - 90I + 5J`. It can fail in a planted example; then a violation has no meaning. `control7.txt` contains the runs with seeds 11, 12 and 13. |

The matrices are numbered from 0, in the order of `structures_18.json`.

## Other statements

| Command | What it does |
|---|---|
| `python order3.py`, then `python order3_check.py` | Counts the matrices, of the 569, that have an automorphism of order 3 which preserves the two parts, for each number of cycles. 51 of them have one with at least four cycles. |
| `python propositions.py` | Numerical checks of the propositions on ordered sites and on reports. |
