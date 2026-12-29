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
| `python pins.py` | Numerical checks of the propositions on pins and on errors in the reports: random small graphs and random joint laws of the missing edges and of the errors. |

## Laws with 29 classes

These programs do not prove anything that the article needs. They test the proposition on 29 classes and show that its conditions allow many matrices.

| Command | What it does |
|---|---|
| `python values29.py` | The possible entries of `C`, from the counts for three sites and the row sums, in integers. |
| `python list29.py 6 3 4` | Searches for matrices with 15 sites in one part and 3 in the other, at most 3 seconds for each choice of the block sizes, 4 processes. Uses floating-point numbers with a tolerance. The recorded run left 42 of 528 cases unfinished, so the list `matrices29_d6.json` is not complete. How many matrices are found depends on the speed of the computer. |
| `python check29.py 100000 matrices29_d6.json` | Exact check of the row sums, the counts for three sites and the positive semidefinite matrix for every matrix in the list. |
| `python entries29.py matrices29_d6.json` | Checks the entries, the triples of negative pairs and the inequality for the two parts. Counts different matrices by a number that does not depend on the order of the sites. |

`matrices29.txt` contains the outputs of the first, third and fourth program.

| Command | What it does |
|---|---|
| `python symmetry29.py` | Goes through the cases in the theorem on laws with 29 classes and a symmetry of odd prime order, with integers and fractions. Then it tests the identities of the proof on random invariant boundary laws, in floating point. The theorem has a proof by hand; this is only a check. |
| `python settest.py` | Exact check of the test for a set of classes: the known laws on 6, 10, 14 and 18 sites, and 80 random sets. |
| `python setsearch.py 60 30 8` | Local search with this test, 60 seconds, 30 classes, 8 starts. It does not find the known law with 30 classes. So nothing follows from its results. |

The outputs are in the `.txt` files with the same names.

| Command | What it does |
|---|---|
| `python same29.py matrices29_d6.json` | Integers only. An exact search shows that no two of the 5298 matrices are equal up to a permutation of the sites. Then it counts the matrices for which some balanced class can have the probability 4/85. |
| `python dependence.py` | Checks of the statements on dependent missing edges, extra pins and dependent errors of two pins, and of the relation between eigenvalues and probabilities on the known laws with 6, 10, 14 and 18 sites. Partly in floating point. |
| `python steps29.py` | Exact checks, with fractions, of the finite facts in the proof of the proposition on the remaining symmetric cases with 29 classes. |
| `python sevenorbits.py` | A second look at the case of 7 orbits and 8 fixed classes with five or six cycles: goes through all possible sums on the triples and tests the moments by linear programs in floating point. It finds no case. The proposition has a proof by hand; this is only a check. About one minute. |
| `python large29.py matrices29_d6.json` | Integers only. For each of the 5298 matrices, the largest number of classes that can have the probability 4/85 at the same time. |
| `python pinrange.py` | Numerical checks of the range of the entropy that two pins leave, of the bounds for extra pins, and of the stability statement. |
