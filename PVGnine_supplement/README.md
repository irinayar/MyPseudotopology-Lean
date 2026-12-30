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

The programs of this section only check statements with a proof by hand, or show that the conditions allow many matrices. The statements on symmetries of odd prime order, on symmetries with three transpositions and on ten classes with the probability 4/85 use programs; see the section "Symmetries of laws with 29 classes".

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

## Symmetries of laws with 29 classes

The theorem that a law with 29 classes on 18 sites has no symmetry of odd prime order depends on `search29.py`. Compile the C file first; the command is in its first lines. Every discarded table has a certificate with integers. The program checks that the multipliers are small enough for 64-bit integers; a table is not discarded otherwise. The files `pos_a_b_c.pkl` with the remaining tables are written to the current folder.

| Command | What it does |
|---|---|
| `python search29.py rows a b c 8` | All tables with `c` cycles for `a` orbits and `b` fixed classes, from the tables with `c-1` cycles, with 8 processes. Run it for (7,8), (8,5), (9,2) and `c` = 2, 3, 4, 5. No table is left for `c` = 5. The longest step takes about 15 minutes. |
| `python search29.py sites a b 4 8` | Adds the six fixed sites to the tables with four cycles. The last number must be 0: no law. |
| `python complete29.py 8` | Tests that `search29.py` does not lose tables: a second listing of all tables with two cycles from the patterns, and the comparison of the lists for 2, 3 and 4 cycles. |
| `python control29.py` | Compares the tables, the equations and the canonical forms with direct computations on patterns. |
| `python seven29.py 8` | Another program for (7,8) with four cycles, with integer certificates. About 15 minutes. |
| `python order2.py` | The inequalities for symmetries of order 2 with one, two and three transpositions, with linear programs in floating point. The proposition for one and two has a proof by hand; this is only a check. |
| `python patterns29.py matrices29_d6.json 8` | Laws with exactly 29 patterns: three tests for the sums of the bits, for the 5298 matrices. The last test uses rounded numbers. About six minutes. |
| `python details29.py` | Exact checks of the class with probability above 1/34 in the three matrices of the main theorem, and of the loss function in the proposition on pins. |
| `python swap29.py` | **Used in a proof.** Symmetries of order 2 with exactly three transpositions. All vectors of the numbers of pairs, and then all tables of signs, are excluded with integer certificates. The four tables that are left are excluded by hand in the article. 20 seconds. |
| `python fewtypes.py 8` | **Used in a proof.** All types of r = 2, ..., 8 balanced patterns with pairwise products -2: 1, 2, 6, 18, 90, 221, 211 types. Two different counts of the ordered r-tuples agree, so no type is missing. A few minutes. It writes the files `types2.pkl`, ..., `types8.pkl`. |
| `python fewpat.py 8 1 14 3`, then `python fewpat.py 7 1 14 3` | **Used in a proof.** At most six patterns have the probability 4/85 if the law uses exactly 29 patterns: first part. For each type integer certificates bound the other probabilities and then exclude the type. All 211 types of eight patterns are excluded, and 218 of the 221 types of seven patterns. The types 204, 216 and 218 are left for `minusfive.py`. The arguments are the number of patterns, the step in the list of types, the number of processes, and the number of rounds for better bounds. About 35 minutes. Recorded outputs: `fewpat8.txt`, `fewpat7.txt`. |
| `python minusfive.py 15` | **Used in a proof.** The last three matrices of seven patterns with the probability 4/85 (types 204, 216, 218) are excluded, with two sites i, j where C has the entry -5. The bounds are proved with fractions and the contradictions with integers. It needs `types7.pkl` from `fewtypes.py`. The argument is the number of processes. About 23 minutes. |
| `python checkcert.py 7 13`, then `python checkcert.py 8 13` | **Checks the exclusions of `fewpat.py` with integers only**, without linear programs. The folders `cert7` and `cert8` contain the multipliers for 218 types of seven patterns and for all 211 types of eight patterns. It needs `types7.pkl` and `types8.pkl` from `fewtypes.py`. The last argument is the number of processes. Less than a minute. Recorded outputs: `checkcert7.txt`, `checkcert8.txt`. |
| `python makecert.py 7 13`, then `python makecert.py 8 13` | Writes the files in `cert7` and `cert8`. It uses `fewpat.py`. About one hour. |
| `python ninehigh.py` | **Used in a proof.** The finite step for nine patterns with a probability above 3/68: 438 cases with fractions. It also tests the formula on examples; for these it needs `types8.pkl` from `fewtypes.py`. One minute. |
| `python sixsets.py 4` | The list of the possible sets of six patterns with the total probability 9/34: 33 tables of products and 11973 sets. The exclusions of the tables are checked with integers, and the sets are counted in two ways. Four minutes. It writes `sixtables.txt` and `sixsets.npy`. |
| `python sixgroups.py 14` | The possible tables of products of the six used patterns with x_i=x_j=1 when C_ij=-5: 4888 tables are left of 330376. All exclusions are checked with integers. Eight minutes with 14 processes. It writes `grouptables.txt`. |
| `python realtables.py 14` | Which of the 4888 tables in `grouptables.txt` belong to six patterns: 4435 do and 453 do not. The matrices are counted with integers (`realtables.c`; compile it first, the command is in the file). A second method with integer linear programs gives the same tables. 15 seconds with 14 processes. |
| `python sitesets.py`, or `python sitesets.py 14` for the search | The 11973 sets in `sixsets.npy` with the inequalities at the sites: 7283 are excluded and 4690 are left. Without an argument it checks the multipliers in `sitecert.npz` with integers only, in a few seconds. With a number of processes it first searches for them and writes `sitecert.npz`; for this compile `closest.c` first, the command is in the file. 20 seconds. |
| `python milpcheck.py 204 0,3 4,7` | A second method for the same three matrices, with integer linear programs in floating point; only a check. The arguments are the matrix and pairs of sites. The recorded output has all 153 pairs for the matrix 204 and 30 random pairs for each of the other two: 189 have no solution, and 24 reached the time limit of four minutes. |
| `python designs.py`, then `python tenpat.py` | Not used in a proof any more. An earlier and weaker computation: ten patterns with the probability 4/85 are impossible. Compile `designs.c` first; the command is in its first line. The first program lists the possible sets of ten patterns with pairwise products -2. The second one sorts them into five types and finds the certificates. Three minutes, 14 processes. |
| `python designs.py`, then `python ninehand_check.py` | Exact checks of the identities in the hand proof that at most nine patterns have a probability above 3/68. One minute. |

The outputs are in the `.txt` files with the same names.
