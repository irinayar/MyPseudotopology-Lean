# Programs for "Further results on pseudotopological vector groups on the real line, VIII"

Python 3 with `numpy` and `scipy`. Run everything inside this folder. `F` stands for `../PVGeight_supplement/support_18_sites_28_classes`; the file `structures_18.json` there is the list of the 3581 matrices of Proposition 1.80(c) of the previous article. The `.txt` files are recorded outputs.

**The proof of Theorem 1.1 (no boundary law on 18 sites uses exactly 28 classes) depends on these programs.** The propositions in the sections on ordered sites and on reports do not.

**The proof that no boundary law on 18 sites uses exactly 29 patterns, so that S(18) = 30, depends on Theorem 1.1 and on the programs of the next section.**

**The proof that no boundary law on 18 sites uses exactly 29 classes depends on the programs in the folder `classes29`.**

## No law with exactly 29 patterns

Compile `twelve.c` and `pairsecond.c` first; the command is in the first lines. Run the programs in the given order. The last argument 14 is the number of processes.

**First step: the twelve patterns with equal values at two sites with C = -5.** `twelve.c` searches with floating-point numbers and writes a log of all its steps. The class `Checker` in `twelve.py` reads the log, builds every condition again from the patterns, tests every contradiction with integers, and makes sure that no case was left out.

| Command | What it does |
|---|---|
| `python twelve.py list 14` | **Used in a proof.** All 107476 matrices for the four special sites, counted in two ways. 101989 of them are excluded by the conditions for six sites, with the check. It writes the other 5487 to `twelve_roots.npy`. Output: `twelve_list.txt`. |
| `python twelve_all.py 14` | **Used in a proof.** The complete search for the other twelve sites, for all 5487 matrices, with the check of every step. Three matrices are divided into parts. Two matrices, 541 and 583, have solutions: 40016 and 4320. About one hour. It writes `twelve_all.pkl`. Output: `twelve_all.txt`. |
| `python twelve_complete.py 14` | **Used in a proof.** The logs for the matrices 541 and 583 again: every log is complete, the only cases left are the solutions, and they are the same as before. |
| `python classes12.py` | **Used in a proof.** The probabilities of the twelve patterns are determined in every solution: four times 5/170 and eight times 7.5/170. Up to symmetry there are 356 sets. It writes `sets12.json`. |
| `python equality.py 4` | Not used in a proof. For the 356 sets it looks for all integer vectors that give equality in condition (d) and counts the balanced patterns that this leaves. No vector contradicts (d). |
| `python overlap.py matrices29_d6.json` | Not used in a proof. Integers only. Two conditions on the matrix of a law with exactly 29 classes, tested on the 5298 matrices. No matrix satisfies both. Output: `overlap.txt`. |
| `python twelve.py control` | Damaged logs must be rejected by the check. If one exclusion is left out of a log, a second direct reading of the log must agree with the check. Ten minutes or less. Output: `twelve_control.txt`. |
| `python twelve_exact.py` | A separate reading of a sample of the contradictions, written from the conditions and not from `Checker`. |
| `Checker`, new version | On 2026-12-30 the integer arithmetic of `Checker` in `twelve.py` and `classes29/classes.py` was corrected. The old version could accept a false contradiction with multipliers above 10^13, because a sum left the range of 64-bit integers. `twelve.c` and `classes.c` never write such multipliers. The search and the list of `classes.py`, the tests of `twelve.py`, and the complete searches `twelve_all.py` and `twelve_complete.py` were repeated with the new version, with the same results (finished on 2026-12-31). |
| `python twelve_planted.py 12` | A test that the search does not lose solutions: with weaker conditions some sets are allowed, and the search must find exactly those for which a separate program finds no contradiction. Two minutes. |

**Second step: a second pair of sites, and the other patterns.** The probabilities are written in the unit 1/340.

| Command | What it does |
|---|---|
| `python pairsearch.py 14` | **Used in a proof.** For the 356 sets and the 152 other pairs of sites: all possible twelve patterns of the second pair. There are 47236 possibilities. A pattern is excluded only by a vector with integer entries. |
| `python types29.py 14` | **Used in a proof.** The same up to symmetry: 14928 sets of 14, 16 or 18 known patterns. It writes `types2.pkl`. |
| `python certify29.py 14 types2.pkl cert2.pkl` | **Used in a proof.** For 14908 of the 14928 sets it finds integer multipliers for a contradiction. It writes them, and the list of the 20 other sets, to `cert2.pkl` (about 55 MB). |
| `python thirdpair.py 14` | **Used in a proof.** For the 20 sets and the 151 other pairs of sites: 2752 possibilities, 1186 up to symmetry. It writes `types3.pkl`. |
| `python certify29.py 14 types3.pkl cert3.pkl` | **Used in a proof.** Contradictions for all 1186 sets. |
| `python reader29.py 14 cert2.pkl types2.pkl`, then `python reader29.py 14 cert3.pkl types3.pkl` | **Checks these contradictions with integers and fractions only.** It imports none of the other programs, and computes the possible patterns, the bounds and all conditions again. |
| `python pairsecond.py 14` | A second program for the second and the third pair of sites. It adds the patterns in another order and finds the same 47236 and 2752 possibilities. |
| `python reader29_test.py` | Tests of `reader29.py`. The known law with 30 patterns must satisfy all conditions, with the numbers for 29 patterns changed accordingly. Damaged contradictions must be rejected, except when they are still true. |

The outputs are in the `.txt` files with the same names; for the two runs of `certify29.py` and `reader29.py` they end with `_2` and `_3`. The `.pkl` files are written by the programs.

## No law with exactly 29 classes

A class consists of a pattern and its opposite. The programs are in the folder `classes29`. Run them inside that folder, in the given order, with this folder's `sets12.json`, `twelve_roots.npy` and `twelve_lattice.h` in place. Compile `classes.c`, `eight.c` and `again8.c` first; the command is in the first lines. An argument 12 is the number of processes. Weights are counted in the unit 1/170 or in a fraction of it.

**First part: the twelve classes with equal values at two sites with C = -5.**

| Command | What it does |
|---|---|
| `python classes.py list 12` | **Used in a proof.** All 1098 matrices for the four special sites, counted in two ways. 867 of them are excluded by the conditions for six sites, with the check. It writes the other 231 to `classes_roots.npy`. Output: `classes_list.txt`. |
| `python classes.py search 12` | **Used in a proof.** The complete search for 230 of the 231 matrices. The class `Checker` reads the log of every search, tests every contradiction with integers and makes sure that no case was left out. There is no solution. It writes `classes_done.jsonl`. Output: `classes_search.txt`. |
| `python classes.py count` | The total numbers. Output: `classes_count.txt`. |
| `python overflow.py` | A test of the arithmetic in `Checker`. A false contradiction with multipliers of 17 digits must be rejected, a true contradiction must be accepted, and 4000 random combinations must give the same result as Python integers. Output: `overflow.txt`. |

**Second part: the last matrix.** Its rows are 0, 0, 0, 0, 7, 7, 11, 11, 13, 13, 14, 14. The article shows by hand which structure follows. `structure.py` tests this structure on the 356 sets of `sets12.json`.

| Command | What it does |
|---|---|
| `python eight.py` | **Used in a proof.** All sets of eight classes in the first four splits that satisfy the conditions for pairs. |
| `python psd8.py`, then `python orb8.py` | **Used in a proof.** The sets for which the remaining matrix can have no negative direction, and the same up to symmetry. `psd8.py` uses floating-point numbers; the next program confirms it. |
| `python again8.py 12`, then `python cmp8.py` | **Used in a proof.** The same enumeration again, in another order and with integers only. `cmp8.py` compares the two lists and looks for the 356 known sets in them. |
| `python filt8.py` | **Used in a proof.** Excludes sets of eight classes by the condition for one balanced pattern. `control.py` computes a witness for every excluded set again. |
| `python fifth.py`, then `python exact5.py 12` | **Used in a proof.** All possible pairs of classes in a fifth split. `fifth.py` uses floating-point numbers. `exact5.py` confirms every exclusion with vectors with integer entries and finds the same pairs. |
| `python lpfive.py`, `python five_orb.py`, `python cert10.py 12` | **Used in a proof.** Sets of ten classes up to symmetry, and one certificate in whole numbers for each set that one linear program excludes. |
| `python finish.py 12` | **Used in a proof.** The other 112 sets: six cases for each, with a list of bounds and a contradiction, all in whole numbers. It writes the folder `last`. |
| `python reader.py ten 12` and `python reader.py last 12` | **Checks these certificates with integers and fractions only.** It does not search and does not use linear programs. Outputs: `reader_ten.txt`, `reader_last.txt`. |
| `python check126.py certificates126.npz 4` | A short separate check of the 4609 certificates for sets of ten classes, from the data file alone and without the other programs. Two minutes. `certificates126.npz` holds plain integer arrays: the 231 matrices from `classes.py list` (`matrices`), the 32299 sets of eight classes from `orb8.py` (`eight`), the 4721 sets of ten classes (`ten`, first the 4609 and then the 112 others), and the multipliers (`linear`, `Q`, `mu`). A class is an 18-bit number, with bit i set for the value -1 at site i. |
| `python check126_last.py certificates126.npz logs126.npz 4` | The same kind of check for the last 112 sets, from the two data files alone and without the other programs. Half a minute. It tests every bound and every final contradiction in all six cases of each set. It also tests the 9698 pairs of a fifth split: each of them, with its eight classes, is mapped by a permutation of the sites to one of the 4721 sets. Output: `check126_last.txt`. In a test the last contradiction was removed from one case of every set, or its sign was changed, and all 112 sets were rejected. When one bound was made smaller by 0.3, all 75 changed lists were rejected. |
| `python pack126.py certificates126.npz 4` | Writes `logs126.npz` from the files of `fifth.py`, `five_orb.py`, `cert10.py` and `finish.py`. Contents of `logs126.npz`: `pairs` (number of the set in `eight`, and the two classes), `pair_type` (number of the set in `ten`) and `pair_sites` (the permutation); for the last 112 sets `last` (number in `ten`), `fifth` (the two classes of the fifth split), `low` (lower bound of their weights in the unit 1/3400), `kernel` (vectors orthogonal to all other used classes) and `sites`; `entry` (set, case 0 to 5, kind 0 for a bound, 1 for a class that is not used, 2 for the final contradiction, class, bound times 1000), and the multipliers `y` for the products of two sites and `mu` for the numbers of classes. |
| `python control.py` | Tests. Damaged certificates must be rejected, except when they are still true. |

`tree.py` and `orb10.py` are used by the other programs. The outputs are in the `.txt` files with the names of the programs. The `.npy`, `.npz`, `.pkl` and `.jsonl` files are written by the programs.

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
| `python pins_more.py` | Exact checks of parts (x) to (xv) of the proposition on pins: pins chosen after the missing edges are known, any number of pins with dependent errors, the worst dependence, pins on a cycle, the rule with one edge removed or contracted, and the error probabilities from three reports. |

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
| `python laws30.py` | **Used in a proof.** The three counts for the laws with 30 classes on 18 sites (12 sets of classes, 47 and 27 laws with 30 patterns): it lists the 840 planes and 5040 grid graphs on nine points and counts orbits, directly and with the lemma of Burnside. It also checks the equations for a boundary law with integers. 45 seconds. |
| `python check30.py` | A second check that no two of the 12 sets of classes are equal up to permutations of the sites and signs of the patterns. It uses only the 30 x 18 matrices of the patterns, which it takes from `laws30.py`. A few minutes. |
| `python symmetry30.py 5` and `python symmetry30.py 7` | **Used in a proof (order 5).** Laws with exactly 30 classes on 18 sites have no symmetry of order 5 with three cycles: it lists all sets of six vectors of sums over the orbits with products at most 0 and solves the linear equations for the weights with fractions. It also excludes order 7 with two cycles; the article proves this case by hand. A few seconds. |
| `python symmetry30_check.py 18 7 2` and `18 5 3` | The same two cases with a different calculation, for any number of sites `n`, a prime `p` and `c` cycles. As a test it finds laws for `10 7 1` and `14 11 1`. A few seconds. |
| `python twopairs.py` | Symmetries of order 2 of laws with exactly 30 classes on 18 sites that exchange exactly two pairs of sites. The article excludes them by hand. The program checks the table of bounds in that proof with fractions, for all numbers of orbits, and the values of W on random patterns. Not used in a proof. A few seconds. Output: `twopairs.txt`. |
| `python swaps30.py 10` | **Used in a proof.** Needs numpy and scipy. Symmetries of order 2 of laws with exactly 30 classes on 18 sites that exchange exactly three pairs of sites. It goes through the numbers of orbits for the 13 types and the numbers of fixed classes in the four sets. Nine lists of types are left. The 44 cases at the end of step 3 are different numbers of fixed classes in the four sets. Two cases with the same numbers and different signs of the sums are counted once. Every other case has multipliers that are tested with integers. The argument is the number of processes; about two minutes. |
| `python swaps30_bounds.py` | **Used in a proof.** The bounds for three of these nine lists, again with integers, and a control of the cases in the proof by hand for two others. The remaining lists are excluded by hand in the article. A few seconds. Output of both programs: `swaps30.txt`. |
| `python swaps4_lists.py 4 13` | **Used in a proof.** Needs numpy and scipy. Symmetries of order 2 of laws with exactly 30 classes on 18 sites that exchange exactly four pairs of sites: the possible lists of types of the orbits. 406 lists are left and are written to `swaps4_lists_4.json`. Every other case has multipliers that are tested with integers. With 3 in place of 4 it is a control for three pairs. The last argument is the number of processes; about five minutes. |
| `python swaps4.py 4 13` | **Used in a proof.** The tables of signs for these lists, first at the four pairs and then at the ten other sites. No table is left. Compile `swaps4.c` first; the command is in its header. Every dropped table has a certificate with integers. About ten minutes with 13 processes. If a list of rows in the program is full, the table is reported as stopped; this did not happen. |
| `python swaps4.py 3 2`, `python swaps4.py 8 2 known` and `python swaps4.py 6 2 known` | Controls. For three pairs 24 of the 26 lists are excluded in a few minutes, in agreement with the proof in the article. The list with 8 orbits and one list with 9 orbits take much longer; we stopped these searches, and they had found no table. For the lists of types of the known laws with symmetries that exchange 8 or 6 pairs the program finds complete tables, and all of them are laws, which is tested with fractions. Output of all these runs: `swaps4.txt`. |
| `python swaps5_supports.py 5 13` | **Used in a proof.** Symmetries of order 2 of laws with exactly 30 classes on 18 sites that exchange exactly five pairs of sites: for every set of pairs the number of orbits that split exactly these pairs. 240323 systems of numbers are left and are written to `swaps5_supports_5.json` (16 MB, not stored here because this program makes it). Compile `swaps5_supports.c` first; the command is in its header. Every other case has multipliers that are tested with integers. The last argument is the number of processes; about 40 minutes. |
| `python swaps5_signs.py 5 13` | **Used in a proof.** Needs numpy. The signs for these systems. 30192 lists of types are left and are written to `swaps4_lists_5.json`. Compile `swaps5_signs.c` first. About half an hour. |
| `python swaps4.py 5 13` | **Used in a proof.** The tables of signs for these lists, first at the five pairs and then at the eight other sites. No table is left. About five minutes. Output of these three programs: `swaps5.txt`. |
| `python swaps5_supports.py 4 2`, `python swaps5_signs.py 4 2`, `python swaps5_compare.py 4`, and the same with 3 in place of 4 | Tests. For three and four pairs the new programs and the inequalities of `swaps4_lists.py` leave exactly the lists of `swaps4_lists_3.json` and `swaps4_lists_4.json`. |
| `python swaps5_test.py 6` and `python swaps5_test.py 8` | Tests with the lists of types of the known laws with symmetries that exchange 6 or 8 pairs. The first program keeps all their beginnings (for 8 pairs a part of the beginnings is tested), and the second one finds their signs. Output of all tests: `swaps5_tests.txt`. |
| `python small_supports.py` | Exact checks for the section on small supports: the sums of the orders of the Hadamard matrices for all 1415 pairs (q, k), the rank of the equations for the 18 patterns on ten sites, the transposed matrices for the quadratic residues, and the numbers in the proof that a law with 18 patterns on 12 sites has a distance of at least 10/99 from the uniform law on its patterns. One second. Output: `small_supports.txt`. |
| `python cubic_graphs.py` | **Used in a proof.** Distance from the uniform law for laws with n+10 patterns, n divisible by 4. All 8 x 8 matrices with entries 0 and 1 and with three ones in every row and column, up to permutations (51, counted in two ways), and their singular values: this is the case n = 16. Also checks of the trace formula and of the counting lemma, the law on 16 sites that attains the bound, and the quotients of consecutive orders 2^a 12^b. Needs numpy. About 15 seconds. Output: `cubic_graphs.txt`. |
| `python twelve_form.py` | A second check of the count of the laws with 18 patterns on 12 sites that come from a boundary law on 6 sites and eight patterns (u,-u): the 12 systems of ten triples, the 30 planes with seven points, the four laws in exact fractions, and their numbers of symmetries 96, 96, 48, 48. The proof in the article is by hand. Two seconds. Output: `twelve_form.txt`. |
| `python fourteen.py` | A second check of the count of the laws with 22 patterns on 14 sites in which every pattern splits one of seven pairs or all of them: the 240 matrices C, the 30 planes, the six laws in exact fractions, their distance 14/143 from the uniform law, their third and fourth moments, and their numbers of symmetries 168, 168, 24, 24, 24, 24. The proof in the article is by hand. Two seconds. Output: `fourteen.txt`. |
| `python every_form.py` | Exact checks for the proof that every law with 18 patterns on 12 sites and every law with 22 classes on 14 sites has the known form: the two quadratic forms for all balanced patterns, the possible products of two patterns, the case of four split pairs, and the identities on the ten known laws. Needs `twelve_form.py` and `fourteen.py` in the same folder. The proof in the article is by hand. A few seconds. Output: `every_form.txt`. |
| `python small_designs.py` | **Used in a proof.** All laws with 14 patterns on 8 sites (4 up to permutations of the sites) and with 18 patterns on 10 sites (21 up to permutations), with their numbers of symmetries, and a check that counts pairs of partners in two ways. Needs numpy. About 25 seconds. Output: `small_designs.txt`. |
| `python extensions.py` | Checks of the explicit growth bound for S(n), of the bound for the probability of a subspace (laws on 10, 12 and 14 sites, in fractions), and of the additions on ordered sites and on reports: the perturbed closest law, the sharper nesting bound, several paths, relative errors for three readers, bounds with missing reports, pins on a path, and the formula with two cosets. The proofs in the article are by hand. Half a minute. Output: `extensions.txt`. |
| `python pattern_numbers.py` | Which numbers of patterns a boundary law can have. Complete list for 6 sites; laws with 14 and 17 to 27 patterns on 8 sites and with 18, 22 and 24 to 44 patterns on 10 sites; and n(n-1)/2 independent patterns with positive probabilities for even n from 8 to 24. Integer arithmetic only. Input: `pattern_numbers.json`, which was found by `pattern_numbers_search.py` (random linear programs, about two minutes, needs numpy and scipy). Half a minute. Output: `pattern_numbers.txt`. |
| `python fixed30.py` | Symmetries of laws with exactly 30 classes on 18 sites. It lists all symmetries of the 12 known sets of classes and tests the inequality for the fixed classes on them. It also goes through the cases of the proof with fractions. Not used in a proof, except for the numbers of symmetries of the 12 sets. 25 seconds. |
| `python five30.py 12 9`, then with 6, 3 and 0 in place of 9 | **Used in a proof.** Laws with exactly 30 classes on 18 sites and a symmetry of order 3 with five cycles. The last number is the number of fixed classes. Compile `five30.c` first; the command is in its first line. Every discarded table has a certificate with integers. The tables that are left are written to `five30_9.json` and so on. Two minutes for 9 and 6 together, six minutes for 3 and two minutes for 0, with 12 processes. |
| `python five30_exact.py five30_9.json five30_6.json five30_3.json five30_0.json` | **Used in a proof.** The 976 tables that are left, with fractions: in 964 of them some class has a weight that is not positive, and in the other 12 the sums for two cycles cannot be equal. A few seconds. Output of both programs: `five30.txt`. |
| `python four30.py 12 7`, then with 8 and 10 in place of 7 | **Used in a proof.** Laws with exactly 30 classes on 18 sites and a symmetry of order 3 with four cycles. The last number is the number of orbits with three classes. Compile `four30.c` first; the command is in its first line. Every discarded table has a certificate with integers. No table is left for 7 and 10. The 166 tables that are left for 8 are written to `four30_8.json`. A few seconds for 7 and for 10, and about ten minutes for 8, with 12 processes. |
| `python four30_sets.py 12 3 0 24` | **Used in a proof.** The same for nine orbits with three classes. There are three fixed classes, and the program goes through all sets of three, up to permutations of the sites and of the cycles (`four30_orbits.py`). No table is left. Half a minute with 12 processes. |
| `python four30_exact.py four30_8.json 10` | **Used in a proof.** Needs scipy. The 166 tables that are left. Multipliers that are rounded to fractions give upper bounds for the weights of the 64 possible fixed classes and a lower bound for their sum. Six fixed classes are not enough for this sum. Ten seconds. |
| `python four30_ten.py 8` | Not used in a proof. A second method for ten orbits with three classes, with integers only. A few seconds. |
| `python four30_equations.py CLANG` and `python four30_planted.py CLANG 10 0 120` | Tests of `four30.c`; `CLANG` is the path of the compiler. The uniform law on all balanced patterns satisfies all equations of the program. In 120 random cases with changed right sides, which have a known solution, the program does not lose this solution. Half a minute. Output of all these programs: `four30.txt`. |
| `python group30.py 16 0 141 1 x` | **Used in a proof.** Needs numpy. Laws with exactly 30 classes on 18 sites whose set of classes is preserved by a group of 16 permutations. `groups.py` lists the 141 possible groups, and the program searches all sets of orbits of classes for each of them. Compile `group30.c` first; the command is in its header. Without `x` the normalizer of the group is used to avoid repetitions (`normal.py`). The three numbers 0, 141, 1 are the first group, the end and the step, so the work can be divided. Most groups take 5 to 50 seconds, number 104 takes 4 minutes and number 15 takes 17 minutes. The laws are written to `group30_16_4.json` and so on: each class is a number from 0 to 24309 in the order of `itertools.combinations(range(1,18),8)`, and its weight has the unit 1/170. Output: `group30.txt`. |
| `python group30_known.py 16` and `python groups_test.py 3000` | Tests. The first program calculates without a search how many laws from the construction each of the 141 groups preserves. These are exactly the numbers that the search finds. The second program makes groups by adding random permutations to smaller groups and compares them with the list of `groups.py`. Three minutes. Set PYTHONHASHSEED=0. Output: in `group30.txt`. |
| `python six30_supports.py` | Laws with exactly 30 classes on 18 sites and a symmetry of order 3 with six cycles: the possible sets of 9, 6, 3 or 0 fixed classes up to permutations of the six cycles (1, 3, 2, 1 sets). A few seconds. |
| `python six30_seven.py` | Control of the proof by hand for seven orbits with three classes: the possible values of W, and all cases of the proof with fractions. Less than a second. Output: `six30_seven.txt`. |
| `python six30.py 12 7`, then with 8, 9 and 10 in place of 7 | **Used in a proof.** First step for this case: all tables of sums over the cycles. For 7 there is now a proof by hand, and this run is only a control. The last number is the number of orbits with three classes. Compile `six30.c` first; the command is in its first line. Every discarded table has a certificate with integers. 0, 325, 914 and 51 tables are left and are written to `six30_7.json` and so on. Other runs can leave slightly different numbers of tables, because the multipliers are found with floating-point numbers. About five minutes together, with 11 processes. |
| `python six30_places.py six30_9.json 9 6`, then with 8 and 10 in place of 9 | **Used in a proof.** Needs scipy. Second step: the places of the entries in every cycle. All bounds are calculated with fractions. 0, 18 and 72 arrangements are left for 8, 9 and 10, and all weights are determined. They are written to `places_9.pkl` and so on. Three minutes for 9 with 6 processes, a few seconds for the others. |
| `python six30_laws.py places_8.pkl places_9.pkl places_10.pkl` | **Used in a proof.** Checks with integers that the 90 arrangements are laws, and finds for each one the plane and the grid graph. So it is one of the 12 sets of `laws30.py`. Only three of these sets occur. 15 seconds. |
| `python six30_planted.py CLANG 6 0 120` and `python six30_shuffle.py 5 12` | Tests. In 120 random cases with changed right sides, which have a known solution, `six30.c` does not lose this solution. If the cycles, the orbits and the signs in the tables are changed at random, the second step finds the same numbers of arrangements. One minute. Output of all these programs: `six30.txt`. |

The outputs are in the `.txt` files with the same names.

## No law with exactly 32 classes on 22 sites or 36 classes on 26 sites

**The proof that every boundary law on 22 sites uses at least 33 classes, and every boundary law on 26 sites at least 37 classes, depends on these programs.** So S(22) is 33 or 34, and S(26) is at least 37. Compile `tenmore.c` and `tensecond.c` first; the command is in the header of `tenmore.py`.

| Command | What it does |
|---|---|
| `python tenmore.py 22 4` | **Used in the proof.** Lists all block matrices that a law with n+10 classes can have, here 88. The last number is the number of processes. A branch is dropped because of the matrix Q only if an integer vector y with y^T Q y < 0 is found. One minute. Writes `tenmore22.json`. With 26 in place of 22 it finds 367 matrices (`tenmore26.json`, about three quarters of an hour with six processes), and with 18 it finds the 860 matrices of `blocks.py` again. Output of the three runs: `tenmore_lists.txt`. |
| `python tensecond.py 22 3 1e11 tenmore22.json` | A second program for the same list, written with another method: a fixed order of the blocks, and another rule for equal blocks. Here too a branch is dropped because of Q only if an integer vector y with y^T Q y < 0 is found. Each matrix is then checked with fractions. It finds the same matrices for 18, 22 and 26 sites. One minute for 22 and about ten minutes for 26. Output: `tensecond.txt`. |
| `python tenmore_tests.py 22 tenmore22.json tenmore_cert22.json` | The search for the certificates: for each matrix two test functions that exclude it. Linear programs with floating-point numbers; needs scipy. One and a half minutes. Output: `tenmore_tests22.txt`. For 26 sites: seven minutes, `tenmore_cert26.json` and `tenmore_tests26.txt`. |
| `python tenmore_check.py 22 tenmore22.json tenmore_cert22.json` | **Used in the proof.** Checks all certificates with integers and fractions. It does not use the program that found them. Half a minute. Output: `tenmore_check22.txt`. For 26 sites: two minutes, `tenmore_check26.txt`. |
| `python tenmore_random.py 26 tenmore26.json 3 150` | Not used in the proof. A random search for block matrices; everything it finds must be in the list. It finds only few matrices. Output for 18, 22 and 26 sites: `tenmore_random.txt`. |
| `python tensecond.py 30 4 1e11 -` and `python tenmore_sample30.py` | Not used in a proof. The number of matrices for 30 sites, 51331, with `tensecond.c` compiled with `-DFLOAT`, and test functions for a random sample of 60 of them, in floating-point numbers. All 60 are excluded. This version does not test the proposals, so it prints 0 proposals not confirmed. The list has 26 megabytes and is not stored here. Outputs: `tensecond30.txt`, `tenmore_sample30.txt`. |
| `python tenmore_control.py` | Controls of the check: changed certificates and changed matrices. Wrong certificates are rejected. One certificate also excludes another matrix of the same size; this is possible, because all conditions are checked for that matrix. Output: `tenmore_control.txt`. |

## Laws with n(n-1)/2 patterns and linearly independent vectors

**The proof that for every even n from 8 to 200, and for n = q+1 with an odd prime power q from 7 to 4999, every number of patterns from n(n-1)/2 on occurs depends on these programs.** All need numpy.

| Command | What it does |
|---|---|
| `python independent_fields.py 5000 direct` | **Used in the proof.** For each of the 697 odd prime powers q from 7 to 4999 it finds a set D in the field with q elements that satisfies the conditions of the theorem. Integers only. For q < 50 it also writes down all patterns, checks the law pair by pair, and computes the rank of all vectors. A few minutes. Output: `independent_fields.txt`. |
| `python independent_primes.py 5000` | A shorter program for primes q only, written with another method for the sums. It finds the same sets. Output: `independent_primes.txt`. |
| `python independent_formula.py 7 50000` | Primes p only. Uses the closed formulas of Theorem 4.18(3) and no sums over pairs. Same sets and trials as above for p < 5000; finds a set for all 5130 primes 7 <= p < 50000. Output: `independent_formula.txt`. |
| `python formula_check.py` | Checks the formulas of Theorem 4.18(3) against direct sums over pairs for all primes 7 <= p < 114 and all allowed t (30278 cases, 0 mismatches). Output: `formula_check.txt`. |
| `python cyclic_search.py 8 200 cyclic_data.txt` | The search for the laws with 8 to 200 sites, with floating-point numbers. The program appends to the file, so delete it first. Other versions of numpy can find other laws. One minute. Output: `cyclic_data.txt`, `cyclic_search.txt`. |
| `python cyclic_check.py cyclic_data.txt direct` | **Used in the proof.** Checks these laws with integers. It does not use the search program. For n up to 40 it also checks the law pair by pair and computes the rank of all vectors in the plain way. One minute. Output: `cyclic_check.txt`. |
| `python cyclic_search.py 202 400 cyclic_data_202_400.txt` | The same search for 202 to 400 sites (numpy 2.5.5, OPENBLAS_NUM_THREADS=2). It found a law for every even n, at the first of 50 random trials except for n = 340, 350, 374 (second trial). About four minutes. Output: `cyclic_data_202_400.txt`, `cyclic_search_202_400.txt`. |
| `python cyclic_check.py cyclic_data_202_400.txt` | **Used in the proof.** The exact check of these 100 laws, as above but without the direct part. About ten minutes. Output: `cyclic_check_202_400.txt`. |
| `python pair_check.py cyclic_data_202_400.txt 202 250` | A second, independent check of the laws for 202 and 250 sites: it writes down all translates, counts every pair of sites (not only one pair of each orbit), solves for the probabilities with fractions and checks positivity, total mass 1, fair bits and the value of every pair. It does not check the rank. About six minutes. Output: `pair_check.txt`. |

Until commit 84dc90c the program `pattern_numbers.py` was called `numbers.py`. This name hides a module of Python that numpy needs, so programs with numpy could stop with an error in this folder.
