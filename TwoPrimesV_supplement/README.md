# TwoPrimesV: computational supplement

`golden_check/golden_check.py` (Python 3, standard library): `python -I golden_check.py` tests, in exact
arithmetic on random numbers, the integrality, the size bound and the three-term identity used in the
effective lower bound for digit changes in two coprime bases. Output in `golden_check.txt`. It is a test of
the algebra, not a proof.

`several_check/several_check.py` (Python 3, standard library): `python -I several_check.py` tests, in exact
arithmetic, the integers, the size bounds, the identity for the next mark and the two identities for the gaps
and the weighted sums used in the effective lower bound for any number of pairwise coprime bases (2 to 5 bases).
Output in `several_check.txt`. It is a test of the algebra, not a proof.

`merge_tree_controls/verify.py`: a test, on made-up integer vectors, of the statements on the least cost of a
tree of merges; see the README there.  It is not a proof.

`gap_necessary_test/gap_exact.py`: a finite test of a necessary condition behind the gap theorem for two bases;
see the README there.  It is not a proof.

`earlier_checks/`: further checks of computations of the earlier article; see the README there.  They are not
proofs.

`second_certificates/`: a second computation of the three low-conductor certificates of the second article,
and a finite block test; see the README there.
