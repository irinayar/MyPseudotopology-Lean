# A second computation of the three low-conductor certificates, and a block test

- `Certificates.cs` (.NET 9, checked integer arithmetic; build with the project file): the three certificates of
  the second article by an exact circular convolution digit by digit and a weighted sum kept by running
  moments.  Output of one run: `certificates.txt`; the fractions `numerator/denominator` are those of the
  article.  It is not the program which produced them.
- `block_tests.py` (Python 3; `python -I block_tests.py`): the inequality h^2 S_j <= (j+h-1)^2 S_h for 30 fixed
  weight vectors on cyclic groups, 4320 cases.  Output: `block_tests.txt`.

The first computation is one selected part of an energy, not a bound for the remaining frequencies.  The second
is a finite test of an inequality which has a general proof.
