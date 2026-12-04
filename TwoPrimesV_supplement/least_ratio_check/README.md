# A consistency check on two ratios for bases with no common prime

- `ratio_check.py` (Python 3; `python -I ratio_check.py`): for a set of bases with no prime in all of them it
  computes the largest value T* of (lambda(B_1)+...+lambda(B_m))/(m-1) over the partitions into m >= 2 blocks and
  the least cost rho* of a merge tree, and checks s/(s-1) <= T* <= rho* <= 2 for some examples and for 4000
  random sets (fixed seed).  Output of one run: `ratio_check.txt`.

This is a test of finitely many cases in floating-point arithmetic.  It is not part of a proof.
