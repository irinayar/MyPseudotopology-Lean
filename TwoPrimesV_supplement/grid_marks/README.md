# Marks of common-grid numbers, and the empty-window step

- `grid_marks.py` (Python 3; `python -I grid_marks.py`): (1) for the bases 6 and 10 and `T = a/2^h`, the smallest
  number of non-zero digits and of digit changes in both bases over all odd `a < 2^h`, for `h <= 20`;
  (2) for some pairs of bases and `R = 2 - lambda + 0.1`, the last tested height `Y <= 200` at which the sizes of the
  two denominators do not yet force two close cuts to be equal.
- `grid_marks.txt`: its output.

Finite computations; they are no part of a proof.

- `audit_check.py` (Python 3; `python -I audit_check.py`; written in an independent audit): checks exactly, in the
  bases 2 to 8, that the least exponent of a constant-tail rational is the place of its last change, the chain
  inequalities for its integer, and that passing to the usual expansion adds at most two changes; and a counting
  inequality on all patterns of up to 14 occupied or empty windows.
- `audit_check.txt`: its output.
