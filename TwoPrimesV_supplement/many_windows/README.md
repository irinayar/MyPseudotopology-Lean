# Late windows with at most K marks, bases that may share a prime

- `many_windows.py` (Python 3; `python -I many_windows.py`): for e^Y = 2^m (m = 4, 8, 12), R = 7/4, beta = 3/2,
  K = 0, 1, digit changes and non-zero digits, and the bases (6,10), (2,4) and, outside the hypothesis of the
  theorem, (2,3): it intersects in exact arithmetic the unions of digit cylinders with at most K marks in the
  window and computes the supremum of the distance from the moving grid.
- `many_windows.txt`: the output of one run.  For (6,10) and (2,4) the bound holds in 22 of 24 cases; the two
  failures are for (6,10), non-zero digits, K = 1, m = 8 and 12, with exact witnesses.  For (2,3) all 12 fail.

This is a finite computation at small heights.  A theorem about all large heights is neither proved nor
disproved by it.
