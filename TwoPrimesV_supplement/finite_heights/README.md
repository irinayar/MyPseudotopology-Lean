# Digit cylinders at small heights

- `finite_heights.py` (Python 3; `python -I finite_heights.py`): for e^Y = 2^(4m), R = 5/2, beta = 9/4 it
  intersects, in exact arithmetic, the unions of digit cylinders of several bases with at most K digit changes
  (or non-zero digits) in (Y, RY], and computes the supremum of the distance of such numbers from the grid.
  It first compares its cylinders with direct digit extraction in 54 cases.
- `finite_heights.txt`: the output of one run (48 cases; 39 meet the bound at that height, 9 do not).

This is a finite computation at small heights.  A theorem about all large heights is neither proved nor
disproved by it.
