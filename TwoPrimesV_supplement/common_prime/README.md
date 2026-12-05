# Empty windows for bases with a common prime

- `empty_windows.py` (Python 3; `python -I empty_windows.py`): for the bases 6,10,14, then 6,10 and 6,15,21, a
  few ratios R and heights Y = 8, 10, 12, 14, it lists in exact arithmetic all choices of one digit cylinder per
  base (no non-zero digit at the places n+1..m, n = floor(Y/ln p), m = floor(RY/ln p)) which have a common point,
  and counts those in which the left ends of all the cylinders are equal (the word 'grid' in the output:
  one point of g(Y)^(-1) Z) and those in which they are not ('other').  Points of the cylinders other than the
  left ends need not lie on a grid.  It first compares the cylinders with
  direct digit extraction.
- `empty_windows.txt`: the output of one run.  Above the ratio T of the first line of each block no choice with
  different left ends occurs; below it some do.

This is a finite computation at small heights.  A theorem about all large heights is neither proved nor
disproved by it.
