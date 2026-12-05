# Lines in the 3-torus

- `torus_density.py` (Python 3; `python -I torus_density.py`): for the bases 2, 3, 5 and heights Y = 6, ..., 14 it
  computes how close the line (P_1 t, P_2 t, P_3 t) mod 1, P_i = p_i^floor(Y/ln p_i), comes to 12 pseudo-random
  points, and prints the exponent -ln(d)/Y of the worst and of the median distance d.
- `torus_density.txt`: the output of one run.

A finite test in floating point with a few targets.  It is no part of a proof.
