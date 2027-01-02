# Exact check of the 23-pattern test on 10 sites

Exact (rational and modular) version of the floating-point test in the parent folder, for the remark after Proposition 4.19 in PVGnine (Question 6.3).

- `mk1.py` writes `T18.json`: the six vertex laws with 18 patterns (`vert_1.json` entries 0, 1 and `vert_2.json` entries 0, 4, 5, 6).
- `exact23.py T18.json w` (w = 0..5):
  1. exact images of the 234 outside patterns in Q^45 / span(a_x : x in T), computed with Fractions and scaled to primitive integer vectors (dimension 27);
  2. a fixed random linear map to 9 coordinates modulo the prime 1000003. A rational dependency stays a dependency modulo p, so no dependent set is lost. The program stops if some triple is dependent modulo p (this never happens, so every three images are independent over Q). For each triple i<j<k it eliminates the three and lists every pair of later residues that are proportional or zero;
  3. every listed five-set is decided with rational arithmetic: the space of relations and whether a relation with all coefficients > 0 exists. Four-element subsets are also tested (positive fours give laws with 22 patterns, which are allowed).
- `exact22.py`: for the six vertex laws with 22 patterns, the exact images of the 230 outside patterns; none is 0.

| support | listed five-sets | dependent (nullity 1) | positive fives | positive fours |
|---|---|---|---|---|
| 0 | 12108 | 12108 | 0 | 12 |
| 1 | 2774 | 2774 | 0 | 10 |
| 2 | 2774 | 2774 | 0 | 10 |
| 3 | 3298 | 3298 | 0 | 12 |
| 4 | 3036 | 3036 | 0 | 11 |
| 5 | 3812 | 3812 | 0 | 14 |

Outputs: `exact23_0.txt` ... `exact23_5.txt`, `exact22.txt`. About 5 minutes per support.

Conclusion: no law on 10 sites with 19, 20, 21 or 23 patterns contains one of these twelve supports. The list of vertex laws comes from a random search and may be incomplete, so Question 6.3 stays open.
