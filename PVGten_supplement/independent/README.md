# PVG IX: a second computation for Theorem 1.1, and Theorem 2.1

These programs were written separately from `../verify.py`. Each one takes only its own files in this folder as input. Run each with `python -I <program>`; Python 3 and SymPy are needed, and all21.py also needs NumPy.

| program | what it does | output |
|---|---|---|
| `xch.py` | Rebuilds the 19 classes (the 17 of PVG VIII in `classes_out.json`, plus the complements of classes 6 and 10). It checks the pair counts and that the classes are inequivalent, and computes symmetries, exchanges of four blocks and the classes of all neighbours. It also builds the orbit graph, the groups K (with SymPy) and a direct labelled BFS of a small component. | `xch.txt` |
| `signs.py` | Finds the class of the complement of each of the 19 classes. | `signs.txt` |
| `all21.py` | The program `small_designs.py` of PVG VIII with two added lines, which write the 21 laws with 18 patterns to `all21.json`. | `all21.txt`, `all21.json` |
| `all21xch.py` | Matches the 21 laws with the 19 classes and finds the two laws outside the family. For those two it gives symmetries, exchanges, neighbour classes and complements. | `all21xch.txt` |
| `part3.py` | Computes the group K for the part {20, 21}, with the number and size of the labelled components and a direct BFS. It also counts all labelled laws with 18 patterns. | `part3.txt` |
| `triples.py` | For the 21 laws in `all21.json` (blocks as bitmasks), counts the triples of sites by the number of blocks containing them, checks a0+a3 = sum over block pairs of binom(|B∩C|,3) - 60, and counts the distinct symmetric differences (Remark 2.4 of PVG IX). | `triples.txt` |
| `erase3.py` | For the 21 laws, with each pattern equally likely, groups the patterns that agree outside each triple of sites, checks that every triple is mixed with probability 5/6, that no group has more than two patterns and that the mean conditional entropy is p/135 (p = pairs of blocks meeting in 4 sites); prints the group sizes, largest and mean loss by class (Remark 2.5 of PVG IX). | `erase3.txt` |
| `comp480.py` | Builds the component of T20 (480 vertices, degree 8) with the exchange search of `xch.py`, runs breadth-first search from every vertex (sphere sizes, distance to the opposite sign law), checks modulo three primes that the stated degree-21 polynomial annihilates the adjacency matrix and that every factor is needed, and prints the numerical eigenvalues with multiplicities (Remark 2.6 of PVG IX). | `comp480.txt` |
| `sparse.py` | Checks in rational arithmetic the laws with 23 and 21 patterns and the two ends of the segment of Theorem 3.1 of PVG IX (site probabilities 1/2, pair probabilities 2/9, positivity), the ranks of their pair-incidence matrices, their symmetries over all 10! site permutations and the complement orbits, the 23 patterns of the midpoint of the segment, and the class of its 18-pattern end. | `sparse.txt` |
| `law23.py` | The 23-pattern law alone: the same conditions, lexicographic indices, rank, the 23 x 23 minor with determinant 360, symmetries (Theorem 3.1(1) of PVG IX). | `law23.txt` |
| `face.py` | The smallest face containing the laws with 21 and 23 patterns: union of 31 blocks, rank 29, its four vertices with 21, 22, 23 and 27 patterns (Remark 3.3 of PVG IX). | `face.txt` |
| `few.py` | Checks in rational arithmetic the law with one block of probability 2/27 and the three-site laws for u = 0, 1/12, 1/6 (Proposition 3.4 of PVG IX), and goes through the 230300 sets of four orbits of the double five-cycle (Proposition 3.5(2)). | `few.txt` |
| `cycles.py` | Exact form of the double five-cycle search: for all 230300 sets of four orbits the 45 pair equations have no solution, even with negative weights (det of N^T N in exact integers; 440 sets of rank 3/4 by exact ranks), and the bound 5/38 for an orbit of one three-cycle (Proposition 3.5(2) of PVG IX). | `cycles.txt` |

`classify.py` provides an invariant and an isomorphism test. It is the same file as in `PVGnine_supplement/ten_sites_23/edgewalk2`.

Results:
- |K| = 320, 10! and 640;
- 11340 components of size 60, one of size 25200000, and 5670 of size 480;
- 28602000 labelled laws in all.

All programs were run a second time inside this folder and gave the same output. Timing lines in `all21.txt` differ between runs.
