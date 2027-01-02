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

`classify.py` provides an invariant and an isomorphism test. It is the same file as in `PVGnine_supplement/ten_sites_23/edgewalk2`.

Results:
- |K| = 320, 10! and 640;
- 11340 components of size 60, one of size 25200000, and 5670 of size 480;
- 28602000 labelled laws in all.

All programs were run a second time inside this folder and gave the same output. Timing lines in `all21.txt` differ between runs.
