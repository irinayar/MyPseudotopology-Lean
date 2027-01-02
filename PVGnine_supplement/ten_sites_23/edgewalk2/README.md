# Second edge walk on ten sites (PVGnine, remark on 23 patterns)

This folder continues `../edgewalk`. The first walk started from the six 18-pattern vertex laws of the catalogue (`T18.json`). It found five new classes (`T18new.json`), for 11 classes up to permutations of the sites and the change of all signs.

Run every program from this folder with `python -I <program>` (Python 3.13, numpy, scipy 1.18; `OPENBLAS_NUM_THREADS=1` was used). `ends.py`, `classify.py`, `exact23.py` and the json inputs are identical copies from `../edgewalk` and `..`.

| program | what it does | output |
|---|---|---|
| `walk.py 4` | Breadth-first walk over the classes. It expands the 5 new classes: it lists their positive sets of four patterns, walks each edge exactly to its other end, and classifies that end. It stops when a round finds no new class. | `walk.txt`, `walk_out.json` |
| `checkwalk.py` | Independent exact check of the 61 second-round edges, written without the code of `exact23.py` and `ends.py`. It checks that every end is a boundary law and a vertex with 18 patterns, and that every midpoint has 22 patterns of rank 21. | `checkwalk.txt` |
| `certwalk.py` | For each of the 61 ends, a site permutation (and a sign flag) that maps it onto its class representative. The map is then checked by plain set arithmetic. | `certwalk.txt`, `certwalk.json` |
| `stab.py` | Automorphism group orders of the 17 permutation classes of the first walk, the orbit sizes 10!/h, and whether the family is closed under the change of all signs. | `stab.txt` |
| `longedges.py 120` | Samples longer edges. For each of the 11 classes it solves 120 random linear programs whose basic solutions are minimal positive relations (HiGHS dual simplex). Each relation is checked exactly, its edge is walked exactly, and the end is classified. | `longedges.txt`, `longedges_out.json`, `longedges_summary.txt` |

## Results

- **The walk closes up.** All 61 edges from the 5 new classes end in the 11 known classes:
  - from new class 6 to class 0;
  - from 7 to classes 1, 4 and 5;
  - from 8 to classes 1 and 5;
  - from 9 to class 2;
  - from 10 to class 5.

  So the 11 classes are closed under edges with four new patterns. By the exact 23-pattern test (`../edgewalk/new23_*.txt` and `..`) no edge from them has five new patterns.
- **Symmetries.** The automorphism orders of the 17 permutation classes are 16, 16, 16, 1, 2, 6, 8, 1, 1, 9, 2, 2, 1, 8, 8, 2, 72. So the classes contain 24,872,400 labelled supports in total. The change of all signs pairs 15 of the classes among themselves: 6 pairs and 3 fixed classes. The complements of classes 5 and 9 are not among the 17.
- **Long edges.** The 1320 sampled minimal positive relations have 4 to 28 new patterns, 1216 of them 28. Their ends have 18 patterns for 7 edges (six with 4 new patterns, one with 6), all in the 11 classes. The other ends have 32 to 45 patterns.

  No new 18-pattern class was found. The sample does not cover all edges, so the list of vertex laws is not known to be complete.
