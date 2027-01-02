# Edge walk from the vertex laws with 18 patterns on 10 sites

For the remark on 23 patterns on 10 sites after Proposition 4.19 in PVGnine (Question 6.3). Continues `../exact`.

- `ends.py noclass`: for each of the six supports in `T18.json`, lists every set of four outside patterns whose images in Q^45/span(a_x : x in T) have a relation with all coefficients > 0 (same method as `exact23.py`: modular listing, then rational decision). Each such set gives an edge of the polytope of laws. The program walks along it to the other end in exact arithmetic and checks that the endpoint is a law (every pair probability 2/9). Output: `ends.txt` and `ends_edges.json` (69 edges with exact endpoint weights). `exact23.py`, `vert_1.json` and `vert_2.json` here are identical copies of `../exact/exact23.py`, `../vert_1.json` and `../vert_2.json`. The classification at the end of `ends.py` uses the networkx matcher. It is very slow on these regular designs, so it was skipped (`noclass`) and replaced by `classify.py`.
- `checkends.py`: an independent exact check, written without the code above. It verifies each of the 69 endpoints:
  - it is a boundary law with 18 patterns;
  - its 18 vectors are independent, so it is a vertex;
  - the midpoint with the start vertex has 22 patterns;
  - those 22 vectors have rank 21, so the segment is an edge.
  
  Output: `checkends.txt`.
- `classify.py`: classes up to permutations of the sites (`perm`), and up to permutations and the change of all signs (`perm+sign`, i.e. complements of all 5-sets). It compares them with the catalogue `vert_1.json + vert_2.json`, using invariants plus an exact backtracking search for a site permutation. Output: `classify.txt`, `classes_out.json`, and `T18new.json` (the 5 new perm+sign classes).
- `pairwise.py`: tests the 6 old and 5 new supports pairwise and prints the separating invariant. For each t = 0..3 it counts the triples of sites that lie in exactly t of the 18 positive 5-sets. Output: `pairwise11.txt`.
- `exact23.py T18new.json w` (w = 0..4): the exact 23-pattern test on the new supports. Output: `new23_0.txt` ... `new23_4.txt`.

Results:
- 69 edges give 69 distinct labelled 18-pattern vertex laws.
- Up to permutation they form 17 classes, up to permutation and sign change 11 classes: the 6 old supports (pairwise different) and 5 new ones.
- On the new supports the exact test finds no positive five. The counts are in `new23_*.txt` and in the table below.

| new support | dependent fives (nullity 1) | positive fives | positive fours |
|---|---|---|---|
| 0 | 12100 | 0 | 12 |
| 1 | 3288 | 0 | 12 |
| 2 | 2764 | 0 | 10 |
| 3 | 2502 | 0 | 9 |
| 4 | 4860 | 0 | 18 |

As in `../exact`, every three images are independent, so no set of one, two or three patterns has a positive relation either.

Conclusion: no law on 10 sites with 19, 20, 21 or 23 patterns contains one of the 17 supports (the 12 of `../exact` and the 5 new ones), also after a permutation or the change of all signs. The new supports have 61 positive fours, and from these the walk can be continued. Edges with more than four new patterns are not used. So the list of vertex laws may still be incomplete, and Question 6.3 stays open.
