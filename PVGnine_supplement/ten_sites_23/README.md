# Laws with 23 patterns on 10 sites: a test of the known small laws

Floating-point exploration for the remark after Proposition 4.19 in PVGnine (Question 6.3). **Nothing here is a proof.**

A law on 10 sites is a probability on the 252 patterns with five signs +; the conditions are 45 linear equations, one for each pair of sites. A *vertex* law is a vertex of this convex set; its patterns give linearly independent columns. The support of every law contains the support T of a vertex law. If w is a law with support T together with a set P of other patterns, then w minus the vertex law gives a positive linear dependency of the images of the columns of P in R^45 / span(columns of T); conversely such a dependency gives a law with support exactly T together with P. So a law with 23 patterns exists whose support contains T if and only if some set P of 23-|T| patterns outside T has a positive dependency in this quotient.

| Command | What it does |
|---|---|
| `python vert.py 1 60` and `python vert.py 2 240` | Random linear programs (time limit in seconds, so runs are not repeatable exactly). Keeps vertex laws with at most 23 patterns. It found vertex laws with 18 and with 22 patterns only. Output: `vert_1.json` (two laws with 18 patterns), `vert_2.json` (four with 18, six with 22). |
| `python five.py vert_1.json 0` (and `1`); `python five2.py vert_2.json 0` (and `4`, `5`, `6`) | For a vertex law with 18 patterns: finds all sets of five patterns outside T whose images have rank at most 4, and tests each for a positive dependency (linear program). About 6 to 9 minutes each. Logs `f0.txt`, `f1.txt`, `g0.txt`, `g4.txt`, `g5.txt`, `g6.txt`; results `five_*.json`, `five2_*.json`. Result: 12108, 2774, 2774, 3298, 3036, 3812 sets of rank at most 4, **none with a positive dependency**. No triple has rank 2, so there is also no positive dependency on 1, 2 or 3 patterns. `five2.py` differs from `five.py` only in the name of the output file. |
| `python one.py` | For the laws in `vert_2.json`: the smallest length of an image of a pattern outside T. For the six laws with 22 patterns it is at least 1.049, so no pattern can be added (no law with 23 patterns contains them). The words seen/new come from an incomplete invariant and are not used. Output: `one.txt`. |
| `python plant.py vert_1.json 1` | Test of the search in `five.py`: 40 of the patterns and two planted vectors, one with a positive dependency on five vectors and one of rank 3 with mixed signs. It finds exactly the planted positive set. Output: `plant.txt`, `plant_1.json`. |
| `python sanity.py` | Linear programs that sample positive dependencies for the second law of `vert_1.json`: only sets of four are found, and the rank of T with them is 21 (laws with 22 patterns). Output: `sanity.txt`. |

The numbers of sets of rank at most 4 are invariant under permutations of the sites and the change of all signs, so at least five of the six laws with 18 patterns are different in this sense. The six laws with 22 patterns are different too (different invariants in `vert.py`).

Conclusion (floating point): a law with 23 patterns on 10 sites, if there is one, contains none of these supports, also after a permutation of the sites or the change of all signs. The same holds for 19, 20 and 21 patterns and the six laws with 18 patterns.
