# Programs for "Further results on pseudotopological vector groups on the real line, VIII"

No proof in the article uses these programs. Python 3 is enough, no other packages are needed. Run them inside this folder. Each takes a few seconds. The `.txt` files are recorded outputs.

| Command | What it does |
|---|---|
| `python order3.py` | Counts, for the 569 matrices that were left in Proposition 1.80(c) of the previous article, how many allow an automorphism of order 3 of the types in Theorem 1.2 (Remark 1.3, Table 1). It works with blocks of sites and writes `order3.json`. |
| `python order3_check.py` | Repeats the count with the 18 x 18 matrices and compares. Run it after `order3.py`. |
| `python propositions.py` | Checks Propositions 2.1 and 2.3 numerically, 3.2 on a grid, and 3.1 and 3.3 in exact fractions on examples. |

In the output of `order3.py` a key such as `(6, 7)` lists the values of `a` in the types `(a, b)` that a matrix allows. For example, type `(6, 10)` is allowed by 163 + 97 + 45 + 26 = 331 matrices.

The matrices are read from `../PVGeight_supplement/support_18_sites_28_classes`. That list was found with floating-point arithmetic, so the counts depend on a computation that is not certified. Theorem 1.2 does not depend on it.
