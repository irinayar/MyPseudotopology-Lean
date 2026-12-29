# Programs for "Further results on pseudotopological vector groups on the real line, VII"

`S(n)` is the smallest number of patterns that a boundary law on `n` sites can use. These programs belong to the subsection on the smallest support (Section 1 of the article, from Proposition 1.64 to Question 1.91). The numbers below are those of version 1 of the article. The Lean modules are described in [`PVGEIGHT_FORMALIZATION.md`](../PVGEIGHT_FORMALIZATION.md).

Python 3 with `numpy`, `scipy`, `sympy` and `networkx` is needed. Run every program inside its own folder. File names ending in `.txt` are recorded outputs, or input lists where a program is said to read them.

## The checks

These are the runs that check a statement. Each takes less than a minute on an ordinary computer, unless a time is given.

| Folder | Commands | Statement |
|---|---|---|
| `support_08_sites` | `support8_exact.py 13 0`, `support8_exact.py 13 -4` | Prop. 1.64: no law on 8 sites with at most 13 patterns |
| `support_10_sites` | `support10_exact.py 17 0 1 100 split t 0`, the same with last argument `1`; `support10_exact.py 17 0 6 60 split t 2`, then `support10_exact.py 17 p 6 60 work t 2` for `p = 0, ..., 5`; every last line must say `closed` | Prop. 1.65: no law on 10 sites with at most 17 classes |
| `constructions` | `doubling.py`, `oddpairs.py`, `skewcore.py` | the upper bounds of 1.66 to 1.72 |
| `support_12_sites` | `support12_exact.py` (up to 16 patterns), record in `support12_exact_output.txt`; for 17 patterns `shapes17b.py gen`, `shapes17b.py run p 10` for `p = 0, ..., 9`, `exact17.py run p 10` for the same `p`, `exact17.py join 10`; second program `check17.py gen`, `check17.py run p 12 150` for `p = 0, ..., 11`, then `finish17.py` (some minutes in all); the other case is `support12_K17.py`, with its record in `run_logs.txt` | Prop. 1.73: `S(12) = 18` |
| `two_mod_four` | `agree.py`, `laws14.py` | checks of Theorem 1.74 on explicit laws |
| `support_18_sites_27_classes` | `verify27.py k` for `k = 0, ..., 8`; `chkstruct.py` | Prop. 1.76: no law on 18 sites with 27 classes |
| `two_mod_four_plus_ten` | `comp2.py n limit`, `chk.py`, `fin.py`, `left.py`, `left2.py` | Prop. 1.77 |
| `support_30_sites` | `exact_a.py`, `exact_b.py i 4` for `i = 0, ..., 3`, `exact_b.py nine`, `verify30.py 0 1 ... 20`, `hand30.py` | Prop. 1.78: no law on 30 sites with 39 classes |
| `two_mod_four_all_plus_ten` | `signs_exact.py 46`, `sizes_exact.py 46`, `sizes_exact.py 18`, `four.py`, `vec.py`, `s66.py` | Theorem 1.79 |
| `support_18_sites_28_classes` | `verify_18.py i 4` for `i = 0, ..., 3`; `tri.py`; `unpack.py`, then `checkc.py i 4` for `i = 0, ..., 3`; `fifteen.py structures_18.json dual.json` | Prop. 1.80 |
| `growth` | `witness.py`, `rational.py`, `growth.py` | 1.82 to 1.84, and the rational rows for 36, 100 and 324 sites |
| `four_divides_n` | `check.py`, `proofnumbers.py`, `six.py`, `chkn7.py`, `line1.py`, `fam.py`, `e7.py`, `e7b.py`, `e8.py` | checks of Theorems 1.85 to 1.87 |
| `four_divides_n_plus_nine` | `cert2.py kd5.txt 2`, `cleb.py`, `tail.py`, `tail2.py`, `uniq.py`, `rate.py` | the second proof of Theorem 1.89 |
| `four_divides_n_plus_ten` | `check_list.py`, `facts.py`, `direct.py`, `lat0.py`, `final16.py`; `indep.py` and `indep2.py` (some minutes each) | checks of Theorem 1.90 |
| `symmetric_laws` | `verify.py` | the laws found by searches with symmetry |

The other files are the programs that found the lists, the multipliers and the certificates. They are included so that the searches can be repeated. Some of them run for hours, and some read files that an earlier program of the same folder writes.

## Exact and floating-point arithmetic

* The exclusions in 1.64, 1.65, 1.73, 1.76, 1.78 and 1.79 are checked with integers or fractions. Multipliers that came from a floating-point solver are read as integers, and the check does not use the solver.
* Theorems 1.74, 1.75, 1.85 to 1.87, 1.89 and 1.90 have proofs by hand. For them the programs are only checks.
* `support_18_sites_28_classes/structures_18.json` is the list of the 3581 structures in Prop. 1.80(c). It was found with floating-point arithmetic (`blocks.py`). **That the list is complete is not certified.** The programs `verify_18.py`, `tri.py`, `checkc.py` and `fifteen.py` are exact, but they start from this list. No bound for `S(n)` in the article depends on it.
* `certs.json` holds 73 exact certificates for the test of heavy classes. After all tests 569 structures are left (`left_after.json`). So 28 classes on 18 sites are not excluded, and `S(18)` is 28, 29 or 30.
* The searches in `symmetric_laws` are not exhaustive. That they find no smaller law proves nothing.
