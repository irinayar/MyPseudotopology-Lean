# TwoPrimes II: the programs which found the matrices

These are the programs which produced the integer matrices of

I. Yaroshevskaya, *Energy Criteria and Exact Certificates for Two Prime-Square Metrics*.

They were written and run by ChatGPT (OpenAI) on 25 November 2026 and are given as they were used.

**They search; they prove nothing.** Every matrix is checked independently of how it was found, by
`../sector_certificates` and `../../TwoPrimes_supplement/basis124`.

## Which program produced which matrix

| Matrix in the article | Program | Output file |
|---|---|---|
| 124 by 124, `D = 10^15` | `joint_lattice/generate_joint_float.py`, which calls `gmp_float_lll.cpp` | `joint_lattice/joint_gmp_float_D1000000000000000_s80_t101_h124.json` |
| the ten partial certificates | `inactive_modulus/generate_bases.py` | `inactive_modulus/basis_certificates.json` |
| 99 digits, `D = 10^12` | `generate_joint_float.py`, then `joint_lattice/reduce_l1.py` | `joint_lattice/..._s64_t81_h99.json`, then `..._h99_l1.json` |
| 100 columns (with the kernel), `D = 10^12` | `weighted_top/generate_weighted_top.py`, then `weighted_top/refine_weighted_top.py` | `weighted_top/..._h100.json`, then `..._h100_l1.json` |

The method is lattice reduction (LLL with the constant 3/4) of the congruence lattice, with the
columns scaled by the digit ranges. For the two matrices at `D = 10^12` a second program then adds
or subtracts rows to shorten the columns.

## Running

Needed: Python 3 (3.12 was used); SymPy 1.14.0 for `inactive_modulus`; NumPy for `reduce_l1.py` and
`refine_weighted_top.py`; a C++17 compiler with GMP (`g++`, `-lgmpxx -lgmp`) for the others. The
programs were written for Linux.

Run them in a copy of this folder, because they overwrite the stored output files.

```sh
python inactive_modulus/generate_bases.py
python joint_lattice/generate_joint_float.py 1000000000000000 80 101 124
python joint_lattice/generate_joint_float.py 1000000000000 64 81 99
python joint_lattice/reduce_l1.py joint_lattice/joint_gmp_float_D1000000000000_s64_t81_h99.json
python weighted_top/generate_weighted_top.py
python weighted_top/refine_weighted_top.py
```

The logs record about 450 seconds of reduction for the 124-dimensional matrix and about 100 seconds
for each of the other two large ones. New output need not be identical byte for byte: it contains
running times, and the choices made in floating arithmetic may depend on the versions used.

The files `verify_*.py` are the verifiers which came with the programs. Some programs import them.

## What was checked for this publication

**The programs were not run again.** What was checked, by the program in `check` (exact integer
arithmetic, .NET 9; output in `check/output.txt`):

* the digits, weights and column scales of the stored matrices follow the rules written in the
  programs;
* the matrices as they come out of the lattice reduction (the ten small ones, the 99- and
  124-dimensional ones and the 100-column one) are reduced in the sense of LLL with the constant 3/4
  in the column scaling of the programs;
* the recorded row additions turn the two unrefined matrices into the refined ones, and the recorded
  hashes of the parent files agree.

```sh
dotnet run -c Release --project check -- .
```

These checks show that the stored matrices are consistent with the programs. They do not show that
a new run reproduces them.
