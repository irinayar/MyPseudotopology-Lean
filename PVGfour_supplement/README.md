# Supplement: pseudotopological vector groups on the real line, two sequences

Lean 4 proofs for results on the finest and the coarsest PVG between the PVGs of two ideals,
in particular of two sequences. All declarations are in the namespace `PVGFour`.

## The objects

- A **PVG** on the line (`Pvg`): a pseudotopology (axioms (P1), (P2), (P3)) on proper filters in
  which addition and every fixed dilation are continuous.
- `ξ.Coarser η`: every filter that converges for `η` converges for `ξ`.
- `IsFinestCommonCoarsening ζ ξ η`: `ζ` is coarser than `ξ` and `η`, and every PVG coarser than
  both is coarser than `ζ`.
- `bohr`, `euclid`: the Bohr and the Euclidean convergence.
- `ofIdeal I`: a filter converges if it converges in the Bohr sense and has a member in `I`.
  The conditions on `I` (`Adm`) are: closed under subsets, finite unions, sums and dilations,
  contains the points and the interval `(-1, 1)`. Properness (the line is not a member) is not
  required and not proved, because no statement here uses it.
- `genAdm s`: the ideal of a sequence `s`, the subsets of `[-m, m] + a₁ S + ... + a_k S` with
  `S = {0} ∪ {±s n}`.

## Results

| Result | Module | Declaration |
|---|---|---|
| For ideals as above: the finest PVG coarser than those of `I` and `J` is the Bohr convergence **if and only if** `ℝ = A + B` with `A ∈ I`, `B ∈ J` | `PVGFourStructures` | `finest_eq_bohr_iff` |
| A common unbounded member gives a filter converging for both and not in the Euclidean sense | `PVGFourStructures` | `not_euclid_of_unbounded` |
| Sequences `s, t → ∞`, `s n > 0`, whose quotients `t m / s n` are dense in an interval of positive numbers: the finest common coarsening is Bohr | `PVGFourJoins` | `join_quotients` |
| The same sequences: the Euclidean convergence is not the coarsest common refinement | `PVGFourJoins` | `refinement_quotients` |
| `p^n` and `q^n` with `p, q > 1` and `log p / log q` irrational: Bohr | `PVGFourJoins` | `join_geometric` |
| The same sequences: the Euclidean convergence is not the coarsest common refinement | `PVGFourJoins` | `refinement_geometric` |
| `2^n` and `3^n`: Bohr | `PVGFourJoins` | `join_two_three` |
| `p^(n^2)`, `q^(m^2)` with `p, q > 1`, `p = q^θ`, and the numbers `m^2 - θ n^2` with `n, m` beyond any bound dense in an interval: Bohr | `PVGFourJoins` | `join_interval_dense` |
| The same when `p = q^(α^2)` with `α > 0` irrational and not badly approximable (for every `ε > 0` there are arbitrarily large `Q` with `Q |Q α - P| < ε`) | `PVGFourJoins` | `join_not_badly_approximable` |
| A case where the finest common coarsening is **not** Bohr (so the statement is not empty) | `PVGFourJoins` | `not_join_bounded` |
| Bogolyubov's theorem for finite colourings of `ℤ` (classical, proved here) | `PVGFourBogolyubov` | `bogolyubov` |
| Splitting of ultrafilters and the inclusion of closures when every integer is `a + b` | `PVGFourBogolyubov` | `splits_unconditional`, `common_unconditional` |
| The converse at the level of sets | `PVGFourConverse` | `sum_of_splits` |
| One factor `r > 0` approximating all targets by `t m - r * s n` when the quotients are dense | `PVGFourQuotients` | `targets_of_quotients`, `geometric_cover` |
| The same for `q^(m^2) - r * p^(n^2)` | `PVGFourDense` | `targets_of_dense`, `targets_of_well`, `dense_differences` |
| `|a * p^(N^2) - q^(M^2)| ≤ 1` for infinitely many pairs, for suitable `a` | `PVGFourCommonTerms` | `common_terms` |
| The set of `r` with bounded returns has Hausdorff dimension 0 | `PVGFourDimension` | `dimH_returns` |
| Quadratic `√θ`: an estimate from below for `m^2 - θ n^2 - b` | `PVGFourSeparated` | `Quad.lower`, `Quad.separated` |

In the target theorems the `k`-th target is approximated with some `n, m > k`. Strictly increasing
sequences follow by listing every pair of a target and a tolerance infinitely often; that step is
not formalized.

## Not formalized

- Independence of the limits of lacunary sequences, and the statements that rest on it: the cases
  in which the finest common coarsening is given by the sum of the two ideals without being the
  Bohr convergence, and the exceptional pairs for exponents at least 3 for which it is neither.
- The continued-fraction example of a badly approximable `√θ` with a dense set of values, and
  statements for almost every pair.
- Properness of the ideals.

## How to check

From the repository root, with the toolchain in `lean-toolchain` (Lean 4.35.0) and the Mathlib
revision pinned in `lake-manifest.json`:

    lake exe cache get
    lake build LeanCheck.PVGFourJoins LeanCheck.PVGFourDimension LeanCheck.PVGFourSeparated
    lake env lean PVGfour_supplement/PVGfourAxioms.lean

`axioms.txt` is the output of the last command's file: every listed declaration depends only on
`propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`.

What was run: each module was checked file by file with `lean` 4.35.0 against that Mathlib
revision, also with the options of `lakefile.toml`, and `axioms.txt` was produced that way.

In a separate check at commit `892ed1a` the modules above and what they import were built with
`lake` from a fresh checkout, using the official Mathlib cache (a build that ran into time limits
was resumed in the same checkout). It finished with style warnings only, and the output of
`PVGfourAxioms.lean` agreed byte for byte with `axioms.txt`.

A Lean proof verifies its formal statement. That a statement matches the mathematics it is meant
to express still has to be read by a person.
