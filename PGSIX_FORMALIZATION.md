# PGsix: Lean formalization

Checked with Lean 4.35.0 and Mathlib. No `sorry`; the declarations listed in `PGSixAxioms` depend only on
`propext`, `Classical.choice` and `Quot.sound`. A Lean proof verifies its formal statement under its
hypotheses.

## `PGSixVicinity` (1 December 2026)

| Declaration | Statement |
|---|---|
| `vicinity_not_neighbourhood` | For the PG of a Hausdorff group topology and an admissible ideal: a double sequence which escapes every member of the ideal gives a set in the vicinity filter at `0` that contains no open set of the topological modification around `0`. |
| `weakStar_vicinity_not_neighbourhood` | The norm bounded sets of a dual space form an admissible ideal, and if the dual has a weak* null sequence of norm one, the same conclusion holds for the weak* topology. |

Not formalized: the existence of such a sequence in every infinite-dimensional dual (the theorem of Josefson
and Nissenzweig).
