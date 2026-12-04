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

## `PGSixSemigroup` (4 December 2026)

The vicinity filter `V` at `0` and the ultrafilters finer than it; `+` is the sum of `βG`.

| Declaration | Statement |
|---|---|
| `nbhds_iff_uniform` | For a filter whose members contain `0`: every member contains an open set around `0` exactly when for every `A` in `V` there is `B` in `V` with `A - x` in `V` for all `x` in `B`. |
| `semigroup_of_nbhds` | In that case the ultrafilters finer than `V` are closed under sums. |
| `add_mem_finer` | If the null ultrafilters are closed under sums, `q + r` is finer than `V` for `q` finer than `V` and `r` null. |
| `lam_add`, `mem_vicU_iff` | For `ξ_M`: limits of sums of ultrafilters; the members of the vicinity filter. |
| `finiteIndex` | If `H = {g | c g ∈ M}` has finite index and the closures of the cosets of `H` outside `M` miss `M`: the vicinity filter is the filter of the sets containing `H`, the ultrafilters finer than it are closed under sums, and `H` is open. |
| `not_semigroup_metrizable` | For a metrizable compactification and a subgroup `M` meeting `G` only in `0` whose closure is not contained in `M + G`: some null `p` and some `q` finer than `V` have `p + q` not finer than `V`. |
| `not_semigroup_metrizable_small` | The same for every infinite `M` of cardinality less than the continuum that meets `G` only in `0`. |

Not formalized: the necessity of the coset condition, the non-metrizable case, and the group topology filter in the
finite index case.

## `PGSixUncountable` (4 December 2026)

| Declaration | Statement |
|---|---|
| `exists_group` | The Bohr compactification of `ℤ` has a subgroup `M` meeting `ℤ` only in `0` which meets the closure of every infinite set of integers. |
| `consequences` | For every such `M`: the vicinity filter consists of the sets containing `0` with finite complement; an ultrafilter is finer than it exactly when it is the principal one of `0` or free; every member contains an open set around `0`; every group topology with this property is indiscrete; some ultrafilter finer than it does not converge to `0`. |
| `separate` | For a sequence growing at least by the factor `10`, with a fixed sign, disjoint sets of terms have disjoint closures in the Bohr compactification, and these closures miss `0`. |
| `continuum_le_inter`, `continuum_le_card` | Such a subgroup (meeting `ℤ` only in `0` and the closure of every infinite set) has at least continuum many elements in the closure of every infinite set, and so at least continuum many elements. |

A group topology is coarser than the topological modification exactly when its neighbourhoods of `0` have the
property used in `consequences`.

