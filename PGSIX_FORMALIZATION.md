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

## `PGSixMetric` (4 December 2026)

No countability is assumed on `M`. `H = M ∩ G`, `D` is the closure of `H`.

| Declaration | Statement |
|---|---|
| `closed_semigroup` | If `M` is closed, the ultrafilters finer than the vicinity filter are closed under sums. |
| `not_semigroup_infinite_index` | Metrizable `C`, `M` not closed, `H` of infinite index: they are not closed under sums. |
| `not_semigroup_index_three` | Metrizable `C`, `H` of finite index, `g ∉ H`, the coset `g + D` meets `M`, and some `h ∈ D` has neither `h` nor `h + g` in `M`: the same conclusion. |
| `index_two` | `H` of finite index, `g ∉ H`, `g + D` meets `M`, and every `d ∈ D` has `d` or `d + g` in `M`: they are closed under sums, but some member of the vicinity filter is not a neighbourhood of `0` for the topological modification. |
| `bohr_example` | In the Bohr compactification of `ℤ`, for `k ≥ 2`: a subgroup `M` with `M ∩ ℤ = kℤ` such that `1 + D` meets `M`, the finer ultrafilters are closed under sums and the modification is indiscrete. |

Not formalized: the description of the topological modification by a subgroup in the index two case, the
explicit example in the Cantor group, and the count showing that the subgroup of `bohr_example` has index at
least three in the sense of `not_semigroup_index_three`.

## `PGSixSmall` and `PGSixSmallSemi` (4 December 2026)

No countability is assumed on the compact group.

| Declaration | Statement |
|---|---|
| `haar_average` | In a compact group with a dense countably enumerated subgroup, the averages over the points `∑ kᵢ eᵢ`, `kᵢ < N`, tend to the Haar integral. |
| `null_holes` | For a null set `E` of a compact metrizable quotient, countable or not, and weights converging to Haar measure: points of positive weight whose images have closure missing `E` and whose closure contains a given fibre. |
| `not_semigroup_small_infinite` | If a metrizable quotient makes the image of `M` infinite, null and of cardinality below the continuum, and the elements of `G` whose image lies in it have infinite index: the ultrafilters finer than the vicinity filter are not closed under sums. |
| `not_semigroup_small_finite` | The finite index case, with the covering property of the quotient as a hypothesis. |
| `not_semigroup_countable_infinite` | `M` countably infinite with `M ∩ G` of infinite index. |
| `not_semigroup_countable_finite` | `M` countable, `M ∩ G` of finite index and a coset of its closure outside `M ∩ G` meeting `M`. |

Not formalized: that a set of cardinality below `non(null)` is null, and that fewer than `cov(meagre)` nowhere
dense sets do not cover a compact metrizable group without isolated points. These enter as hypotheses.

## `PGSixWhich` (5 December 2026)

`bG` is the Bohr compactification of an abelian group `G`.

| Declaration | Statement |
|---|---|
| `condition_of_meets` | If a subgroup `M` of `bG` meets `G` only in `0` and meets the closure of every infinite subset of `G`, then `G` has prime exponent, or `{g \| ng = 0}` is finite for every `n` other than `0`. |
| `exists_dense_character` | If `G` is countable and every such set is finite, every infinite subset of `G` has dense image in the circle under some character. |
| `continuum_le_closure_prime` | In a group of prime exponent the closure in `bG` of an infinite subset has at least continuum many points. |
| `meets_of_condition` | For countable `G` the converse of `condition_of_meets` holds; if `G` is infinite, the subgroup constructed has exactly continuum many elements. |
| `which_groups` | The equivalence, for countable `G`. |
| `consequences` | For such a subgroup of an infinite `G`: the vicinity filter consists of the sets containing `0` with finite complement; an ultrafilter is finer than it exactly when it is the principal one of `0` or free; these are closed under sums; every member contains an open set around `0`; every group topology with this property is indiscrete; some ultrafilter finer than it does not converge to `0`. |
| `closure_countable_le` | The closure in `bG` of a countably infinite subset has at most `2^c` points. |
| `card_le_closure`, `card_le_of_meets` | For every infinite `G`, a subgroup as in `condition_of_meets` forces `#G <= #(closure W)` for every infinite `W`, hence `#G <= 2^c`. |
| `torsion_finite` | If `G` has finitely many elements of order dividing `k`, so does `bG`. |
| `meets_general` | The converse of `condition_of_meets` for `#G <= 2^c`, assuming that the closures in `bG` of the countably infinite subsets of `G` have at least `2^c` points. |

Not formalized: that these closures have `2^c` points (a theorem of van Douwen); it enters `meets_general` as a hypothesis.

## Module PGSixNormedGroup (Corollary `cor:normedseq` for an arbitrary Hausdorff group topology)

| Article | Declaration | What is formalized |
|---|---|---|
| Corollary 3.2 (`cor:normedseq`), for a Hausdorff group topology | `PG.NormedGroupSix.group_vicinity_not_neighbourhood` | For a real normed space `X`, a Hausdorff group topology on the type synonym `Tw X` (so it cannot be confused with the norm topology) and a sequence of norm-one vectors tending to `0` for it, the norm-bounded sets form an admissible ideal and some member of the vicinity filter at `0` contains no open set of the topological modification around `0`. Only the continuity of `x ↦ (n + 2) • x` is used. |

Not formalized: Remark 3.3 (`rem:normedhyp`).

## Modules PGSixCross and PGSixBlocks (vicinity filters of the form `V_E`)

`IsPGConv` is the pseudotopological group convergence of `PGNullFilters`. `V_E` (the sets `A` with `0 ∈ A` and `E \ A` finite) is the vicinity filter when a set belongs to it exactly if it belongs to every ultrafilter converging to `0` (`PG.CrossSix.IsVicinityOf`).

| Article | Declaration | What is formalized |
|---|---|---|
| Proposition 5.15 (`prop:crossE`), case `k = 2` | `PG.CrossSix.cross_two` | If `V_E` is the vicinity filter and `X, Y ⊆ E` are infinite, there are infinite `X' ⊆ X`, `Y' ⊆ Y` with `a + σ b ∈ E ∪ {0}` for `a ∈ X'`, `b ∈ Y'`; `σ` is any map preserving convergence to `0` (`id` or `-id`). |
| Corollary 5.24 (`cor:onesided`) | `PG.CrossSix.one_sided` | If every `x ∈ X` has only finitely many `y ∈ Y` with `x + σ y ∈ E ∪ {0}`, then `V_E` is not the vicinity filter. |
| Proposition 5.25 (`prop:subplussparse`) | `PG.CrossSix.subgroup_add_sparse` | `H` an additive subgroup, `T` infinite and disjoint from `H`, `X ⊆ H \ {0}` infinite with `T ∩ (T + (x - x'))` finite for `x ≠ x'` in `X`: then `V_E` for `E = (H ∪ T) \ {0}` is not the vicinity filter. |
| Proposition 5.27 (`prop:lacunaryblocks`) | `PG.BlocksSix.lacunary_blocks` | On `ℤ`: odd `a k ≤ b k` with `0 < a 0` and `a k + 2 b k < a (k+1)`, `T` the odd `n` with `a k ≤ |n| ≤ b k` for some `k`: `V_E` for `E = (2ℤ ∪ T) \ {0}` is not the vicinity filter of any pseudotopological group convergence on `ℤ`. |

Not formalized: Proposition 5.15 for `k ≥ 3`, Example 5.26 (a special case of Proposition 5.27 after removing finitely many blocks), the example after Proposition 5.25.

## Module PGSixThick (finite modifications of `E`; Example `ex:thickblocks`)

| Article | Declaration | What is formalized |
|---|---|---|
| Sentence after Theorem 5.21 (`V_E = V_{E'}` when `E` and `E'` differ by finite sets) | `PG.ThickSix.isVicinityOf_congr` | If `E \ E'` and `E' \ E` are finite, `V_E` is the vicinity filter exactly when `V_{E'}` is. |
| Example 5.26 (`ex:thickblocks`) | `PG.ThickSix.thick_blocks` | `T` the odd `n` with `k! ≤ |n| ≤ 2 k!` for some `k ≥ 1`, `E = (2ℤ ∪ T) \ {0}`: `V_E` is not the vicinity filter of any pseudotopological group convergence on `ℤ`. Proved from `lacunary_blocks` with `a k = (k+4)! + 1`, `b k = 2 (k+4)! - 1`; the two sets differ only inside `[-12, 12]`. |

## Module PGSixGaps (unbounded gaps)

| Article | Declaration | What is formalized |
|---|---|---|
| Proposition 5.28 (`prop:unboundedgaps`) | `PG.GapsSix.gaps_below`, `PG.GapsSix.gaps_above` | `T` a set of odd integers, `E = (2ℤ ∪ T) \ {0}`; distinct `y i ∈ T` and `d i → ∞` with no element of `T` strictly between `y i - d i` and `y i` (respectively `y i` and `y i + d i`): `V_E` is not the vicinity filter of any pseudotopological group convergence on `ℤ`. |

## Module PGSixSymm (symmetry of `E`)

| Article | Declaration | What is formalized |
|---|---|---|
| Corollary 5.30 (`cor:boundedgaps`), first part, in any abelian group | `PG.SymmSix.diff_neg_finite` | If `0 ∉ E` and `V_E` is the vicinity filter of a pseudotopological group convergence, then `E \ (-E)` is finite. |

## Module PGSixLimits (limits along homomorphisms; the Bohr obstruction for odd sets)

| Article | Declaration | What is formalized |
|---|---|---|
| Proposition 5.31 (`prop:limits`) | `PG.LimitsSix.limits_add`, `PG.LimitsSix.limits_sub` | If `V_E` is the vicinity filter of a PG on an abelian group `G`, `φ : G →+ K` is a homomorphism into a topological additive group, and `x`, `y` are injective sequences in `E` with `φ ∘ x → a`, `φ ∘ y → b`, then `a + b` and `a - b` lie in the closure of `φ '' (E ∪ {0})`. |
| The argument of Corollary 5.32 (`cor:bohrdense`) | `PG.LimitsSix.odd_obstruction` | `T` an infinite set of odd integers, `E = (2ℤ ∪ T) \ {0}`, `φ : ℤ →+ K` into a compact first-countable topological additive group, `N` open with `φ c ∈ N`, and every `n` with `φ n ∈ N` odd and outside `T`: then `V_E` is not the vicinity filter of any pseudotopological group convergence on `ℤ`. The choice `K = (ℝ/ℤ)^k × ℤ/2` with characters, which gives the Bohr-topology statement, is not formalized. |

## Module PGSixExamples (Examples `ex:densityone` and `ex:thuemorse`)

| Article | Declaration | What is formalized |
|---|---|---|
| Example 5.29 (`ex:densityone`) | `PG.ExamplesSix.density_one` | `T` the odd integers outside `±[2^k + 1 - 2k, 2^k + 1)`, `k ≥ 4`: `V_E` for `E = (2ℤ ∪ T) \ {0}` is not the vicinity filter of any pseudotopological group convergence on `ℤ` (via `gaps_below` with `y i = 2^(i+4) + 1`, `d i = 2 (i+4)`). That `T` has density one is not formalized. |
| Example 5.34 (`ex:thuemorse`) | `PG.ExamplesSix.thue_morse` | `T` the odd integers `n` with an even number of ones in the binary expansion of `|n|` (`Nat.bitIndices`): `V_E` is not the vicinity filter of any pseudotopological group convergence on `ℤ` (via `one_sided` with `x i = 2^(2i+2)`, `y j = 2^(2j+3) + 1`). Symmetry, syndeticity and Bohr density of `T` are not formalized. |

The exact computer checks for Section 5 are in `PGsix_supplement/`.

## Module PGSixDilation (dilation invariance of vicinity filters)

| Article | Declaration | What is formalized |
|---|---|---|
| Proposition 5.37 (`prop:dilation`) | `PG.DilationSix.dilation_finite` (with `nsmul_conv`, `zsmul_conv`) | If `V_E` is the vicinity filter of a pseudotopological group convergence on an abelian group `G`, then for every integer `d` the set `{x ∈ E \| d • x ∉ E ∪ {0}}` is finite. `nsmul_conv` and `zsmul_conv` show that the image of a filter converging to `0` under `x ↦ d • x` converges to `0`. |

## Module PGSixPrimes (the sets `T_P`: failure of the vicinity filter)

| Article | Declaration | What is formalized |
|---|---|---|
| Propositions 5.39 and 5.40 (`prop:tpfails`, `prop:tpgen`) | `PG.PrimesSix.tpgen` (with `prime_dvd_pow_add`, `two_pow_succ_dvd`, `not_mem_EP`) | On `ℤ`, with `T_P` the odd integers with a prime factor outside `P` and `E ∪ {0} = 2ℤ ∪ T_P`: if `P` contains every prime `p` with `2^(k+1) ∣ p - 1` and omits an odd prime `q`, then `V_E` is not the vicinity filter of a pseudotopological group convergence. `prime_dvd_pow_add`: an odd prime divisor of `a^(2^k) + b^(2^k)` with `p ∤ b` is `≡ 1 mod 2^(k+1)`. `k = 1`, `q = 3` is Proposition 5.39. |
| Proposition 5.42 (`prop:tpmod3`) | `PG.PrimesSix.tpmod3` (with `prime_dvd_sq_add_three_sq`) | If `P` contains every prime `p ≡ 1 mod 3` and omits a prime `q ≠ 2, 3`, then `V_E` is not the vicinity filter of a pseudotopological group convergence on `ℤ` (witnesses `3(2^i)^2` and `(q^j)^2`). |
| Proposition 5.43 (`prop:tpquad`) | `PG.PrimesSix.tpquad` (with `isSquare_of_dvd_sq_add`) | For `d ≠ 0`: if `P` contains every prime `p ≠ 2` with `p ∤ d` for which `-d` is a square modulo `p`, and omits a prime `q ≠ 2` with `q ∤ d`, then `V_E` is not the vicinity filter of a pseudotopological group convergence on `ℤ` (witnesses `d (2^i)^2` and `(q^j)^2`; a prime divisor `p ∤ a` of `b^2 + d a^2` makes `-d` a square modulo `p`). `d = 1` is Proposition 5.39 and `d = 3` is Proposition 5.42. |
