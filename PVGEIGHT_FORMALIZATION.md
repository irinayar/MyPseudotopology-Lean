# PVGeight: Lean formalization

Checked with Lean 4.35.0 and Mathlib. No `sorry`. All results depend only on `propext`,
`Classical.choice` and `Quot.sound`. A Lean proof verifies its formal statement under its hypotheses;
the correspondence with the article requires mathematical review.

## The smallest support on the complete graph (`PVGEightSupport`, 27 December 2026)

`IsBoundaryLaw s p`: `s` is a finite set of sign patterns on a finite set `V` of sites, `p` is positive on
`s` with sum `1`, every bit is fair, and every pair of sites has correlation `-1/(|V|-1)`.
`HasLaw V k`: such a law exists with at most `k` patterns. `S n` is the least such `k` for `n` sites,
when such a law exists. (For odd `n ≥ 3` there is none, and Lean's convention gives `S n = 0`.)

| Article | Declaration | What is formalized |
|---|---|---|
| Theorem `thm:supportdoubling` | `HasLaw.double`, `rows_of_hadamard` | From a law on `m ≥ 2` sites with at most `a` patterns and nonempty `IsRows` data of size `N`, for example from a normalized Hadamard matrix of order `N ≥ m + 1`, a law on `2m` sites with at most `a + N` patterns. |
| Theorem `thm:supportodd`, first part | `hasLaw_odd` | From a matrix `C` as in the theorem (`IsCore`) and nonempty `IsRows` data of size `N`, for example from a normalized Hadamard matrix of order `N ≥ m + 1`, a law on `2m` sites with at most `N + 2m` patterns. Zero row sums are not a hypothesis; they follow from the other conditions. |
| Corollary `cor:supportbounds` (1) and the text after `thm:supportodd` | `hasLaw_4`, ..., `hasLaw_28` | `S(4) ≤ 6`, `S(6) ≤ 10`, `S(8) ≤ 14`, `S(10) ≤ 18`, `S(12) ≤ 18`, `S(14) ≤ 22`, `S(16) ≤ 26`, `S(18) ≤ 30`, `S(20) ≤ 30`, `S(22) ≤ 34`, `S(24) ≤ 34`, `S(26) ≤ 42`, `S(28) ≤ 38`, with explicit matrices. |
| Proposition `prop:supportfloor`, the general bounds | `IsBoundaryLaw.lower_four`, `IsBoundaryLaw.lower_two` | At least `n + 3` patterns if `4` divides `n` and `n ≥ 8`; at least `n + 4` if `n ≡ 2 (mod 4)` and `n ≥ 6`. |
| Summary | `S_six`, `S_twelve`, `S_fourteen` | `S 6 = 10`, `15 ≤ S 12 ≤ 18`, `18 ≤ S 14 ≤ 22`. |

## At least `n + 8` patterns for `n ≡ 2 (mod 4)` (`PVGEightTwoModFour`, 27 December 2026)

`IsPairLaw s p`: as `IsBoundaryLaw`, but the bits need not be fair. In the article the theorem is stated for
balanced patterns; here balance is proved (`IsPairLaw.balanced`) from the pair correlations.

| Article | Declaration | What is formalized |
|---|---|---|
| Theorem `thm:supporttwomodfour`, the bound for `P_x` | `IsPairLaw.atom` | `p x ≤ (n - 2) / ((n - 1)(n + 2))` for every used pattern. |
| The same, one pair of sites | `IsPairLaw.colSum_bound`, `IsPairLaw.colSum_parity`, `IsPairLaw.colSum_total`, `IsPairLaw.agree_card` | Every two sites agree in at least `(n + 6)/2` used patterns. |
| The same, main statement | `IsPairLaw.lower`, `IsPairLaw.lower_classes` | At least `n + 8` patterns, and at least `n + 8` classes `{x, -x}`, if `n ≡ 2 (mod 4)` and `n ≥ 10`. |
| Summary | `S_lower_twomodfour`, `S_ten`, `S_fourteen_eq`, `S_eighteen`, `S_twentytwo`, `S_twentysix` | `S n ≥ n + 8`; `S 10 = 18`, `S 14 = 22`, `26 ≤ S 18 ≤ 30`, `30 ≤ S 22 ≤ 34`, `34 ≤ S 26 ≤ 42`. |

## At least `n + 4` patterns for `4 ∣ n` (`PVGEightDivFour`, 28 December 2026)

| Article | Declaration | What is formalized |
|---|---|---|
| Proposition `prop:supportfloor`, the bound for `p_x` | `IsBoundaryLaw.excess_moment`, `IsBoundaryLaw.atom_four` | `p x ≤ n / ((n - 1)(n + 4))` for every used pattern. |
| Theorem `thm:supportplusfour`, Step 1, without vectors | `IsBoundaryLaw.pair_moment`, `IsBoundaryLaw.grp_mass`, `IsBoundaryLaw.grp_disjoint`, `IsBoundaryLaw.orthogonal_card`, `IsBoundaryLaw.flat_card` | The patterns with products `0` and `-4` with all others lie in at most three groups. There are at most `3 (n + 4) / 4` of them. |
| The same, Step 2 | `IsBoundaryLaw.lower_four_strong`, `S_lower_four_strong` | At least `n + 4` patterns if `4` divides `n` and `n ≥ 12`. |
| Proposition `prop:supportfloor`, 16 and 24 sites | `S_sixteen`, `S_twentyfour` | `20 ≤ S 16 ≤ 26`, `28 ≤ S 24 ≤ 34`. |
| Summary | `S_twelve'`, `S_twenty`, `S_twentyeight` | `16 ≤ S 12 ≤ 18`, `24 ≤ S 20 ≤ 30`, `32 ≤ S 28 ≤ 38`. |

## At least `n + 5` patterns for `4 ∣ n`, `n ≥ 16` (six modules, 28 December 2026)

| Module | Declaration | What is formalized |
|---|---|---|
| `PVGEightBridge` | `rel`, `IsBoundaryLaw.rel_finrank` | The relations between the scaled patterns form a space of dimension at most `|s| - n + 1`. |
| `PVGEightBridge` | `vec`, `IsBoundaryLaw.vec_mem`, `vec_inner`, `IsBoundaryLaw.clique` | Every used pattern gives a vector in that space. If `n / 4 + 1` used patterns have pairwise products `-4`, then `n / 4` is odd. |
| `PVGEightReduced` | `pathfree_card`, `low_card`, `planar_card` | A space of dimension `D` contains at most `D` short vectors of this kind. In dimension `3` at most five have squared length below `2`. |
| `PVGEightCount` | `Red.unsat`, `Red.four`, `Red.three`, `Red.two`, `Red.one_card`, `Red.one_false` | The cases of `0`, `1`, `2` and `3` groups. |
| `PVGEightLine` | `line_false` | The case of three groups: numbers with prescribed products and two prescribed sums do not exist. |
| `PVGEightFrame` | `frame_false` | There is no such family of `n + 4` vectors in dimension at most `5`. |
| `PVGEightPlusFive` | `IsBoundaryLaw.frame`, `IsBoundaryLaw.lower_five`, `S_lower_five` | Theorem `thm:supportplusfour` for `n ≥ 16`: at least `n + 5` patterns if `4` divides `n`. |
| `PVGEightPlusFive` | `S_sixteen'`, `S_twenty'`, `S_twentyfour'`, `S_twentyeight'` | `21 ≤ S 16 ≤ 26`, `25 ≤ S 20 ≤ 30`, `29 ≤ S 24 ≤ 34`, `33 ≤ S 28 ≤ 38`. |

The proof uses no computer search.

## At least `n + 9` patterns for `n ≡ 2 (mod 4)`, `n ≥ 18` (two modules, 28 December 2026)

| Module | Declaration | What is formalized |
|---|---|---|
| `PVGEightBlocks` | `gram_two`, `IsPairLaw.blocks_card`, `IsPairLaw.sites` | With exactly `n + 8` patterns, `n = 4 m + 2`, `m ≥ 4`, two sites have product sum `2` or `-2`. The sites fall into blocks of `m - 1`, so `n = 18` or `n = 30`. |
| `PVGEightPlusNine` | `IsPairLaw.not_eighteen`, `IsPairLaw.not_thirty` | These two cases do not occur. |
| `PVGEightPlusNine` | `IsPairLaw.lower_nine`, `IsPairLaw.lower_nine_classes`, `S_lower_nine` | Theorem `thm:supportplusnine`: at least `n + 9` patterns, and at least `n + 9` classes `{x, -x}`. Fairness is not assumed. |
| `PVGEightPlusNine` | `S_eighteen'`, `S_twentytwo'`, `S_twentysix'` | `27 ≤ S 18 ≤ 30`, `31 ≤ S 22 ≤ 34`, `35 ≤ S 26 ≤ 42`. |

## The difference `S(n) - n` tends to infinity (three modules, 28 December 2026)

| Module | Declaration | What is formalized |
|---|---|---|
| `PVGEightEven` | `bal_law`, `hasLaw_even`, `IsBoundaryLaw.even_card` | A boundary law on `n ≥ 2` sites exists if and only if `n` is even. |
| `PVGEightGrowthVectors` | `det_step`, `nonint_card`, `Sys.step`, `Sys.bound` | Vectors with integral products in a space of dimension at most `k`: the number `n` is at most `grow k`. |
| `PVGEightGrowth` | `IsBoundaryLaw.grow` | A law on `n` sites with at most `n + k - 1` patterns has `n ≤ grow k`. |
| `PVGEightGrowth` | `S_grow`, `tendsto_S_sub` | `S(n) - n → ∞` along the even numbers. |

The bound `grow k` is much larger than the one in Theorem `thm:supportgrowth` of the article. No
module uses a computer search.

## At least `n + 7` patterns for `4 ∣ n`, `n ≥ 16` (one module, 28 December 2026)

| Module | Declaration | What is formalized |
|---|---|---|
| `PVGEightPlusSeven` | `IsBoundaryLaw.lower_six`, `S_lower_six` | At least `n + 6` patterns if `4 ∣ n` and `n ≥ 8`. |
| `PVGEightPlusSeven` | `S_eight`, `S_twelve_eq` | `S 8 = 14` and `S 12 = 18`. |
| `PVGEightPlusSeven` | `IsBoundaryLaw.six_sites` | Exactly `n + 6` patterns are possible only for `n = 8` and `n = 12`. |
| `PVGEightPlusSeven` | `IsBoundaryLaw.lower_seven`, `S_lower_seven` | At least `n + 7` patterns if `4 ∣ n` and `n ≥ 16`. |
| `PVGEightPlusSeven` | `S_sixteen''`, `S_twenty''`, `S_twentyfour''`, `S_twentyeight''` | `23 ≤ S 16 ≤ 26`, `27 ≤ S 20 ≤ 30`, `31 ≤ S 24 ≤ 34`, `35 ≤ S 28 ≤ 38`. |

The proofs are short and use no computer search. They replace the bound `n + 5` of
`PVGEightPlusFive`.

## At least `n + 8` patterns for `4 ∣ n`, `n ≥ 16` (two modules, 28 December 2026)

| Module | Declaration | What is formalized |
|---|---|---|
| `PVGEightSites` | `no_cover` | Sets with whole weights, also of the intersections, do not cover a set of the weight `2 + ε`. |
| `PVGEightSites` | `Sites.main` | Weighted balanced patterns on `4 ν ≥ 16` sites with the distances `0, 1, 2, 3` and the total weight `4 + 1 / ν` exist at most for 20 sites, and then there are at least 21 patterns. |
| `PVGEightPlusEight` | `IsBoundaryLaw.not_seven` | There is no law with exactly `n + 7` patterns. |
| `PVGEightPlusEight` | `IsBoundaryLaw.lower_eight`, `S_lower_eight` | At least `n + 8` patterns if `4 ∣ n` and `n ≥ 16`. |
| `PVGEightPlusEight` | `S_sixteen_eight`, `S_twenty_eight`, `S_twentyfour_eight`, `S_twentyeight_eight` | `24 ≤ S 16 ≤ 26`, `28 ≤ S 20 ≤ 30`, `32 ≤ S 24 ≤ 34`, `36 ≤ S 28 ≤ 38`. |

The proof uses no computer search.

## At least `n + 9` patterns for `4 ∣ n`, `n ≥ 16` (one module, 28 December 2026)

| Module | Declaration | What is formalized |
|---|---|---|
| `PVGEightPairAgree` | `IsBoundaryLaw.agree_five` | For `4 ∣ n` and `n ≥ 16`, every two sites agree in at least `n / 2 + 3` used patterns. |
| `PVGEightPairAgree` | `IsBoundaryLaw.not_eight` | There is no law with exactly `n + 8` patterns. |
| `PVGEightPairAgree` | `IsBoundaryLaw.lower_nine_four`, `S_lower_nine_four` | At least `n + 9` patterns if `4 ∣ n` and `n ≥ 16`. |
| `PVGEightPairAgree` | `S_sixteen_nine`, `S_twenty_nine`, `S_twentyfour_nine`, `S_twentyeight_nine` | `25 ≤ S 16 ≤ 26`, `29 ≤ S 20 ≤ 30`, `33 ≤ S 24 ≤ 34`, `37 ≤ S 28 ≤ 38`. |

The proof uses no computer search.

## The structure of a law with `n + 10` patterns, `n ≡ 2 (mod 4)` (one module, 29 December 2026)

Let `n = 4 m + 2` with `m ≥ 4`, and suppose that a law with all correlations `-1 / (n - 1)` uses exactly `n + 10` patterns. Fairness is not assumed.

| Module | Declaration | What is formalized |
|---|---|---|
| `PVGEightTriangle` | `IsPairLaw.gram_low_ten`, `IsPairLaw.gram_high_ten` | For two different sites the sum of the products of the values, over the used patterns, is between `-4` and `4`. |
| `PVGEightTriangle` | `IsPairLaw.no_triangle_gram` | The rule for three sites, in terms of these sums. |
| `PVGEightTriangle` | `IsPairLaw.structure_ten` | The sums are `4 S i j + c i * c j - 1` with signs `c i` and `S i j` in `{-1, 0, 1}`, with `S i j ≥ 0` between the two parts; the row sums satisfy `4 ∑ S i j + c i * ∑ c j = -10`; and no three sites are joined pairwise. |

This is a part of Proposition `prop:tenmore` (a), and (d), for patterns. The article states them for classes `{x, -x}`; since fairness is not assumed here, one pattern can be taken from each class. The condition `Q ⪰ 0` is not in the module. The proof uses no computer search.

The programs for the results that use a computer are in [`PVGeight_supplement`](PVGeight_supplement/README.md).

## Not formalized

For `n ≡ 2 (mod 4)`: `S(n) ≥ n + 10`. Also the parts of Proposition `prop:tenmore` that are not listed above. Also the explicit bounds of Theorem `thm:supportgrowth`. The existence of the matrix `C` for every
odd prime power, and of Hadamard matrices beyond the explicit ones used here (orders 4, 8, 12, 16).
The section on containment posets and forest entropy.
