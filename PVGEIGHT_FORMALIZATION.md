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

## Not formalized

The sharper lower bounds of the article: `S(8) = 14`, `S(10) = 18`, `S(12) = 18`, `S(14) ≥ 21`, the
eigenvalue argument in `prop:supportfloor`, and `S(n) - n → ∞`. The existence of the matrix `C` for every
odd prime power, and of Hadamard matrices beyond the explicit ones used here (orders 4, 8, 12, 16).
The section on containment posets and forest entropy.
