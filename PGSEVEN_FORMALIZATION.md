# PGseven: Lean formalization

Checked with Lean 4.35.0 and Mathlib. No `sorry`; the declarations listed in `PGSevenAxioms` depend only on
`propext`, `Classical.choice` and `Quot.sound`. A Lean proof verifies its formal statement under its
hypotheses; the correspondence with the article requires mathematical review.

## `PGSevenFinite` (9 December 2026)

Imports `PGSixPrimes` (definitions `PG.PrimesSix.TP`, `PG.PrimesSix.EP`: the odd integers with a prime factor outside `P`, and the nonzero elements of `2ℤ ∪ T_P`).

| Article | Declaration | What is formalized |
|---|---|---|
| Proposition 3.1 (`prop:tpfinite`) | `PG.SevenFinite.tpfinite` (with `prime_dvd_mul_prod`) | On `ℤ`, for any pseudotopological group convergence: let `d ≠ 0`. If all but finitely many primes `p ≠ 2` with `p ∤ d` for which `-d` is a square modulo `p` lie in `P`, and `P` omits a prime `q ≠ 2` with `q ∤ d`, then `V_E` for `E ∪ {0} = 2ℤ ∪ T_P` is not the vicinity filter. Witnesses `d (2^i)^2` and `(m^j)^2` with `m = q ∏ F`, `F` the finite set of exceptional primes. |
| Proposition 3.3 (`prop:tppowers`) | `PG.SevenFinite.tppowers_finite` | On `ℤ`, for any pseudotopological group convergence: let `k ≥ 0`. If only finitely many primes `p` with `2^(k+1) ∣ p - 1` lie outside `P`, and `P` omits a prime `q ≠ 2`, then `V_E` for `E ∪ {0} = 2ℤ ∪ T_P` is not the vicinity filter. Witnesses `(2^i)^(2^k)` and `(m^j)^(2^k)` with `m = q ∏ F`; the order argument is `PG.PrimesSix.prime_dvd_pow_add`. |

## `PGSevenNth` (10 December 2026)

Imports `PGSevenFinite`.

| Article | Declaration | What is formalized |
|---|---|---|
| Proposition 3.6 (`prop:tpnth`) | `PG.SevenNth.tpnth` (with `exists_nth_of_dvd`) | On `ℤ`, for any pseudotopological group convergence: let `N ≠ 0`, `u ≠ 0`, `v` odd, `u` and `v` coprime. If all but finitely many primes `p ≠ 2` with `p ∤ u v` for which `u t^N = -v` is solvable modulo `p` lie in `P`, and `P` omits a prime `q ≠ 2` with `q ∤ u v`, then `V_E` for `E ∪ {0} = 2ℤ ∪ T_P` is not the vicinity filter. Witnesses `u (2^i)^N` and `v (m^j)^N`, `m = q ∏ F`. Contains `tpfinite` (`N = 2`, `(u, v) = (d, 1)`) and `tppowers_finite` (`N = 2^k`, `(u, v) = (1, 1)`). |

## `PGSevenSparse` (10 December 2026)

Imports Mathlib only. The file `PGSevenSparseAxioms.lean` prints the axioms of both declarations: `propext`, `Classical.choice`, `Quot.sound`.

| Article | Declaration | What is formalized |
|---|---|---|
| Proposition 3.9 (`prop:sparseQ`), first step | `PG.SevenSparse.inC_exists` | For `N ≥ 1`, `u ≠ 0`, `v ≠ 0` and every bound `b` there is a prime `p > b`, `p ≠ 2`, `p ∤ u v`, such that `u t^N ≡ -v (mod p)` is solvable (the class `C(N;u,v)` is infinite); elementary proof with `M = 4 |u| |v| b!`, `a = v M`, `g = u v^(N-1) M^N + 1`. |
| Proposition 3.9, the set `Q` | `PG.SevenSparse.sparse_Q` | A strictly increasing sequence `q` of odd primes with `2^k < q k` (fewer than `log₂ x` values below `x`: density `0`) such that for every triple `(N,u,v)` with `N ≥ 1`, `u ≠ 0`, `v` odd and `u`, `v` coprime, the class `C(N;u,v)` contains `q k` for arbitrarily large `k`. |

## `PGSevenSieve` (11 and 12 December 2026)

Imports `PGSevenFinite`. `PGSevenSieveAxioms.lean` prints the axioms of 15 declarations: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

| Article | Declaration | What is formalized |
|---|---|---|
| Lemma 3.11 (`lem:sieve`), the Chinese remainder count | `PG.SevenSieve.card_crt`, `card_window`, `card_good` | For pairwise coprime moduli the number of `t` below the product with prescribed residues is the product of the numbers of allowed residues; for primes `q`, the allowed residues of `t` are those with no `q ∣ α + M t`. |
| Lemma 3.11, the estimates | `prod_ge`, `vanish`, `card_tail`, `sieve_core_inf`, `sieve_core_fin`, `sieve_core` | Existence form: for `M ≥ 1`, a finite set `Al` of integers, a set `Q'` of primes not dividing `M` with convergent reciprocal sum such that for each `q ∈ Q'` some `t` avoids all `α + M t ≡ 0`, and a bound `B`, there is `t > B` with `α + M t ≠ 0` and no `q ∈ Q'` dividing `α + M t` for all `α ∈ Al` (the proof counts the `t` below the product of finitely many primes). The exact value of the density is not formalized. |
| Theorem 3.12 (`thm:qdiverges`) | `PG.SevenSieve.qdiverges` (with `exists_avoid`, `ystep`, `xstep`, `step`, `seq_exists`) | On `ℤ`, for any pseudotopological group convergence: if `P` omits an odd prime `q0` and the sum of `1/q` over the odd primes `q ∉ P` converges, then `V_E` for `E ∪ {0} = 2ℤ ∪ T_P` is not the vicinity filter. |

Not formalized: Proposition 3.13 (exact densities, upper Banach density), Corollary 3.14 and Theorem 3.15 (the extension of Theorem 5.23 of PGsix to infinite sets of primes; it rests on the selective-ultrafilter machinery).


## `PGSevenDiverge` (12 December 2026)

Imports `PGSevenSieve`. `PGSevenDivergeAxioms.lean` prints the axioms of `PG.SevenDiverge.not_hasU_of_summable`: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

| Article | Declaration | What is formalized |
|---|---|---|
| Remark 3.19 (`rem:infiniteP`): for every set `P` of odd primes with property (U), the sum of `1/q` over the other odd primes diverges, with no set-theoretic hypothesis | `PG.SevenDiverge.not_hasU_of_summable` (uses `PG.SevenSieve.sieve_core` and `exists_avoid`) | `InC P t` means `t ≠ 0` and every prime factor of `t` lies in `P`; `HasU P` means that for every integer `δ ≠ 0` there are finitely many pairs `(t, t')` with `InC P t`, `InC P t'` and `t' - t = δ`. If the reciprocals of the odd primes outside `P` form a summable family, then `¬ HasU P`: the sieve with `M = 2` and the shifts `1`, `3` gives arbitrarily large odd `y` with `y`, `y + 2` free of omitted prime factors. |

Not formalized: Lemma 3.16, Theorem 3.17 and Corollary 3.18 (they rest on Matveev's lower bound for linear forms in logarithms, which is not in Mathlib).

## `PGSevenBanach` (13 December 2026)

Imports `PGSevenSieve`. `PGSevenBanachAxioms.lean` prints the axioms of 4 declarations: `propext`, `Classical.choice`, `Quot.sound`. No `sorry`.

| Article | Declaration | What is formalized |
|---|---|---|
| Proposition 3.13, the half used in Corollary 3.14: if `∑ 1/q` over the omitted odd primes diverges, the complement `C` of `T_P` among the odd integers has upper Banach density `0` | `PG.SevenBanach.window_count`, `totient_ratio_le`, `not_posBanach_of_not_summable` | `PosBanach A` means: there is `δ > 0` such that for arbitrarily large `L` some window `[a, a + L)` contains at least `δ L` elements of `A` (positive upper Banach density). If no element of `A` is divisible by a prime of a set `Q` with non-summable reciprocal family, then `¬ PosBanach A`. A window of length `L` has at most `φ(m)(L/m + 1)` integers coprime to `m = ∏ q`; `φ(m)/m ≤ exp(-∑ 1/q)`. |
| Corollary 3.14 (`cor:banachTP`), Question 5.46 of PGsix for every `T_P` with `Q ≠ ∅` | `PG.SevenBanach.cor314` | If `PosBanach {n | Odd n ∧ n ∉ TP P}` and some odd prime is omitted by `P`, then `V_E` for `E ∪ {0} = 2ℤ ∪ T_P` is not the vicinity filter of a pseudotopological group convergence on `ℤ`. Uses `PG.SevenSieve.qdiverges`. |

Not formalized: the exact value of the upper Banach density and the natural density in the convergent case (Proposition 3.13), and the equivalence of `PosBanach` with the usual definition by a limit.
