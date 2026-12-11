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

