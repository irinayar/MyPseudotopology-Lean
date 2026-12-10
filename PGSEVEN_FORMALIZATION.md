# PGseven: Lean formalization

Checked with Lean 4.35.0 and Mathlib. No `sorry`; the declarations listed in `PGSevenAxioms` depend only on
`propext`, `Classical.choice` and `Quot.sound`. A Lean proof verifies its formal statement under its
hypotheses; the correspondence with the article requires mathematical review.

## `PGSevenFinite` (9 December 2026)

Imports `PGSixPrimes` (definitions `PG.PrimesSix.TP`, `PG.PrimesSix.EP`: the odd integers with a prime factor outside `P`, and the nonzero elements of `2ℤ ∪ T_P`).

| Article | Declaration | What is formalized |
|---|---|---|
| Proposition 3.1 (`prop:tpfinite`) | `PG.SevenFinite.tpfinite` (with `prime_dvd_mul_prod`) | On `ℤ`, for any pseudotopological group convergence: let `d ≠ 0`. If all but finitely many primes `p ≠ 2` with `p ∤ d` for which `-d` is a square modulo `p` lie in `P`, and `P` omits a prime `q ≠ 2` with `q ∤ d`, then `V_E` for `E ∪ {0} = 2ℤ ∪ T_P` is not the vicinity filter. Witnesses `d (2^i)^2` and `(m^j)^2` with `m = q ∏ F`, `F` the finite set of exceptional primes. |
