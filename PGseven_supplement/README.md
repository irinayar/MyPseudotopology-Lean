# PGseven supplement

Exact computer checks for the results of PGseven. Python 3, standard library only; each program prints the output stored next to it (`*_output.txt`). The checks illustrate or confirm finite cases; they are not part of the proofs.

| Program | Article | What it checks |
|---|---|---|
| `tpfinite_check.py` | Proposition `prop:tpfinite` | for five choices of `d`, `q` and a finite set `F` of exceptional primes of the class `{p : -d is a square mod p}`, with `m = q ∏ F`: for every odd prime `p < 400` not dividing `d`, either `p` is in the class and not in `F`, or `p` never divides `m^(2j) + d 4^i` (9230400 exponent pairs); the sums with `i <= 10`, `j <= 2` are factored and all 195 prime factors are in the class, not in `F`, and different from `q` |
| `tppowers_check.py` | Proposition `prop:tppowers` | for `N = 2^k` with `k = 1, 2, 3`, a finite set `F` of exceptional primes `p = 1 mod 2N` and `m = q prod(F)`: every odd prime `p < 400` that is not `1 mod 2N`, or lies in `F`, never divides `2^(iN) + m^(jN)` (10626416 exponent pairs); the sums below 4.9e13 are factored and all 67 prime factors are `1 mod 2N`, not in `F` and do not divide `m` |
