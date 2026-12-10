# PGseven supplement

Exact computer checks for the results of PGseven. Python 3, standard library only; each program prints the output stored next to it (`*_output.txt`). The checks illustrate or confirm finite cases; they are not part of the proofs.

| Program | Article | What it checks |
|---|---|---|
| `tpfinite_check.py` | Proposition `prop:tpfinite` | for five choices of `d`, `q` and a finite set `F` of exceptional primes of the class `{p : -d is a square mod p}`, with `m = q ∏ F`: for every odd prime `p < 400` not dividing `d`, either `p` is in the class and not in `F`, or `p` never divides `m^(2j) + d 4^i` (9230400 exponent pairs); the sums with `i <= 10`, `j <= 2` are factored and all 195 prime factors are in the class, not in `F`, and different from `q` |
