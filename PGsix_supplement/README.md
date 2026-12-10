# PGsix supplement

Exact computer checks for Section 5 of PGsix (vicinity filters of the form `V_E`). Python 3, standard library only; each program prints the output stored next to it (`*_output.txt`). The checks illustrate or confirm finite cases; the proofs are in the article, and several of the statements are also checked in Lean (modules `PGSixCross`, `PGSixBlocks`, `PGSixThick`, `PGSixGaps`, `PGSixSymm`, `PGSixLimits`, `PGSixExamples`).

| Program | Article | What it checks |
|---|---|---|
| `diffcount.py` | example after Proposition `prop:subplussparse` | for `T = {±3^n}`, every difference `d` with `0 < |d| ≤ 10^5` has at most 3 representations `t - t'`, all with `max(|t|,|t'|) ≤ 3|d|/2` |
| `blocks_check.py` | Example `ex:thickblocks`; example with `X = 4ℤ` | (A) for `4 ≤ j, k ≤ 16`, `-3·k! + j! + 1` lies in `2ℤ ∪ T` exactly when `j = k`; (B) for `T = {2·3^n+1, 2·3^n+3}`, every `h ∈ 4ℤ` with `0 < |h| ≤ 4000` has at most two pairs, from different blocks |
| `lacunary_check.py` | Proposition `prop:lacunaryblocks` | 200 random families of 12 blocks with admissible gaps: only the diagonal pairs are good; with the gap condition violated, other pairs appear |
| `densityone_check.py` | Example `ex:densityone` | disjointness of the removed intervals, the gaps below `2^k + 1`, and the number of odd integers of `[-N, N]` missing from `T` |
| `bohrset_check.py` | Example `ex:bohrset` | `‖n√2‖ < 1/4` decided exactly with integer square roots for `n ≤ 10^6`: size of `T`, gaps at most 8, symmetry, and that the odd integers of `U` lie outside `T` |
| `thuemorse_check.py` | Example `ex:thuemorse` | size and gaps of the Thue-Morse odd set, symmetry, the sums `2^(2i) + 2^(2j+1) + 1` outside `2ℤ ∪ T`, and the share of `T` in several Bohr sets |
| `dilation_check.py` | Corollary `cor:dilationodd` | the Thue-Morse set (an explicit infinite family `t_k = 23 + 3·2^k` with `t_k ∈ T`, `3 t_k ∉ T`), the `√2` set (shares of `t` with `3t ∉ T`) and the set `T = odd minus {±3^m}` (no `t` with `d·t ∉ T`, `d = 3, 5, 7, 9, 15`) |
| `tpfails_check.py` | Proposition `prop:tpfails` | the sums `4^i + 9^j` (`i, j ≤ 12`) have no prime factor `≡ 3 mod 4`; `9^j ∈ T_P`; every positive `n ≡ 3 mod 4` is in `T_P`, `-5` is not; gaps at most 4; `d·t ∈ T_P` for `t ∈ T_P` (`d = 3, 5, 7, 9, 13`) |
| `tpgen_check.py` | Proposition `prop:tpgen` | for `N = 2, 4, 8, 16` no odd prime `p` below 400 with `p ≢ 1 mod 2N` divides any `2^(iN) + q^(jN)` (`q = 3, 5, 7, 11`; all exponent pairs modulo `p - 1`); the primes that occur are all `≡ 1 mod 2N` |
| `tpmod3_check.py` | Proposition `prop:tpmod3` | no prime `p < 400` with `p ≢ 1 mod 3` divides `3(2^i)^2 + (q^j)^2` (`q = 5, 7, 11, 13`; all exponent pairs modulo `p - 1`; 6972428 pairs); for `p ≡ 2 mod 3` the congruence `b^2 + 3a^2 ≡ 0 mod p` has no solution with `a ≢ 0` (all residues); the primes dividing some `3(2^i)^2 + (5^j)^2` are all `≡ 1 mod 3` |
| `tpquad_check.py` | Proposition `prop:tpquad` | for `0 < |d| <= 12` and every odd prime `p < 400` with `p ∤ d`, the congruence `b^2 + d a^2 ≡ 0 mod p` with `a ≢ 0` is solvable exactly when `-d` is a square mod `p`; the sums `d 4^i + q^(2j)` (`i, j <= 8`, `q` the least odd prime not dividing `d`) are odd and all their prime factors have `-d` a square (1536 sums) |
