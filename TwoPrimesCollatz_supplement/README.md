# TwoPrimesCollatz supplement

Programs (Python 3, standard library only; run with `python -I`) and exact outputs behind the CURRENT draft TwoPrimesCollatz (the cycles of the maps `T_q(n) = (qn+1)/2^v`, `U_q(n) = (qn-1)/2^v`; continuation of the open questions of TwoPrimesVII_v2). Finite computations which support or check statements of the draft; no part of a proof. The Lean module is `LeanCheck/TwoPrimesTwoCycleQ.lean` of this repository (see `TWOPRIMES_FORMALIZATION.md`, axioms in `LeanCheck/TwoPrimesAxioms77.lean`). `MANIFEST.txt` lists the SHA-256 of every file; files are stored byte for byte (`.gitattributes`).

| folder | program | what it computes | output |
|---|---|---|---|
| `two_cycles/` | `two_cycles_E.py LMAX` | all cycles with two odd elements of `T_q`, `U_q`, all odd `q`, with `a + b <= LMAX` halvings, by the equation `2^a r^2 - 2^b s^2 = e (r - s)`: for each `(a, b)` the odd `q` in the window which `r >= 1` leaves are tested; no use of the lemma of TwoPrimesVII that `L` is odd and `q = floor(2^(L/2))` (an independent check of it) | `two_cycles_E_out_L36.txt`, `two_cycles_E_out_L46.txt` (the four cycles `T_5: 1,3`; `T_181: 27,611` and `35,99`; `U_3: 5,7`) |
| `two_cycles/` | `gaps_to_255.py CMAX` | the census of the cycles with two odd elements for all odd gaps `c = b - a <= CMAX`, all odd `q` and all lengths `L = a + b`, given the bounds on `L` of Beukers (Acta Arith. 38, Corollaries 1 and 2, quoted from the report of ChatGPT of 10 December 2026, not re-read): for each odd `L` below the bound the one candidate `q`, `d = |2^L - q^2|`, the test `d | 2^c - 1`, then the cycle by running the map | `gaps_to_255_out.txt` (82240 candidates, six survivors, the four cycles; the other two have `s` not an integer) |

