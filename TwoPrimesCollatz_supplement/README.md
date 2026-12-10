# TwoPrimesCollatz supplement

Programs (Python 3, standard library only; run with `python -I`) and exact outputs behind the CURRENT draft TwoPrimesCollatz (the cycles of the maps `T_q(n) = (qn+1)/2^v`, `U_q(n) = (qn-1)/2^v`; continuation of the open questions of TwoPrimesVII_v2). Finite computations which support or check statements of the draft; no part of a proof. The Lean module is `LeanCheck/TwoPrimesTwoCycleQ.lean` of this repository (see `TWOPRIMES_FORMALIZATION.md`, axioms in `LeanCheck/TwoPrimesAxioms77.lean`). `MANIFEST.txt` lists the SHA-256 of every file; files are stored byte for byte (`.gitattributes`).

| folder | program | what it computes | output |
|---|---|---|---|
| `two_cycles/` | `two_cycles_E.py LMAX` | all cycles with two odd elements of `T_q`, `U_q`, all odd `q`, with `a + b <= LMAX` halvings, by the equation `2^a r^2 - 2^b s^2 = e (r - s)`: for each `(a, b)` the odd `q` in the window which `r >= 1` leaves are tested; no use of the lemma of TwoPrimesVII that `L` is odd and `q = floor(2^(L/2))` (an independent check of it) | `two_cycles_E_out_L36.txt`, `two_cycles_E_out_L46.txt` (the four cycles `T_5: 1,3`; `T_181: 27,611` and `35,99`; `U_3: 5,7`) |
