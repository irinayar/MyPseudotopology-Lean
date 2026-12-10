# TwoPrimesVII supplement

Programs (Python 3, standard library only; run with `python -I`) and their exact outputs behind the tables and checks of the article TwoPrimesVII (cycles of the maps `T_q(n) = (qn+1)/2^v` and `U_q(n) = (qn-1)/2^v` on the positive odd integers, odd `q`). The statements and proofs are in the article; these files are finite computations that support or check them, and no part of a proof. The elementary algebra of the article is formalized in the five Lean modules `LeanCheck/TwoPrimesCircuitQ.lean`, `TwoPrimesRecordsQ.lean`, `TwoPrimesBohmQ.lean`, `TwoPrimesA2Q.lean`, `TwoPrimesBoundQ.lean` of this repository (see `TWOPRIMES_FORMALIZATION.md`, axioms in `LeanCheck/TwoPrimesAxioms77.lean`).

| folder | program | what it computes | output files |
|---|---|---|---|
| `cycles_qx1/` | `qx1_enumerate.py q A0` | all cycles of `T_q` with at most `A0` odd elements (the bound `m < A/(q delta_+(A))` and exact orbits) | `out_q*_A*.txt`, `p_q*_A*.txt` |
| `cycles_qx1/` | `qx1_enumerate2.py q A0` | the same with step pruning; not faster (negative result) | `v2_q*_A1000.txt` |
| `cycles_qx1/` | `qxm1_enumerate.py q A0` | all cycles of `U_q` with at most `A0` odd elements | `m_q*_A*.txt` |
| `records_q/` | `qrecords.py q N` | the records of `A*delta_+(A)` for `log2 q`, from above, on certified continued fractions (`N` partial quotients) | `rec_q*.txt`, `rec2k_q*.txt` (constants to about 1000 digits) |
| `records_q/` | `qrecords_below.py q N` | the same from below | `recb_q*.txt`, `recb2k_q*.txt` |
| `records_q/` | `records_stress.py N` | strict running minima of `A*eps(A)` for 16 irrational numbers and both sides, `A <= N`, compared with the convergents (the theorem on records) | `records_stress_out.txt` |
| `records_q/` | `nonconv_search.py` | random continued fractions: a record `A >= 2` which is not a convergent denominator (none found) | printed |
| `records_q/` | | the cut-down least values of `A*delta` used for the constants `C_q`, `C'_q` | `constants_2k.json` |
| `cycles_all_q/` | `qall_enumerate.py A0 qlo qhi` | all cycles of `T_q` and `U_q` with at most `A0` odd elements for every odd `q` in `[qlo, qhi]` (both maps in one run; the ceilings of the two propositions, exact orbits) | `qall_A300_q3_31.txt`, `qall_A300_q33_999.txt` (odd `q <= 999`, `A <= 300`; the cycles of `q = 5` and `q = 181` of Table 1 of Sultanow appear) |
| `cycles_few_A/` | `a2_search.py L0` | all cycles with `A = 2` odd elements of `T_q` and `U_q` for EVERY odd `q` (no bound on `q`): by the lemma of the article `L` is odd and `q` is determined by `L`, so only `L <= L0` and `a < L/2` are tested | `a2_out_L30000.txt` (`L <= 30000`, so all odd `q` with `q + 1 <= 2^15000`: only `T_5`, `T_181`, `U_3`) |
| `cycles_few_A/` | `a2_bruteforce.py QMAX` | independent check of that lemma: all `A = 2` cycles for odd `q <= QMAX` from the exact windows and all `L`, `a`, without the lemma | `a2_brute_out.txt` (`q <= 20001`) |
| `cycles_few_A/` | `aq_all.py A L0` | all primitive cycles with `A` odd elements of `T_q` and `U_q` for every odd `q`: the exact windows fix `q` from `L`; the formula of Bohm and Sontacchi is solved over all increasing exponent vectors | `aq_A3_L360.txt` (all odd `q < 2^120`), `aq_A4_L140.txt` (`q < 2^35`), `aq_A5_L75.txt` (`q < 2^15`) |
| `circuits_q/` | `circuits_q.py q kmax` | circuits (one run of `k` shortcut steps and `l` halvings) of `T_q` and `U_q` | `circuits_out.txt` |
| `boehm_check/` | `boehm_check.py q Amax` | an independent enumeration of all cycles with at most `Amax` odd elements by the formula of Bohm and Sontacchi (all compositions of `L`, each candidate verified by running the map) | `boehm_out.txt` (odd `q <= 31`, `A <= 7`), `boehm_q1000_A4.txt` (odd `q <= 999`, `A <= 4`) |

Notes. Runs that hit a time limit left empty or partial output files (`q = 9, 11, 13, 15` at `A0 = 3000` for `T_q`; `q = 9` at `A0 = 1000` for `U_q`) and are not claimed in the article. In `circuits_out.txt`, entries `(1, k, 0)` with `k > 1` for `U_3` are repetitions of the fixed point, not circuits. `boehm_q1000_A4.txt` is compared in the article with Table 1 of E. Sultanow, Preprints.org 202610.2552 (version 2). `MANIFEST.txt` lists the SHA-256 of every file; the files are stored byte for byte (`.gitattributes`).
