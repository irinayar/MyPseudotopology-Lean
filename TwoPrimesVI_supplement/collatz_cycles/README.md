# collatz_cycles

Numerical data (no part of a proof; necessary conditions only) for the remark on the 3x+1 problem in the question on 2^L - 3^A of TwoPrimesVI.

- collatz_cycle_min_length.py: a cycle with A odd elements, L halvings and all elements > M0 has log2(3) < L/A < log2(3 + 1/M0); the least denominator of a fraction in that interval (exact, simplest-fraction recursion, 200 digits). M0 = 2^40 gives L >= 17087915 (Eliahou 1993); M0 = 2^68 gives A >= 72057431991, L >= 114208327604.
- collatz_cycle_offsets.py: the best approximations L/A of log2(3) from above (record small positive offsets L ln2 - A ln3) and the least value of A*(L ln2 - A ln3) for A <= 10^12 (0.012291 at A = 190537, L = 301994), giving m < 27.12 A^2 for a cycle with A <= 10^12 odd elements. Its last block of weaker interval bounds is kept for comparison.

Python 3, standard library only.
- collatz_cycle_farey.py: all fractions L/A in (log2 3, log2(3 + 1/M0)) are (a p + b r)/(a q + b s) with a, b >= 1 and alpha < a/b < beta, where p/q < log2 3 < log2(3+1/M0) < r/s are the Farey neighbours whose mediant first falls in the interval (exact, 200 digits). For M0 = 2^68: L = 103768467013 a + 10439860591 b, A = 65470613321 a + 6586818670 b, 0.0341694561 < a/b < 2.194842.
- collatz_circuits.py: circuits (k odd steps in a row, then l halvings) need 0 < 2^(k+l) - 3^k <= 2^l - 1, hence delta < 2^(1-k); with k*delta >= 0.012291 for k <= 10^12 this leaves k <= 10, and an exact integer check of k <= 2000 finds only the trivial circuit (k, l, n) = (1, 1, 1). Steiner (1977) proved that there are no others for all k.
- cycles_3xminus1.py: cycles of n -> (3n-1)/2^v (the 3x+1 map on negative integers) among odd starts below 2*10^5: smallest elements 1, 5, 17 with (A, L) = (1,1), (2,3), (7,11), all below log2 3 (approximations from below).
- circuits_3xminus1.py: circuits of the 3x-1 map (k odd steps (3n-1)/2, then l >= 1 halvings) need 0 < 3^k - 2^(k+l) <= 2^l - 1, hence k ln3 - (k+l) ln2 < 2^(-k); the least A*(A ln3 - L ln2) over approximations of log2 3 from below with A <= 10^12 is 0.029030 (A = 665, L = 1054), leaving k <= 8; exact check of k <= 2000 finds only (k, l, n) = (2, 1, 5).
- minus_cycle_min_length.py: for the 3x-1 map a new cycle with all elements > M0 needs log2(3 - 1/M0) < L/A < log2 3; least A for M0 = 2^20..2^68 (e.g. 2^40: A >= 5827312, L >= 9236071; 2^68: A >= 45710157311).
- minus_cycle_farey.py: for the 3x-1 map, all (L, A) of a further cycle with elements > M0 as (ap + br, aq + bs) from the Stern-Brocot neighbours of (log2(3 - 1/M0), log2 3); M0 = 2^68: L = 62009024649 a + 10439860591 b, A = 39123338641 a + 6586818670 b, 0.22443597 < a/b < 19.094928.
- cycles_qx1.py: cycles of n -> (qn+1)/2^v for q = 3, 5, 7, 9 among odd starts below 20000: every one has L/A > log2 q (2^L > q^A); for q = 5 the cycles of 13 and 17 have (A, L) = (3, 7), 2^7 - 5^3 = 3, at the convergent 7/3 of log2 5.
