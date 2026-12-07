# collatz_cycles

Numerical data (no part of a proof; necessary conditions only) for the remark on the 3x+1 problem in the question on 2^L - 3^A of TwoPrimesVI.

- collatz_cycle_min_length.py: a cycle with A odd elements, L halvings and all elements > M0 has log2(3) < L/A < log2(3 + 1/M0); the least denominator of a fraction in that interval (exact, simplest-fraction recursion, 200 digits). M0 = 2^40 gives L >= 17087915 (Eliahou 1993); M0 = 2^68 gives A >= 72057431991, L >= 114208327604.
- collatz_cycle_offsets.py: the best approximations L/A of log2(3) from above (record small positive offsets L ln2 - A ln3) and the least value of A*(L ln2 - A ln3) for A <= 10^12 (0.012291 at A = 190537, L = 301994), giving m < 27.12 A^2 for a cycle with A <= 10^12 odd elements. Its last block of weaker interval bounds is kept for comparison.

Python 3, standard library only.
