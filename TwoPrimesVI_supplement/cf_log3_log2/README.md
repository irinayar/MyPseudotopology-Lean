# cf_log3_log2

Numerical data (no part of a proof) for the question on the approximation of 2^L - 3^A in TwoPrimesVI: the first partial quotients of ln3/ln2 and the values A|L ln2 - A ln3| at the convergents L/A, computed with 120 decimal digits (Python decimal). Python 3, standard library only: python cf_log3_log2.py

cf_log3_log2_2000.py: the first 2000 partial quotients (3200 digits, checked against 2800 digits), the largest of even and odd index, and A*delta at the convergents before the three largest even-index quotients.

cf_records_above.py: the record minima of A*delta over the approximations of log2 3 from above among the first 2000 partial quotients (the function c(A) of item (b)): 0.2877, 0.2606, 0.01229 (A = 190537), 0.006903 (107 digits), 7.187e-4 (115), 2.844e-4 (168), 2.094e-4 (273).

records_complete.py (added 2026-12-07): the complete record lists of A*delta on BOTH sides of log2 3 (from above: 3x+1 side; from below: 3x-1 side) for all A up to q_1999 / q_2000 (1032 digits). 2005 partial quotients are certified (common prefix of the continued fractions of alpha -/+ 10^-3280), every run of intermediate fractions is walked, and on each run with a >= 2 the value at j = a-1 is checked against the running minimum. No record lies at an intermediate fraction (this also follows for every A from the lemma (q_{k+1}-q_k)(|e_k|+|e_{k+1}|) > 1/2 when a_{k+1} >= 2). Above: 7 records, the last 2.094e-4 (273 digits). Below: 11 records, 0.4055, 0.2356, 0.1626, 0.1107, 0.02903 (A = 665), 0.01382 (25 digits), 0.007745 (123), 0.003532 (186), 0.002876 (496), 0.002547 (588), 0.002019 (699). Output: output_records_complete.txt. Run: python -I records_complete.py 2000

records_brute.py: direct check of every A <= 2*10^6 with 60-digit integer arithmetic; same records in that range. Output: output_records_brute.txt.
