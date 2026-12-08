# cf_log3_log2

Numerical data (no part of a proof) for the question on the approximation of 2^L - 3^A in TwoPrimesVI: the first partial quotients of ln3/ln2 and the values A|L ln2 - A ln3| at the convergents L/A, computed with 120 decimal digits (Python decimal). Python 3, standard library only: python cf_log3_log2.py

cf_log3_log2_2000.py: the first 2000 partial quotients (3200 digits, checked against 2800 digits), the largest of even and odd index, and A*delta at the convergents before the three largest even-index quotients.

cf_records_above.py: the record minima of A*delta over the approximations of log2 3 from above among the first 2000 partial quotients (the function c(A) of item (b)): 0.2877, 0.2606, 0.01229 (A = 190537), 0.006903 (107 digits), 7.187e-4 (115), 2.844e-4 (168), 2.094e-4 (273).
