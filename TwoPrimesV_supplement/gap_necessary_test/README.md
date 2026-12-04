# A finite test related to the gap theorem

`gap_exact.py` (Python 3, standard library only, integer arithmetic): `python -I gap_exact.py`.  Output of one
run: `output.txt`.

For the pairs of bases (2,3), (3,5), (2,7), (5,7) and g = 0 it takes all heights Y for which e^Y is a power of
one of the two bases, at most 2^24, with both levels n = floor(Y/log p) and m = floor(Y/log q) at least 1.  For
every two of them, Y1 < Y2, and all nonzero integers N1, N2 of absolute value at most 2(p-1)(q-1), it computes
K = N1 p^(n2-n1) q^(m2-m1) - N2 and tests whether the distance of N1 x1 - N2 x2 from the integers is at most
2(p-1)(q-1) e^(-2 Y1), where x = u/p^n and u q^m = 1 modulo p^n.  Two heights without digit changes would force
this inequality.

Columns of the output: p, q, number of heights, number of choices tested, number of them with K nonzero which
satisfy the inequality, number of these with e^(Y1) at least 2^12 (it is 0 for all four pairs).

This tests a necessary condition in a finite range.  It is not a test of digits of any number, not part of any
proof, and gives no bound for larger heights.
