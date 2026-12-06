# corner_check: the size F of (a+b) e^{-(1-lambda) y} for two bases

Finite check (no part of a proof) of a formula in TwoPrimesVI, Proposition (rational targets at the corner, two bases):
at the left end y of a stretch of two multiplicatively independent bases, with g = gcd(P_1, P_2), a = P_2/g, b = P_1/g,

    F = (a + b) e^{-(1 - lambda) y} = (1 + e^{-delta}) e^{mu delta},

where delta is the offset of the other base's exponent and mu a constant given by the primes common to both bases.
`check_F.py` compares both sides, for the bases 6 and 12, stretches starting with either base, n from 60 to 400.
Output: `output.txt`. Python 3, standard library only.

`check_C.py` (output `output_C.txt`): for six pairs of bases and rational targets it computes, at the left ends of 2920
stretches each, the critical constant C_st = ||a th1 - b th2|| / F with exact integers, and checks the inequality
C_st > k / (D M_t) used in the proof (k = D ||a th1 - b th2||, M_t the larger value of f at the two ends of the offset
interval). No violation; the smallest C_st come close to the bound from above.
