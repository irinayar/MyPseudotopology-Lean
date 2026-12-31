# A_min(q) for odd q: exact computation and comparison with the random-interval law

Programs and data of the numerical test in the TwoPrimes Collatz IV article (30 December 2026).

- `amin_empirical.py n` : for every odd q in [2^n, 2^(n+1)), q != 2^m +- 1, computes A^T(q), A^U(q), the least denominators of fractions L/A in (log2 q, log2(q+1)] and [log2(q-1), log2 q); each result is checked with integers. Writes `amin_n{n}.csv` (q, AT, AU). Run with `python -I`, from this folder.
- `amin_analysis.py`, `amin_analysis2.py`, `amin_analysis3.py` : compare the empirical distributions of A_min/sqrt(q) and of the single maps with F(t) = 1 - G_inf(t) (midpoint rule). `analysis*_out.txt` are their outputs.
- `amin_n10.csv` ... `amin_n18.csv` : the raw data (n = 10..18).

Result: A_min/sqrt(q) follows F(2x^2/ln 2), each single map F(x^2/ln 2); the largest distance over 119 values of x is 0.0014 at n = 18. This is a numerical observation; the equidistribution of log2 q at scale 1/q is not proved.
