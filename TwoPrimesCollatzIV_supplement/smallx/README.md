# Exact law of A_min for x < sqrt(ln 2 / 2) (Collatz IV)

`smallx_check.py` compares, for the data `amin_n12.csv` ... `amin_n18.csv` of `../amin_empirical/`, the proportion of odd q in [2^n, 2^(n+1)) with A_min(q) <= x sqrt(q) with the exact limit 6x^2/(pi^2 ln 2) of the theorem proved in TwoPrimesCollatzIV (x < sqrt(ln2/2) = 0.5887). `smallx_out.txt` is the output. Copy the CSV files next to the script, or edit the path at the top, then run `python -I smallx_check.py 12 13 14 15 16 17 18`.
