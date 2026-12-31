# First failing rank J(D) and the distribution of Z_D (TwoPrimes VIII)

Wednesday 2026-12-30 19:04 (Phoenix). Computation only: nothing here is a theorem.

Definitions as in Section 3 of TwoPrimes VIII: J(D) is the first rank j at which the j-th largest adjacent product t (t and t+1 both in P_D) differs from (D-j)^2-1; Z_D = (J(D) - sqrt D)/D^(1/6).

| file | what it does |
| --- | --- |
| jd_scan2.py | J(D) for all D up to N by one pass over products bc (reduction J(D) = D - max g(h)); chunked. `python -I jd_scan2.py validate N` compares with brute force; `python -I jd_scan2.py scan N out.npy` writes J(D). Needs numpy. |
| jd_scan_unchunked.py | the same without chunking (agrees with jd_scan2.py for D <= 5e6) |
| jd_scan2_validate_out.txt | validation output: D = 5..160, 0 mismatches |
| z_stats.py, z_stats_out.txt | window statistics of Z_D (mean, max, proportions) up to D = 6e7 |
| z_fit.py, z_fit_out.txt | the Weibull(3/2) comparison, the shift a, the fit of the means |
| tail_ratio.py, tail_ratio_out.txt | observed over predicted tail ratios |
| survival_data.csv | survival function of Z_D on (2^24, 2^25] |

The 240 MB array J(D), D <= 6e7, is not stored; rerun `scan 60000000` (about two minutes).
The reduction rests on Theorems 3.15 and 3.16 of the article; only D <= 160 was checked against the definition.

## Replay of the ChatGPT delivery Hourly301853 (R03-R10)

| file | what it does |
| --- | --- |
| check301853.py, check301853_out.txt | reads the array J(D), D <= 6e7 (path inside; regenerate with `jd_scan2.py scan 60000000`) and checks: exact classification of nonpositive deviations (only D = n^2 + 1), count of D with J(D) <= sqrt D + 1, J(D+1) <= J(D) + 1, threshold counts on upper half intervals, and the exact count of D with J(D) = j in the last window of rank j (0 mismatches for 5 <= j <= 7744) |
| r04_and_max.py, r04_and_max_out.txt | greedy minimum cover of 3..37 by r = 1 witnesses (14 intervals) and the window maxima of Z_D against (ln n / B)^(2/3) - a |
