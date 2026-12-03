# Two bases at the ratio 2

`change_free_intervals.py` searches exactly, through all numbers, for intervals (Y,2Y] without digit changes in two coprime bases (see the docstring for what is exact and what is not).

Run: `python change_free_intervals.py 300000`. Its output is `output.txt`. A finite computation only: it proves nothing about large Y.

`exact_criterion.py 40 200` evaluates the exact (finite) criterion for all coprime pairs p < q with p <= 40, q <= 200 in rational arithmetic; output in `output_criterion.txt`. `compare_search.py 120000` compares the criterion with the exact search, pair by pair; output in `output_compare.txt`. In that range the search finds no change-free interval for the pairs which satisfy the criterion, and some for all others tried except (7,8).

`window_denominator_check.py` checks in exact integers, for several pairs p < q, all N from q in steps of 7 up to a bound and every d <= N*N/p, that some V in [N, N*N] has d*x at distance at least 1/(q+1) from the integers (x as in the docstring); output in `window_denominator_check.txt`. The general statement is `window_denominator` in `LeanCheck/TwoPrimesTwoWindow.lean`.
