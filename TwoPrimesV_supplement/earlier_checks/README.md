# Further checks of computations of the earlier article

Python 3, standard library only.  Run each program with `python -I NAME.py`.

- `denominators.py` (output `denominators.txt`): a finite test, in exact arithmetic, of the statement on
  denominators for two bases, over windows [log N, log M] with N <= 30 and M = N^2, N^2 + 1, N^2 + q.
- `gamma_certificate.py` (output `gamma_certificate.txt`): the lower bound for one value of Gamma_D in exact
  rational arithmetic; the second, upper bound it prints assumes the lemma on convergents which it names.
- `short_relations_domain.py` (output `short_relations_domain.txt`, about three minutes): the table of short
  relations computed again with a search proved to be exhaustive, on the stretches which begin after 5 and on
  all of [5, 2000].  Heights are compared with decimal logarithms of 90 digits; the statistics are not interval
  arithmetic.
- `matrix_bound.py MATRIX.json` (output `matrix_bound.txt`): the figures for the 124-column matrix.  The matrix
  is `TwoPrimes_supplement/basis124/joint_gmp_float_D1000000000000000_s80_t101_h124.json`.

These are finite computations.  They are no part of a proof of a general statement.
