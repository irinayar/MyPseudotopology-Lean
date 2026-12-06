# count_check: exact counts for the lemma on boxes with unequal sides

Finite check (no part of a proof) of the counting lemma of TwoPrimesVI (Lemma 3.1): for sets of bases
B_1, ..., B_k with gcd-lattices g_j^{-1} Z and numbers r_j > 1, the number

    N(Y) = #{ (gamma_j) : gamma_j in g_j^{-1} Z, 0 <= gamma_ref < 1, |gamma_j - gamma_ref| <= exp(-r_j Y) }

has exponent max over partitions Q of the sets of
v(Q) = sum_G lambda(union G) - sum_G max_G r + max r.

- `count_check.py`: lambda, partitions, the predicted exponent, exact integer counting.
- `run_sets.py "6;12" "1.3,1.3" 9 11 13 15`: runs it on given sets and rates.
- `output.txt`: the output for the sets {6}, {12} with rates (1.1,1.1), (1.3,1.3), (1.5,1.05), and {6}, {12}, {18}
  with rates (1.1,1.1,1.1), (1.25,1.25,1.25).

The two-set runs show both regimes (finest partition best: 0.9 and 0.95; the joined set best: 0.829) at Y up to 15; the
counts are of the size of the gcd or of the product, up to the floor effects in the exponents n_i = floor(Y / ln p_i).
The three-set runs are too small to tell the partitions apart. Python 3, standard library only.
