# perbase_check

Finite check (no part of a proof) of the closed form for pairwise coprime bases in TwoPrimesVI (corollary after Corollary perbase): with lambda = 1 for a single base and 0 for a set of two or more, the largest value over all partitions of v(Q) = sum lambda(G) - sum max_G R_i + max R_i equals max(s - sum R_i + max R_i, 0). Random ratios in (1, 2.5), s = 2..7, all partitions; 1560 trials, largest difference 0.0. Python 3, standard library only: python perbase_coprime_check.py
