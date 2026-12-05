# Two finite checks: an identity and a reachability criterion

Run `python -I identity_and_criterion.py` (standard library only, under a minute). `output.txt` is its output.

1. E(1+rho) = 1 - sum_k min(rho, tau_k) on 2000 random sets of bases, in floating point.
2. The least error with which some t has ||P_i t - theta_i|| small for all i, against the largest
   ||r.theta|| / |r| over a short basis of the integer relations r among the P_i, for three sets of three bases.

The exponents n_i are taken from floating-point logarithms and the least error is found by bisection in
floating point. These are finite tests and no part of a proof.
