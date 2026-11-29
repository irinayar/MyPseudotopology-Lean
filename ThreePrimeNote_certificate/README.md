# Shifted certificates for D(k) = max(P_2(k-1), P_3(k), P_5(k))

`certificate.py` is the program printed in the appendix of the author's note "An Exact Certificate for Shifted Approximation in Three Prime-Square Chains" (ResearchGate publication 417932583). It uses integer arithmetic for the search and rational arithmetic for the norms.

Run with Python 3.8 or later, standard library only:

```
python certificate.py > certificate_out.txt
```

Recorded run: Python 3.9.5 on Windows, exit code 0, about 23 seconds.

It asserts:
- the three coordinate norms of k* = -14057403874393228150222683135, whose maximum is below 1/57;
- D(h) = 21611019521/1099511627776 < 1/50 for h = 3914458306129929505181663745;
- k* is the only integer with |k| <= |k*| and D(k) < 1/57;
- h is the only integer with |k| <= h and D(k) < 1/50;
- no integer with |k| <= 2h has D(k) < (99/100) D(h).

The three searches are run with two different splits of the sieve depths, (4,4,2) and (5,3,2). A failed check stops the program with an error; do not run it with `python -O`, which disables the checks.
