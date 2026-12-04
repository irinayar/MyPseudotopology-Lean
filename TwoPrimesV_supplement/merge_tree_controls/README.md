# Test of the statements on merge trees

`verify.py` (Python 3, standard library only, fixed random seed) tests, on made-up data, the statements on the
least cost of a tree of merges: the data are small integer vectors in place of the numbers v_r(p)/log p, so no
actual integer bases are involved.  It compares, case by case, the least cost over all trees with the greatest
value over all partitions and with the rule which joins the cheapest pair; checks for every threshold that all
orders of joining end in the same partition; and checks the estimate with perturbed lower and upper bounds.

Run:  python -I verify.py        Output of one run: output.txt

This is a test of finitely many cases.  It is not part of any proof and says nothing about digits.
