# Joint law of the two maps, endpoint of the exact A_min law (Collatz IV)

`joint_check.py` checks, on the data `amin_n12.csv` ... `amin_n18.csv` of `../amin_empirical/` (copy them next to the script or edit the path at the top): (1) no odd q has both A^T and A^U at most x sqrt(q) for x up to sqrt(ln2/2); (2) the fraction with both small against 2F(t)-F(2t), t = x^2/ln 2; (3) a common-centre Farey simulation. `joint_out.txt` is the output. Run `python -I joint_check.py 12 13 14 15 16 17 18`.
