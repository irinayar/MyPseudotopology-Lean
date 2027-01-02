# A floating-point check of the case of 26 classes on 18 sites

This is a control for Remark `rem:reliability` of PVGnine. It is **not a proof**: it uses floating-point linear programs only.

Setting. A boundary law on 18 sites with exactly 26 classes has the matrix C = 24I - 2J + 4P, where P has blocks of ones on six triples of sites. (Short argument: the matrix w of the agreement counts has even triangle parity and row sums 4, so w = 2U with U a 2-regular simple graph; Q = C - 22.5I + 1.25J must be positive semidefinite, which excludes cycles of length 4 and cycles longer than 3.) Put Q = C - 22.5I + 1.25J. With n_x in {0,1} for the use of the class x and q_x = 1 - v_x/8, the law gives

- sum n_x x x^T = C, sum q_x x x^T = Q, sum n_x = 26,
- 0 <= q_x <= u_x n_x with u_x = min(1, 1/(x^T (Q+J)^{-1} x)),
- if k is the number of used classes that are constant on the six triples (H), then (9+k) sum_{x in H} q_x <= 7k.

The last inequality: for a used x in H the off-diagonal row sum of W(x,y) = ((x.y)^2-4)/32 over the used classes is 7, and two different classes of H have W = 1; subtract the weighted identity.

| Program | Output | Result |
|---|---|---|
| `lp26.py` (simplex) | `lp26.txt` | k = 0 infeasible (stopped afterwards, k = 1 was slow) |
| `lp26ipm.py 2 3 4 5 6 7 8 9 10 1` (interior point) | `lp26ipm.txt` | k = 1, ..., 10 infeasible |
| `lp26ipm.py 1 10` | `lp26ipm_b.txt` | k = 1 and 10 infeasible again |
| `lp26ctl.py 0 4 10` (control: the same without the inequality for H) | `lp26ctl.txt` | k = 0 and 10 infeasible, k = 4 feasible |

The linear relaxation (n_x between 0 and 1) is infeasible for every k = 0, ..., 10, so there is no such law, if the floating-point solver is right. The control shows that the programs are not infeasible for a trivial reason: the inequality for H is needed for k = 4. Python 3.13, numpy 2.5.5, scipy (HiGHS), OPENBLAS_NUM_THREADS=1 or 2; about 2 minutes for each k.

Correction (2027-01-01): an unused line of `lp26.py` built two dense 24310 x 24310 zero matrices (about 4.7 GB each) and was immediately overwritten. It has been removed; it had no effect on the results, but it could exhaust the memory of a smaller machine.
