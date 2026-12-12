"""Scaling limit of the random-interval model of amin_random_model.py.  With N = x*sqrt(q ln 2) (so t = N^2 l = x^2 for l = 1/(q ln 2)), the model probability that I
contains no fraction of denominator <= N tends to
   G(t) = (6/pi^2) * Int_{0<beta<=1} [ (1/beta) ln(dmax/(1-beta)) - t (dmax - (1-beta)) ]_+ d beta,   dmax = min(1, 1/(t beta)),
(the bracket counted only where dmax > 1 - beta).  The model CDF of A_min/sqrt(q) is F(x) = 1 - G(x^2 ln 2 / ln2 ...) : precisely P(A_min <= x sqrt(q)) = 1 - G(x^2 / ln 2).
Prints the model quartiles of A_min/sqrt(q) (the empirical ones of the exact data for q in 10001..20001 are 0.89, 1.31, 1.80 (T) approx.).  Usage: python -I amin_scaling_limit.py"""
import math
def G(t, n=200000):
    s = 0.0
    h = 1.0 / n
    for i in range(n):
        b = (i + 0.5) * h
        dmax = min(1.0, 1.0 / (t * b))
        lo = 1.0 - b
        if dmax > lo:
            s += ((1.0 / b) * math.log(dmax / lo) - t * (dmax - lo)) * h
    return 6 / math.pi ** 2 * s
def F(x):   # P(A_min / sqrt(q) <= x)
    return 1 - G(x * x / math.log(2))
def quant(p):
    lo, hi = 0.05, 6.0
    for _ in range(50):
        mid = (lo + hi) / 2
        if F(mid) < p: lo = mid
        else: hi = mid
    return (lo + hi) / 2
print("G(0.5), G(1), G(2) =", round(G(0.5), 5), round(G(1), 5), round(G(2), 5))
for p in (0.1, 0.25, 0.5, 0.75, 0.9):
    print("model quantile %.2f of A_min/sqrt(q): %.4f" % (p, quant(p)))
