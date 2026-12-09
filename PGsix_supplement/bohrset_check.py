# PGsix: exact-arithmetic check of Example ex:bohrset.
# T = odd n with ||n*sqrt(2)|| < 1/4, U = {n : ||n*sqrt(2) - 1/2|| < 1/4}.
# ||x|| = distance to the nearest integer. Decided exactly with integer square roots:
# for n != 0, n*sqrt(2) = sign(n) * sqrt(2 n^2); floor via math.isqrt, comparisons with 4*...
import math

def frac_quarter_class(n):
    """Return the position of n*sqrt(2) mod 1 relative to 1/4, 1/2, 3/4, exactly.
    Returns q in {0,1,2,3} with frac in (q/4, (q+1)/4); exact hits are impossible for n != 0."""
    if n == 0:
        return None
    # frac(n sqrt2) in (q/4,(q+1)/4)  <=>  floor(4 n sqrt2) mod 4 == q   (4 n sqrt2 irrational)
    m = 32 * n * n                      # (4 n sqrt2)^2
    r = math.isqrt(m)                   # floor(4|n| sqrt2)
    if n > 0:
        f = r
    else:
        f = -r - 1                      # floor of a negative irrational
    return f % 4

def in_T(n):
    return n % 2 != 0 and frac_quarter_class(n) in (0, 3)    # ||n sqrt2|| < 1/4
def in_U(n):
    return n != 0 and frac_quarter_class(n) in (1, 2)        # ||n sqrt2 - 1/2|| < 1/4

N = 10**6
Tpos = [n for n in range(1, N + 1) if in_T(n)]
assert all(in_T(-n) for n in Tpos[:20000]), "symmetry"
gaps = [b - a for a, b in zip(Tpos, Tpos[1:])]
oddU = sum(1 for n in range(1, N + 1, 2) if in_U(n))
assert not any(in_T(n) and in_U(n) for n in range(-2000, 2001))
print("T = odd n with ||n sqrt2|| < 1/4, checked for 1 <= n <= %d (exact integer arithmetic)" % N)
print("elements of T in [1, N]: %d (fraction of odd numbers %.4f)" % (len(Tpos), len(Tpos) / (N // 2)))
print("largest gap between consecutive positive elements of T: %d" % max(gaps))
print("T = -T: checked for the first 20000 positive elements")
print("odd n in [1, N] lying in U = {||n sqrt2 - 1/2|| < 1/4}: %d; none of them in T" % oddU)
print("first elements of T:", Tpos[:12])
