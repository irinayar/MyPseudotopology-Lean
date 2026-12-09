# PGsix: exact check of Example ex:thuemorse.
# T = odd n whose binary digit sum s_2(|n|) is even.
# Checks: symmetry; largest gap between consecutive positive elements; the pairs
# x_i = 2^(2i), y_j = 2^(2j+1) + 1 give x_i + y_j outside 2Z u T; and, as an illustration of
# Bohr density, the share of T among the odd integers of some Bohr sets and residue classes.
import math
def s2(n): return bin(abs(n)).count('1')
def in_T(n): return n % 2 != 0 and s2(n) % 2 == 0
N = 10**6
pos = [n for n in range(1, N + 1) if in_T(n)]
gaps = [b - a for a, b in zip(pos, pos[1:])]
print("T = odd n with even binary digit sum; 1 <= n <= %d: %d elements, largest gap %d" % (N, len(pos), max(gaps)))
assert all(in_T(-n) == in_T(n) for n in range(1, 10**5))
print("T = -T checked for |n| <= 10^5")
bad = 0
for i in range(1, 40):
    for j in range(1, 40):
        x, y = 2 ** (2 * i), 2 ** (2 * j + 1) + 1
        assert x % 2 == 0 and in_T(y)
        s = x + y
        if s % 2 == 0 or in_T(s):
            bad += 1
print("pairs x_i = 2^(2i), y_j = 2^(2j+1)+1, 1 <= i, j < 40: %d of %d sums lie in 2Z u T" % (bad, 39 * 39))
# Bohr sets, decided exactly for sqrt2 via integer square roots: frac(n sqrt2) in quarter q
def quarter(n):
    r = math.isqrt(32 * n * n)
    f = r if n > 0 else -r - 1
    return f % 4
for name, test in [("||n sqrt2|| < 1/4", lambda n: quarter(n) in (0, 3)),
                   ("||n sqrt2 - 1/2|| < 1/4", lambda n: quarter(n) in (1, 2)),
                   ("n = 1 mod 3", lambda n: n % 3 == 1), ("n = 5 mod 12", lambda n: n % 12 == 5),
                   ("n = 7 mod 30", lambda n: n % 30 == 7)]:
    odd_U = [n for n in range(1, N + 1, 2) if test(n)]
    share = sum(1 for n in odd_U if in_T(n)) / len(odd_U)
    print("odd n <= 10^6 with %s: %d, share in T %.4f" % (name, len(odd_U), share))
