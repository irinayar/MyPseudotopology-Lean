"""Two examples with Z = {0} for the section on more top clusters (M = 100).  Run with python -I singleton_examples.py.

For each example (p, q, n, m, M, D) it checks, in exact integers: p and q prime (Miller-Rabin with the first 13 primes as
bases, exact below 3.3e24, which covers q; p and q here are far below it), n, m >= 3, M >= 100, D >= max(100, 2 q^2),
with u = q^((n-1)^2) and v = p^((m-1)^2): v >= 20 D u and D M v < min(q^(n^2), p^(m^2)); that p^(2j-1) < D for
j = 1, ..., m-1 (so every digit range of the lower p-digits is {0}, Z = {0}); and the value of the three factors
(1+2u/X)^-2 (1+1/(M|Z|))^-2 (1+4/(M-3))^-1 with X = M v and |Z| = 1 against 1 - 5/M.
Regularity of D is not checked here.
"""
from fractions import Fraction


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41)
    for p in small:
        if n % p == 0:
            return n == p
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in small:
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def check(p, q, n, m, M, D):
    u = q ** ((n - 1) ** 2)
    v = p ** ((m - 1) ** 2)
    X = M * v
    print("p = %d, q = %d, n = %d, m = %d, M = %d, D = %d" % (p, q, n, m, M, D))
    print("  p, q prime:", is_prime(p), is_prime(q))
    print("  n, m >= 3 and M >= 100:", n >= 3 and m >= 3 and M >= 100)
    print("  D >= max(100, 2 q^2):", D >= max(100, 2 * q * q))
    print("  v >= 20 D u:", v >= 20 * D * u)
    print("  D M v < min(q^(n^2), p^(m^2)):", D * M * v < min(q ** (n * n), p ** (m * m)))
    print("  p^(2j-1) < D for j = 1..m-1 (Z = {0}):", all(p ** (2 * j - 1) < D for j in range(1, m)))
    f = Fraction(1) / (1 + Fraction(2 * u, X)) ** 2 / (1 + Fraction(1, M)) ** 2 / (1 + Fraction(4, M - 3))
    print("  product of the three factors with |Z| = 1: %.6f; 1 - 5/M = %.6f; below 1 - 5/M: %s"
          % (float(f), 1 - 5 / M, f < 1 - Fraction(5, M)))
    print("  the bound (1+1/100)^-2 * 97/101 = 970000/1030301 = %.6f < 19/20: %s"
          % (970000 / 1030301, Fraction(970000, 1030301) < Fraction(19, 20)))


check(101, 10000000019, 5, 11, 100, 101 ** 19 + 1)
check(11, 11 ** 8 + 10, 4, 11, 100, 11 ** 19 + 1)
