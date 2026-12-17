"""Numerical check for PGseven Proposition prop:Ufailsmod11 (discriminant -11,
form x^2+xy+3y^2). For b >= 0 with 3 | b, write b = 3c and put

    n_b    = 11*b^2 - 33*b + 25 = (1-b)^2 + (1-b)(2b-3) + 3(2b-3)^2
    n_b+2  = 11*b^2 - 33*b + 27 = 9 * (11*c^2 - 11*c + 3)
    11c^2-11c+3 = (-c)^2 + (-c)(2c-1) + 3(2c-1)^2

Checks, for b = 0, 3, 6, ..., up to a bound:
  - the three algebraic identities,
  - n_b and n_b+2 are positive and odd,
  - neither n_b nor n_b+2 (nor 11*c^2-11*c+3) is ever divisible by 11,
  - n_b is never divisible by 3 (in this branch),
  - every prime factor of n_b, and every prime factor of n_b+2 other than 3,
    is congruent to 1, 3, 4, 5 or 9 mod 11 (the quadratic residues mod 11).
"""

QR11 = {1, 3, 4, 5, 9}


def factor(n):
    n = abs(n)
    f = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            f[d] = f.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        f[n] = f.get(n, 0) + 1
    return f


def n_b(b):
    return 11 * b * b - 33 * b + 25


def n_b_plus2(b):
    return 11 * b * b - 33 * b + 27


def g(c):
    return 11 * c * c - 11 * c + 3


def check(bound):
    violations = []
    for b in range(0, bound, 3):
        c = b // 3
        v1 = n_b(b)
        v2 = n_b_plus2(b)
        gv = g(c)

        # identities
        x1, y1 = 1 - b, 2 * b - 3
        if x1 * x1 + x1 * y1 + 3 * y1 * y1 != v1:
            violations.append(("identity n_b", b))
        if 9 * gv != v2:
            violations.append(("identity n_b+2 = 9*g(c)", b))
        x2, y2 = -c, 2 * c - 1
        if x2 * x2 + x2 * y2 + 3 * y2 * y2 != gv:
            violations.append(("identity g(c)", b))

        if v1 <= 0 or v2 <= 0:
            violations.append(("nonpositive", b, v1, v2))
        if v1 % 2 == 0 or v2 % 2 == 0:
            violations.append(("even", b, v1, v2))
        if v1 % 11 == 0 or v2 % 11 == 0 or gv % 11 == 0:
            violations.append(("divisible by 11", b, v1, v2, gv))
        if v1 % 3 == 0:
            violations.append(("n_b divisible by 3", b, v1))

        f1 = factor(v1)
        for p in f1:
            if p != 11 and p % 11 not in QR11:
                violations.append(("bad prime factor of n_b", b, p, v1))
        f2 = factor(v2)
        for p in f2:
            if p not in (3, 11) and p % 11 not in QR11:
                violations.append(("bad prime factor of n_b+2", b, p, v2))

    return violations


if __name__ == "__main__":
    bound = 30000
    violations = check(bound)
    print("checked b = 0, 3, 6, ... up to", bound)
    print("violations found:", len(violations))
    for v in violations[:20]:
        print(v)
