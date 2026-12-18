"""Numerical check for PGeight Proposition prop:Ufailsmod67 (discriminant -67,
form x^2+xy+17y^2). For b >= 3 with 3 | b, write b = 3c and put

    n_b    = 67*b^2 - 201*b + 151 = (1-b)^2 + (1-b)(2b-3) + 17(2b-3)^2
    n_b+2  = 67*b^2 - 201*b + 153 = 9 * (67*c^2 - 67*c + 17)
    67c^2-67c+17 = (-c)^2 + (-c)(2c-1) + 17(2c-1)^2

Checks, for b = 0, 3, 6, ..., up to a bound:
  - the three algebraic identities,
  - n_b and n_b+2 are positive and odd,
  - neither n_b nor n_b+2 (nor 67*c^2-67*c+17) is ever divisible by 67,
  - n_b is never divisible by 3 (in this branch),
  - every prime factor of n_b, and every prime factor of n_b+2 other than 3,
    is a quadratic residue modulo 67.
"""

QR67 = set((x * x) % 67 for x in range(67)) - {0}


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
    return 67 * b * b - 201 * b + 151


def n_b_plus2(b):
    return 67 * b * b - 201 * b + 153


def g(c):
    return 67 * c * c - 67 * c + 17


def check(bound):
    violations = []
    for b in range(0, bound, 3):
        c = b // 3
        v1 = n_b(b)
        v2 = n_b_plus2(b)
        gv = g(c)

        x1, y1 = 1 - b, 2 * b - 3
        if x1 * x1 + x1 * y1 + 17 * y1 * y1 != v1:
            violations.append(("identity n_b", b))
        if 9 * gv != v2:
            violations.append(("identity n_b+2 = 9*g(c)", b))
        x2, y2 = -c, 2 * c - 1
        if x2 * x2 + x2 * y2 + 17 * y2 * y2 != gv:
            violations.append(("identity g(c)", b))

        if v1 <= 0 or v2 <= 0:
            violations.append(("nonpositive", b, v1, v2))
        if v1 % 2 == 0 or v2 % 2 == 0:
            violations.append(("even", b, v1, v2))
        if v1 % 67 == 0 or v2 % 67 == 0 or gv % 67 == 0:
            violations.append(("divisible by 67", b, v1, v2, gv))
        if v1 % 3 == 0:
            violations.append(("n_b divisible by 3", b, v1))

        f1 = factor(v1)
        for p in f1:
            if p != 67 and p % 67 not in QR67:
                violations.append(("bad prime factor of n_b", b, p, v1))
        f2 = factor(v2)
        for p in f2:
            if p not in (3, 67) and p % 67 not in QR67:
                violations.append(("bad prime factor of n_b+2", b, p, v2))

    return violations


if __name__ == "__main__":
    bound = 30000
    violations = check(bound)
    print("checked b = 0, 3, 6, ... up to", bound)
    print("violations found:", len(violations))
    for v in violations[:20]:
        print(v)
