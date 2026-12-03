"""Which coprime pairs p < q satisfy the exact criterion for change-free intervals (Y,2Y]?

For digits d mod p, e mod q (theta = d/(p-1), phi = e/(q-1)) and the residues of q^m mod (p-1)
and p^n mod (q-1) which occur for large n, m, let nu be the smallest positive number with
nu - theta q^m + phi p^n integral.  The criterion is
    nu sqrt(p) >= theta + (1-phi)/q   and   nu sqrt(q) >= theta/p + (1-phi)
for all of them.  All comparisons are exact: nu = c/L, theta = d/(p-1), phi = e/(q-1) are rational
and the square roots are compared by squaring."""
import math
import sys
from fractions import Fraction


def tail(base, mod):
    if mod == 1:
        return [0]
    seen, x, order = {}, 1, []
    while x not in seen:
        seen[x] = len(order)
        order.append(x)
        x = x * base % mod
    return sorted(set(order[seen[x]:]))


def violation(p, q):
    """A violating (d, e, residue of q^m, residue of p^n, nu, which) or None."""
    a, b = p - 1, q - 1
    L = a * b // math.gcd(a, b)
    ka, kb = L // a, L // b
    rq, rp = tail(q, a), tail(p, b)
    for u in rq:
        for v in rp:
            for d in range(p - 1, -1, -1):
                for e in range(q):
                    c = (d * u * ka - e * v * kb) % L or L          # nu = c / L
                    # nu sqrt(p) < theta + (1-phi)/q ,  right side = (d q b + (b-e) a) / (a q b)
                    rhs = d * q * b + (b - e) * a
                    if c * c * p * (a * q * b) ** 2 < (rhs * L) ** 2:
                        return (d, e, u, v, Fraction(c, L), "first")
                    # nu sqrt(q) < theta/p + (1-phi) ,  right side = (d b + (b-e) p a) / (a p b)
                    rhs = d * b + (b - e) * p * a
                    if c * c * q * (a * p * b) ** 2 < (rhs * L) ** 2:
                        return (d, e, u, v, Fraction(c, L), "second")
    return None


def h_value(p, q):
    h = (p - 1) * (q - 1) // math.gcd(p - 1, q - 1)
    while math.gcd(h, p * q) > 1:
        h //= math.gcd(h, p * q)
    return h


if __name__ == "__main__":
    PMAX, QMAX = int(sys.argv[1]), int(sys.argv[2])
    sat, extra, bad = [], [], []
    for p in range(2, PMAX + 1):
        for q in range(p + 1, QMAX + 1):
            if math.gcd(p, q) != 1:
                continue
            h = h_value(p, q)
            simple = h * (q + 1) < q * math.sqrt(p)
            w = violation(p, q)
            if w is None:
                sat.append((p, q, h))
                if not simple:
                    extra.append((p, q, h))
            elif simple:
                bad.append((p, q, h, w))
    print("p <= %d, q <= %d" % (PMAX, QMAX))
    print("pairs satisfying the criterion:", len(sat))
    print("of these with h > 1:", [t for t in sat if t[2] > 1])
    print("not covered by h(1+1/q) < sqrt(p):", extra)
    print("contradictions with the proved condition:", bad[:5])
