"""Finite check for the example of TwoPrimesVI in which the room of a union enters the dimension.

Six bases in three pairs:
  A1 = {2*5^4*7^2, 3*5^4*7^2}, A2 = {2*5^4*11^2, 3*5^4*11^2}, A3 = {2*13^4, 3*13^4},  R = 1.2.
lambda(B) = sum over primes q of ln q * min over bases b in B of v_q(b)/ln b (floating point).
The program prints the lambdas, delta = l1 + l2 - l12 - R, omega = l12 + l3 - R, and E_R of all 203 partitions of the
six bases (the largest ones), to check that the three pairs are the only partition with the largest value."""
import math

BASES = [
    {2: 1, 5: 4, 7: 2},
    {3: 1, 5: 4, 7: 2},
    {2: 1, 5: 4, 11: 2},
    {3: 1, 5: 4, 11: 2},
    {2: 1, 13: 4},
    {3: 1, 13: 4},
]
R = 1.2


def value(f):
    n = 1
    for p, e in f.items():
        n *= p ** e
    return n


def lam(idx):
    fs = [BASES[i] for i in idx]
    primes = set().union(*[set(f) for f in fs])
    return sum(math.log(q) * min(f.get(q, 0) / math.log(value(f)) for f in fs) for q in primes)


def partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in partitions(rest):
        yield [[first]] + part
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]


if __name__ == "__main__":
    print("bases", [value(f) for f in BASES])
    l1, l2, l3 = lam([0, 1]), lam([2, 3]), lam([4, 5])
    l12 = lam([0, 1, 2, 3])
    print("lambda(A1), lambda(A2), lambda(A3): %.4f %.4f %.4f" % (l1, l2, l3))
    print("lambda(A1 u A2) = %.4f, lambda(A1 u A3) = %.4f, lambda(A2 u A3) = %.4f, lambda(all) = %.4f"
          % (l12, lam([0, 1, 4, 5]), lam([2, 3, 4, 5]), lam(range(6))))
    print("R = %.2f, 2 - lambda_j: %.4f %.4f %.4f" % (R, 2 - l1, 2 - l2, 2 - l3))
    print("delta = l1 + l2 - l12 - R = %.4f" % (l1 + l2 - l12 - R))
    print("omega = l12 + l3 - R = %.4f" % (l12 + l3 - R))
    rows = []
    for Q in partitions(list(range(6))):
        rows.append((sum(lam(G) for G in Q) - (len(Q) - 1) * R, Q))
    rows.sort(key=lambda x: -x[0])
    print("partitions:", len(rows))
    for v, Q in rows[:4]:
        print("  E_R = %.4f  %s" % (v, Q))
    print("gap between the largest and the second largest value: %.4f" % (rows[0][0] - rows[1][0]))
