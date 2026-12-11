"""Check of the construction in the proof of Theorem 3.12 of PGseven (sum of 1/q finite implies that V_E is not a
vicinity filter): greedy choice of even x_i and odd multiples y_j of q_0 such that every x_i + y_j has no prime
factor in Q, with the congruence rule (c): y_j = y_1 mod q for q in Q, q != q_0, q <= j.

This is a sanity check of the bookkeeping of the proof (the conditions (a), (b), (c) can be met step by step for the
sets Q below), not a proof. Python 3 standard library only.
"""
import sys


def has_factor_in(n, Q):
    return n == 0 or any(n % q == 0 for q in Q)


def construct(Q, steps):
    q0 = Q[0]
    xs, ys = [], []
    # x_1 = 2
    xs.append(2)
    for n in range(1, steps + 1):
        # choose y_n: odd multiple of q0, = y_1 mod q for q in Q, q <= n, q != q0, with x_i + y_n good for i <= n
        y = None
        cand = q0
        while y is None:
            ok = cand % 2 == 1
            if ok:
                for q in Q:
                    if q != q0 and q <= n and ys and cand % q != ys[0] % q:
                        ok = False
                        break
            if ok and cand not in ys:
                if all(not has_factor_in(x + cand, Q) for x in xs):
                    y = cand
            cand += q0
        ys.append(y)
        if n == steps:
            break
        # choose x_{n+1}: even, not 0 mod q0, x + y_j good for j <= n
        x = None
        cand = 2
        while x is None:
            if cand not in xs and all(not has_factor_in(cand + yy, Q) for yy in ys):
                x = cand
            cand += 2
        xs.append(x)
    return xs, ys


def check(Q, steps):
    xs, ys = construct(Q, steps)
    bad = [(x, y) for x in xs for y in ys if has_factor_in(x + y, Q)]
    cond_c = all(ys[j - 1] % q == ys[0] % q for q in Q[1:] for j in range(1, len(ys) + 1) if j >= q)
    print("Q =", Q, "pairs", len(xs), "x", len(ys), "y")
    print("  x =", xs)
    print("  y =", ys)
    print("  cross sums with a prime factor in Q:", len(bad), "; condition (c) holds:", cond_c)
    print("  all x even and not 0 mod q0:", all(x % 2 == 0 and x % Q[0] for x in xs),
          "; all y odd multiples of q0:", all(y % 2 == 1 and y % Q[0] == 0 for y in ys))
    return not bad and cond_c


if __name__ == "__main__":
    ok = True
    ok &= check([3, 5, 7, 11, 13], 8)
    ok &= check([3, 7, 31, 127, 8191], 8)
    ok &= check([5, 11, 17, 23, 29, 41], 8)
    ok &= check([3], 8)
    print("all constructions satisfy (a), (b), (c):", ok)
    sys.exit(0 if ok else 1)
