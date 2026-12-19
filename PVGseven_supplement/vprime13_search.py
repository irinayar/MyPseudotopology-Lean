"""Search for a prime p = 3^E * d * j + 1, E in {13,14}, d<=60 (d%3!=0),
j<=120, with v_3(ord_p(2)) == E exactly and ord_p(3) <= 6*10^5.
Negative result (bounded, independent re-check of PVGsix.tex's own
stated search); see Research.tex for context and the standing holds
this deliberately does not touch.
"""
import random


def is_prime(n, k=15):
    if n < 2:
        return False
    for p in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        if n % p == 0:
            return n == p
    d = n - 1
    r = 0
    while d % 2 == 0:
        d //= 2
        r += 1
    for _ in range(k):
        a = random.randrange(2, n - 1)
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(r - 1):
            x = pow(x, 2, n)
            if x == n - 1:
                break
        else:
            return False
    return True


def factorize(n):
    factors = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors[d] = factors.get(d, 0) + 1
            n //= d
        d += 1
    if n > 1:
        factors[n] = factors.get(n, 0) + 1
    return factors


def ord_mod(a, p):
    pm1 = p - 1
    factors = factorize(pm1)
    order = pm1
    for q in factors:
        while order % q == 0 and pow(a, order // q, p) == 1:
            order //= q
    return order


def main():
    best = []
    for E in [13, 14]:
        base = 3 ** E
        for d in range(1, 61):
            if d % 3 == 0:
                continue
            n = base * d
            for j in range(1, 121):
                p = n * j + 1
                if p % 2 == 0:
                    continue
                if is_prime(p):
                    o2 = ord_mod(2, p)
                    v3o2 = 0
                    t = o2
                    while t % 3 == 0:
                        t //= 3
                        v3o2 += 1
                    if v3o2 == E:
                        o3 = ord_mod(3, p)
                        if o3 <= 600000:
                            best.append((E, d, j, p, o2, o3))
    print("matches with ord_p(3) <= 600000:", len(best))
    for b in best:
        print(b)


if __name__ == "__main__":
    main()
