"""Check the table of the numerical remark of PG I: positive integers below 2**44 that are sums of at most k
signed powers of p and of q, for (p,q) = (2,3), (2,5), (3,5) and k = 2, 3, 4."""

B = 2 ** 44


def weight(n, q):
    """Minimal number of signed powers of q with sum n (balanced digits; non-adjacent form for q = 2)."""
    w = 0
    n = abs(n)
    while n:
        if q == 2:
            if n & 1:
                d = 2 - (n % 4)
                n -= d
                w += 1
            n //= 2
        else:
            d = n % q
            if d > q // 2:
                d -= q
            w += abs(d)
            n = (n - d) // q
    return w


def candidates(q, top):
    terms = []
    for e in range(top + 1):
        terms += [q ** e, -(q ** e)]
    level = {0}
    allv = {0}
    for _ in range(4):
        level = {x + t for x in level for t in terms} - allv
        allv |= level
    return sorted(n for n in allv if 0 < n < B)


for p, q in [(2, 3), (2, 5), (3, 5)]:
    top = 0
    while q ** (top + 1) < 2 * B:
        top += 1
    cand = candidates(q, top)
    wp = {n: weight(n, p) for n in cand}
    wq = {n: weight(n, q) for n in cand}
    assert max(wq.values()) <= 4
    row = []
    for k in (2, 3, 4):
        good = [n for n in cand if wp[n] <= k and wq[n] <= k]
        row.append((k, len(good), good[-1]))
    print("pair", (p, q), "largest exponent in base", q, "is", top, "candidates", len(cand), "rows", row)
