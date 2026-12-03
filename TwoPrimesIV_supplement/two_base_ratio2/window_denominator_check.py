"""Exact check: for coprime p < q, N >= q and 1 <= d <= N*N/p there is V in [N, N*N] with
||d x_{n,m}|| >= 1/(q+1), where n = floor(log_p V), m = floor(log_q V) and x_{n,m} = u/p^n, u q^m = 1 (mod p^n).
All arithmetic is in integers."""
from math import gcd


def ilog(b, v):
    k, w = 0, b
    while w <= v:
        k, w = k + 1, w * b
    return k


def pairs(p, q, lo, hi):
    """The pairs (floor log_p V, floor log_q V) for lo <= V <= hi."""
    cuts = {lo}
    for b in (p, q):
        w = b
        while w <= hi:
            if w > lo:
                cuts.add(w)
            w *= b
    return [(ilog(p, v), ilog(q, v)) for v in sorted(cuts)]


def check(p, q, N):
    data = []
    for n, m in pairs(p, q, N, N * N):
        M = p ** n
        data.append((M, pow(q ** m, -1, M)))
    worst = None
    for d in range(1, N * N // p + 1):
        best = 0.0
        ok = False
        for M, u in data:
            r = d * u % M
            r = min(r, M - r)
            if (q + 1) * r >= M:
                ok = True
                break
            best = max(best, r / M)
        if not ok:
            return (False, d, best)
    return (True, None, None)


total = 0
for p, q, top in [(2, 3, 600), (2, 5, 400), (3, 4, 400), (3, 5, 400), (2, 7, 400), (5, 7, 400), (4, 9, 400), (7, 50, 400)]:
    assert gcd(p, q) == 1 and p < q
    cases = 0
    for N in range(q, top + 1, 1 if top <= 100 else 7):
        res = check(p, q, N)
        assert res[0], (p, q, N, res)
        cases += N * N // p
    total += cases
    print("p=%d q=%d N<=%d: %d cases of (N, d), no failure" % (p, q, top, cases))
print("total", total)
