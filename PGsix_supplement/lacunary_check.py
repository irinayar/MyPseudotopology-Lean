# PGsix: exact check of Proposition prop:lacunaryblocks.
# Odd a_1 <= b_1 < a_2 <= b_2 < ... with a_{k+1} > a_k + 2 b_k; T = odd n with a_k <= |n| <= b_k.
# X = {-(a_k + b_k)}, Y = {a_j}: x + y lies in 2Z u T exactly when j = k.
# Random block lengths (from 0 to huge), random admissible gaps; fixed seed, exact integers.
import random
random.seed(20261208)

def run(K, admissible=True):
    a, b = [], []
    cur = 1
    for k in range(K):
        ak = cur
        bk = ak + 2 * random.choice([0, 1, random.randint(0, 10**3), random.randint(0, 10**12)])
        a.append(ak); b.append(bk)
        extra = 2 * random.randint(1, 10**6) if admissible else -2 * random.randint(1, max(1, bk // 2))
        cur = ak + 2 * bk + extra
        if cur <= bk:
            cur = bk + 2
    def in_T(n):
        if n % 2 == 0:
            return False
        m = abs(n)
        return any(a[i] <= m <= b[i] for i in range(K))
    good = []
    for k in range(K):
        x = -(a[k] + b[k])
        assert x % 2 == 0 and x != 0
        for j in range(K):
            s = x + a[j]
            if s % 2 == 0 or in_T(s):
                good.append((k, j))
    return good

trials, K = 200, 12
for _ in range(trials):
    g = run(K, True)
    assert g == [(k, k) for k in range(K)], g
print("admissible gaps: %d random families of %d blocks, good pairs exactly the diagonal in every family" % (trials, K))
viol = 0
for _ in range(trials):
    g = run(K, False)
    if g != [(k, k) for k in range(K)]:
        viol += 1
print("gap condition violated on purpose: %d of %d families have off-diagonal good pairs" % (viol, trials))
print("(the second line only shows that the argument uses the gap condition; it says nothing about V_E there)")
