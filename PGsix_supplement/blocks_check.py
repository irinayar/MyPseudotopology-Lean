# PGsix: exact integer checks for Example ex:thickblocks (part A) and the example with X = 4Z after Proposition prop:subplussparse (part B).
# (A) Thick blocks: T = {n odd : k! <= |n| <= 2 k! for some k >= 1}, X = {-3 k! : k >= 4},
#     Y = {j! + 1 : j >= 4}. Claim: x + y lies in 2Z u T exactly when j = k.
# (B) Weaker hypothesis example: T = {2*3^n+1, 2*3^n+3 : n >= 1}; for every nonzero h in 4Z
#     the set T n (T+h) is finite, and pairs (t, t-h) only use blocks n with 4*3^n - 2 <= |h|.
from math import factorial

K = 16
F = [factorial(m) for m in range(K + 3)]

def in_T(n):
    if n % 2 == 0:
        return False
    a = abs(n)
    return any(F[m] <= a <= 2 * F[m] for m in range(1, K + 3))

def in_S(n):
    return n % 2 == 0 or in_T(n)

good = []
for k in range(4, K + 1):
    x = -3 * F[k]
    assert x % 2 == 0 and x != 0
    for j in range(4, K + 1):
        y = F[j] + 1
        assert in_T(y)
        if in_S(x + y):
            good.append((k, j))
assert all(k == j for k, j in good) and len(good) == K - 3, good
print("(A) k, j in 4..%d: x + y in 2Z u T exactly for j = k (%d pairs out of %d)" % (K, len(good), (K - 3) ** 2))
print("    example k = j = 5: x + y =", -3 * F[5] + F[5] + 1, "with |.| = 2*5! - 1 in block 5")

N = 14
T = sorted({2 * 3**n + a for n in range(1, N + 1) for a in (1, 3)})
blk = {2 * 3**n + a: n for n in range(1, N + 1) for a in (1, 3)}
Tset = set(T)
H = 4000
worst = 0
for h in range(4, H + 1, 4):
    for hh in (h, -h):
        pairs = [(t, t - hh) for t in T if (t - hh) in Tset]
        for t, u in pairs:
            n = min(blk[t], blk[u])
            assert blk[t] != blk[u]
            assert 4 * 3**n - 2 <= abs(hh), (hh, t, u)
        worst = max(worst, len(pairs))
print("(B) T cut at n <= %d, all h in 4Z with 0 < |h| <= %d: largest |T n (T+h)| = %d;" % (N, H, worst))
print("    every pair uses two different blocks, the smaller index n with 4*3^n - 2 <= |h|")
print("    shift 2 (not in 4Z):", sum(1 for t in T if t - 2 in Tset), "pairs (one per block)")
