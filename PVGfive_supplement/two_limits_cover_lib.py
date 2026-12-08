def cycle(g, M):
    """Eventual cycle of g^n mod M (the residues met infinitely often)."""
    seen = {}
    x = 1 % M
    n = 0
    while x not in seen:
        seen[x] = n
        x = (x * g) % M
        n += 1
    start = seen[x]
    return [r for r, k in seen.items() if k >= start]


def sumset_mask(S, M):
    full = (1 << M) - 1
    mask = 0
    for x in S:
        for y in S:
            mask |= 1 << ((x + y) % M)
    return mask, full


def rot(mask, k, M, full):
    k %= M
    return ((mask << k) | (mask >> (M - k))) & full


