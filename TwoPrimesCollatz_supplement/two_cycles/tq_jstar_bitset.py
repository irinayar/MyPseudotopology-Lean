"""Second independent computation of j*_b(q) (see tq_jstar_check.py), by bitsets: S[t] is an integer whose bit r is set iff the residue r modulo M = q^b is the value c of a partial word with t ones
placed so far (the t-th one at position p contributes q^(b-t) 2^p).  Adding the position p is a cyclic left shift of S[t-1] by (q^(b-t) 2^p mod M) or-ed into S[t].  j*_b is the first p+1 at which
every unit modulo q^b is set in S[b].  Usage: python -I tq_jstar_bitset.py Q BMIN BMAX"""
import sys
q, bmin, bmax = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
for b in range(bmin, bmax + 1):
    M = q ** b; full = (1 << M) - 1
    # mask of the units: bits r with r % q != 0
    nonunit = 0
    pat = 1
    # bits at multiples of q
    blk = ((1 << (q * (M // q))) - 1) // ((1 << q) - 1)      # bits 0, q, 2q, ..., (M/q - 1) q
    units = full ^ blk
    def rot(x, k):
        k %= M
        return x if k == 0 else (((x << k) | (x >> (M - k))) & full)
    S = [1] + [0] * b
    p = 0
    while True:
        pw = pow(2, p, M)
        for t in range(b, 0, -1):
            S[t] |= rot(S[t - 1], (pow(q, b - t, M) * pw) % M)
        p += 1
        if S[b] & units == units: break
    print("q = %d  b = %d  j* = %d  (q^b = %d)" % (q, b, p, M), flush=True)
