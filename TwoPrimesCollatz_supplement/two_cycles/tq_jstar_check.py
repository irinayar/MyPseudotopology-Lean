"""Independent computation of the thresholds j*_b(q) of the inverse-word theory of T_q (q an odd prime, 2 a primitive root modulo q^2):
j*_b(q) = least length j such that every unit modulo q^b is c_u mod q^b for a parity word u of length j with b ones, c_u = sum_{i=1}^b q^(b-i) 2^(a_i) (a_1 < ... < a_b the positions of the ones).
Method (different from the bitset program of the note): sets of residues; S[t] = residues of c-values of partial words with t ones (the t-th one contributes q^(b-t) 2^p when placed at position p);
positions p = 0, 1, 2, ... are added one at a time until S[b] contains every unit.  Usage: python -I tq_jstar_check.py Q BMAX"""
import sys
q, bmax = int(sys.argv[1]), int(sys.argv[2])
res = []
for b in range(1, bmax + 1):
    M = q ** b
    units = {r for r in range(M) if r % q}
    S = [set() for _ in range(b + 1)]; S[0].add(0)
    p = 0
    while True:
        pw = pow(2, p, M)
        for t in range(b, 0, -1):               # descending t: position p used at most once
            add = (pow(q, b - t, M) * pw) % M
            S[t] |= {(r + add) % M for r in S[t - 1]}
        p += 1
        if units <= S[b]: break
    res.append(p)
    print("q = %d  b = %d  j* = %d  (q^b = %d)" % (q, b, p, M), flush=True)
print("q = %d: j*_b = %s" % (q, res))
