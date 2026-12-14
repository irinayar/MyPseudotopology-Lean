"""Exact block lengths L_q(m) of the block lemma of the inverse-word theory of T_q: the least L such that for every unit class w' modulo q^m the set
R_{m,L} = { sum_{i=1}^m q^(m-i) 2^(s_i) mod q^(m+1) : 0 <= s_1 < ... < s_m < L } contains at least two different lifts of w' modulo q^(m+1).
Method: positions are added one at a time (sets of residues modulo q^(m+1), as in tq_jstar_check.py) and the lift condition is tested after each position.
Usage: python -I tq_blocklen_check.py Q MMAX"""
import sys
q, mmax = int(sys.argv[1]), int(sys.argv[2])
res = []
for m in range(1, mmax + 1):
    M = q ** (m + 1); Mm = q ** m
    S = [set() for _ in range(m + 1)]; S[0].add(0)
    L = 0
    while True:
        pw = pow(2, L, M)
        for t in range(m, 0, -1):
            add = (pow(q, m - t, M) * pw) % M
            S[t] |= {(r + add) % M for r in S[t - 1]}
        L += 1
        lifts = {}
        for r in S[m]:
            if r % q: lifts.setdefault(r % Mm, set()).add(r)
        units = [w for w in range(Mm) if w % q]
        if all(len(lifts.get(w, ())) >= 2 for w in units): break
    res.append(L)
    print("q = %d  m = %d  L_q(m) = %d" % (q, m, L), flush=True)
print("q = %d: L_q(m) = %s" % (q, res))
