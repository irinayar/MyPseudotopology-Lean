"""(k,l) = (2,2), class-restricted reduced test (Lemma IV.5.26): for each value t only the class 2^r1+2^r2 = t (mod 3^(v+1)) and the class
3^s1+3^s2 = -t (mod 2^(w+2)) are built (two_limits_fast.pairsums), then A meets t + B modulo M'.
passes22(M, ts) returns the list of the values among ts that are EXCLUDED by M (same output as limits_kl.test(M, ts, 2, 2))."""
import os, sys
from math import gcd
sys.path.insert(0, os.path.dirname(os.path.abspath(__file__)))
from two_limits_fast import pairsums, rot, order, vp


def excluded22(M, ts):
    o2, o3 = order(2, M), order(3, M)
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    full = (1 << M) - 1
    cA = {t % q3 for t in ts}
    cB = {(-t) % q2 for t in ts}
    SA = pairsums(2, L, M, q3, cA, full)
    SB = pairsums(3, L, M, q2, cB, full)
    out = []
    for t in ts:
        if not (SA[t % q3] & rot(SB[(-t) % q2], t, M, full)):
            out.append(t)
    return out
