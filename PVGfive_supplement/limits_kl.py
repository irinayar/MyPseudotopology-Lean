"""Reduced test for k limits of 2^n and l limits of 3^m (general form of Lemma IV.5.26).

Pattern: lim e(2^{n_1})+...+lim e(2^{n_k}) - lim e(3^{m_1})-...-lim e(3^{m_l}) = e(t).
For M' prime to 6: L = lcm(2, ord_{M'} 2, ord_{M'} 3), v = v_3(L), w = v_2(L), q3 = 3^(v+1), q2 = 2^(w+2).
t passes every M = 2^a 3^b M' iff there are r_1..r_k, s_1..s_l with
  sum 2^{r_i} - sum 3^{s_j} = t (mod M'),  sum 2^{r_i} = t (mod q3),  sum 3^{s_j} = -t (mod q2).
Exponents run over 0..L-1 (a full period modulo M'*q3 and M'*q2).  Bit sets over M'.
Usage: python -I limits_kl.py K L_ TMIN TMAX MPMAX WORKERS [PARITY]
  tests every t in [TMIN, TMAX] (PARITY 'odd'/'even'/'all') against every M' <= MPMAX prime to 6.
"""
import sys, time
from math import gcd
from multiprocessing import Pool


def order(g, m):
    if m == 1:
        return 1
    x, k = g % m, 1
    while x != 1:
        x = x * g % m
        k += 1
    return k


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def rot(x, k, m, full):
    k %= m
    return ((x << k) | (x >> (m - k))) & full if k else x


def ksums(g, L, m, q, k, full):
    """{c: bitset over m of residues of g^{r_1}+...+g^{r_k} with that sum = c (mod q)}"""
    pts = {(pow(g, r, m), pow(g, r, q)) for r in range(L)}
    cur = {0: 1}  # empty sum: residue 0 mod m, class 0 mod q
    for _ in range(k):
        nxt = {}
        for c, bits in cur.items():
            for a, ca in pts:
                cc = (c + ca) % q
                nxt[cc] = nxt.get(cc, 0) | rot(bits, a, m, full)
        cur = nxt
    return cur


def test(Mp, ts, k, l):
    o2, o3 = order(2, Mp), order(3, Mp)
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    full = (1 << Mp) - 1
    SA = ksums(2, L, Mp, q3, k, full)
    SB = ksums(3, L, Mp, q2, l, full)
    out = []
    for t in ts:
        A = SA.get(t % q3, 0)
        B = SB.get((-t) % q2, 0)
        if not (A & rot(B, t, Mp, full)):
            out.append(t)
    return out


def work(args):
    Mp, ts, k, l = args
    return Mp, test(Mp, ts, k, l)


if __name__ == "__main__":
    K, L_, T0, T1, MPMAX, W = map(int, sys.argv[1:7])
    par = sys.argv[7] if len(sys.argv) > 7 else "all"
    ts = [t for t in range(T0, T1 + 1) if par == "all" or (t % 2 == 1) == (par == "odd")]
    mps = [m for m in range(1, MPMAX + 1) if m % 2 and m % 3]
    first = {}
    t0 = time.time()
    with Pool(W) as pool:
        for Mp, ex in pool.imap(work, [(m, ts, K, L_) for m in mps], chunksize=2):
            for t in ex:
                if t not in first:
                    first[t] = Mp
    surv = [t for t in ts if t not in first]
    print("k=%d l=%d, t in [%d, %d] %s, M' <= %d: survivors %d of %d (%.0fs)" % (K, L_, T0, T1, par, MPMAX, len(surv), len(ts), time.time() - t0))
    print(surv)
    from collections import Counter
    print("least excluding M':", sorted(Counter(first.values()).items()))
    print("excluded:", sorted(first.items()))
