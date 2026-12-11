"""Class-restricted direct test of a gcd/modulus M' = g for very long cycles of 3^m (millions of terms), with a streamed enumeration and a compact hash of A_t.
M = 2^(w+2) 3^(v+1) g.  x = 2^n1 + 2^n2 (n >= 64, one period), y = 3^m1 + 3^m2 (m >= 64, one period); the classes mod 3^(v+1) and 2^(w+2) are handled by bucketing, and the
equality x = t + y is tested modulo g only (the congruences modulo 3^(v+1) and 2^(w+2) hold by the choice of the classes).
t is excluded iff no (x, y) gives x = t + y mod g.  A_t is stored as a sorted array of the low 64 bits of x mod g plus a bit filter; every hit of the filter is verified exactly.
Usage: bigtest.py g o2 o3 t1 t2 ...   (o2 = order of 2 mod g, o3 = order of 3 mod g; v, w are computed)"""
import sys, time
from array import array
from bisect import bisect_left
from math import gcd


def vp(n, p):
    k = 0
    while n % p == 0:
        n //= p
        k += 1
    return k


def run(g, o2, o3, ts, verbose=True):
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    q3, q2 = 3 ** (v + 1), 2 ** (w + 2)
    # periods of the exponent sequences modulo M (n, m >= 64)
    ord2q3 = 2 * 3 ** v            # order of 2 modulo 3^(v+1)
    ord3q2 = 2 ** w                # order of 3 modulo 2^(w+2), w + 2 >= 3
    P2 = o2 * ord2q3 // gcd(o2, ord2q3)
    P3 = o3 * ord3q2 // gcd(o3, ord3q2)
    if verbose:
        print("g", g, "bits", g.bit_length(), "v,w", v, w, "P2", P2, "P3", P3, flush=True)
    # cycle of 2: x_n = 2^n mod g and class 2^n mod q3
    x = pow(2, 64, g)
    c = pow(2, 64, q3)
    X = []
    XC = []
    for _ in range(P2):
        X.append(x)
        XC.append(c)
        x = x * 2 % g
        c = c * 2 % q3
    # cycle of 3: y_m = 3^m mod g and class 3^m mod q2
    y = pow(3, 64, g)
    d = pow(3, 64, q2)
    Ybuck = {}
    for _ in range(P3):
        Ybuck.setdefault(d, []).append(y)
        y = y * 3 % g
        d = d * 3 % q2
    result = {}
    for t in ts:
        T0 = time.time()
        # A_t: sums x_i + x_j (i <= j) with class sum = t mod q3
        by = {}
        for i, cc in enumerate(XC):
            by.setdefault(cc, []).append(i)
        hashes = array("Q")
        for cc, idx in by.items():
            pc = (t - cc) % q3
            if pc < cc or pc not in by:
                continue
            jdx = by[pc]
            if pc == cc:
                for ii in range(len(idx)):
                    xi = X[idx[ii]]
                    for jj in range(ii, len(idx)):
                        hashes.append(((xi + X[idx[jj]]) % g) & 0xFFFFFFFFFFFFFFFF)
            else:
                for i in idx:
                    xi = X[i]
                    for j in jdx:
                        hashes.append(((xi + X[j]) % g) & 0xFFFFFFFFFFFFFFFF)
        nA = len(hashes)
        hl = sorted(hashes)
        del hashes
        hs = array("Q", hl)
        del hl
        # bit filter on the low 30 bits
        FB = 30
        filt = bytearray(1 << (FB - 3))
        for h in hs:
            k = h & ((1 << FB) - 1)
            filt[k >> 3] |= 1 << (k & 7)
        if verbose:
            print("  t", t, "|A_t| pairs", nA, "built in", round(time.time() - T0), "s", flush=True)
        # B_t: pairs (m1, m2) with class sum = -t mod q2; y1 + y2 + t mod g looked up in A_t
        hits = 0
        npairs = 0
        mask = (1 << FB) - 1
        keys = list(Ybuck.keys())
        for d1 in keys:
            d2 = (-t - d1) % q2
            if d2 < d1 or d2 not in Ybuck:
                continue
            l1, l2 = Ybuck[d1], Ybuck[d2]
            same = d1 == d2
            for ii in range(len(l1)):
                s = l1[ii] + t
                for jj in range(ii if same else 0, len(l2)):
                    z = (s + l2[jj]) % g
                    npairs += 1
                    k = z & mask
                    if filt[k >> 3] >> (k & 7) & 1:
                        zz = z & 0xFFFFFFFFFFFFFFFF
                        pos = bisect_left(hs, zz)
                        if pos < nA and hs[pos] == zz:
                            hits += 1
                            break
                if hits:
                    break
            if hits:
                break
        result[t] = hits == 0
        if verbose:
            print("  t", t, "B pairs checked", npairs, "hits", hits, "->", "EXCLUDED" if hits == 0 else "passes", round(time.time() - T0), "s", flush=True)
    return result


if __name__ == "__main__":
    g, o2, o3 = int(sys.argv[1]), int(sys.argv[2]), int(sys.argv[3])
    run(g, o2, o3, [int(z) for z in sys.argv[4:]])
