"""Exact search for cycles with A odd elements and L halvings of T_q (sign +1) and U_q (sign -1), for the windows
(T_q: q^A < 2^L <= (q+1)^A; U_q: (q-1)^A <= 2^L < q^A), by meet in the middle on the Boehm-Sontacchi sum.
A cycle is given by 0 = V_0 < V_1 < ... < V_(A-1) < L (V_i = halvings of the first i steps) with d n_1 = S := sum_{i=1}^{A} q^(A-i) 2^(V_(i-1)),
d = |2^L - q^A|.  Split S into the terms i <= h (left, V_1..V_(h-1)) and i > h (right, V_h..V_(A-1)), h = A // 2, with V_(h-1) < V_h:
hash the left sums modulo d; for every right sum look for the residue -r.  Hits are verified by running the map (exact integers).
A window is skipped when the left or right list has more than CAP elements (reported).  Usage: python -I mitm_cycles.py QMAX AMIN AMAX CAP"""
import sys
from math import comb


def windows(q, A, sign):
    """all (L, d) with an integer L in the window"""
    out = []
    if sign == 1:
        L = (q ** A).bit_length()
        while (1 << L) <= (q + 1) ** A:
            out.append((L, (1 << L) - q ** A)); L += 1
    else:
        L = ((q - 1) ** A - 1).bit_length() if A >= 1 else 0
        while (1 << L) < q ** A:
            out.append((L, q ** A - (1 << L))); L += 1
    return out


def run(q, sign, n, A):
    tot = 0; m = n
    for _ in range(A):
        x = q * m + sign
        if x <= 0: return None
        v = (x & -x).bit_length() - 1
        tot += v; m = x >> v
        if m % 2 == 0: return None
    return (m == n, tot)


def best_h(A, L):
    """split index h (left terms i <= h) minimizing the larger of the two list sizes"""
    return min(range(1, A), key=lambda h: max(comb(L - 1, h - 1), comb(L - 1, A - h)))


def search(q, A, L, d, sign, counter=None):
    h = best_h(A, L)
    pw = [q ** (A - i) for i in range(1, A + 1)]      # pw[i-1] = q^(A-i)
    # left: V_1 < ... < V_(h-1), values in [1, L-1], and V_j <= L - (A - j)
    left = {}
    def gl(j, last, s, mask):
        if j == h:
            left.setdefault(s % d, []).append((last, mask)); return
        # choose V_j, term i = j+1: q^(A-j-1) 2^V_j
        for V in range(last + 1, L - (A - j) + 1):
            gl(j + 1, V, s + pw[j] * (1 << V), mask | (1 << V))
    gl(1, 0, pw[0], 0)
    found = []
    # right: V_h < ... < V_(A-1), V_h >= h
    def gr(j, last, s, vs):
        if j == A:
            key = (-s) % d
            for (lastL, mask) in left.get(key, ()):
                if lastL < vs[0]:
                    Vl = [0] + [b for b in range(1, L) if (mask >> b) & 1] + vs
                    S = sum(pw[i] * (1 << Vl[i]) for i in range(A))
                    if S % d == 0:
                        if counter is not None: counter[0] += 1
                        n1 = S // d
                        if n1 % 2 == 1 and n1 > 0:
                            r = run(q, sign, n1, A)
                            if r and r[0] and r[1] == L: found.append(n1)
            return
        for V in range(last + 1, L - (A - j) + 1):
            gr(j + 1, V, s + pw[j] * (1 << V), vs + [V])
    # first right index j = h: term i = h+1 : q^(A-h-1) 2^V_h
    def start():
        for V in range(h, L - (A - h) + 1):
            gr(h + 1, V, pw[h] * (1 << V), [V])
    start()
    return sorted(set(found))


if __name__ == "__main__":
    QMAX, AMIN, AMAX, CAP = map(int, sys.argv[1:5])
    done = skipped = 0
    cycles = []
    skipped_list = []
    for A in range(AMIN, AMAX + 1):
        for sign in (1, -1):
            for q in range(3, QMAX + 1, 2):
                for (L, d) in windows(q, A, sign):
                  if d == 0: continue
                  h = best_h(A, L)
                  nl = comb(L - 1, h - 1) if h >= 1 else 1
                  nr = comb(L - 1, A - h)
                  if max(nl, nr) > CAP:
                      skipped += 1; skipped_list.append((sign, q, A, L, max(nl, nr))); continue
                  r = search(q, A, L, d, sign)
                  done += 1
                  seen = set()
                  for n1 in r:
                      # primitive cycles only, reported once by the least element
                      el = [n1]; m = n1
                      for _ in range(A - 1):
                          x = q * m + sign; m = x >> ((x & -x).bit_length() - 1); el.append(m)
                      if len(set(el)) < A: continue          # a repetition of a shorter cycle
                      key = min(el)
                      if key in seen: continue
                      seen.add(key); cycles.append((sign, q, A, L, key))
        print("A = %d done; windows searched so far %d, skipped %d, cycles %d" % (A, done, skipped, len(cycles)), flush=True)
    print("cycles (sign, q, A, L, n1):", cycles)
    print("skipped windows (sign, q, A, L, list size):", skipped_list[:40], "..." if len(skipped_list) > 40 else "")
