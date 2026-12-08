"""Independent check by exponents: t = 2^n1 + 2^n2 - 3^m1 - 3^m2 (mod M) with
n's, m's in a full period window beyond the preperiod.  Prints excluded t list.
Usage: python -I two_limits_bruteM.py M t1 t2 ..."""
import sys
M = int(sys.argv[1]); ts = [int(x) for x in sys.argv[2:]]
def win(g):
    # preperiod bound: exponent of the largest prime power, <= log2 M + 1; period divides lambda(M) <= M
    L = 1
    while pow(g, 64 + L, M) != pow(g, 64, M):
        L += 1
    return [pow(g, 64 + k, M) for k in range(L)]
A = win(2); B = win(3)
vals = {(a1 + a2 - b1 - b2) % M for a1 in A for a2 in A for b1 in B for b2 in B}
for t in ts:
    print(M, t, "solvable" if t % M in vals else "EXCLUDED")
