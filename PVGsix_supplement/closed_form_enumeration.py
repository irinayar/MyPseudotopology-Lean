"""
The closed form for the n=3 exception family in the (1,3) case of PVG V (PVGsix.tex).

Every known n=3 exception has t = 8 - S for S = 3^a + 3^b + 3^c (a <= b <= c, repeats
allowed). This enumerates all such S with v_3(S) >= 11 (the exact 3-adic valuation,
NOT the minimum exponent -- see the note below) and |8 - S| <= RANGE, and prints the
resulting values of t and the (a,b,c) triples.

At RANGE = 10_000_000 this gives exactly the eighteen values found by the actual
full combined census of that range (see census13_combined_10m.py and the survivor
classification in find_reps13_10m.py) -- no extra value, none missing. At larger
RANGE it predicts further candidates, checked directly (not by a further full
census) in verify_15_new_30m.py, verify_22_new_100m.py, verify_28_new_300m.py, and
verify_37_new_1b.py.

Note on v_3(S) vs minimum exponent: three EQUAL exponents can raise the 3-adic
valuation of S above the minimum individual exponent, e.g. -177139 = 2^3 - 3^11 =
2^3 - (3^10+3^10+3^10) has minimum exponent 10 but v_3(S) = 11. Filtering by
minimum exponent >= 11 instead of v_3(S) >= 11 misses this case (and would find
only 17 of the 18 known values at RANGE = 10_000_000, not 18).
"""


def v3(n):
    n = abs(n)
    c = 0
    while n % 3 == 0:
        n //= 3
        c += 1
    return c


def enumerate_candidates(range_limit, nmax):
    cands = {}
    for a in range(nmax):
        for b in range(a, nmax):
            for c in range(b, nmax):
                S = 3**a + 3**b + 3**c
                if v3(S) >= 11:
                    t = 8 - S
                    if abs(t) <= range_limit:
                        cands.setdefault(t, (a, b, c))
    return cands


if __name__ == "__main__":
    for RANGE, NMAX in [
        (10_000_000, 21),
        (30_000_000, 23),
        (100_000_000, 25),
        (300_000_000, 27),
        (1_000_000_000, 29),
    ]:
        cands = enumerate_candidates(RANGE, NMAX)
        print(f"RANGE={RANGE}: {len(cands)} candidates")
        for t in sorted(cands):
            print(" ", t, cands[t])
