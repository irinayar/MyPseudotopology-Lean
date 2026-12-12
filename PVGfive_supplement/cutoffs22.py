"""Cutoffs for (2,2): t = 2^a1 + 2^a2 - 3^c1 - 3^c2 passes every modulus with  v_2(2^a1+2^a2) >= w+2  and  v_3(3^c1+3^c2) >= v+1  (lift of the exponents).
So a modulus can exclude t only if for EVERY exact representation: w >= v_2(X) - 1  or  v >= v_3(Y).  X = 2^a1+2^a2, Y = 3^c1+3^c2."""
miss = [-96932, -92150, -85836, -84060, -80508, -72356, -71530, -66202, -42918, -41142, -32990, -28612, -26836, -14306, 25948, 34362, 65314, 77844]
def v2(n):
    k = 0
    while n % 2 == 0: n //= 2; k += 1
    return k
def v3(n):
    k = 0
    while n % 3 == 0: n //= 3; k += 1
    return k
sums2 = {}
for a1 in range(0, 71):
    for a2 in range(a1, 71):
        sums2.setdefault((1 << a1) + (1 << a2), []).append((a1, a2))
print("t | representations (a1,a2,c1,c2) | for each: (w >= , v >=) | all must hold")
for t in miss:
    reps = []
    for c1 in range(0, 45):
        for c2 in range(c1, 45):
            Y = 3 ** c1 + 3 ** c2
            for (a1, a2) in sums2.get(t + Y, ()):
                X = (1 << a1) + (1 << a2)
                reps.append(((a1, a2, c1, c2), v2(X) - 1, v3(Y)))
    print(t, [(r[0], "w>=%d or v>=%d" % (r[1], r[2])) for r in reps])
