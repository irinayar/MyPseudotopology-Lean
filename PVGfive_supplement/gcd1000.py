import sys, time, math, pickle
N = int(sys.argv[1]); T0 = time.time()
P2 = [(1 << a) - 1 for a in range(N + 1)]
P3 = [3 ** b - 1 for b in range(N + 1)]
g = {}
for a in range(1, N + 1):
    for b in range(1, N + 1):
        x = math.gcd(P2[a], P3[b])
        if x > 1: g.setdefault(x, (a, b))
print("N", N, "distinct gcds", len(g), "time", round(time.time() - T0))
bits = sorted(x.bit_length() for x in g)
print("bits: max", bits[-1], "median", bits[len(bits)//2], "count >24 bits", sum(1 for b in bits if b > 24), ">40 bits", sum(1 for b in bits if b > 40))
pickle.dump(g, open("gcd%d.pkl" % N, "wb"))
