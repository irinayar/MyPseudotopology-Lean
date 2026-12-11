"""Gcds g(a,b), a,b <= N, with a or b a multiple of 1024 or of 2187 (the reach of -278: w >= 10 or v >= 7; also 68: w >= 11), as a pickle for gcdtest.py."""
import sys, math, pickle, time
N = int(sys.argv[1]); T0 = time.time()
P2 = [(1 << a) - 1 for a in range(N + 1)]
P3 = [3 ** b - 1 for b in range(N + 1)]
sel = lambda x: x % 512 == 0 or x % 729 == 0
g = {}
for a in range(1, N + 1):
    for b in range(1, N + 1):
        if not (sel(a) or sel(b)): continue
        x = math.gcd(P2[a], P3[b])
        if x > 1 and x not in g: g[x] = (a, b)
print("N", N, "selected gcds", len(g), "time", round(time.time() - T0))
pickle.dump(g, open("gcdsel512_%d.pkl" % N, "wb"))
