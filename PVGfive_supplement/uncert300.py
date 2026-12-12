import sys
done = set()
for k in range(3):
    for line in open("cert300000_out_%d.txt" % k):
        if line.startswith("CERT"): done.add(int(line.split()[1]))
miss = [t for t in range(-300000, 300001) if t not in done]
print("certified", len(done), "uncertified", len(miss))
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
out = []
for t in miss:
    reps = []
    for c1 in range(0, 45):
        for c2 in range(c1, 45):
            Y = 3 ** c1 + 3 ** c2
            for (a1, a2) in sums2.get(t + Y, ()):
                reps.append((v2((1 << a1) + (1 << a2)) - 1, v3(Y), (a1, a2, c1, c2)))
    # exclusion needs, for every representation, w' >= wc or v' >= vc
    out.append((t, reps))
for t, reps in out:
    print(t, "; ".join("%s: w>=%d or v>=%d" % (r[2], r[0], r[1]) for r in reps) if reps else "NO exact representation (<=70)")
