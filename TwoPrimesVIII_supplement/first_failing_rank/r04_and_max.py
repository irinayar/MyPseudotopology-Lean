import math, numpy as np
# R04: greedy minimum cover of 3..37 by r=1 witnesses
def isq(n):
    r = math.isqrt(n); return r*r == n
wit = {}   # h -> max floor sqrt T
for h in range(3, 38):
    for e in (1, -1):
        n = h + e
        for b in range(1, math.isqrt(n)+1):
            if n % b: continue
            c = n // b
            if b + c > h: continue
            t = h*(h-b-c+1) + min(0, e)
            if t < 1 or isq(t+1): continue
            wit[(h, b, c, e)] = math.isqrt(t)
def K(H): 
    return math.isqrt(2*H-2)+1 if 2*H-1 > 0 else 0   # ceil(sqrt(2H-1))
def Kc(H):
    x = 2*H-1; r = math.isqrt(x); return r if r*r == x else r+1
ints = []
for (h,b,c,e), s in wit.items():
    H = h
    while H+1 <= 37 and (H+1) - Kc(H+1) <= s: H += 1
    if h - Kc(h) <= s:        # covers H=h itself
        ints.append((h, H, (h,b,c,e)))
# greedy
cur = 3; used = []
while cur <= 37:
    cand = [(H, w) for (h, H, w) in ints if h <= cur]
    H, w = max(cand)
    if H < cur: print("gap at", cur); break
    used.append((w, H)); cur = H+1
print("greedy size", len(used), [u[1] for u in used])
print("witness list", [u[0] for u in used])
# max Z vs (ln n / B)^(2/3)
SC = r"C:/Users/Irina/AppData/Local/Temp/claude/s/895354821269/scratchpad/"
J = np.load(SC + "J6e7.npy", mmap_mode="r")
B = 2*math.sqrt(2)/3
for k in range(14, 25):
    lo, hi = 2**k, 2**(k+1)
    D = np.arange(lo+1, hi+1, dtype=np.int64)
    Z = (np.asarray(J[lo+1:hi+1], dtype=np.int64) - np.sqrt(D)) / D.astype(float)**(1/6)
    n = hi - lo
    a = 2.0 * hi**(-1/6)
    pred = (math.log(n)/B)**(2/3) - a
    print(k, "max %.3f  pred (ln n/B)^(2/3)-a = %.3f" % (Z.max(), pred))
