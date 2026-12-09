import sys
from math import gcd

NL = chr(10)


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


def data(Mp):
    o2, o3 = order(2, Mp), order(3, Mp)
    L = o2 * o3 // gcd(o2, o3)
    L = L * 2 // gcd(L, 2)
    v, w = vp(L, 3), vp(L, 2)
    return v, w, 3 ** (v + 1), 2 ** (w + 2)


def case(shape, t, Mp):
    k, l = shape
    v, w, q3, q2 = data(Mp)
    P2, P3 = order(2, q3 * Mp), order(3, q2 * Mp)
    M = q2 * Mp * q3
    tm, tm2, tm3 = t % Mp, t % q2, t % q3
    tneg, tpos = max(-t, 0), max(t, 0)
    name = "k%dl%d_%s%d_%d" % (k, l, "tm" if t < 0 else "tp", abs(t), Mp)
    tstr = "(-%d)" % (-t) if t < 0 else str(t)
    ns = ["n%d" % (i + 1) for i in range(k)]
    ms = ["m%d" % (j + 1) for j in range(l)]
    xs = ["x%d" % (i + 1) for i in range(k)]
    ys = ["y%d" % (j + 1) for j in range(l)]
    o = []
    o.append("set_option maxRecDepth 100000 in")
    o.append("/-- %d limits of `2^n`, %d of `3^m`, `t = %d`, `M = %d = %d * %d * %d`. -/" % (k, l, t, M, q2, Mp, q3))
    LA = "cyc 2 %d %d %d" % (q3, Mp, P2)
    LB = "cyc 3 %d %d %d" % (q2, Mp, P3)
    if shape == (3, 1):
        o.append("theorem %s_chk :" % name)
        o.append("    ∀ b ∈ %s, (b.1 + %d) %% %d = 0 →" % (LB, tm2, q2))
        o.append("    ∀ a1 ∈ %s, ∀ a2 ∈ %s, ∀ a3 ∈ %s," % (LA, LA, LA))
        o.append("    (a1.1 + a2.1 + a3.1) %% %d = %d →" % (q3, tm3))
        o.append("    (a1.2 + a2.2 + a3.2) %% %d ≠ (b.2 + %d) %% %d := by decide +kernel" % (Mp, tm, Mp))
        o.append("")
    else:
        o.append("theorem %s_chk :" % name)
        o.append("    ∀ a ∈ %s, a.1 = %d →" % (LA, tm3))
        o.append("    ∀ b1 ∈ %s, ∀ b2 ∈ %s, (b1.1 + b2.1 + %d) %% %d = 0 →" % (LB, LB, tm2, q2))
        o.append("    a.2 ≠ (b1.2 + b2.2 + %d) %% %d := by decide +kernel" % (tm, Mp))
        o.append("")
    hyp = " ".join("(%s : ℕ)" % a for a in ns + ms)
    hyp += " " + " ".join("(h%d : %d ≤ %s)" % (i + 1, w + 2, a) for i, a in enumerate(ns))
    hyp += " " + " ".join("(g%d : %d ≤ %s)" % (j + 1, v + 1, b) for j, b in enumerate(ms))
    sx = " + ".join("(2 : ℤ) ^ %s" % a for a in ns)
    sy = " - ".join("3 ^ %s" % b for b in ms)
    o.append("set_option maxHeartbeats 1000000 in")
    o.append("theorem %s %s :" % (name, hyp))
    o.append("    ¬ ((%d : ℤ) ∣ %s - %s - %s) := by" % (M, sx, sy, tstr))
    o.append("  intro h")
    for i, a in enumerate(ns):
        o.append("  have m%s := mem_cyc 2 %d %d %d (by decide +kernel) (by norm_num) (by norm_num) %s" % (a, q3, Mp, P2, a))
        o.append("  have z%d : 2 ^ %s %% %d = 0 := by" % (i + 1, a, q2))
        o.append("    have := pow_mod_zero 2 %d %s h%d" % (w + 2, a, i + 1))
        o.append("    norm_num at this ⊢; exact this")
    for j, b in enumerate(ms):
        o.append("  have m%s := mem_cyc 3 %d %d %d (by decide +kernel) (by norm_num) (by norm_num) %s" % (b, q2, Mp, P3, b))
        o.append("  have w%d : 3 ^ %s %% %d = 0 := by" % (j + 1, b, q3))
        o.append("    have := pow_mod_zero 3 %d %s g%d" % (v + 1, b, j + 1))
        o.append("    norm_num at this ⊢; exact this")
    for i, a in enumerate(ns):
        o.append("  have c%d : (2 : ℤ) ^ %s = ((2 ^ %s : ℕ) : ℤ) := by push_cast; ring" % (i + 1, a, a))
    for j, b in enumerate(ms):
        o.append("  have d%d : (3 : ℤ) ^ %s = ((3 ^ %s : ℕ) : ℤ) := by push_cast; ring" % (j + 1, b, b))
    o.append("  rw [" + ", ".join(["c%d" % (i + 1) for i in range(k)] + ["d%d" % (j + 1) for j in range(l)]) + "] at h")
    for a, x in zip(ns, xs):
        o.append("  generalize 2 ^ %s = %s at *" % (a, x))
    for b, y in zip(ms, ys):
        o.append("  generalize 3 ^ %s = %s at *" % (b, y))
    sumx = " + ".join(xs)
    sumy = " + ".join(ys)
    o.append("  have E : (%s + %d) %% %d = (%s + %d) %% %d := by omega" % (sumx, tneg, M, sumy, tpos, M))
    for q, nm in ((q2, "E2"), (q3, "E3"), (Mp, "EM")):
        o.append("  have %s : (%s + %d) %% %d = (%s + %d) %% %d := Nat.ModEq.of_dvd (by norm_num) E" % (nm, sumx, tneg, q, sumy, tpos, q))
    resl = "res31 x1 x2 x3 y1" if shape == (3, 1) else "res12 x1 y1 y2"
    for q, nm in ((q2, "R2"), (q3, "R3"), (Mp, "RM")):
        o.append("  have %s := %s %d %d %d %s" % (nm, resl, q, tneg, tpos, "E" + nm[1:] if nm != "RM" else "EM"))
    chk = name + "_chk"
    if shape == (3, 1):
        o.append("  rw [z1, z2, z3] at R2")
        o.append("  rw [w1] at R3")
        o.append("  have hA : (y1 %% %d + %d) %% %d = 0 := by clear * - R2; omega" % (q2, tm2, q2))
        o.append("  have hB : (x1 %% %d + x2 %% %d + x3 %% %d) %% %d = %d := by clear * - R3; omega" % (q3, q3, q3, q3, tm3))
        o.append("  have hC : (x1 %% %d + x2 %% %d + x3 %% %d) %% %d = (y1 %% %d + %d) %% %d := by" % (Mp, Mp, Mp, Mp, Mp, tm, Mp))
        o.append("    generalize x1 %% %d = a1 at RM ⊢" % Mp)
        o.append("    generalize x2 %% %d = a2 at RM ⊢" % Mp)
        o.append("    generalize x3 %% %d = a3 at RM ⊢" % Mp)
        o.append("    generalize y1 %% %d = b1 at RM ⊢" % Mp)
        o.append("    clear * - RM")
        o.append("    omega")
        o.append("  exact %s _ mm1 hA _ mn1 _ mn2 _ mn3 hB hC" % chk)
    else:
        o.append("  rw [z1] at R2")
        o.append("  rw [w1, w2] at R3")
        o.append("  have hA : x1 %% %d = %d := by clear * - R3; omega" % (q3, tm3))
        o.append("  have hB : (y1 %% %d + y2 %% %d + %d) %% %d = 0 := by clear * - R2; omega" % (q2, q2, tm2, q2))
        o.append("  have hC : x1 %% %d = (y1 %% %d + y2 %% %d + %d) %% %d := by" % (Mp, Mp, Mp, tm, Mp))
        o.append("    have ha : x1 %% %d < %d := Nat.mod_lt _ (by norm_num)" % (Mp, Mp))
        o.append("    generalize x1 %% %d = a1 at RM ha ⊢" % Mp)
        o.append("    generalize y1 %% %d = b1 at RM ⊢" % Mp)
        o.append("    generalize y2 %% %d = b2 at RM ⊢" % Mp)
        o.append("    clear * - RM ha")
        o.append("    omega")
        o.append("  exact %s _ mn1 hA _ mm1 _ mm2 hB hC" % chk)
    o.append("")
    return NL.join(o) + NL


if __name__ == "__main__":
    out = open("lean_header_PVGFiveKLimits.lean", encoding="utf8").read()
    for s in sys.argv[2:]:
        k, l, t, Mp = map(int, s.split(","))
        out += case((k, l), t, Mp)
    out += "end KLimits" + NL + "end PVGFive" + NL
    open(sys.argv[1], "w", encoding="utf8", newline=NL).write(out)
