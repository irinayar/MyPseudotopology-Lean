"""Writes PVGFiveKLimitsBig.lean: the case (k,l) = (1,2), t = -74, M' = 997291.

The finite check runs over explicit literal lists (the 3^m residues with even exponent, grouped by the class modulo 19),
which are proved equal to the lists computed from the periodicity data, so that the kernel does not recompute them."""
import sys
sys.path.insert(0, ".")
import gen

NL = chr(10)
Mp, t = 997291, -74
v, w, q3, q2 = gen.data(Mp)
P2, P3 = gen.order(2, q3 * Mp), gen.order(3, q2 * Mp)
tm, tm2, tm3 = t % Mp, t % q2, t % q3
name = "k1l2_tm74_997291"

# literal data, computed here and checked in Lean
LB = []
x = 1
for s in range(P3):
    if x % q2 == 1:
        LB.append((x % q2, x % Mp))
    x = x * 3 % (q2 * Mp)
tab = [[b for b in LB if b[1] % 19 == c] for c in range(19)]
x = 1
LA = []
for i in range(P2):
    if x % q3 == tm3:
        LA.append((x % q3, x % Mp))
    x = x * 2 % (q3 * Mp)


def lit(lst):
    return "[" + ", ".join("(%d, %d)" % b for b in lst) + "]"


o = []
o.append("import Mathlib")
o.append("import LeanCheck.PVGFiveKLimits")
o.append("")
o.append("/-!")
o.append("# PVG IV: `t = -74` is excluded by `M' = 997291 = 19 * 52489` (one limit of `2^n`, two of `3^m`)")
o.append("")
o.append("Here `v = 8`, `w = 1`, `q2 = 8`, `q3 = 3^9 = 19683` and `M = 8 * 19683 * 997291 = 157037430024`.  For `n >= 3` and")
o.append("`m1, m2 >= 9` the modulus `M` does not divide `2^n - 3^m1 - 3^m2 + 74`.  The list check of")
o.append("`PVGFiveKLimits` over all pairs of the `3^m`-list is too large for one kernel run (it used 17 GB), so the")
o.append("pairs are cut down first: both `3^m` residues modulo 8 must be `1` (even exponents: `2187` of the `4374` entries),")
o.append("and since `19` divides `M'` the second residue must lie in the class modulo `19` that the first one and the `2^n`")
o.append("residue determine, which leaves about `2187 * 115` pairs.  The lists used in the check are written out as literals")
o.append("and proved equal to the lists computed from the periodicity data.")
o.append("-/")
o.append("")
o.append("namespace PVGFive")
o.append("namespace KLimits")
o.append("")
o.append("/-- The `3^m` residues (modulo 8, modulo `M'`) with the class `1` modulo 8, as computed from the period. -/")
o.append("def LBd : List (ℕ × ℕ) := (cyc 3 %d %d %d).filter (fun b => b.1 == 1)" % (q2, Mp, P3))
o.append("")
o.append("/-- The same list written out. -/")
o.append("set_option maxRecDepth 100000 in")
o.append("def LBlit : List (ℕ × ℕ) := " + lit(LB))
o.append("")
o.append("set_option maxRecDepth 100000 in")
o.append("lemma LBd_eq : LBd = LBlit := by decide +kernel")
o.append("")
o.append("/-- The entries of `LBlit` by the class of the second component modulo 19. -/")
o.append("set_option maxRecDepth 100000 in")
o.append("def LBtab : List (List (ℕ × ℕ)) := " + "[" + ", ".join(lit(c) for c in tab) + "]")
o.append("")
o.append("set_option maxRecDepth 100000 in")
o.append("lemma LBtab_get (c : ℕ) (hc : c < 19) : LBtab.getD c [] = LBlit.filter (fun b => b.2 % 19 == c) := by")
o.append("  interval_cases c <;> decide +kernel")
o.append("")
o.append("/-- The `2^n` residues (modulo `3^9`, modulo `M'`) with the class `%d` modulo `3^9`, as computed from the period. -/" % tm3)
o.append("def LAf : List (ℕ × ℕ) := (cyc 2 %d %d %d).filter (fun a => a.1 == %d)" % (q3, Mp, P2, tm3))
o.append("")
o.append("set_option maxRecDepth 100000 in")
o.append("lemma LAf_eq : LAf = %s := by decide +kernel" % lit(LA))
o.append("")
o.append("set_option maxRecDepth 100000 in")
o.append("lemma cls3 : ∀ b ∈ cyc 3 %d %d %d, b.1 = 1 ∨ b.1 = 3 := by decide +kernel" % (q2, Mp, P3))
o.append("")
o.append("set_option maxRecDepth 100000 in")
o.append("theorem %s_chk :" % name)
o.append("    ∀ a ∈ %s, ∀ b1 ∈ LBlit, ∀ b2 ∈ LBtab.getD ((a.2 %% 19 + 19 - (b1.2 + %d) %% 19) %% 19) []," % (lit(LA), tm))
o.append("    a.2 ≠ (b1.2 + b2.2 + %d) %% %d := by decide +kernel" % (tm, Mp))
o.append("")

main = gen.case((1, 2), t, Mp)
k = main.index("set_option maxHeartbeats 1000000 in")
main = main[k:]
last = main.rindex("  exact " + name + "_chk")
main = main[:last]
main += "  have e1 : y1 %% %d = 1 ∧ y2 %% %d = 1 := by" % (q2, q2) + NL
main += "    have h1 := cls3 _ mm1" + NL
main += "    have h2 := cls3 _ mm2" + NL
main += "    simp only at h1 h2" + NL
main += "    clear * - h1 h2 hB" + NL
main += "    omega" + NL
main += "  have hd : (y2 %% %d) %% 19 = ((x1 %% %d) %% 19 + 19 - (y1 %% %d + %d) %% 19) %% 19 := by" % (Mp, Mp, Mp, tm) + NL
main += "    clear * - hC" + NL
main += "    generalize x1 %% %d = a at hC ⊢" % Mp + NL
main += "    generalize y1 %% %d = b1 at hC ⊢" % Mp + NL
main += "    generalize y2 %% %d = b2 at hC ⊢" % Mp + NL
main += "    omega" + NL
main += "  have mb1 : (y1 %% %d, y1 %% %d) ∈ LBlit := by" % (q2, Mp) + NL
main += "    rw [← LBd_eq]" + NL
main += "    exact List.mem_filter.mpr ⟨mm1, by simp [e1.1]⟩" + NL
main += "  have mb2 : (y2 %% %d, y2 %% %d) ∈ LBlit := by" % (q2, Mp) + NL
main += "    rw [← LBd_eq]" + NL
main += "    exact List.mem_filter.mpr ⟨mm2, by simp [e1.2]⟩" + NL
main += "  have mb3 : (y2 %% %d, y2 %% %d) ∈ LBtab.getD (((x1 %% %d) %% 19 + 19 - (y1 %% %d + %d) %% 19) %% 19) [] := by" % (q2, Mp, Mp, Mp, tm) + NL
main += "    rw [LBtab_get _ (by omega)]" + NL
main += "    exact List.mem_filter.mpr ⟨mb2, by simpa using hd⟩" + NL
main += "  have mA : (x1 %% %d, x1 %% %d) ∈ LAf := List.mem_filter.mpr ⟨mn1, by simp [hA]⟩" % (q3, Mp) + NL
main += "  rw [LAf_eq] at mA" + NL
main += "  exact %s_chk _ mA _ mb1 _ mb3 hC" % name + NL + NL
o.append(main)
o.append("end KLimits")
o.append("end PVGFive")
open(sys.argv[1], "w", encoding="utf8", newline=NL).write(NL.join(o) + NL)
print("written", sys.argv[1], "LBlit", len(LB), "LA", len(LA), "tab sizes", [len(c) for c in tab][:5])
