"""Writes PVGFiveKLimitsTwoTwo.lean: two limits of 2^n and two of 3^m, bit-mask check by classes."""
import os, sys
sys.path.insert(0, ".")
import gen

NL = chr(10)
CASES = [(-142, 613273), (276, 613273), (-142, 4292911), (276, 4292911),
         (-142, 217613), (-98, 337573), (60, 248005), (-214, 722591), (30, 657379), (-220, 1296991),
         (276, 1523291), (252, 1616797)]

HEAD = """import Mathlib
import LeanCheck.PVGFiveKLimitsBig

/-!
# PVG IV: exclusions for two limits of `2^n` and two of `3^m` by moduli of short period

Each theorem says: for `n1, n2 >= w+2` and `m1, m2 >= v+1` the modulus `M = 2^(w+2) * M' * 3^(v+1)` does not divide
`2^n1 + 2^n2 - 3^m1 - 3^m2 - t`.  Cases: `M' = 613273 = 31 * 73 * 271` and `M' = 4292911 = 7 * 613273` (both with
`v = 3`, `w = 2`), `t = -142` and `t = 276`, and for each of the values `-142, -98, 60, -214, 30, -220, 276, 252` the least
modulus found by the search (`217613, 337573, 248005, 722591, 657379, 1296991, 1523291, 1616797`).

The finite check uses bit masks (natural numbers with `M'` bits, built by shifts and `or`, which the kernel computes
with GMP, see `PVGFiveKLimitsBig`): the mask `A` of the sums `a1 + a2 mod M'` of two residues of `2^n` whose classes modulo
`3^(v+1)` add up to `t`, the mask `B` of the sums of two residues of `3^m` whose classes modulo `2^(w+2)` add up to `-t`,
and the test that `A` and `B` shifted by `t` have no common bit.
-/

namespace PVGFive
namespace KLimits

lemma foldl_or_testBit' {α : Type} (f : α → ℕ) (l : List α) (acc i : ℕ)
    (h : acc.testBit i = true ∨ ∃ b ∈ l, (f b).testBit i = true) :
    (l.foldl (fun a b => a ||| f b) acc).testBit i = true := by
  induction l generalizing acc with
  | nil =>
    rcases h with h | ⟨b, hb, _⟩
    · exact h
    · simp at hb
  | cons c l ih =>
    simp only [List.foldl_cons]
    apply ih
    rcases h with h | ⟨b, hb, hfb⟩
    · left; simp [Nat.testBit_or, h]
    · rcases List.mem_cons.mp hb with rfl | hb'
      · left; simp [Nat.testBit_or, hfb]
      · right; exact ⟨b, hb', hfb⟩

/-- The mask of the second components of the entries of `l` with first component `c`. -/
def classMask (l : List (ℕ × ℕ)) (c : ℕ) : ℕ := setOf ((l.filter (fun a => a.1 == c)).map Prod.snd)

lemma classMask_mem (l : List (ℕ × ℕ)) (c : ℕ) (a : ℕ × ℕ) (ha : a ∈ l) (hc : a.1 = c) :
    (classMask l c).testBit a.2 = true :=
  setOf_mem _ _ (List.mem_map.mpr ⟨a, List.mem_filter.mpr ⟨ha, by simp [hc]⟩, rfl⟩)

/-- The mask of the sums `a1.2 + a2.2 mod M` of two entries of `l` whose classes add up to `c` modulo `q`. -/
def sumClass (M q : ℕ) (l : List (ℕ × ℕ)) (c : ℕ) : ℕ :=
  l.foldl (fun acc a => acc ||| rotM M (classMask l ((c + q - a.1) % q)) a.2) 0

lemma sumClass_mem (M q : ℕ) (l : List (ℕ × ℕ)) (c : ℕ) (a1 a2 : ℕ × ℕ) (h1 : a1 ∈ l) (h2 : a2 ∈ l)
    (hq : a2.1 = (c + q - a1.1) % q) (hb1 : a1.2 < M) (hb2 : a2.2 < M) :
    (sumClass M q l c).testBit ((a2.2 + a1.2) % M) = true := by
  unfold sumClass
  apply foldl_or_testBit' (fun a => rotM M (classMask l ((c + q - a.1) % q)) a.2) l 0
  right
  refine ⟨a1, h1, ?_⟩
  exact testBit_rotM M (classMask l ((c + q - a1.1) % q)) a1.2 a2.2 hb1 hb2 (classMask_mem l _ a2 h2 hq)

/-- Reduce the two `x`-terms and the two `y`-terms of a congruence modulo `m` to their residues. -/
lemma res22 (x1 x2 y1 y2 m tn tp : ℕ) (E : (x1 + x2 + tn) % m = (y1 + y2 + tp) % m) :
    (x1 % m + x2 % m + tn) % m = (y1 % m + y2 % m + tp) % m := by
  have E' : Nat.ModEq m (x1 + x2 + tn) (y1 + y2 + tp) := E
  have h1 : Nat.ModEq m (x1 + x2 + tn) (x1 % m + x2 % m + tn) :=
    (((Nat.mod_modEq x1 m).symm.add (Nat.mod_modEq x2 m).symm).add_right tn)
  have h2 : Nat.ModEq m (y1 + y2 + tp) (y1 % m + y2 % m + tp) :=
    (((Nat.mod_modEq y1 m).symm.add (Nat.mod_modEq y2 m).symm).add_right tp)
  exact h1.symm.trans (E'.trans h2)

"""


HEAD2 = """import Mathlib
import LeanCheck.PVGFiveKLimitsTwoTwo

/-!
# PVG IV: further exclusions for two limits of `2^n` and two of `3^m` (continuation of `PVGFiveKLimitsTwoTwo`)

`M' = 10557673 = 7 * 19 * 163 * 487` (`v = 5`, `w = 1`, `M = 2^3 * 3^6 * M' = 61572348936`) excludes `t = -166, 52, 90`.
Same bit-mask method as in `PVGFiveKLimitsTwoTwo`; one theorem per module file would keep the kernel memory lower, so the
three values are in three modules `PVGFiveKLimitsTwoTwoC1`, `C2`, `C3`.
-/

namespace PVGFive
namespace KLimits

"""


def case(t, Mp):
    v, w, q3, q2 = gen.data(Mp)
    P2, P3 = gen.order(2, q3 * Mp), gen.order(3, q2 * Mp)
    M = q2 * Mp * q3
    tm, tm2, tm3 = t % Mp, t % q2, t % q3
    tneg, tpos = max(-t, 0), max(t, 0)
    cB = (q2 - tm2) % q2
    name = "k2l2_%s%d_%d" % ("tm" if t < 0 else "tp", abs(t), Mp)
    tstr = "(-%d)" % (-t) if t < 0 else str(t)
    LA = "cyc 2 %d %d %d" % (q3, Mp, P2)
    LB = "cyc 3 %d %d %d" % (q2, Mp, P3)
    o = []
    o.append("set_option maxRecDepth 100000 in")
    o.append("set_option maxHeartbeats 4000000 in")
    o.append("lemma %s_notin :" % name)
    o.append("    (sumClass %d %d (%s) %d) &&& (rotM %d (sumClass %d %d (%s) %d) %d) = 0 := by decide +kernel" % (Mp, q3, LA, tm3, Mp, Mp, q2, LB, cB, tm))
    o.append("")
    o.append("set_option maxHeartbeats 1000000 in")
    o.append("/-- Two limits of `2^n`, two of `3^m`, `t = %d`, `M = %d = %d * %d * %d`. -/" % (t, M, q2, Mp, q3))
    o.append("theorem %s (n1 n2 m1 m2 : ℕ) (h1 : %d ≤ n1) (h2 : %d ≤ n2) (g1 : %d ≤ m1) (g2 : %d ≤ m2) :" % (name, w + 2, w + 2, v + 1, v + 1))
    o.append("    ¬ ((%d : ℤ) ∣ (2 : ℤ) ^ n1 + (2 : ℤ) ^ n2 - 3 ^ m1 - 3 ^ m2 - %s) := by" % (M, tstr))
    o.append("  intro h")
    for a in ("n1", "n2"):
        o.append("  have m%s := mem_cyc 2 %d %d %d (by decide +kernel) (by norm_num) (by norm_num) %s" % (a, q3, Mp, P2, a))
    for i, a in enumerate(("n1", "n2")):
        o.append("  have z%d : 2 ^ %s %% %d = 0 := by" % (i + 1, a, q2))
        o.append("    have := pow_mod_zero 2 %d %s h%d" % (w + 2, a, i + 1))
        o.append("    norm_num at this ⊢; exact this")
    for b in ("m1", "m2"):
        o.append("  have m%s := mem_cyc 3 %d %d %d (by decide +kernel) (by norm_num) (by norm_num) %s" % (b, q2, Mp, P3, b))
    for j, b in enumerate(("m1", "m2")):
        o.append("  have w%d : 3 ^ %s %% %d = 0 := by" % (j + 1, b, q3))
        o.append("    have := pow_mod_zero 3 %d %s g%d" % (v + 1, b, j + 1))
        o.append("    norm_num at this ⊢; exact this")
    for i, a in enumerate(("n1", "n2")):
        o.append("  have c%d : (2 : ℤ) ^ %s = ((2 ^ %s : ℕ) : ℤ) := by push_cast; ring" % (i + 1, a, a))
    for j, b in enumerate(("m1", "m2")):
        o.append("  have d%d : (3 : ℤ) ^ %s = ((3 ^ %s : ℕ) : ℤ) := by push_cast; ring" % (j + 1, b, b))
    o.append("  rw [c1, c2, d1, d2] at h")
    o.append("  generalize 2 ^ n1 = x1 at *")
    o.append("  generalize 2 ^ n2 = x2 at *")
    o.append("  generalize 3 ^ m1 = y1 at *")
    o.append("  generalize 3 ^ m2 = y2 at *")
    o.append("  have E : (x1 + x2 + %d) %% %d = (y1 + y2 + %d) %% %d := by omega" % (tneg, M, tpos, M))
    for q, nm in ((q2, "E2"), (q3, "E3"), (Mp, "EM")):
        o.append("  have %s : (x1 + x2 + %d) %% %d = (y1 + y2 + %d) %% %d := Nat.ModEq.of_dvd (by norm_num) E" % (nm, tneg, q, tpos, q))
    for q, nm in ((q2, "R2"), (q3, "R3"), (Mp, "RM")):
        o.append("  have %s := res22 x1 x2 y1 y2 %d %d %d %s" % (nm, q, tneg, tpos, "E" + nm[1:] if nm != "RM" else "EM"))
    o.append("  rw [z1, z2] at R2")
    o.append("  rw [w1, w2] at R3")
    o.append("  have hA : (x1 %% %d + x2 %% %d) %% %d = %d := by clear * - R3; omega" % (q3, q3, q3, tm3))
    o.append("  have hB : (y1 %% %d + y2 %% %d + %d) %% %d = 0 := by clear * - R2; omega" % (q2, q2, tm2, q2))
    o.append("  have hC : (x1 %% %d + x2 %% %d) %% %d = ((y1 %% %d + y2 %% %d) %% %d + %d) %% %d := by" % (Mp, Mp, Mp, Mp, Mp, Mp, tm, Mp))
    o.append("    generalize x1 %% %d = a1 at RM ⊢" % Mp)
    o.append("    generalize x2 %% %d = a2 at RM ⊢" % Mp)
    o.append("    generalize y1 %% %d = b1 at RM ⊢" % Mp)
    o.append("    generalize y2 %% %d = b2 at RM ⊢" % Mp)
    o.append("    clear * - RM")
    o.append("    omega")
    # class facts
    o.append("  have qA : x2 %% %d = (%d + %d - x1 %% %d) %% %d := by clear * - hA; omega" % (q3, tm3, q3, q3, q3))
    o.append("  have qB : y2 %% %d = (%d + %d - y1 %% %d) %% %d := by clear * - hB; omega" % (q2, cB, q2, q2, q2))
    o.append("  have bA := sumClass_mem %d %d (cyc 2 %d %d %d) %d (x1 %% %d, x1 %% %d) (x2 %% %d, x2 %% %d) mn1 mn2 qA (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))" % (Mp, q3, q3, Mp, P2, tm3, q3, Mp, q3, Mp))
    o.append("  have bB := sumClass_mem %d %d (cyc 3 %d %d %d) %d (y1 %% %d, y1 %% %d) (y2 %% %d, y2 %% %d) mm1 mm2 qB (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))" % (Mp, q2, q2, Mp, P3, cB, q2, Mp, q2, Mp))
    o.append("  have bC := testBit_rotM %d (sumClass %d %d (cyc 3 %d %d %d) %d) %d ((y2 %% %d + y1 %% %d) %% %d) (by norm_num) (Nat.mod_lt _ (by norm_num)) bB" % (Mp, Mp, q2, q2, Mp, P3, cB, tm, Mp, Mp, Mp))
    o.append("  have idx : ((y2 %% %d + y1 %% %d) %% %d + %d) %% %d = (x2 %% %d + x1 %% %d) %% %d := by" % (Mp, Mp, Mp, tm, Mp, Mp, Mp, Mp))
    o.append("    clear * - hC")
    o.append("    omega")
    o.append("  rw [idx] at bC")
    o.append("  have bA' : (sumClass %d %d (cyc 2 %d %d %d) %d).testBit ((x2 %% %d + x1 %% %d) %% %d) = true := bA" % (Mp, q3, q3, Mp, P2, tm3, Mp, Mp, Mp))
    o.append("  have both : ((sumClass %d %d (cyc 2 %d %d %d) %d) &&& (rotM %d (sumClass %d %d (cyc 3 %d %d %d) %d) %d)).testBit ((x2 %% %d + x1 %% %d) %% %d) = true := by" % (Mp, q3, q3, Mp, P2, tm3, Mp, Mp, q2, q2, Mp, P3, cB, tm, Mp, Mp, Mp))
    o.append("    rw [Nat.testBit_and, bA', bC]")
    o.append("    rfl")
    o.append("  rw [%s_notin] at both" % name)
    o.append("  simp at both")
    o.append("")
    return NL.join(o) + NL


if __name__ == "__main__":
    sel = [tuple(int(x) for x in a.split(",")) for a in sys.argv[2:]]
    out = HEAD2 if os.environ.get("TT_EXTRA") else HEAD
    for t, Mp in (sel or CASES):
        out += case(t, Mp)
    out += "end KLimits" + NL + "end PVGFive" + NL
    open(sys.argv[1], "w", encoding="utf8", newline=NL).write(out)
    print("written", sys.argv[1])
