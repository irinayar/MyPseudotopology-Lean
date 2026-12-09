"""Writes PVGFiveKLimitsBig.lean: (k,l) = (1,2), t = -74, M' = 997291, with the finite check done on bit masks
(natural numbers; the kernel computes with shifts and `or` on GMP numbers)."""
import sys
sys.path.insert(0, ".")
import gen

NL = chr(10)
Mp, t = 997291, -74
v, w, q3, q2 = gen.data(Mp)
P2, P3 = gen.order(2, q3 * Mp), gen.order(3, q2 * Mp)
tm, tm2, tm3 = t % Mp, t % q2, t % q3
name = "k1l2_tm74_997291"
LA = [(pow(2, i, q3), pow(2, i, Mp)) for i in range(P2) if pow(2, i, q3) == tm3]
assert len(LA) == 1
a0 = LA[0][1]
cc = (a0 - tm) % Mp

o = []
o.append("import Mathlib")
o.append("import LeanCheck.PVGFiveKLimits")
o.append("")
o.append("/-!")
o.append("# PVG IV: `t = -74` is excluded by `M' = 997291 = 19 * 52489` (one limit of `2^n`, two of `3^m`)")
o.append("")
o.append("Here `v = 8`, `w = 1`, `q2 = 8`, `q3 = 3^9 = 19683` and `M = 8 * 19683 * 997291 = 157037430024`.  For `n >= 3` and")
o.append("`m1, m2 >= 9` the modulus `M` does not divide `2^n - 3^m1 - 3^m2 + 74`.  The list check of `PVGFiveKLimits`")
o.append("over all pairs of the `3^m`-list is too large for the kernel (it used 17 GB), so here the set of the sums")
o.append("`b1 + b2 mod M'` of two entries of the `3^m`-list (even exponents: both residues modulo 8 must be `1`) is built as a")
o.append("bit mask, a natural number with `M'` bits, by shifts and `or`; the kernel computes these with GMP.  The `2^n`")
o.append("residue is `%d`, so the sum `b1 + b2` would have to be `%d` modulo `M'`, and that bit of the mask is `0`." % (a0, cc))
o.append("-/")
o.append("")
o.append("namespace PVGFive")
o.append("namespace KLimits")
o.append("")
o.append("/-- Rotation of the `M` low bits of `x` by `s` places. -/")
o.append("def rotM (M x s : ℕ) : ℕ := ((x <<< s) ||| (x >>> (M - s))) &&& (2 ^ M - 1)")
o.append("")
o.append("lemma testBit_rotM (M x s k : ℕ) (hs : s < M) (hk : k < M) (hx : x.testBit k = true) :")
o.append("    (rotM M x s).testBit ((k + s) % M) = true := by")
o.append("  unfold rotM")
o.append("  by_cases h : k + s < M")
o.append("  · rw [Nat.mod_eq_of_lt h]")
o.append("    simp [Nat.testBit_or, Nat.testBit_shiftLeft, h, hx]")
o.append("  · have h' : (k + s) % M = k + s - M := by")
o.append("      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]")
o.append("    have e : M - s + (k + s - M) = k := by omega")
o.append("    have h2 : k + s - M < M := by omega")
o.append("    rw [h']")
o.append("    simp [Nat.testBit_or, Nat.testBit_shiftRight, h2, e, hx]")
o.append("")
o.append("lemma foldl_or_testBit (f : ℕ → ℕ) (l : List ℕ) (acc i : ℕ)")
o.append("    (h : acc.testBit i = true ∨ ∃ b ∈ l, (f b).testBit i = true) :")
o.append("    (l.foldl (fun a b => a ||| f b) acc).testBit i = true := by")
o.append("  induction l generalizing acc with")
o.append("  | nil =>")
o.append("    rcases h with h | ⟨b, hb, _⟩")
o.append("    · exact h")
o.append("    · simp at hb")
o.append("  | cons c l ih =>")
o.append("    simp only [List.foldl_cons]")
o.append("    apply ih")
o.append("    rcases h with h | ⟨b, hb, hfb⟩")
o.append("    · left; simp [Nat.testBit_or, h]")
o.append("    · rcases List.mem_cons.mp hb with rfl | hb'")
o.append("      · left; simp [Nat.testBit_or, hfb]")
o.append("      · right; exact ⟨b, hb', hfb⟩")
o.append("")
o.append("/-- The bit mask of a list of residues. -/")
o.append("def setOf (l : List ℕ) : ℕ := l.foldl (fun a b => a ||| (1 <<< b)) 0")
o.append("")
o.append("lemma setOf_mem (l : List ℕ) (b : ℕ) (hb : b ∈ l) : (setOf l).testBit b = true :=")
o.append("  foldl_or_testBit (fun b => 1 <<< b) l 0 b (Or.inr ⟨b, hb, by simp [Nat.testBit_shiftLeft]⟩)")
o.append("")
o.append("/-- The bit mask of the sums `b1 + b2 mod M` of two entries of `l`. -/")
o.append("def sumSet (M : ℕ) (l : List ℕ) : ℕ := l.foldl (fun a b => a ||| rotM M (setOf l) b) 0")
o.append("")
o.append("lemma sumSet_mem (M : ℕ) (l : List ℕ) (b1 b2 : ℕ) (h1 : b1 ∈ l) (h2 : b2 ∈ l) (hb1 : b1 < M) (hb2 : b2 < M) :")
o.append("    (sumSet M l).testBit ((b2 + b1) % M) = true :=")
o.append("  foldl_or_testBit (fun b => rotM M (setOf l) b) l 0 _")
o.append("    (Or.inr ⟨b1, h1, testBit_rotM M (setOf l) b1 b2 hb1 hb2 (setOf_mem l b2 h2)⟩)")
o.append("")
o.append("/-- The `3^m` residues (modulo 8, modulo `M'`) with the class `1` modulo 8 (even exponents). -/")
o.append("def LBd : List (ℕ × ℕ) := (cyc 3 %d %d %d).filter (fun b => b.1 == 1)" % (q2, Mp, P3))
o.append("")
o.append("def LBv : List ℕ := LBd.map Prod.snd")
o.append("")
o.append("/-- The `2^n` residues (modulo `3^9`, modulo `M'`) with the class `%d` modulo `3^9`. -/" % tm3)
o.append("def LAf : List (ℕ × ℕ) := (cyc 2 %d %d %d).filter (fun a => a.1 == %d)" % (q3, Mp, P2, tm3))
o.append("")
o.append("set_option maxRecDepth 100000 in")
o.append("lemma LAf_eq : LAf = [(%d, %d)] := by decide +kernel" % (tm3, a0))
o.append("")
o.append("set_option maxRecDepth 100000 in")
o.append("lemma cls3 : ∀ b ∈ cyc 3 %d %d %d, b.1 = 1 ∨ b.1 = 3 := by decide +kernel" % (q2, Mp, P3))
o.append("")
o.append("set_option maxRecDepth 100000 in")
o.append("lemma notin : (sumSet %d LBv).testBit %d = false := by decide +kernel" % (Mp, cc))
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
main += "  have mA : (x1 %% %d, x1 %% %d) ∈ LAf := List.mem_filter.mpr ⟨mn1, by simp [hA]⟩" % (q3, Mp) + NL
main += "  rw [LAf_eq] at mA" + NL
main += "  have ha0 : x1 %% %d = %d := by" % (Mp, a0) + NL
main += "    simp at mA" + NL
main += "    exact mA.2" + NL
main += "  have hs : (y1 %% %d + y2 %% %d) %% %d = %d := by" % (Mp, Mp, Mp, cc) + NL
main += "    clear * - hC ha0" + NL
main += "    generalize y1 %% %d = b1 at hC ⊢" % Mp + NL
main += "    generalize y2 %% %d = b2 at hC ⊢" % Mp + NL
main += "    generalize x1 %% %d = a at hC ha0 ⊢" % Mp + NL
main += "    omega" + NL
main += "  have mb1 : y1 %% %d ∈ LBv := List.mem_map.mpr ⟨(y1 %% %d, y1 %% %d), List.mem_filter.mpr ⟨mm1, by simp [e1.1]⟩, rfl⟩" % (Mp, q2, Mp) + NL
main += "  have mb2 : y2 %% %d ∈ LBv := List.mem_map.mpr ⟨(y2 %% %d, y2 %% %d), List.mem_filter.mpr ⟨mm2, by simp [e1.2]⟩, rfl⟩" % (Mp, q2, Mp) + NL
main += "  have s := sumSet_mem %d LBv (y1 %% %d) (y2 %% %d) mb1 mb2 (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))" % (Mp, Mp, Mp) + NL
main += "  rw [Nat.add_comm, hs, notin] at s" + NL
main += "  exact absurd s (by simp)" + NL + NL
o.append(main)
o.append("end KLimits")
o.append("end PVGFive")
open(sys.argv[1], "w", encoding="utf8", newline=NL).write(NL.join(o) + NL)
print("written", sys.argv[1], "a0", a0, "c", cc)
