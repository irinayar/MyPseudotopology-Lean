import Mathlib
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

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma k2l2_tm142_613273_notin :
    (sumClass 613273 81 (cyc 2 81 613273 270) 20) &&& (rotM 613273 (sumClass 613273 16 (cyc 3 16 613273 60) 14) 613131) = 0 := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- Two limits of `2^n`, two of `3^m`, `t = -142`, `M = 794801808 = 16 * 613273 * 81`. -/
theorem k2l2_tm142_613273 (n1 n2 m1 m2 : ℕ) (h1 : 4 ≤ n1) (h2 : 4 ≤ n2) (g1 : 4 ≤ m1) (g2 : 4 ≤ m2) :
    ¬ ((794801808 : ℤ) ∣ (2 : ℤ) ^ n1 + (2 : ℤ) ^ n2 - 3 ^ m1 - 3 ^ m2 - (-142)) := by
  intro h
  have mn1 := mem_cyc 2 81 613273 270 (by decide +kernel) (by norm_num) (by norm_num) n1
  have mn2 := mem_cyc 2 81 613273 270 (by decide +kernel) (by norm_num) (by norm_num) n2
  have z1 : 2 ^ n1 % 16 = 0 := by
    have := pow_mod_zero 2 4 n1 h1
    norm_num at this ⊢; exact this
  have z2 : 2 ^ n2 % 16 = 0 := by
    have := pow_mod_zero 2 4 n2 h2
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 16 613273 60 (by decide +kernel) (by norm_num) (by norm_num) m1
  have mm2 := mem_cyc 3 16 613273 60 (by decide +kernel) (by norm_num) (by norm_num) m2
  have w1 : 3 ^ m1 % 81 = 0 := by
    have := pow_mod_zero 3 4 m1 g1
    norm_num at this ⊢; exact this
  have w2 : 3 ^ m2 % 81 = 0 := by
    have := pow_mod_zero 3 4 m2 g2
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have c2 : (2 : ℤ) ^ n2 = ((2 ^ n2 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  have d2 : (3 : ℤ) ^ m2 = ((3 ^ m2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, c2, d1, d2] at h
  generalize 2 ^ n1 = x1 at *
  generalize 2 ^ n2 = x2 at *
  generalize 3 ^ m1 = y1 at *
  generalize 3 ^ m2 = y2 at *
  have E : (x1 + x2 + 142) % 794801808 = (y1 + y2 + 0) % 794801808 := by omega
  have E2 : (x1 + x2 + 142) % 16 = (y1 + y2 + 0) % 16 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + x2 + 142) % 81 = (y1 + y2 + 0) % 81 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + x2 + 142) % 613273 = (y1 + y2 + 0) % 613273 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res22 x1 x2 y1 y2 16 142 0 E2
  have R3 := res22 x1 x2 y1 y2 81 142 0 E3
  have RM := res22 x1 x2 y1 y2 613273 142 0 EM
  rw [z1, z2] at R2
  rw [w1, w2] at R3
  have hA : (x1 % 81 + x2 % 81) % 81 = 20 := by clear * - R3; omega
  have hB : (y1 % 16 + y2 % 16 + 2) % 16 = 0 := by clear * - R2; omega
  have hC : (x1 % 613273 + x2 % 613273) % 613273 = ((y1 % 613273 + y2 % 613273) % 613273 + 613131) % 613273 := by
    generalize x1 % 613273 = a1 at RM ⊢
    generalize x2 % 613273 = a2 at RM ⊢
    generalize y1 % 613273 = b1 at RM ⊢
    generalize y2 % 613273 = b2 at RM ⊢
    clear * - RM
    omega
  have qA : x2 % 81 = (20 + 81 - x1 % 81) % 81 := by clear * - hA; omega
  have qB : y2 % 16 = (14 + 16 - y1 % 16) % 16 := by clear * - hB; omega
  have bA := sumClass_mem 613273 81 (cyc 2 81 613273 270) 20 (x1 % 81, x1 % 613273) (x2 % 81, x2 % 613273) mn1 mn2 qA (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bB := sumClass_mem 613273 16 (cyc 3 16 613273 60) 14 (y1 % 16, y1 % 613273) (y2 % 16, y2 % 613273) mm1 mm2 qB (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bC := testBit_rotM 613273 (sumClass 613273 16 (cyc 3 16 613273 60) 14) 613131 ((y2 % 613273 + y1 % 613273) % 613273) (by norm_num) (Nat.mod_lt _ (by norm_num)) bB
  have idx : ((y2 % 613273 + y1 % 613273) % 613273 + 613131) % 613273 = (x2 % 613273 + x1 % 613273) % 613273 := by
    clear * - hC
    omega
  rw [idx] at bC
  have bA' : (sumClass 613273 81 (cyc 2 81 613273 270) 20).testBit ((x2 % 613273 + x1 % 613273) % 613273) = true := bA
  have both : ((sumClass 613273 81 (cyc 2 81 613273 270) 20) &&& (rotM 613273 (sumClass 613273 16 (cyc 3 16 613273 60) 14) 613131)).testBit ((x2 % 613273 + x1 % 613273) % 613273) = true := by
    rw [Nat.testBit_and, bA', bC]
    rfl
  rw [k2l2_tm142_613273_notin] at both
  simp at both

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma k2l2_tp276_613273_notin :
    (sumClass 613273 81 (cyc 2 81 613273 270) 33) &&& (rotM 613273 (sumClass 613273 16 (cyc 3 16 613273 60) 12) 276) = 0 := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- Two limits of `2^n`, two of `3^m`, `t = 276`, `M = 794801808 = 16 * 613273 * 81`. -/
theorem k2l2_tp276_613273 (n1 n2 m1 m2 : ℕ) (h1 : 4 ≤ n1) (h2 : 4 ≤ n2) (g1 : 4 ≤ m1) (g2 : 4 ≤ m2) :
    ¬ ((794801808 : ℤ) ∣ (2 : ℤ) ^ n1 + (2 : ℤ) ^ n2 - 3 ^ m1 - 3 ^ m2 - 276) := by
  intro h
  have mn1 := mem_cyc 2 81 613273 270 (by decide +kernel) (by norm_num) (by norm_num) n1
  have mn2 := mem_cyc 2 81 613273 270 (by decide +kernel) (by norm_num) (by norm_num) n2
  have z1 : 2 ^ n1 % 16 = 0 := by
    have := pow_mod_zero 2 4 n1 h1
    norm_num at this ⊢; exact this
  have z2 : 2 ^ n2 % 16 = 0 := by
    have := pow_mod_zero 2 4 n2 h2
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 16 613273 60 (by decide +kernel) (by norm_num) (by norm_num) m1
  have mm2 := mem_cyc 3 16 613273 60 (by decide +kernel) (by norm_num) (by norm_num) m2
  have w1 : 3 ^ m1 % 81 = 0 := by
    have := pow_mod_zero 3 4 m1 g1
    norm_num at this ⊢; exact this
  have w2 : 3 ^ m2 % 81 = 0 := by
    have := pow_mod_zero 3 4 m2 g2
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have c2 : (2 : ℤ) ^ n2 = ((2 ^ n2 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  have d2 : (3 : ℤ) ^ m2 = ((3 ^ m2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, c2, d1, d2] at h
  generalize 2 ^ n1 = x1 at *
  generalize 2 ^ n2 = x2 at *
  generalize 3 ^ m1 = y1 at *
  generalize 3 ^ m2 = y2 at *
  have E : (x1 + x2 + 0) % 794801808 = (y1 + y2 + 276) % 794801808 := by omega
  have E2 : (x1 + x2 + 0) % 16 = (y1 + y2 + 276) % 16 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + x2 + 0) % 81 = (y1 + y2 + 276) % 81 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + x2 + 0) % 613273 = (y1 + y2 + 276) % 613273 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res22 x1 x2 y1 y2 16 0 276 E2
  have R3 := res22 x1 x2 y1 y2 81 0 276 E3
  have RM := res22 x1 x2 y1 y2 613273 0 276 EM
  rw [z1, z2] at R2
  rw [w1, w2] at R3
  have hA : (x1 % 81 + x2 % 81) % 81 = 33 := by clear * - R3; omega
  have hB : (y1 % 16 + y2 % 16 + 4) % 16 = 0 := by clear * - R2; omega
  have hC : (x1 % 613273 + x2 % 613273) % 613273 = ((y1 % 613273 + y2 % 613273) % 613273 + 276) % 613273 := by
    generalize x1 % 613273 = a1 at RM ⊢
    generalize x2 % 613273 = a2 at RM ⊢
    generalize y1 % 613273 = b1 at RM ⊢
    generalize y2 % 613273 = b2 at RM ⊢
    clear * - RM
    omega
  have qA : x2 % 81 = (33 + 81 - x1 % 81) % 81 := by clear * - hA; omega
  have qB : y2 % 16 = (12 + 16 - y1 % 16) % 16 := by clear * - hB; omega
  have bA := sumClass_mem 613273 81 (cyc 2 81 613273 270) 33 (x1 % 81, x1 % 613273) (x2 % 81, x2 % 613273) mn1 mn2 qA (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bB := sumClass_mem 613273 16 (cyc 3 16 613273 60) 12 (y1 % 16, y1 % 613273) (y2 % 16, y2 % 613273) mm1 mm2 qB (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bC := testBit_rotM 613273 (sumClass 613273 16 (cyc 3 16 613273 60) 12) 276 ((y2 % 613273 + y1 % 613273) % 613273) (by norm_num) (Nat.mod_lt _ (by norm_num)) bB
  have idx : ((y2 % 613273 + y1 % 613273) % 613273 + 276) % 613273 = (x2 % 613273 + x1 % 613273) % 613273 := by
    clear * - hC
    omega
  rw [idx] at bC
  have bA' : (sumClass 613273 81 (cyc 2 81 613273 270) 33).testBit ((x2 % 613273 + x1 % 613273) % 613273) = true := bA
  have both : ((sumClass 613273 81 (cyc 2 81 613273 270) 33) &&& (rotM 613273 (sumClass 613273 16 (cyc 3 16 613273 60) 12) 276)).testBit ((x2 % 613273 + x1 % 613273) % 613273) = true := by
    rw [Nat.testBit_and, bA', bC]
    rfl
  rw [k2l2_tp276_613273_notin] at both
  simp at both

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma k2l2_tm142_4292911_notin :
    (sumClass 4292911 81 (cyc 2 81 4292911 270) 20) &&& (rotM 4292911 (sumClass 4292911 16 (cyc 3 16 4292911 60) 14) 4292769) = 0 := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- Two limits of `2^n`, two of `3^m`, `t = -142`, `M = 5563612656 = 16 * 4292911 * 81`. -/
theorem k2l2_tm142_4292911 (n1 n2 m1 m2 : ℕ) (h1 : 4 ≤ n1) (h2 : 4 ≤ n2) (g1 : 4 ≤ m1) (g2 : 4 ≤ m2) :
    ¬ ((5563612656 : ℤ) ∣ (2 : ℤ) ^ n1 + (2 : ℤ) ^ n2 - 3 ^ m1 - 3 ^ m2 - (-142)) := by
  intro h
  have mn1 := mem_cyc 2 81 4292911 270 (by decide +kernel) (by norm_num) (by norm_num) n1
  have mn2 := mem_cyc 2 81 4292911 270 (by decide +kernel) (by norm_num) (by norm_num) n2
  have z1 : 2 ^ n1 % 16 = 0 := by
    have := pow_mod_zero 2 4 n1 h1
    norm_num at this ⊢; exact this
  have z2 : 2 ^ n2 % 16 = 0 := by
    have := pow_mod_zero 2 4 n2 h2
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 16 4292911 60 (by decide +kernel) (by norm_num) (by norm_num) m1
  have mm2 := mem_cyc 3 16 4292911 60 (by decide +kernel) (by norm_num) (by norm_num) m2
  have w1 : 3 ^ m1 % 81 = 0 := by
    have := pow_mod_zero 3 4 m1 g1
    norm_num at this ⊢; exact this
  have w2 : 3 ^ m2 % 81 = 0 := by
    have := pow_mod_zero 3 4 m2 g2
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have c2 : (2 : ℤ) ^ n2 = ((2 ^ n2 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  have d2 : (3 : ℤ) ^ m2 = ((3 ^ m2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, c2, d1, d2] at h
  generalize 2 ^ n1 = x1 at *
  generalize 2 ^ n2 = x2 at *
  generalize 3 ^ m1 = y1 at *
  generalize 3 ^ m2 = y2 at *
  have E : (x1 + x2 + 142) % 5563612656 = (y1 + y2 + 0) % 5563612656 := by omega
  have E2 : (x1 + x2 + 142) % 16 = (y1 + y2 + 0) % 16 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + x2 + 142) % 81 = (y1 + y2 + 0) % 81 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + x2 + 142) % 4292911 = (y1 + y2 + 0) % 4292911 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res22 x1 x2 y1 y2 16 142 0 E2
  have R3 := res22 x1 x2 y1 y2 81 142 0 E3
  have RM := res22 x1 x2 y1 y2 4292911 142 0 EM
  rw [z1, z2] at R2
  rw [w1, w2] at R3
  have hA : (x1 % 81 + x2 % 81) % 81 = 20 := by clear * - R3; omega
  have hB : (y1 % 16 + y2 % 16 + 2) % 16 = 0 := by clear * - R2; omega
  have hC : (x1 % 4292911 + x2 % 4292911) % 4292911 = ((y1 % 4292911 + y2 % 4292911) % 4292911 + 4292769) % 4292911 := by
    generalize x1 % 4292911 = a1 at RM ⊢
    generalize x2 % 4292911 = a2 at RM ⊢
    generalize y1 % 4292911 = b1 at RM ⊢
    generalize y2 % 4292911 = b2 at RM ⊢
    clear * - RM
    omega
  have qA : x2 % 81 = (20 + 81 - x1 % 81) % 81 := by clear * - hA; omega
  have qB : y2 % 16 = (14 + 16 - y1 % 16) % 16 := by clear * - hB; omega
  have bA := sumClass_mem 4292911 81 (cyc 2 81 4292911 270) 20 (x1 % 81, x1 % 4292911) (x2 % 81, x2 % 4292911) mn1 mn2 qA (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bB := sumClass_mem 4292911 16 (cyc 3 16 4292911 60) 14 (y1 % 16, y1 % 4292911) (y2 % 16, y2 % 4292911) mm1 mm2 qB (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bC := testBit_rotM 4292911 (sumClass 4292911 16 (cyc 3 16 4292911 60) 14) 4292769 ((y2 % 4292911 + y1 % 4292911) % 4292911) (by norm_num) (Nat.mod_lt _ (by norm_num)) bB
  have idx : ((y2 % 4292911 + y1 % 4292911) % 4292911 + 4292769) % 4292911 = (x2 % 4292911 + x1 % 4292911) % 4292911 := by
    clear * - hC
    omega
  rw [idx] at bC
  have bA' : (sumClass 4292911 81 (cyc 2 81 4292911 270) 20).testBit ((x2 % 4292911 + x1 % 4292911) % 4292911) = true := bA
  have both : ((sumClass 4292911 81 (cyc 2 81 4292911 270) 20) &&& (rotM 4292911 (sumClass 4292911 16 (cyc 3 16 4292911 60) 14) 4292769)).testBit ((x2 % 4292911 + x1 % 4292911) % 4292911) = true := by
    rw [Nat.testBit_and, bA', bC]
    rfl
  rw [k2l2_tm142_4292911_notin] at both
  simp at both

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma k2l2_tp276_4292911_notin :
    (sumClass 4292911 81 (cyc 2 81 4292911 270) 33) &&& (rotM 4292911 (sumClass 4292911 16 (cyc 3 16 4292911 60) 12) 276) = 0 := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- Two limits of `2^n`, two of `3^m`, `t = 276`, `M = 5563612656 = 16 * 4292911 * 81`. -/
theorem k2l2_tp276_4292911 (n1 n2 m1 m2 : ℕ) (h1 : 4 ≤ n1) (h2 : 4 ≤ n2) (g1 : 4 ≤ m1) (g2 : 4 ≤ m2) :
    ¬ ((5563612656 : ℤ) ∣ (2 : ℤ) ^ n1 + (2 : ℤ) ^ n2 - 3 ^ m1 - 3 ^ m2 - 276) := by
  intro h
  have mn1 := mem_cyc 2 81 4292911 270 (by decide +kernel) (by norm_num) (by norm_num) n1
  have mn2 := mem_cyc 2 81 4292911 270 (by decide +kernel) (by norm_num) (by norm_num) n2
  have z1 : 2 ^ n1 % 16 = 0 := by
    have := pow_mod_zero 2 4 n1 h1
    norm_num at this ⊢; exact this
  have z2 : 2 ^ n2 % 16 = 0 := by
    have := pow_mod_zero 2 4 n2 h2
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 16 4292911 60 (by decide +kernel) (by norm_num) (by norm_num) m1
  have mm2 := mem_cyc 3 16 4292911 60 (by decide +kernel) (by norm_num) (by norm_num) m2
  have w1 : 3 ^ m1 % 81 = 0 := by
    have := pow_mod_zero 3 4 m1 g1
    norm_num at this ⊢; exact this
  have w2 : 3 ^ m2 % 81 = 0 := by
    have := pow_mod_zero 3 4 m2 g2
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have c2 : (2 : ℤ) ^ n2 = ((2 ^ n2 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  have d2 : (3 : ℤ) ^ m2 = ((3 ^ m2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, c2, d1, d2] at h
  generalize 2 ^ n1 = x1 at *
  generalize 2 ^ n2 = x2 at *
  generalize 3 ^ m1 = y1 at *
  generalize 3 ^ m2 = y2 at *
  have E : (x1 + x2 + 0) % 5563612656 = (y1 + y2 + 276) % 5563612656 := by omega
  have E2 : (x1 + x2 + 0) % 16 = (y1 + y2 + 276) % 16 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + x2 + 0) % 81 = (y1 + y2 + 276) % 81 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + x2 + 0) % 4292911 = (y1 + y2 + 276) % 4292911 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res22 x1 x2 y1 y2 16 0 276 E2
  have R3 := res22 x1 x2 y1 y2 81 0 276 E3
  have RM := res22 x1 x2 y1 y2 4292911 0 276 EM
  rw [z1, z2] at R2
  rw [w1, w2] at R3
  have hA : (x1 % 81 + x2 % 81) % 81 = 33 := by clear * - R3; omega
  have hB : (y1 % 16 + y2 % 16 + 4) % 16 = 0 := by clear * - R2; omega
  have hC : (x1 % 4292911 + x2 % 4292911) % 4292911 = ((y1 % 4292911 + y2 % 4292911) % 4292911 + 276) % 4292911 := by
    generalize x1 % 4292911 = a1 at RM ⊢
    generalize x2 % 4292911 = a2 at RM ⊢
    generalize y1 % 4292911 = b1 at RM ⊢
    generalize y2 % 4292911 = b2 at RM ⊢
    clear * - RM
    omega
  have qA : x2 % 81 = (33 + 81 - x1 % 81) % 81 := by clear * - hA; omega
  have qB : y2 % 16 = (12 + 16 - y1 % 16) % 16 := by clear * - hB; omega
  have bA := sumClass_mem 4292911 81 (cyc 2 81 4292911 270) 33 (x1 % 81, x1 % 4292911) (x2 % 81, x2 % 4292911) mn1 mn2 qA (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bB := sumClass_mem 4292911 16 (cyc 3 16 4292911 60) 12 (y1 % 16, y1 % 4292911) (y2 % 16, y2 % 4292911) mm1 mm2 qB (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bC := testBit_rotM 4292911 (sumClass 4292911 16 (cyc 3 16 4292911 60) 12) 276 ((y2 % 4292911 + y1 % 4292911) % 4292911) (by norm_num) (Nat.mod_lt _ (by norm_num)) bB
  have idx : ((y2 % 4292911 + y1 % 4292911) % 4292911 + 276) % 4292911 = (x2 % 4292911 + x1 % 4292911) % 4292911 := by
    clear * - hC
    omega
  rw [idx] at bC
  have bA' : (sumClass 4292911 81 (cyc 2 81 4292911 270) 33).testBit ((x2 % 4292911 + x1 % 4292911) % 4292911) = true := bA
  have both : ((sumClass 4292911 81 (cyc 2 81 4292911 270) 33) &&& (rotM 4292911 (sumClass 4292911 16 (cyc 3 16 4292911 60) 12) 276)).testBit ((x2 % 4292911 + x1 % 4292911) % 4292911) = true := by
    rw [Nat.testBit_and, bA', bC]
    rfl
  rw [k2l2_tp276_4292911_notin] at both
  simp at both

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma k2l2_tm142_217613_notin :
    (sumClass 217613 81 (cyc 2 81 217613 270) 20) &&& (rotM 217613 (sumClass 217613 16 (cyc 3 16 217613 60) 14) 217471) = 0 := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- Two limits of `2^n`, two of `3^m`, `t = -142`, `M = 282026448 = 16 * 217613 * 81`. -/
theorem k2l2_tm142_217613 (n1 n2 m1 m2 : ℕ) (h1 : 4 ≤ n1) (h2 : 4 ≤ n2) (g1 : 4 ≤ m1) (g2 : 4 ≤ m2) :
    ¬ ((282026448 : ℤ) ∣ (2 : ℤ) ^ n1 + (2 : ℤ) ^ n2 - 3 ^ m1 - 3 ^ m2 - (-142)) := by
  intro h
  have mn1 := mem_cyc 2 81 217613 270 (by decide +kernel) (by norm_num) (by norm_num) n1
  have mn2 := mem_cyc 2 81 217613 270 (by decide +kernel) (by norm_num) (by norm_num) n2
  have z1 : 2 ^ n1 % 16 = 0 := by
    have := pow_mod_zero 2 4 n1 h1
    norm_num at this ⊢; exact this
  have z2 : 2 ^ n2 % 16 = 0 := by
    have := pow_mod_zero 2 4 n2 h2
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 16 217613 60 (by decide +kernel) (by norm_num) (by norm_num) m1
  have mm2 := mem_cyc 3 16 217613 60 (by decide +kernel) (by norm_num) (by norm_num) m2
  have w1 : 3 ^ m1 % 81 = 0 := by
    have := pow_mod_zero 3 4 m1 g1
    norm_num at this ⊢; exact this
  have w2 : 3 ^ m2 % 81 = 0 := by
    have := pow_mod_zero 3 4 m2 g2
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have c2 : (2 : ℤ) ^ n2 = ((2 ^ n2 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  have d2 : (3 : ℤ) ^ m2 = ((3 ^ m2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, c2, d1, d2] at h
  generalize 2 ^ n1 = x1 at *
  generalize 2 ^ n2 = x2 at *
  generalize 3 ^ m1 = y1 at *
  generalize 3 ^ m2 = y2 at *
  have E : (x1 + x2 + 142) % 282026448 = (y1 + y2 + 0) % 282026448 := by omega
  have E2 : (x1 + x2 + 142) % 16 = (y1 + y2 + 0) % 16 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + x2 + 142) % 81 = (y1 + y2 + 0) % 81 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + x2 + 142) % 217613 = (y1 + y2 + 0) % 217613 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res22 x1 x2 y1 y2 16 142 0 E2
  have R3 := res22 x1 x2 y1 y2 81 142 0 E3
  have RM := res22 x1 x2 y1 y2 217613 142 0 EM
  rw [z1, z2] at R2
  rw [w1, w2] at R3
  have hA : (x1 % 81 + x2 % 81) % 81 = 20 := by clear * - R3; omega
  have hB : (y1 % 16 + y2 % 16 + 2) % 16 = 0 := by clear * - R2; omega
  have hC : (x1 % 217613 + x2 % 217613) % 217613 = ((y1 % 217613 + y2 % 217613) % 217613 + 217471) % 217613 := by
    generalize x1 % 217613 = a1 at RM ⊢
    generalize x2 % 217613 = a2 at RM ⊢
    generalize y1 % 217613 = b1 at RM ⊢
    generalize y2 % 217613 = b2 at RM ⊢
    clear * - RM
    omega
  have qA : x2 % 81 = (20 + 81 - x1 % 81) % 81 := by clear * - hA; omega
  have qB : y2 % 16 = (14 + 16 - y1 % 16) % 16 := by clear * - hB; omega
  have bA := sumClass_mem 217613 81 (cyc 2 81 217613 270) 20 (x1 % 81, x1 % 217613) (x2 % 81, x2 % 217613) mn1 mn2 qA (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bB := sumClass_mem 217613 16 (cyc 3 16 217613 60) 14 (y1 % 16, y1 % 217613) (y2 % 16, y2 % 217613) mm1 mm2 qB (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bC := testBit_rotM 217613 (sumClass 217613 16 (cyc 3 16 217613 60) 14) 217471 ((y2 % 217613 + y1 % 217613) % 217613) (by norm_num) (Nat.mod_lt _ (by norm_num)) bB
  have idx : ((y2 % 217613 + y1 % 217613) % 217613 + 217471) % 217613 = (x2 % 217613 + x1 % 217613) % 217613 := by
    clear * - hC
    omega
  rw [idx] at bC
  have bA' : (sumClass 217613 81 (cyc 2 81 217613 270) 20).testBit ((x2 % 217613 + x1 % 217613) % 217613) = true := bA
  have both : ((sumClass 217613 81 (cyc 2 81 217613 270) 20) &&& (rotM 217613 (sumClass 217613 16 (cyc 3 16 217613 60) 14) 217471)).testBit ((x2 % 217613 + x1 % 217613) % 217613) = true := by
    rw [Nat.testBit_and, bA', bC]
    rfl
  rw [k2l2_tm142_217613_notin] at both
  simp at both

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma k2l2_tm98_337573_notin :
    (sumClass 337573 243 (cyc 2 243 337573 324) 145) &&& (rotM 337573 (sumClass 337573 16 (cyc 3 16 337573 324) 2) 337475) = 0 := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- Two limits of `2^n`, two of `3^m`, `t = -98`, `M = 1312483824 = 16 * 337573 * 243`. -/
theorem k2l2_tm98_337573 (n1 n2 m1 m2 : ℕ) (h1 : 4 ≤ n1) (h2 : 4 ≤ n2) (g1 : 5 ≤ m1) (g2 : 5 ≤ m2) :
    ¬ ((1312483824 : ℤ) ∣ (2 : ℤ) ^ n1 + (2 : ℤ) ^ n2 - 3 ^ m1 - 3 ^ m2 - (-98)) := by
  intro h
  have mn1 := mem_cyc 2 243 337573 324 (by decide +kernel) (by norm_num) (by norm_num) n1
  have mn2 := mem_cyc 2 243 337573 324 (by decide +kernel) (by norm_num) (by norm_num) n2
  have z1 : 2 ^ n1 % 16 = 0 := by
    have := pow_mod_zero 2 4 n1 h1
    norm_num at this ⊢; exact this
  have z2 : 2 ^ n2 % 16 = 0 := by
    have := pow_mod_zero 2 4 n2 h2
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 16 337573 324 (by decide +kernel) (by norm_num) (by norm_num) m1
  have mm2 := mem_cyc 3 16 337573 324 (by decide +kernel) (by norm_num) (by norm_num) m2
  have w1 : 3 ^ m1 % 243 = 0 := by
    have := pow_mod_zero 3 5 m1 g1
    norm_num at this ⊢; exact this
  have w2 : 3 ^ m2 % 243 = 0 := by
    have := pow_mod_zero 3 5 m2 g2
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have c2 : (2 : ℤ) ^ n2 = ((2 ^ n2 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  have d2 : (3 : ℤ) ^ m2 = ((3 ^ m2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, c2, d1, d2] at h
  generalize 2 ^ n1 = x1 at *
  generalize 2 ^ n2 = x2 at *
  generalize 3 ^ m1 = y1 at *
  generalize 3 ^ m2 = y2 at *
  have E : (x1 + x2 + 98) % 1312483824 = (y1 + y2 + 0) % 1312483824 := by omega
  have E2 : (x1 + x2 + 98) % 16 = (y1 + y2 + 0) % 16 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + x2 + 98) % 243 = (y1 + y2 + 0) % 243 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + x2 + 98) % 337573 = (y1 + y2 + 0) % 337573 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res22 x1 x2 y1 y2 16 98 0 E2
  have R3 := res22 x1 x2 y1 y2 243 98 0 E3
  have RM := res22 x1 x2 y1 y2 337573 98 0 EM
  rw [z1, z2] at R2
  rw [w1, w2] at R3
  have hA : (x1 % 243 + x2 % 243) % 243 = 145 := by clear * - R3; omega
  have hB : (y1 % 16 + y2 % 16 + 14) % 16 = 0 := by clear * - R2; omega
  have hC : (x1 % 337573 + x2 % 337573) % 337573 = ((y1 % 337573 + y2 % 337573) % 337573 + 337475) % 337573 := by
    generalize x1 % 337573 = a1 at RM ⊢
    generalize x2 % 337573 = a2 at RM ⊢
    generalize y1 % 337573 = b1 at RM ⊢
    generalize y2 % 337573 = b2 at RM ⊢
    clear * - RM
    omega
  have qA : x2 % 243 = (145 + 243 - x1 % 243) % 243 := by clear * - hA; omega
  have qB : y2 % 16 = (2 + 16 - y1 % 16) % 16 := by clear * - hB; omega
  have bA := sumClass_mem 337573 243 (cyc 2 243 337573 324) 145 (x1 % 243, x1 % 337573) (x2 % 243, x2 % 337573) mn1 mn2 qA (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bB := sumClass_mem 337573 16 (cyc 3 16 337573 324) 2 (y1 % 16, y1 % 337573) (y2 % 16, y2 % 337573) mm1 mm2 qB (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bC := testBit_rotM 337573 (sumClass 337573 16 (cyc 3 16 337573 324) 2) 337475 ((y2 % 337573 + y1 % 337573) % 337573) (by norm_num) (Nat.mod_lt _ (by norm_num)) bB
  have idx : ((y2 % 337573 + y1 % 337573) % 337573 + 337475) % 337573 = (x2 % 337573 + x1 % 337573) % 337573 := by
    clear * - hC
    omega
  rw [idx] at bC
  have bA' : (sumClass 337573 243 (cyc 2 243 337573 324) 145).testBit ((x2 % 337573 + x1 % 337573) % 337573) = true := bA
  have both : ((sumClass 337573 243 (cyc 2 243 337573 324) 145) &&& (rotM 337573 (sumClass 337573 16 (cyc 3 16 337573 324) 2) 337475)).testBit ((x2 % 337573 + x1 % 337573) % 337573) = true := by
    rw [Nat.testBit_and, bA', bC]
    rfl
  rw [k2l2_tm98_337573_notin] at both
  simp at both

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma k2l2_tp60_248005_notin :
    (sumClass 248005 9 (cyc 2 9 248005 96) 6) &&& (rotM 248005 (sumClass 248005 1024 (cyc 3 1024 248005 256) 964) 60) = 0 := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- Two limits of `2^n`, two of `3^m`, `t = 60`, `M = 2285614080 = 1024 * 248005 * 9`. -/
theorem k2l2_tp60_248005 (n1 n2 m1 m2 : ℕ) (h1 : 10 ≤ n1) (h2 : 10 ≤ n2) (g1 : 2 ≤ m1) (g2 : 2 ≤ m2) :
    ¬ ((2285614080 : ℤ) ∣ (2 : ℤ) ^ n1 + (2 : ℤ) ^ n2 - 3 ^ m1 - 3 ^ m2 - 60) := by
  intro h
  have mn1 := mem_cyc 2 9 248005 96 (by decide +kernel) (by norm_num) (by norm_num) n1
  have mn2 := mem_cyc 2 9 248005 96 (by decide +kernel) (by norm_num) (by norm_num) n2
  have z1 : 2 ^ n1 % 1024 = 0 := by
    have := pow_mod_zero 2 10 n1 h1
    norm_num at this ⊢; exact this
  have z2 : 2 ^ n2 % 1024 = 0 := by
    have := pow_mod_zero 2 10 n2 h2
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 1024 248005 256 (by decide +kernel) (by norm_num) (by norm_num) m1
  have mm2 := mem_cyc 3 1024 248005 256 (by decide +kernel) (by norm_num) (by norm_num) m2
  have w1 : 3 ^ m1 % 9 = 0 := by
    have := pow_mod_zero 3 2 m1 g1
    norm_num at this ⊢; exact this
  have w2 : 3 ^ m2 % 9 = 0 := by
    have := pow_mod_zero 3 2 m2 g2
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have c2 : (2 : ℤ) ^ n2 = ((2 ^ n2 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  have d2 : (3 : ℤ) ^ m2 = ((3 ^ m2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, c2, d1, d2] at h
  generalize 2 ^ n1 = x1 at *
  generalize 2 ^ n2 = x2 at *
  generalize 3 ^ m1 = y1 at *
  generalize 3 ^ m2 = y2 at *
  have E : (x1 + x2 + 0) % 2285614080 = (y1 + y2 + 60) % 2285614080 := by omega
  have E2 : (x1 + x2 + 0) % 1024 = (y1 + y2 + 60) % 1024 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + x2 + 0) % 9 = (y1 + y2 + 60) % 9 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + x2 + 0) % 248005 = (y1 + y2 + 60) % 248005 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res22 x1 x2 y1 y2 1024 0 60 E2
  have R3 := res22 x1 x2 y1 y2 9 0 60 E3
  have RM := res22 x1 x2 y1 y2 248005 0 60 EM
  rw [z1, z2] at R2
  rw [w1, w2] at R3
  have hA : (x1 % 9 + x2 % 9) % 9 = 6 := by clear * - R3; omega
  have hB : (y1 % 1024 + y2 % 1024 + 60) % 1024 = 0 := by clear * - R2; omega
  have hC : (x1 % 248005 + x2 % 248005) % 248005 = ((y1 % 248005 + y2 % 248005) % 248005 + 60) % 248005 := by
    generalize x1 % 248005 = a1 at RM ⊢
    generalize x2 % 248005 = a2 at RM ⊢
    generalize y1 % 248005 = b1 at RM ⊢
    generalize y2 % 248005 = b2 at RM ⊢
    clear * - RM
    omega
  have qA : x2 % 9 = (6 + 9 - x1 % 9) % 9 := by clear * - hA; omega
  have qB : y2 % 1024 = (964 + 1024 - y1 % 1024) % 1024 := by clear * - hB; omega
  have bA := sumClass_mem 248005 9 (cyc 2 9 248005 96) 6 (x1 % 9, x1 % 248005) (x2 % 9, x2 % 248005) mn1 mn2 qA (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bB := sumClass_mem 248005 1024 (cyc 3 1024 248005 256) 964 (y1 % 1024, y1 % 248005) (y2 % 1024, y2 % 248005) mm1 mm2 qB (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bC := testBit_rotM 248005 (sumClass 248005 1024 (cyc 3 1024 248005 256) 964) 60 ((y2 % 248005 + y1 % 248005) % 248005) (by norm_num) (Nat.mod_lt _ (by norm_num)) bB
  have idx : ((y2 % 248005 + y1 % 248005) % 248005 + 60) % 248005 = (x2 % 248005 + x1 % 248005) % 248005 := by
    clear * - hC
    omega
  rw [idx] at bC
  have bA' : (sumClass 248005 9 (cyc 2 9 248005 96) 6).testBit ((x2 % 248005 + x1 % 248005) % 248005) = true := bA
  have both : ((sumClass 248005 9 (cyc 2 9 248005 96) 6) &&& (rotM 248005 (sumClass 248005 1024 (cyc 3 1024 248005 256) 964) 60)).testBit ((x2 % 248005 + x1 % 248005) % 248005) = true := by
    rw [Nat.testBit_and, bA', bC]
    rfl
  rw [k2l2_tp60_248005_notin] at both
  simp at both

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma k2l2_tm214_722591_notin :
    (sumClass 722591 3 (cyc 2 3 722591 88) 2) &&& (rotM 722591 (sumClass 722591 128 (cyc 3 128 722591 352) 86) 722377) = 0 := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- Two limits of `2^n`, two of `3^m`, `t = -214`, `M = 277474944 = 128 * 722591 * 3`. -/
theorem k2l2_tm214_722591 (n1 n2 m1 m2 : ℕ) (h1 : 7 ≤ n1) (h2 : 7 ≤ n2) (g1 : 1 ≤ m1) (g2 : 1 ≤ m2) :
    ¬ ((277474944 : ℤ) ∣ (2 : ℤ) ^ n1 + (2 : ℤ) ^ n2 - 3 ^ m1 - 3 ^ m2 - (-214)) := by
  intro h
  have mn1 := mem_cyc 2 3 722591 88 (by decide +kernel) (by norm_num) (by norm_num) n1
  have mn2 := mem_cyc 2 3 722591 88 (by decide +kernel) (by norm_num) (by norm_num) n2
  have z1 : 2 ^ n1 % 128 = 0 := by
    have := pow_mod_zero 2 7 n1 h1
    norm_num at this ⊢; exact this
  have z2 : 2 ^ n2 % 128 = 0 := by
    have := pow_mod_zero 2 7 n2 h2
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 128 722591 352 (by decide +kernel) (by norm_num) (by norm_num) m1
  have mm2 := mem_cyc 3 128 722591 352 (by decide +kernel) (by norm_num) (by norm_num) m2
  have w1 : 3 ^ m1 % 3 = 0 := by
    have := pow_mod_zero 3 1 m1 g1
    norm_num at this ⊢; exact this
  have w2 : 3 ^ m2 % 3 = 0 := by
    have := pow_mod_zero 3 1 m2 g2
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have c2 : (2 : ℤ) ^ n2 = ((2 ^ n2 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  have d2 : (3 : ℤ) ^ m2 = ((3 ^ m2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, c2, d1, d2] at h
  generalize 2 ^ n1 = x1 at *
  generalize 2 ^ n2 = x2 at *
  generalize 3 ^ m1 = y1 at *
  generalize 3 ^ m2 = y2 at *
  have E : (x1 + x2 + 214) % 277474944 = (y1 + y2 + 0) % 277474944 := by omega
  have E2 : (x1 + x2 + 214) % 128 = (y1 + y2 + 0) % 128 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + x2 + 214) % 3 = (y1 + y2 + 0) % 3 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + x2 + 214) % 722591 = (y1 + y2 + 0) % 722591 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res22 x1 x2 y1 y2 128 214 0 E2
  have R3 := res22 x1 x2 y1 y2 3 214 0 E3
  have RM := res22 x1 x2 y1 y2 722591 214 0 EM
  rw [z1, z2] at R2
  rw [w1, w2] at R3
  have hA : (x1 % 3 + x2 % 3) % 3 = 2 := by clear * - R3; omega
  have hB : (y1 % 128 + y2 % 128 + 42) % 128 = 0 := by clear * - R2; omega
  have hC : (x1 % 722591 + x2 % 722591) % 722591 = ((y1 % 722591 + y2 % 722591) % 722591 + 722377) % 722591 := by
    generalize x1 % 722591 = a1 at RM ⊢
    generalize x2 % 722591 = a2 at RM ⊢
    generalize y1 % 722591 = b1 at RM ⊢
    generalize y2 % 722591 = b2 at RM ⊢
    clear * - RM
    omega
  have qA : x2 % 3 = (2 + 3 - x1 % 3) % 3 := by clear * - hA; omega
  have qB : y2 % 128 = (86 + 128 - y1 % 128) % 128 := by clear * - hB; omega
  have bA := sumClass_mem 722591 3 (cyc 2 3 722591 88) 2 (x1 % 3, x1 % 722591) (x2 % 3, x2 % 722591) mn1 mn2 qA (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bB := sumClass_mem 722591 128 (cyc 3 128 722591 352) 86 (y1 % 128, y1 % 722591) (y2 % 128, y2 % 722591) mm1 mm2 qB (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bC := testBit_rotM 722591 (sumClass 722591 128 (cyc 3 128 722591 352) 86) 722377 ((y2 % 722591 + y1 % 722591) % 722591) (by norm_num) (Nat.mod_lt _ (by norm_num)) bB
  have idx : ((y2 % 722591 + y1 % 722591) % 722591 + 722377) % 722591 = (x2 % 722591 + x1 % 722591) % 722591 := by
    clear * - hC
    omega
  rw [idx] at bC
  have bA' : (sumClass 722591 3 (cyc 2 3 722591 88) 2).testBit ((x2 % 722591 + x1 % 722591) % 722591) = true := bA
  have both : ((sumClass 722591 3 (cyc 2 3 722591 88) 2) &&& (rotM 722591 (sumClass 722591 128 (cyc 3 128 722591 352) 86) 722377)).testBit ((x2 % 722591 + x1 % 722591) % 722591) = true := by
    rw [Nat.testBit_and, bA', bC]
    rfl
  rw [k2l2_tm214_722591_notin] at both
  simp at both

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma k2l2_tp30_657379_notin :
    (sumClass 657379 243 (cyc 2 243 657379 324) 30) &&& (rotM 657379 (sumClass 657379 16 (cyc 3 16 657379 324) 2) 30) = 0 := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- Two limits of `2^n`, two of `3^m`, `t = 30`, `M = 2555889552 = 16 * 657379 * 243`. -/
theorem k2l2_tp30_657379 (n1 n2 m1 m2 : ℕ) (h1 : 4 ≤ n1) (h2 : 4 ≤ n2) (g1 : 5 ≤ m1) (g2 : 5 ≤ m2) :
    ¬ ((2555889552 : ℤ) ∣ (2 : ℤ) ^ n1 + (2 : ℤ) ^ n2 - 3 ^ m1 - 3 ^ m2 - 30) := by
  intro h
  have mn1 := mem_cyc 2 243 657379 324 (by decide +kernel) (by norm_num) (by norm_num) n1
  have mn2 := mem_cyc 2 243 657379 324 (by decide +kernel) (by norm_num) (by norm_num) n2
  have z1 : 2 ^ n1 % 16 = 0 := by
    have := pow_mod_zero 2 4 n1 h1
    norm_num at this ⊢; exact this
  have z2 : 2 ^ n2 % 16 = 0 := by
    have := pow_mod_zero 2 4 n2 h2
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 16 657379 324 (by decide +kernel) (by norm_num) (by norm_num) m1
  have mm2 := mem_cyc 3 16 657379 324 (by decide +kernel) (by norm_num) (by norm_num) m2
  have w1 : 3 ^ m1 % 243 = 0 := by
    have := pow_mod_zero 3 5 m1 g1
    norm_num at this ⊢; exact this
  have w2 : 3 ^ m2 % 243 = 0 := by
    have := pow_mod_zero 3 5 m2 g2
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have c2 : (2 : ℤ) ^ n2 = ((2 ^ n2 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  have d2 : (3 : ℤ) ^ m2 = ((3 ^ m2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, c2, d1, d2] at h
  generalize 2 ^ n1 = x1 at *
  generalize 2 ^ n2 = x2 at *
  generalize 3 ^ m1 = y1 at *
  generalize 3 ^ m2 = y2 at *
  have E : (x1 + x2 + 0) % 2555889552 = (y1 + y2 + 30) % 2555889552 := by omega
  have E2 : (x1 + x2 + 0) % 16 = (y1 + y2 + 30) % 16 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + x2 + 0) % 243 = (y1 + y2 + 30) % 243 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + x2 + 0) % 657379 = (y1 + y2 + 30) % 657379 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res22 x1 x2 y1 y2 16 0 30 E2
  have R3 := res22 x1 x2 y1 y2 243 0 30 E3
  have RM := res22 x1 x2 y1 y2 657379 0 30 EM
  rw [z1, z2] at R2
  rw [w1, w2] at R3
  have hA : (x1 % 243 + x2 % 243) % 243 = 30 := by clear * - R3; omega
  have hB : (y1 % 16 + y2 % 16 + 14) % 16 = 0 := by clear * - R2; omega
  have hC : (x1 % 657379 + x2 % 657379) % 657379 = ((y1 % 657379 + y2 % 657379) % 657379 + 30) % 657379 := by
    generalize x1 % 657379 = a1 at RM ⊢
    generalize x2 % 657379 = a2 at RM ⊢
    generalize y1 % 657379 = b1 at RM ⊢
    generalize y2 % 657379 = b2 at RM ⊢
    clear * - RM
    omega
  have qA : x2 % 243 = (30 + 243 - x1 % 243) % 243 := by clear * - hA; omega
  have qB : y2 % 16 = (2 + 16 - y1 % 16) % 16 := by clear * - hB; omega
  have bA := sumClass_mem 657379 243 (cyc 2 243 657379 324) 30 (x1 % 243, x1 % 657379) (x2 % 243, x2 % 657379) mn1 mn2 qA (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bB := sumClass_mem 657379 16 (cyc 3 16 657379 324) 2 (y1 % 16, y1 % 657379) (y2 % 16, y2 % 657379) mm1 mm2 qB (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bC := testBit_rotM 657379 (sumClass 657379 16 (cyc 3 16 657379 324) 2) 30 ((y2 % 657379 + y1 % 657379) % 657379) (by norm_num) (Nat.mod_lt _ (by norm_num)) bB
  have idx : ((y2 % 657379 + y1 % 657379) % 657379 + 30) % 657379 = (x2 % 657379 + x1 % 657379) % 657379 := by
    clear * - hC
    omega
  rw [idx] at bC
  have bA' : (sumClass 657379 243 (cyc 2 243 657379 324) 30).testBit ((x2 % 657379 + x1 % 657379) % 657379) = true := bA
  have both : ((sumClass 657379 243 (cyc 2 243 657379 324) 30) &&& (rotM 657379 (sumClass 657379 16 (cyc 3 16 657379 324) 2) 30)).testBit ((x2 % 657379 + x1 % 657379) % 657379) = true := by
    rw [Nat.testBit_and, bA', bC]
    rfl
  rw [k2l2_tp30_657379_notin] at both
  simp at both

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma k2l2_tm220_1296991_notin :
    (sumClass 1296991 243 (cyc 2 243 1296991 324) 23) &&& (rotM 1296991 (sumClass 1296991 16 (cyc 3 16 1296991 324) 12) 1296771) = 0 := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- Two limits of `2^n`, two of `3^m`, `t = -220`, `M = 5042701008 = 16 * 1296991 * 243`. -/
theorem k2l2_tm220_1296991 (n1 n2 m1 m2 : ℕ) (h1 : 4 ≤ n1) (h2 : 4 ≤ n2) (g1 : 5 ≤ m1) (g2 : 5 ≤ m2) :
    ¬ ((5042701008 : ℤ) ∣ (2 : ℤ) ^ n1 + (2 : ℤ) ^ n2 - 3 ^ m1 - 3 ^ m2 - (-220)) := by
  intro h
  have mn1 := mem_cyc 2 243 1296991 324 (by decide +kernel) (by norm_num) (by norm_num) n1
  have mn2 := mem_cyc 2 243 1296991 324 (by decide +kernel) (by norm_num) (by norm_num) n2
  have z1 : 2 ^ n1 % 16 = 0 := by
    have := pow_mod_zero 2 4 n1 h1
    norm_num at this ⊢; exact this
  have z2 : 2 ^ n2 % 16 = 0 := by
    have := pow_mod_zero 2 4 n2 h2
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 16 1296991 324 (by decide +kernel) (by norm_num) (by norm_num) m1
  have mm2 := mem_cyc 3 16 1296991 324 (by decide +kernel) (by norm_num) (by norm_num) m2
  have w1 : 3 ^ m1 % 243 = 0 := by
    have := pow_mod_zero 3 5 m1 g1
    norm_num at this ⊢; exact this
  have w2 : 3 ^ m2 % 243 = 0 := by
    have := pow_mod_zero 3 5 m2 g2
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have c2 : (2 : ℤ) ^ n2 = ((2 ^ n2 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  have d2 : (3 : ℤ) ^ m2 = ((3 ^ m2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, c2, d1, d2] at h
  generalize 2 ^ n1 = x1 at *
  generalize 2 ^ n2 = x2 at *
  generalize 3 ^ m1 = y1 at *
  generalize 3 ^ m2 = y2 at *
  have E : (x1 + x2 + 220) % 5042701008 = (y1 + y2 + 0) % 5042701008 := by omega
  have E2 : (x1 + x2 + 220) % 16 = (y1 + y2 + 0) % 16 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + x2 + 220) % 243 = (y1 + y2 + 0) % 243 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + x2 + 220) % 1296991 = (y1 + y2 + 0) % 1296991 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res22 x1 x2 y1 y2 16 220 0 E2
  have R3 := res22 x1 x2 y1 y2 243 220 0 E3
  have RM := res22 x1 x2 y1 y2 1296991 220 0 EM
  rw [z1, z2] at R2
  rw [w1, w2] at R3
  have hA : (x1 % 243 + x2 % 243) % 243 = 23 := by clear * - R3; omega
  have hB : (y1 % 16 + y2 % 16 + 4) % 16 = 0 := by clear * - R2; omega
  have hC : (x1 % 1296991 + x2 % 1296991) % 1296991 = ((y1 % 1296991 + y2 % 1296991) % 1296991 + 1296771) % 1296991 := by
    generalize x1 % 1296991 = a1 at RM ⊢
    generalize x2 % 1296991 = a2 at RM ⊢
    generalize y1 % 1296991 = b1 at RM ⊢
    generalize y2 % 1296991 = b2 at RM ⊢
    clear * - RM
    omega
  have qA : x2 % 243 = (23 + 243 - x1 % 243) % 243 := by clear * - hA; omega
  have qB : y2 % 16 = (12 + 16 - y1 % 16) % 16 := by clear * - hB; omega
  have bA := sumClass_mem 1296991 243 (cyc 2 243 1296991 324) 23 (x1 % 243, x1 % 1296991) (x2 % 243, x2 % 1296991) mn1 mn2 qA (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bB := sumClass_mem 1296991 16 (cyc 3 16 1296991 324) 12 (y1 % 16, y1 % 1296991) (y2 % 16, y2 % 1296991) mm1 mm2 qB (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bC := testBit_rotM 1296991 (sumClass 1296991 16 (cyc 3 16 1296991 324) 12) 1296771 ((y2 % 1296991 + y1 % 1296991) % 1296991) (by norm_num) (Nat.mod_lt _ (by norm_num)) bB
  have idx : ((y2 % 1296991 + y1 % 1296991) % 1296991 + 1296771) % 1296991 = (x2 % 1296991 + x1 % 1296991) % 1296991 := by
    clear * - hC
    omega
  rw [idx] at bC
  have bA' : (sumClass 1296991 243 (cyc 2 243 1296991 324) 23).testBit ((x2 % 1296991 + x1 % 1296991) % 1296991) = true := bA
  have both : ((sumClass 1296991 243 (cyc 2 243 1296991 324) 23) &&& (rotM 1296991 (sumClass 1296991 16 (cyc 3 16 1296991 324) 12) 1296771)).testBit ((x2 % 1296991 + x1 % 1296991) % 1296991) = true := by
    rw [Nat.testBit_and, bA', bC]
    rfl
  rw [k2l2_tm220_1296991_notin] at both
  simp at both

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma k2l2_tp276_1523291_notin :
    (sumClass 1523291 81 (cyc 2 81 1523291 270) 33) &&& (rotM 1523291 (sumClass 1523291 16 (cyc 3 16 1523291 60) 12) 276) = 0 := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- Two limits of `2^n`, two of `3^m`, `t = 276`, `M = 1974185136 = 16 * 1523291 * 81`. -/
theorem k2l2_tp276_1523291 (n1 n2 m1 m2 : ℕ) (h1 : 4 ≤ n1) (h2 : 4 ≤ n2) (g1 : 4 ≤ m1) (g2 : 4 ≤ m2) :
    ¬ ((1974185136 : ℤ) ∣ (2 : ℤ) ^ n1 + (2 : ℤ) ^ n2 - 3 ^ m1 - 3 ^ m2 - 276) := by
  intro h
  have mn1 := mem_cyc 2 81 1523291 270 (by decide +kernel) (by norm_num) (by norm_num) n1
  have mn2 := mem_cyc 2 81 1523291 270 (by decide +kernel) (by norm_num) (by norm_num) n2
  have z1 : 2 ^ n1 % 16 = 0 := by
    have := pow_mod_zero 2 4 n1 h1
    norm_num at this ⊢; exact this
  have z2 : 2 ^ n2 % 16 = 0 := by
    have := pow_mod_zero 2 4 n2 h2
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 16 1523291 60 (by decide +kernel) (by norm_num) (by norm_num) m1
  have mm2 := mem_cyc 3 16 1523291 60 (by decide +kernel) (by norm_num) (by norm_num) m2
  have w1 : 3 ^ m1 % 81 = 0 := by
    have := pow_mod_zero 3 4 m1 g1
    norm_num at this ⊢; exact this
  have w2 : 3 ^ m2 % 81 = 0 := by
    have := pow_mod_zero 3 4 m2 g2
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have c2 : (2 : ℤ) ^ n2 = ((2 ^ n2 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  have d2 : (3 : ℤ) ^ m2 = ((3 ^ m2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, c2, d1, d2] at h
  generalize 2 ^ n1 = x1 at *
  generalize 2 ^ n2 = x2 at *
  generalize 3 ^ m1 = y1 at *
  generalize 3 ^ m2 = y2 at *
  have E : (x1 + x2 + 0) % 1974185136 = (y1 + y2 + 276) % 1974185136 := by omega
  have E2 : (x1 + x2 + 0) % 16 = (y1 + y2 + 276) % 16 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + x2 + 0) % 81 = (y1 + y2 + 276) % 81 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + x2 + 0) % 1523291 = (y1 + y2 + 276) % 1523291 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res22 x1 x2 y1 y2 16 0 276 E2
  have R3 := res22 x1 x2 y1 y2 81 0 276 E3
  have RM := res22 x1 x2 y1 y2 1523291 0 276 EM
  rw [z1, z2] at R2
  rw [w1, w2] at R3
  have hA : (x1 % 81 + x2 % 81) % 81 = 33 := by clear * - R3; omega
  have hB : (y1 % 16 + y2 % 16 + 4) % 16 = 0 := by clear * - R2; omega
  have hC : (x1 % 1523291 + x2 % 1523291) % 1523291 = ((y1 % 1523291 + y2 % 1523291) % 1523291 + 276) % 1523291 := by
    generalize x1 % 1523291 = a1 at RM ⊢
    generalize x2 % 1523291 = a2 at RM ⊢
    generalize y1 % 1523291 = b1 at RM ⊢
    generalize y2 % 1523291 = b2 at RM ⊢
    clear * - RM
    omega
  have qA : x2 % 81 = (33 + 81 - x1 % 81) % 81 := by clear * - hA; omega
  have qB : y2 % 16 = (12 + 16 - y1 % 16) % 16 := by clear * - hB; omega
  have bA := sumClass_mem 1523291 81 (cyc 2 81 1523291 270) 33 (x1 % 81, x1 % 1523291) (x2 % 81, x2 % 1523291) mn1 mn2 qA (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bB := sumClass_mem 1523291 16 (cyc 3 16 1523291 60) 12 (y1 % 16, y1 % 1523291) (y2 % 16, y2 % 1523291) mm1 mm2 qB (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bC := testBit_rotM 1523291 (sumClass 1523291 16 (cyc 3 16 1523291 60) 12) 276 ((y2 % 1523291 + y1 % 1523291) % 1523291) (by norm_num) (Nat.mod_lt _ (by norm_num)) bB
  have idx : ((y2 % 1523291 + y1 % 1523291) % 1523291 + 276) % 1523291 = (x2 % 1523291 + x1 % 1523291) % 1523291 := by
    clear * - hC
    omega
  rw [idx] at bC
  have bA' : (sumClass 1523291 81 (cyc 2 81 1523291 270) 33).testBit ((x2 % 1523291 + x1 % 1523291) % 1523291) = true := bA
  have both : ((sumClass 1523291 81 (cyc 2 81 1523291 270) 33) &&& (rotM 1523291 (sumClass 1523291 16 (cyc 3 16 1523291 60) 12) 276)).testBit ((x2 % 1523291 + x1 % 1523291) % 1523291) = true := by
    rw [Nat.testBit_and, bA', bC]
    rfl
  rw [k2l2_tp276_1523291_notin] at both
  simp at both

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
lemma k2l2_tp252_1616797_notin :
    (sumClass 1616797 243 (cyc 2 243 1616797 324) 9) &&& (rotM 1616797 (sumClass 1616797 16 (cyc 3 16 1616797 324) 4) 252) = 0 := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- Two limits of `2^n`, two of `3^m`, `t = 252`, `M = 6286106736 = 16 * 1616797 * 243`. -/
theorem k2l2_tp252_1616797 (n1 n2 m1 m2 : ℕ) (h1 : 4 ≤ n1) (h2 : 4 ≤ n2) (g1 : 5 ≤ m1) (g2 : 5 ≤ m2) :
    ¬ ((6286106736 : ℤ) ∣ (2 : ℤ) ^ n1 + (2 : ℤ) ^ n2 - 3 ^ m1 - 3 ^ m2 - 252) := by
  intro h
  have mn1 := mem_cyc 2 243 1616797 324 (by decide +kernel) (by norm_num) (by norm_num) n1
  have mn2 := mem_cyc 2 243 1616797 324 (by decide +kernel) (by norm_num) (by norm_num) n2
  have z1 : 2 ^ n1 % 16 = 0 := by
    have := pow_mod_zero 2 4 n1 h1
    norm_num at this ⊢; exact this
  have z2 : 2 ^ n2 % 16 = 0 := by
    have := pow_mod_zero 2 4 n2 h2
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 16 1616797 324 (by decide +kernel) (by norm_num) (by norm_num) m1
  have mm2 := mem_cyc 3 16 1616797 324 (by decide +kernel) (by norm_num) (by norm_num) m2
  have w1 : 3 ^ m1 % 243 = 0 := by
    have := pow_mod_zero 3 5 m1 g1
    norm_num at this ⊢; exact this
  have w2 : 3 ^ m2 % 243 = 0 := by
    have := pow_mod_zero 3 5 m2 g2
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have c2 : (2 : ℤ) ^ n2 = ((2 ^ n2 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  have d2 : (3 : ℤ) ^ m2 = ((3 ^ m2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, c2, d1, d2] at h
  generalize 2 ^ n1 = x1 at *
  generalize 2 ^ n2 = x2 at *
  generalize 3 ^ m1 = y1 at *
  generalize 3 ^ m2 = y2 at *
  have E : (x1 + x2 + 0) % 6286106736 = (y1 + y2 + 252) % 6286106736 := by omega
  have E2 : (x1 + x2 + 0) % 16 = (y1 + y2 + 252) % 16 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + x2 + 0) % 243 = (y1 + y2 + 252) % 243 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + x2 + 0) % 1616797 = (y1 + y2 + 252) % 1616797 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res22 x1 x2 y1 y2 16 0 252 E2
  have R3 := res22 x1 x2 y1 y2 243 0 252 E3
  have RM := res22 x1 x2 y1 y2 1616797 0 252 EM
  rw [z1, z2] at R2
  rw [w1, w2] at R3
  have hA : (x1 % 243 + x2 % 243) % 243 = 9 := by clear * - R3; omega
  have hB : (y1 % 16 + y2 % 16 + 12) % 16 = 0 := by clear * - R2; omega
  have hC : (x1 % 1616797 + x2 % 1616797) % 1616797 = ((y1 % 1616797 + y2 % 1616797) % 1616797 + 252) % 1616797 := by
    generalize x1 % 1616797 = a1 at RM ⊢
    generalize x2 % 1616797 = a2 at RM ⊢
    generalize y1 % 1616797 = b1 at RM ⊢
    generalize y2 % 1616797 = b2 at RM ⊢
    clear * - RM
    omega
  have qA : x2 % 243 = (9 + 243 - x1 % 243) % 243 := by clear * - hA; omega
  have qB : y2 % 16 = (4 + 16 - y1 % 16) % 16 := by clear * - hB; omega
  have bA := sumClass_mem 1616797 243 (cyc 2 243 1616797 324) 9 (x1 % 243, x1 % 1616797) (x2 % 243, x2 % 1616797) mn1 mn2 qA (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bB := sumClass_mem 1616797 16 (cyc 3 16 1616797 324) 4 (y1 % 16, y1 % 1616797) (y2 % 16, y2 % 1616797) mm1 mm2 qB (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  have bC := testBit_rotM 1616797 (sumClass 1616797 16 (cyc 3 16 1616797 324) 4) 252 ((y2 % 1616797 + y1 % 1616797) % 1616797) (by norm_num) (Nat.mod_lt _ (by norm_num)) bB
  have idx : ((y2 % 1616797 + y1 % 1616797) % 1616797 + 252) % 1616797 = (x2 % 1616797 + x1 % 1616797) % 1616797 := by
    clear * - hC
    omega
  rw [idx] at bC
  have bA' : (sumClass 1616797 243 (cyc 2 243 1616797 324) 9).testBit ((x2 % 1616797 + x1 % 1616797) % 1616797) = true := bA
  have both : ((sumClass 1616797 243 (cyc 2 243 1616797 324) 9) &&& (rotM 1616797 (sumClass 1616797 16 (cyc 3 16 1616797 324) 4) 252)).testBit ((x2 % 1616797 + x1 % 1616797) % 1616797) = true := by
    rw [Nat.testBit_and, bA', bC]
    rfl
  rw [k2l2_tp252_1616797_notin] at both
  simp at both

end KLimits
end PVGFive
