import Mathlib
import LeanCheck.PVGFiveKLimitsBig

/-!
# PVG IV: exclusions for two limits of `2^n` and two of `3^m` by moduli of short period

Each theorem says: for `n1, n2 >= w+2` and `m1, m2 >= v+1` the modulus `M = 2^(w+2) * M' * 3^(v+1)` does not divide
`2^n1 + 2^n2 - 3^m1 - 3^m2 - t`.  Cases: `M' = 613273 = 31 * 73 * 271` and `M' = 4292911 = 7 * 613273` (both with
`v = 3`, `w = 2`), `t = -142` and `t = 276`.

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

end KLimits
end PVGFive
