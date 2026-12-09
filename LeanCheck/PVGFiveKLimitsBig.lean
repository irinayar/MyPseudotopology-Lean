import Mathlib
import LeanCheck.PVGFiveKLimits

/-!
# PVG IV: `t = -74` is excluded by `M' = 997291 = 19 * 52489` (one limit of `2^n`, two of `3^m`)

Here `v = 8`, `w = 1`, `q2 = 8`, `q3 = 3^9 = 19683` and `M = 8 * 19683 * 997291 = 157037430024`.  For `n >= 3` and
`m1, m2 >= 9` the modulus `M` does not divide `2^n - 3^m1 - 3^m2 + 74`.  The list check of `PVGFiveKLimits`
over all pairs of the `3^m`-list is too large for the kernel (it used 17 GB), so here the set of the sums
`b1 + b2 mod M'` of two entries of the `3^m`-list (even exponents: both residues modulo 8 must be `1`) is built as a
bit mask, a natural number with `M'` bits, by shifts and `or`; the kernel computes these with GMP.  The `2^n`
residue is `6085`, so the sum `b1 + b2` would have to be `6159` modulo `M'`, and that bit of the mask is `0`.
-/

namespace PVGFive
namespace KLimits

/-- Rotation of the `M` low bits of `x` by `s` places. -/
def rotM (M x s : ℕ) : ℕ := ((x <<< s) ||| (x >>> (M - s))) &&& (2 ^ M - 1)

lemma testBit_rotM (M x s k : ℕ) (hs : s < M) (hk : k < M) (hx : x.testBit k = true) :
    (rotM M x s).testBit ((k + s) % M) = true := by
  unfold rotM
  by_cases h : k + s < M
  · rw [Nat.mod_eq_of_lt h]
    simp [Nat.testBit_or, Nat.testBit_shiftLeft, h, hx]
  · have h' : (k + s) % M = k + s - M := by
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    have e : M - s + (k + s - M) = k := by omega
    have h2 : k + s - M < M := by omega
    rw [h']
    simp [Nat.testBit_or, Nat.testBit_shiftRight, h2, e, hx]

lemma foldl_or_testBit (f : ℕ → ℕ) (l : List ℕ) (acc i : ℕ)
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

/-- The bit mask of a list of residues. -/
def setOf (l : List ℕ) : ℕ := l.foldl (fun a b => a ||| (1 <<< b)) 0

lemma setOf_mem (l : List ℕ) (b : ℕ) (hb : b ∈ l) : (setOf l).testBit b = true :=
  foldl_or_testBit (fun b => 1 <<< b) l 0 b (Or.inr ⟨b, hb, by simp [Nat.testBit_shiftLeft]⟩)

/-- The bit mask of the sums `b1 + b2 mod M` of two entries of `l`. -/
def sumSet (M : ℕ) (l : List ℕ) : ℕ := l.foldl (fun a b => a ||| rotM M (setOf l) b) 0

lemma sumSet_mem (M : ℕ) (l : List ℕ) (b1 b2 : ℕ) (h1 : b1 ∈ l) (h2 : b2 ∈ l) (hb1 : b1 < M) (hb2 : b2 < M) :
    (sumSet M l).testBit ((b2 + b1) % M) = true :=
  foldl_or_testBit (fun b => rotM M (setOf l) b) l 0 _
    (Or.inr ⟨b1, h1, testBit_rotM M (setOf l) b1 b2 hb1 hb2 (setOf_mem l b2 h2)⟩)

/-- The `3^m` residues (modulo 8, modulo `M'`) with the class `1` modulo 8 (even exponents). -/
def LBd : List (ℕ × ℕ) := (cyc 3 8 997291 4374).filter (fun b => b.1 == 1)

def LBv : List ℕ := LBd.map Prod.snd

/-- The `2^n` residues (modulo `3^9`, modulo `M'`) with the class `19609` modulo `3^9`. -/
def LAf : List (ℕ × ℕ) := (cyc 2 19683 997291 13122).filter (fun a => a.1 == 19609)

set_option maxRecDepth 100000 in
lemma LAf_eq : LAf = [(19609, 6085)] := by decide +kernel

set_option maxRecDepth 100000 in
lemma cls3 : ∀ b ∈ cyc 3 8 997291 4374, b.1 = 1 ∨ b.1 = 3 := by decide +kernel

set_option maxRecDepth 100000 in
lemma notin : (sumSet 997291 LBv).testBit 6159 = false := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem k1l2_tm74_997291 (n1 : ℕ) (m1 : ℕ) (m2 : ℕ) (h1 : 3 ≤ n1) (g1 : 9 ≤ m1) (g2 : 9 ≤ m2) :
    ¬ ((157037430024 : ℤ) ∣ (2 : ℤ) ^ n1 - 3 ^ m1 - 3 ^ m2 - (-74)) := by
  intro h
  have mn1 := mem_cyc 2 19683 997291 13122 (by decide +kernel) (by norm_num) (by norm_num) n1
  have z1 : 2 ^ n1 % 8 = 0 := by
    have := pow_mod_zero 2 3 n1 h1
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 8 997291 4374 (by decide +kernel) (by norm_num) (by norm_num) m1
  have w1 : 3 ^ m1 % 19683 = 0 := by
    have := pow_mod_zero 3 9 m1 g1
    norm_num at this ⊢; exact this
  have mm2 := mem_cyc 3 8 997291 4374 (by decide +kernel) (by norm_num) (by norm_num) m2
  have w2 : 3 ^ m2 % 19683 = 0 := by
    have := pow_mod_zero 3 9 m2 g2
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  have d2 : (3 : ℤ) ^ m2 = ((3 ^ m2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, d1, d2] at h
  generalize 2 ^ n1 = x1 at *
  generalize 3 ^ m1 = y1 at *
  generalize 3 ^ m2 = y2 at *
  have E : (x1 + 74) % 157037430024 = (y1 + y2 + 0) % 157037430024 := by omega
  have E2 : (x1 + 74) % 8 = (y1 + y2 + 0) % 8 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + 74) % 19683 = (y1 + y2 + 0) % 19683 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + 74) % 997291 = (y1 + y2 + 0) % 997291 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res12 x1 y1 y2 8 74 0 E2
  have R3 := res12 x1 y1 y2 19683 74 0 E3
  have RM := res12 x1 y1 y2 997291 74 0 EM
  rw [z1] at R2
  rw [w1, w2] at R3
  have hA : x1 % 19683 = 19609 := by clear * - R3; omega
  have hB : (y1 % 8 + y2 % 8 + 6) % 8 = 0 := by clear * - R2; omega
  have hC : x1 % 997291 = (y1 % 997291 + y2 % 997291 + 997217) % 997291 := by
    have ha : x1 % 997291 < 997291 := Nat.mod_lt _ (by norm_num)
    generalize x1 % 997291 = a1 at RM ha ⊢
    generalize y1 % 997291 = b1 at RM ⊢
    generalize y2 % 997291 = b2 at RM ⊢
    clear * - RM ha
    omega
  have e1 : y1 % 8 = 1 ∧ y2 % 8 = 1 := by
    have h1 := cls3 _ mm1
    have h2 := cls3 _ mm2
    simp only at h1 h2
    clear * - h1 h2 hB
    omega
  have mA : (x1 % 19683, x1 % 997291) ∈ LAf := List.mem_filter.mpr ⟨mn1, by simp [hA]⟩
  rw [LAf_eq] at mA
  have ha0 : x1 % 997291 = 6085 := by
    simp at mA
    exact mA.2
  have hs : (y1 % 997291 + y2 % 997291) % 997291 = 6159 := by
    clear * - hC ha0
    generalize y1 % 997291 = b1 at hC ⊢
    generalize y2 % 997291 = b2 at hC ⊢
    generalize x1 % 997291 = a at hC ha0 ⊢
    omega
  have mb1 : y1 % 997291 ∈ LBv := List.mem_map.mpr ⟨(y1 % 8, y1 % 997291), List.mem_filter.mpr ⟨mm1, by simp [e1.1]⟩, rfl⟩
  have mb2 : y2 % 997291 ∈ LBv := List.mem_map.mpr ⟨(y2 % 8, y2 % 997291), List.mem_filter.mpr ⟨mm2, by simp [e1.2]⟩, rfl⟩
  have s := sumSet_mem 997291 LBv (y1 % 997291) (y2 % 997291) mb1 mb2 (Nat.mod_lt _ (by norm_num)) (Nat.mod_lt _ (by norm_num))
  rw [Nat.add_comm, hs, notin] at s
  exact absurd s (by simp)


end KLimits
end PVGFive
