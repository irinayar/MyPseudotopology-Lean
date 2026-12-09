import Mathlib

/-!
# PVG IV: exclusions for k limits of `2^n` and l limits of `3^m` (Remark `rem:klimits`)

Each theorem says: for all exponents `n_i ≥ w+2` and `m_j ≥ v+1` the modulus
`M = 2^(w+2) * M' * 3^(v+1)` does not divide `sum 2^(n_i) - sum 3^(m_j) - t`.
So the character `x ↦ x/M` keeps every such sum at distance at least `1/M` from `t` modulo `1`.
(The translation into the Bohr topology is in the article and is not formalized.)

Cases: three limits of `2^n` and one of `3^m` (`M' = 4369`, `t = -75, -25, 95`), and one limit of `2^n`
and two of `3^m` (`M' = 6031, 6481, 19927`, `t = -98, -68, 52`).  The last value `t = -74` of that pattern is
excluded by `M' = 997291 = 19 * 52489`; that case is confirmed by the direct Python test only (see the supplement),
because the list check over `4374^2` pairs is too large for `decide +kernel` in this form.

Proof pattern: `2^n` is periodic modulo `q3 * M'` and `3^m` modulo `q2 * M'`
(`q2 = 2^(w+2)`, `q3 = 3^(v+1)`).  The residues over one period are written as lists of pairs
(residue modulo `q`, residue modulo `M'`), and the finite check over these lists is `decide +kernel`.
-/

namespace PVGFive
namespace KLimits

/-- The pairs `(g^i mod d, g^i mod e)` for `i < P`. -/
def cyc (g d e P : ℕ) : List (ℕ × ℕ) := (List.range P).map (fun i => (g ^ i % d, g ^ i % e))

/-- Every power `g^n` has its pair of residues in `cyc g d e P`, when `g^P ≡ 1 (mod d*e)`. -/
lemma mem_cyc (g d e P : ℕ) (hP : g ^ P % (d * e) = 1) (hQ : 1 < d * e) (hP0 : 0 < P) (n : ℕ) :
    (g ^ n % d, g ^ n % e) ∈ cyc g d e P := by
  have key : g ^ n % (d * e) = g ^ (n % P) % (d * e) := by
    conv_lhs => rw [← Nat.div_add_mod n P, pow_add, pow_mul]
    rw [Nat.mul_mod, Nat.pow_mod, hP, one_pow, Nat.mod_eq_of_lt hQ, one_mul, Nat.mod_mod]
  have h1 : g ^ n % d = g ^ (n % P) % d := Nat.ModEq.of_dvd (dvd_mul_right d e) key
  have h2 : g ^ n % e = g ^ (n % P) % e := Nat.ModEq.of_dvd (dvd_mul_left e d) key
  exact List.mem_map.mpr ⟨n % P, List.mem_range.mpr (Nat.mod_lt _ hP0), by rw [h1, h2]⟩

lemma pow_mod_zero (g a n : ℕ) (hn : a ≤ n) : g ^ n % g ^ a = 0 :=
  Nat.mod_eq_zero_of_dvd (pow_dvd_pow g hn)

/-- Reduce the three `x`-terms and the `y`-term of a congruence modulo `m` to their residues. -/
lemma res31 (x1 x2 x3 y m tn tp : ℕ) (E : (x1 + x2 + x3 + tn) % m = (y + tp) % m) :
    ((x1 % m + x2 % m + x3 % m) + tn) % m = (y % m + tp) % m := by
  have E' : Nat.ModEq m (x1 + x2 + x3 + tn) (y + tp) := E
  have h1 : Nat.ModEq m (x1 + x2 + x3 + tn) (x1 % m + x2 % m + x3 % m + tn) :=
    ((((Nat.mod_modEq x1 m).symm.add (Nat.mod_modEq x2 m).symm).add (Nat.mod_modEq x3 m).symm).add_right tn)
  have h2 : Nat.ModEq m (y + tp) (y % m + tp) := (Nat.mod_modEq y m).symm.add_right tp
  exact h1.symm.trans (E'.trans h2)

/-- The same for one `x`-term and two `y`-terms. -/
lemma res12 (x1 y1 y2 m tn tp : ℕ) (E : (x1 + tn) % m = (y1 + y2 + tp) % m) :
    (x1 % m + tn) % m = (y1 % m + y2 % m + tp) % m := by
  have E' : Nat.ModEq m (x1 + tn) (y1 + y2 + tp) := E
  have h1 : Nat.ModEq m (x1 + tn) (x1 % m + tn) := (Nat.mod_modEq x1 m).symm.add_right tn
  have h2 : Nat.ModEq m (y1 + y2 + tp) (y1 % m + y2 % m + tp) :=
    (((Nat.mod_modEq y1 m).symm.add (Nat.mod_modEq y2 m).symm).add_right tp)
  exact h1.symm.trans (E'.trans h2)

set_option maxRecDepth 100000 in
/-- 3 limits of `2^n`, 1 of `3^m`, `t = -75`, `M = 13421568 = 1024 * 4369 * 3`. -/
theorem k3l1_tm75_4369_chk :
    ∀ b ∈ cyc 3 1024 4369 256, (b.1 + 949) % 1024 = 0 →
    ∀ a1 ∈ cyc 2 3 4369 16, ∀ a2 ∈ cyc 2 3 4369 16, ∀ a3 ∈ cyc 2 3 4369 16,
    (a1.1 + a2.1 + a3.1) % 3 = 0 →
    (a1.2 + a2.2 + a3.2) % 4369 ≠ (b.2 + 4294) % 4369 := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem k3l1_tm75_4369 (n1 : ℕ) (n2 : ℕ) (n3 : ℕ) (m1 : ℕ) (h1 : 10 ≤ n1) (h2 : 10 ≤ n2) (h3 : 10 ≤ n3) (g1 : 1 ≤ m1) :
    ¬ ((13421568 : ℤ) ∣ (2 : ℤ) ^ n1 + (2 : ℤ) ^ n2 + (2 : ℤ) ^ n3 - 3 ^ m1 - (-75)) := by
  intro h
  have mn1 := mem_cyc 2 3 4369 16 (by decide +kernel) (by norm_num) (by norm_num) n1
  have z1 : 2 ^ n1 % 1024 = 0 := by
    have := pow_mod_zero 2 10 n1 h1
    norm_num at this ⊢; exact this
  have mn2 := mem_cyc 2 3 4369 16 (by decide +kernel) (by norm_num) (by norm_num) n2
  have z2 : 2 ^ n2 % 1024 = 0 := by
    have := pow_mod_zero 2 10 n2 h2
    norm_num at this ⊢; exact this
  have mn3 := mem_cyc 2 3 4369 16 (by decide +kernel) (by norm_num) (by norm_num) n3
  have z3 : 2 ^ n3 % 1024 = 0 := by
    have := pow_mod_zero 2 10 n3 h3
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 1024 4369 256 (by decide +kernel) (by norm_num) (by norm_num) m1
  have w1 : 3 ^ m1 % 3 = 0 := by
    have := pow_mod_zero 3 1 m1 g1
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have c2 : (2 : ℤ) ^ n2 = ((2 ^ n2 : ℕ) : ℤ) := by push_cast; ring
  have c3 : (2 : ℤ) ^ n3 = ((2 ^ n3 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, c2, c3, d1] at h
  generalize 2 ^ n1 = x1 at *
  generalize 2 ^ n2 = x2 at *
  generalize 2 ^ n3 = x3 at *
  generalize 3 ^ m1 = y1 at *
  have E : (x1 + x2 + x3 + 75) % 13421568 = (y1 + 0) % 13421568 := by omega
  have E2 : (x1 + x2 + x3 + 75) % 1024 = (y1 + 0) % 1024 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + x2 + x3 + 75) % 3 = (y1 + 0) % 3 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + x2 + x3 + 75) % 4369 = (y1 + 0) % 4369 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res31 x1 x2 x3 y1 1024 75 0 E2
  have R3 := res31 x1 x2 x3 y1 3 75 0 E3
  have RM := res31 x1 x2 x3 y1 4369 75 0 EM
  rw [z1, z2, z3] at R2
  rw [w1] at R3
  have hA : (y1 % 1024 + 949) % 1024 = 0 := by clear * - R2; omega
  have hB : (x1 % 3 + x2 % 3 + x3 % 3) % 3 = 0 := by clear * - R3; omega
  have hC : (x1 % 4369 + x2 % 4369 + x3 % 4369) % 4369 = (y1 % 4369 + 4294) % 4369 := by
    generalize x1 % 4369 = a1 at RM ⊢
    generalize x2 % 4369 = a2 at RM ⊢
    generalize x3 % 4369 = a3 at RM ⊢
    generalize y1 % 4369 = b1 at RM ⊢
    clear * - RM
    omega
  exact k3l1_tm75_4369_chk _ mm1 hA _ mn1 _ mn2 _ mn3 hB hC

set_option maxRecDepth 100000 in
/-- 3 limits of `2^n`, 1 of `3^m`, `t = -25`, `M = 13421568 = 1024 * 4369 * 3`. -/
theorem k3l1_tm25_4369_chk :
    ∀ b ∈ cyc 3 1024 4369 256, (b.1 + 999) % 1024 = 0 →
    ∀ a1 ∈ cyc 2 3 4369 16, ∀ a2 ∈ cyc 2 3 4369 16, ∀ a3 ∈ cyc 2 3 4369 16,
    (a1.1 + a2.1 + a3.1) % 3 = 2 →
    (a1.2 + a2.2 + a3.2) % 4369 ≠ (b.2 + 4344) % 4369 := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem k3l1_tm25_4369 (n1 : ℕ) (n2 : ℕ) (n3 : ℕ) (m1 : ℕ) (h1 : 10 ≤ n1) (h2 : 10 ≤ n2) (h3 : 10 ≤ n3) (g1 : 1 ≤ m1) :
    ¬ ((13421568 : ℤ) ∣ (2 : ℤ) ^ n1 + (2 : ℤ) ^ n2 + (2 : ℤ) ^ n3 - 3 ^ m1 - (-25)) := by
  intro h
  have mn1 := mem_cyc 2 3 4369 16 (by decide +kernel) (by norm_num) (by norm_num) n1
  have z1 : 2 ^ n1 % 1024 = 0 := by
    have := pow_mod_zero 2 10 n1 h1
    norm_num at this ⊢; exact this
  have mn2 := mem_cyc 2 3 4369 16 (by decide +kernel) (by norm_num) (by norm_num) n2
  have z2 : 2 ^ n2 % 1024 = 0 := by
    have := pow_mod_zero 2 10 n2 h2
    norm_num at this ⊢; exact this
  have mn3 := mem_cyc 2 3 4369 16 (by decide +kernel) (by norm_num) (by norm_num) n3
  have z3 : 2 ^ n3 % 1024 = 0 := by
    have := pow_mod_zero 2 10 n3 h3
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 1024 4369 256 (by decide +kernel) (by norm_num) (by norm_num) m1
  have w1 : 3 ^ m1 % 3 = 0 := by
    have := pow_mod_zero 3 1 m1 g1
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have c2 : (2 : ℤ) ^ n2 = ((2 ^ n2 : ℕ) : ℤ) := by push_cast; ring
  have c3 : (2 : ℤ) ^ n3 = ((2 ^ n3 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, c2, c3, d1] at h
  generalize 2 ^ n1 = x1 at *
  generalize 2 ^ n2 = x2 at *
  generalize 2 ^ n3 = x3 at *
  generalize 3 ^ m1 = y1 at *
  have E : (x1 + x2 + x3 + 25) % 13421568 = (y1 + 0) % 13421568 := by omega
  have E2 : (x1 + x2 + x3 + 25) % 1024 = (y1 + 0) % 1024 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + x2 + x3 + 25) % 3 = (y1 + 0) % 3 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + x2 + x3 + 25) % 4369 = (y1 + 0) % 4369 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res31 x1 x2 x3 y1 1024 25 0 E2
  have R3 := res31 x1 x2 x3 y1 3 25 0 E3
  have RM := res31 x1 x2 x3 y1 4369 25 0 EM
  rw [z1, z2, z3] at R2
  rw [w1] at R3
  have hA : (y1 % 1024 + 999) % 1024 = 0 := by clear * - R2; omega
  have hB : (x1 % 3 + x2 % 3 + x3 % 3) % 3 = 2 := by clear * - R3; omega
  have hC : (x1 % 4369 + x2 % 4369 + x3 % 4369) % 4369 = (y1 % 4369 + 4344) % 4369 := by
    generalize x1 % 4369 = a1 at RM ⊢
    generalize x2 % 4369 = a2 at RM ⊢
    generalize x3 % 4369 = a3 at RM ⊢
    generalize y1 % 4369 = b1 at RM ⊢
    clear * - RM
    omega
  exact k3l1_tm25_4369_chk _ mm1 hA _ mn1 _ mn2 _ mn3 hB hC

set_option maxRecDepth 100000 in
/-- 3 limits of `2^n`, 1 of `3^m`, `t = 95`, `M = 13421568 = 1024 * 4369 * 3`. -/
theorem k3l1_tp95_4369_chk :
    ∀ b ∈ cyc 3 1024 4369 256, (b.1 + 95) % 1024 = 0 →
    ∀ a1 ∈ cyc 2 3 4369 16, ∀ a2 ∈ cyc 2 3 4369 16, ∀ a3 ∈ cyc 2 3 4369 16,
    (a1.1 + a2.1 + a3.1) % 3 = 2 →
    (a1.2 + a2.2 + a3.2) % 4369 ≠ (b.2 + 95) % 4369 := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem k3l1_tp95_4369 (n1 : ℕ) (n2 : ℕ) (n3 : ℕ) (m1 : ℕ) (h1 : 10 ≤ n1) (h2 : 10 ≤ n2) (h3 : 10 ≤ n3) (g1 : 1 ≤ m1) :
    ¬ ((13421568 : ℤ) ∣ (2 : ℤ) ^ n1 + (2 : ℤ) ^ n2 + (2 : ℤ) ^ n3 - 3 ^ m1 - 95) := by
  intro h
  have mn1 := mem_cyc 2 3 4369 16 (by decide +kernel) (by norm_num) (by norm_num) n1
  have z1 : 2 ^ n1 % 1024 = 0 := by
    have := pow_mod_zero 2 10 n1 h1
    norm_num at this ⊢; exact this
  have mn2 := mem_cyc 2 3 4369 16 (by decide +kernel) (by norm_num) (by norm_num) n2
  have z2 : 2 ^ n2 % 1024 = 0 := by
    have := pow_mod_zero 2 10 n2 h2
    norm_num at this ⊢; exact this
  have mn3 := mem_cyc 2 3 4369 16 (by decide +kernel) (by norm_num) (by norm_num) n3
  have z3 : 2 ^ n3 % 1024 = 0 := by
    have := pow_mod_zero 2 10 n3 h3
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 1024 4369 256 (by decide +kernel) (by norm_num) (by norm_num) m1
  have w1 : 3 ^ m1 % 3 = 0 := by
    have := pow_mod_zero 3 1 m1 g1
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have c2 : (2 : ℤ) ^ n2 = ((2 ^ n2 : ℕ) : ℤ) := by push_cast; ring
  have c3 : (2 : ℤ) ^ n3 = ((2 ^ n3 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, c2, c3, d1] at h
  generalize 2 ^ n1 = x1 at *
  generalize 2 ^ n2 = x2 at *
  generalize 2 ^ n3 = x3 at *
  generalize 3 ^ m1 = y1 at *
  have E : (x1 + x2 + x3 + 0) % 13421568 = (y1 + 95) % 13421568 := by omega
  have E2 : (x1 + x2 + x3 + 0) % 1024 = (y1 + 95) % 1024 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + x2 + x3 + 0) % 3 = (y1 + 95) % 3 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + x2 + x3 + 0) % 4369 = (y1 + 95) % 4369 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res31 x1 x2 x3 y1 1024 0 95 E2
  have R3 := res31 x1 x2 x3 y1 3 0 95 E3
  have RM := res31 x1 x2 x3 y1 4369 0 95 EM
  rw [z1, z2, z3] at R2
  rw [w1] at R3
  have hA : (y1 % 1024 + 95) % 1024 = 0 := by clear * - R2; omega
  have hB : (x1 % 3 + x2 % 3 + x3 % 3) % 3 = 2 := by clear * - R3; omega
  have hC : (x1 % 4369 + x2 % 4369 + x3 % 4369) % 4369 = (y1 % 4369 + 95) % 4369 := by
    generalize x1 % 4369 = a1 at RM ⊢
    generalize x2 % 4369 = a2 at RM ⊢
    generalize x3 % 4369 = a3 at RM ⊢
    generalize y1 % 4369 = b1 at RM ⊢
    clear * - RM
    omega
  exact k3l1_tp95_4369_chk _ mm1 hA _ mn1 _ mn2 _ mn3 hB hC

set_option maxRecDepth 100000 in
/-- 1 limits of `2^n`, 2 of `3^m`, `t = -98`, `M = 23448528 = 16 * 6031 * 243`. -/
theorem k1l2_tm98_6031_chk :
    ∀ a ∈ cyc 2 243 6031 324, a.1 = 145 →
    ∀ b1 ∈ cyc 3 16 6031 324, ∀ b2 ∈ cyc 3 16 6031 324, (b1.1 + b2.1 + 14) % 16 = 0 →
    a.2 ≠ (b1.2 + b2.2 + 5933) % 6031 := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem k1l2_tm98_6031 (n1 : ℕ) (m1 : ℕ) (m2 : ℕ) (h1 : 4 ≤ n1) (g1 : 5 ≤ m1) (g2 : 5 ≤ m2) :
    ¬ ((23448528 : ℤ) ∣ (2 : ℤ) ^ n1 - 3 ^ m1 - 3 ^ m2 - (-98)) := by
  intro h
  have mn1 := mem_cyc 2 243 6031 324 (by decide +kernel) (by norm_num) (by norm_num) n1
  have z1 : 2 ^ n1 % 16 = 0 := by
    have := pow_mod_zero 2 4 n1 h1
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 16 6031 324 (by decide +kernel) (by norm_num) (by norm_num) m1
  have w1 : 3 ^ m1 % 243 = 0 := by
    have := pow_mod_zero 3 5 m1 g1
    norm_num at this ⊢; exact this
  have mm2 := mem_cyc 3 16 6031 324 (by decide +kernel) (by norm_num) (by norm_num) m2
  have w2 : 3 ^ m2 % 243 = 0 := by
    have := pow_mod_zero 3 5 m2 g2
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  have d2 : (3 : ℤ) ^ m2 = ((3 ^ m2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, d1, d2] at h
  generalize 2 ^ n1 = x1 at *
  generalize 3 ^ m1 = y1 at *
  generalize 3 ^ m2 = y2 at *
  have E : (x1 + 98) % 23448528 = (y1 + y2 + 0) % 23448528 := by omega
  have E2 : (x1 + 98) % 16 = (y1 + y2 + 0) % 16 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + 98) % 243 = (y1 + y2 + 0) % 243 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + 98) % 6031 = (y1 + y2 + 0) % 6031 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res12 x1 y1 y2 16 98 0 E2
  have R3 := res12 x1 y1 y2 243 98 0 E3
  have RM := res12 x1 y1 y2 6031 98 0 EM
  rw [z1] at R2
  rw [w1, w2] at R3
  have hA : x1 % 243 = 145 := by clear * - R3; omega
  have hB : (y1 % 16 + y2 % 16 + 14) % 16 = 0 := by clear * - R2; omega
  have hC : x1 % 6031 = (y1 % 6031 + y2 % 6031 + 5933) % 6031 := by
    have ha : x1 % 6031 < 6031 := Nat.mod_lt _ (by norm_num)
    generalize x1 % 6031 = a1 at RM ha ⊢
    generalize y1 % 6031 = b1 at RM ⊢
    generalize y2 % 6031 = b2 at RM ⊢
    clear * - RM ha
    omega
  exact k1l2_tm98_6031_chk _ mn1 hA _ mm1 _ mm2 hB hC

set_option maxRecDepth 100000 in
/-- 1 limits of `2^n`, 2 of `3^m`, `t = -68`, `M = 50396256 = 32 * 6481 * 243`. -/
theorem k1l2_tm68_6481_chk :
    ∀ a ∈ cyc 2 243 6481 810, a.1 = 175 →
    ∀ b1 ∈ cyc 3 32 6481 24, ∀ b2 ∈ cyc 3 32 6481 24, (b1.1 + b2.1 + 28) % 32 = 0 →
    a.2 ≠ (b1.2 + b2.2 + 6413) % 6481 := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem k1l2_tm68_6481 (n1 : ℕ) (m1 : ℕ) (m2 : ℕ) (h1 : 5 ≤ n1) (g1 : 5 ≤ m1) (g2 : 5 ≤ m2) :
    ¬ ((50396256 : ℤ) ∣ (2 : ℤ) ^ n1 - 3 ^ m1 - 3 ^ m2 - (-68)) := by
  intro h
  have mn1 := mem_cyc 2 243 6481 810 (by decide +kernel) (by norm_num) (by norm_num) n1
  have z1 : 2 ^ n1 % 32 = 0 := by
    have := pow_mod_zero 2 5 n1 h1
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 32 6481 24 (by decide +kernel) (by norm_num) (by norm_num) m1
  have w1 : 3 ^ m1 % 243 = 0 := by
    have := pow_mod_zero 3 5 m1 g1
    norm_num at this ⊢; exact this
  have mm2 := mem_cyc 3 32 6481 24 (by decide +kernel) (by norm_num) (by norm_num) m2
  have w2 : 3 ^ m2 % 243 = 0 := by
    have := pow_mod_zero 3 5 m2 g2
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  have d2 : (3 : ℤ) ^ m2 = ((3 ^ m2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, d1, d2] at h
  generalize 2 ^ n1 = x1 at *
  generalize 3 ^ m1 = y1 at *
  generalize 3 ^ m2 = y2 at *
  have E : (x1 + 68) % 50396256 = (y1 + y2 + 0) % 50396256 := by omega
  have E2 : (x1 + 68) % 32 = (y1 + y2 + 0) % 32 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + 68) % 243 = (y1 + y2 + 0) % 243 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + 68) % 6481 = (y1 + y2 + 0) % 6481 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res12 x1 y1 y2 32 68 0 E2
  have R3 := res12 x1 y1 y2 243 68 0 E3
  have RM := res12 x1 y1 y2 6481 68 0 EM
  rw [z1] at R2
  rw [w1, w2] at R3
  have hA : x1 % 243 = 175 := by clear * - R3; omega
  have hB : (y1 % 32 + y2 % 32 + 28) % 32 = 0 := by clear * - R2; omega
  have hC : x1 % 6481 = (y1 % 6481 + y2 % 6481 + 6413) % 6481 := by
    have ha : x1 % 6481 < 6481 := Nat.mod_lt _ (by norm_num)
    generalize x1 % 6481 = a1 at RM ha ⊢
    generalize y1 % 6481 = b1 at RM ⊢
    generalize y2 % 6481 = b2 at RM ⊢
    clear * - RM ha
    omega
  exact k1l2_tm68_6481_chk _ mn1 hA _ mm1 _ mm2 hB hC

set_option maxRecDepth 100000 in
/-- 1 limits of `2^n`, 2 of `3^m`, `t = 52`, `M = 116214264 = 8 * 19927 * 729`. -/
theorem k1l2_tp52_19927_chk :
    ∀ a ∈ cyc 2 729 19927 19926, a.1 = 52 →
    ∀ b1 ∈ cyc 3 8 19927 54, ∀ b2 ∈ cyc 3 8 19927 54, (b1.1 + b2.1 + 4) % 8 = 0 →
    a.2 ≠ (b1.2 + b2.2 + 52) % 19927 := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem k1l2_tp52_19927 (n1 : ℕ) (m1 : ℕ) (m2 : ℕ) (h1 : 3 ≤ n1) (g1 : 6 ≤ m1) (g2 : 6 ≤ m2) :
    ¬ ((116214264 : ℤ) ∣ (2 : ℤ) ^ n1 - 3 ^ m1 - 3 ^ m2 - 52) := by
  intro h
  have mn1 := mem_cyc 2 729 19927 19926 (by decide +kernel) (by norm_num) (by norm_num) n1
  have z1 : 2 ^ n1 % 8 = 0 := by
    have := pow_mod_zero 2 3 n1 h1
    norm_num at this ⊢; exact this
  have mm1 := mem_cyc 3 8 19927 54 (by decide +kernel) (by norm_num) (by norm_num) m1
  have w1 : 3 ^ m1 % 729 = 0 := by
    have := pow_mod_zero 3 6 m1 g1
    norm_num at this ⊢; exact this
  have mm2 := mem_cyc 3 8 19927 54 (by decide +kernel) (by norm_num) (by norm_num) m2
  have w2 : 3 ^ m2 % 729 = 0 := by
    have := pow_mod_zero 3 6 m2 g2
    norm_num at this ⊢; exact this
  have c1 : (2 : ℤ) ^ n1 = ((2 ^ n1 : ℕ) : ℤ) := by push_cast; ring
  have d1 : (3 : ℤ) ^ m1 = ((3 ^ m1 : ℕ) : ℤ) := by push_cast; ring
  have d2 : (3 : ℤ) ^ m2 = ((3 ^ m2 : ℕ) : ℤ) := by push_cast; ring
  rw [c1, d1, d2] at h
  generalize 2 ^ n1 = x1 at *
  generalize 3 ^ m1 = y1 at *
  generalize 3 ^ m2 = y2 at *
  have E : (x1 + 0) % 116214264 = (y1 + y2 + 52) % 116214264 := by omega
  have E2 : (x1 + 0) % 8 = (y1 + y2 + 52) % 8 := Nat.ModEq.of_dvd (by norm_num) E
  have E3 : (x1 + 0) % 729 = (y1 + y2 + 52) % 729 := Nat.ModEq.of_dvd (by norm_num) E
  have EM : (x1 + 0) % 19927 = (y1 + y2 + 52) % 19927 := Nat.ModEq.of_dvd (by norm_num) E
  have R2 := res12 x1 y1 y2 8 0 52 E2
  have R3 := res12 x1 y1 y2 729 0 52 E3
  have RM := res12 x1 y1 y2 19927 0 52 EM
  rw [z1] at R2
  rw [w1, w2] at R3
  have hA : x1 % 729 = 52 := by clear * - R3; omega
  have hB : (y1 % 8 + y2 % 8 + 4) % 8 = 0 := by clear * - R2; omega
  have hC : x1 % 19927 = (y1 % 19927 + y2 % 19927 + 52) % 19927 := by
    have ha : x1 % 19927 < 19927 := Nat.mod_lt _ (by norm_num)
    generalize x1 % 19927 = a1 at RM ha ⊢
    generalize y1 % 19927 = b1 at RM ⊢
    generalize y2 % 19927 = b2 at RM ⊢
    clear * - RM ha
    omega
  exact k1l2_tp52_19927_chk _ mn1 hA _ mm1 _ mm2 hB hC

end KLimits
end PVGFive
