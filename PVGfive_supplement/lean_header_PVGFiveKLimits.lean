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

