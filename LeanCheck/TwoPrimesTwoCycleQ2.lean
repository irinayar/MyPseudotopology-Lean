import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination

/-!
# TwoPrimesCollatz: the prime factors of `d = |2^L − q²|` for odd `L`

* `prime_factor_mod_eight`: let `p ≠ 2` be a prime, `L = 2k + 1`, and `p ∣ q² − 2^L` (in `ℤ`). Then `p % 8 = 1` or `p % 8 = 7`: `2` is a square modulo `p`, since `2 · (2^k)² = q²`.

Used in the draft TwoPrimesCollatz: every odd prime factor of `d = |2^L − q²|` is `≡ ±1 (mod 8)`. (The same statement for the prime factors of `2^c − 1`, `c` odd, uses that the order of `2` is odd; not formalized.)
No cited theorem beyond the supplementary law of quadratic reciprocity of Mathlib.
-/

namespace TwoPrimesTwoCycleQ2

theorem prime_factor_mod_eight (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) (q : ℤ) (k : ℕ)
    (h : (p : ℤ) ∣ q ^ 2 - 2 ^ (2 * k + 1)) : p % 8 = 1 ∨ p % 8 = 7 := by
  have h2 : ((q : ZMod p)) ^ 2 = 2 * ((2 : ZMod p) ^ k) ^ 2 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
    push_cast at this
    have e : (2 : ZMod p) ^ (2 * k + 1) = 2 * ((2 : ZMod p) ^ k) ^ 2 := by ring
    rw [e] at this
    linear_combination this
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    apply hp
    have h1 : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h0
    rw [CharP.cast_eq_zero_iff (ZMod p) p] at h1
    exact ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h1)
  have hk : ((2 : ZMod p) ^ k) ≠ 0 := pow_ne_zero k h2ne
  have hsq : IsSquare (2 : ZMod p) := by
    refine ⟨(q : ZMod p) * ((2 : ZMod p) ^ k)⁻¹, ?_⟩
    field_simp
    first | linear_combination h2 | linear_combination (-1 : ZMod p) * h2
  exact (ZMod.exists_sq_eq_two_iff hp).mp hsq

end TwoPrimesTwoCycleQ2
