import LeanCheck.PVGThreeUpperGap
import Mathlib.NumberTheory.Pell

/-!
# PVGthree: quartics with a non-square leading coefficient that are not rigid

* `not_rig_pell`: if `A` is a positive non-square, `r ≠ 0`, and `L_k = (r k + s)^2 (A k^2 + 1) + c` for all
  large `k`, then `δ_k = 2^(-L_k)` is not rigid. The solutions of Pell's equation make `L_k - c` a square
  infinitely often. The family is due to a hand proof by ChatGPT.

Sequences are indexed from `0` in Lean; the polynomial is evaluated at `k + 1`.
-/

namespace PVG
namespace Three
open Two Q95 Lac

lemma pell_unbounded (A : ℤ) (hA0 : 0 < A) (hA : ¬ IsSquare A) :
    ∀ N : ℕ, ∃ t y : ℤ, (N : ℤ) < y ∧ 0 < t ∧ t ^ 2 = A * y ^ 2 + 1 := by
  obtain ⟨x, z, h, hz⟩ := Pell.exists_of_not_isSquare hA0 hA
  obtain ⟨u, hu⟩ : ∃ u : ℤ, u = |x| := ⟨_, rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : ℤ, v = |z| := ⟨_, rfl⟩
  have huv : u ^ 2 = A * v ^ 2 + 1 := by
    rw [hu, hv, sq_abs, sq_abs]
    omega
  have hv1 : 1 ≤ v := by
    rw [hv]
    exact Int.one_le_abs hz
  have hu1 : 1 ≤ u := by
    have h0 : 0 ≤ u := hu ▸ abs_nonneg x
    rcases h0.lt_or_eq with h1 | h1
    · omega
    · exfalso
      rw [← h1] at huv
      have : 0 ≤ A * v ^ 2 := mul_nonneg hA0.le (sq_nonneg v)
      omega
  intro N
  induction N with
  | zero => exact ⟨u, v, by omega, by omega, huv⟩
  | succ N ih =>
    obtain ⟨t, y, hy, ht, e⟩ := ih
    have hy0 : 0 ≤ y := le_trans (Int.natCast_nonneg N) hy.le
    have h1 : y * 1 ≤ y * u := mul_le_mul_of_nonneg_left hu1 hy0
    have h2 : 1 * 1 ≤ t * v := mul_le_mul (by omega) hv1 (by norm_num) ht.le
    refine ⟨t * u + A * y * v, y * u + t * v, by push_cast; omega, ?_, ?_⟩
    · have h3 : 0 < t * u := mul_pos ht (by omega)
      have h4 : 0 ≤ A * y * v := mul_nonneg (mul_nonneg hA0.le hy0) (by omega)
      omega
    · have key : (t * u + A * y * v) ^ 2 - A * (y * u + t * v) ^ 2
          = (t ^ 2 - A * y ^ 2) * (u ^ 2 - A * v ^ 2) := by ring
      have e1 : t ^ 2 - A * y ^ 2 = 1 := by omega
      have e2 : u ^ 2 - A * v ^ 2 = 1 := by omega
      rw [e1, e2, one_mul] at key
      omega

/-- **A non-rigid family with a non-square leading coefficient.** -/
theorem not_rig_pell (L : ℕ → ℕ) (hL : StrictMono L) (A : ℤ) (hA0 : 0 < A) (hA : ¬ IsSquare A)
    (r s c : ℤ) (hr : r ≠ 0) (k0 : ℕ)
    (hk : ∀ k, k0 ≤ k → (L k : ℤ) = (r * ((k : ℤ) + 1) + s) ^ 2 * (A * ((k : ℤ) + 1) ^ 2 + 1) + c) :
    ¬ Rig (dyseq L) := by
  have hgaps : ∀ G : ℕ, ∃ k, L k + G ≤ L (k + 1) := by
    obtain ⟨K1, hK1⟩ : ∃ K1, K1 = k0 + 2 * s.natAbs + 2 * c.natAbs + 2 := ⟨_, rfl⟩
    refine gaps_unbounded_of_pow L (8 + K1 ^ 4) fun k => ?_
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    have hLpos : 1 ≤ L k := le_trans h0 hL.le_apply
    rcases lt_or_ge k K1 with h | h
    · refine le_trans (Nat.pow_le_pow_left h.le 4) ?_
      exact le_trans (Nat.le_mul_of_pos_right _ hLpos) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    · have h1 : k ^ 4 ≤ 8 * L k := by
        have e := hk k (by omega)
        obtain ⟨y, hy⟩ : ∃ y : ℤ, y = (k : ℤ) + 1 := ⟨_, rfl⟩
        rw [← hy] at e
        have hys : 2 * (s.natAbs : ℤ) + 2 * (c.natAbs : ℤ) + 2 ≤ y := by
          rw [hy]
          omega
        have hry : y ≤ |r * y| := by
          rw [abs_mul, abs_of_nonneg (by omega : 0 ≤ y)]
          have := mul_le_mul_of_nonneg_right (Int.one_le_abs hr) (by omega : 0 ≤ y)
          rwa [one_mul] at this
        have habs : y ≤ 2 * |r * y + s| := by
          have h2 : |r * y| - |s| ≤ |r * y + s| := by
            have := abs_sub_abs_le_abs_add (r * y) s
            omega
          have h3 : |s| = (s.natAbs : ℤ) := Int.abs_eq_natAbs s
          omega
        have hsq : y ^ 2 ≤ 4 * (r * y + s) ^ 2 := by
          have := pow_le_pow_left₀ (by omega : 0 ≤ y) habs 2
          rwa [mul_pow, sq_abs, show (2 : ℤ) ^ 2 = 4 by norm_num] at this
        have hAy : y ^ 2 ≤ A * y ^ 2 + 1 := by
          have := mul_le_mul_of_nonneg_right (by omega : 1 ≤ A) (sq_nonneg y)
          omega
        have h4 : y ^ 2 * y ^ 2 ≤ (4 * (r * y + s) ^ 2) * (A * y ^ 2 + 1) :=
          mul_le_mul hsq hAy (sq_nonneg y) (by positivity)
        have e4 : (4 * (r * y + s) ^ 2) * (A * y ^ 2 + 1) = 4 * ((r * y + s) ^ 2 * (A * y ^ 2 + 1)) := by ring
        have e5 : y ^ 2 * y ^ 2 = y ^ 4 := by ring
        have h5 : 4 * y ≤ y ^ 4 := by
          have h8 : (2 : ℤ) ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ (by norm_num) (by omega) 3
          have h9 : 4 * y ≤ y ^ 3 * y := mul_le_mul_of_nonneg_right (by omega) (by omega)
          have e9 : y ^ 3 * y = y ^ 4 := by ring
          omega
        have hc : -(c.natAbs : ℤ) ≤ c := by omega
        have h6 : y ^ 4 ≤ 8 * (L k : ℤ) := by omega
        have h7 : (k : ℤ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (Int.natCast_nonneg k) (by omega) 4
        exact_mod_cast h7.trans h6
      exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  refine not_rig_of_infinite_shifted_squares L hL hgaps (-c) ?_
  refine Set.infinite_of_forall_exists_gt fun a => ?_
  obtain ⟨t, y, hy, -, e⟩ := pell_unbounded A hA0 hA (a + k0 + 1)
  obtain ⟨k, hky⟩ : ∃ k : ℕ, (k : ℤ) + 1 = y := ⟨(y - 1).toNat, by omega⟩
  have hak : a < k := by omega
  refine ⟨k, ⟨((r * y + s) * t).natAbs, ?_⟩, hak⟩
  rw [hk k (by omega), hky, Int.natAbs_sq, mul_pow, e]
  ring

end Three
end PVG
