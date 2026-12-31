import Mathlib

/-!
# PGnine, Remark `rem:weightedmetric`(7),(8): doubling tail and the Walsh step

(7) If every band `(r/2^{j+1}, r/2^j]` has at most `M` coordinates, the coordinates of
weight at most `r/2^k` weigh at most `∑_j M r 2^{-(k+j)} ≤ 2 M r 2^{-k}` (`tail_le`), and this
is at most `r/2` once `4M ≤ 2^k` (`tail_half`).
(8) Enflo's inequality on the cube, coefficientwise: odd Walsh degrees `|S| ≥ 1` give
`∑_S [|S| odd] 4 a_S ≤ ∑_S 4 |S| a_S` for `a_S ≥ 0` (`walsh_le`).
-/

namespace PG
namespace NineDoubling

theorem tail_le (M r : ℝ) (hM : 0 ≤ M) (hr : 0 ≤ r) (k n : ℕ) :
    ∑ j ∈ Finset.range n, M * r * (1 / 2 : ℝ) ^ (k + j) ≤ 2 * M * r * (1 / 2 : ℝ) ^ k := by
  have hg : ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j ≤ 2 := by
    have := sum_geometric_two_le n
    simpa [one_div] using this
  have hc : 0 ≤ M * r * (1 / 2 : ℝ) ^ k := by positivity
  calc ∑ j ∈ Finset.range n, M * r * (1 / 2 : ℝ) ^ (k + j)
      = M * r * (1 / 2 : ℝ) ^ k * ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_; rw [pow_add]; ring
    _ ≤ M * r * (1 / 2 : ℝ) ^ k * 2 := mul_le_mul_of_nonneg_left hg hc
    _ = 2 * M * r * (1 / 2 : ℝ) ^ k := by ring

theorem tail_half (M r : ℝ) (hr : 0 ≤ r) (k : ℕ) (h : 4 * M ≤ 2 ^ k) :
    2 * M * r * (1 / 2 : ℝ) ^ k ≤ r / 2 := by
  have h2 : (0 : ℝ) < 2 ^ k := by positivity
  have : 2 * M * (1 / 2 : ℝ) ^ k ≤ 1 / 2 := by
    rw [one_div_pow, ← div_eq_mul_one_div, div_le_iff₀ h2]; linarith
  nlinarith

theorem walsh_le {ι : Type*} (s : Finset ι) (deg : ι → ℕ) (a : ι → ℝ) (ha : ∀ i, 0 ≤ a i) :
    ∑ i ∈ s, (if Odd (deg i) then 4 * a i else 0) ≤ ∑ i ∈ s, 4 * (deg i : ℝ) * a i := by
  refine Finset.sum_le_sum fun i _ => ?_
  split_ifs with h
  · have : (1 : ℝ) ≤ deg i := by
      have := h.pos; exact_mod_cast this
    nlinarith [ha i]
  · have := ha i; positivity

end NineDoubling
end PG
