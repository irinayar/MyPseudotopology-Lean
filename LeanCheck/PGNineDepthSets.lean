import Mathlib

/-!
# PGnine, Remark `rem:depthsets`: elementary steps

* `count_floor_steps`: for `0 ≤ a ≤ 1`, the number of `n < N` with `⌊a n⌋ < ⌊a (n+1)⌋` is `⌊a N⌋`;
* `block_shift`, `block_shift_top`: shifts of the trimmed blocks `[h, g+1-k]`;
* `interior_shift`: shifts of the interior blocks `[h+r, g-r]` by `|a| ≤ r`;
* `log_ratio`: if `(r+1) x ≤ y` and `0 ≤ x` then `r/(r+1) · y ≤ y - x`.
-/

namespace PG
namespace NineDepthSets

theorem floor_step (a x : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ⌊x⌋ ≤ ⌊x + a⌋ ∧ ⌊x + a⌋ ≤ ⌊x⌋ + 1 := by
  constructor
  · exact Int.floor_mono (by linarith)
  · have := Int.floor_mono (show x + a ≤ x + 1 by linarith)
    rwa [Int.floor_add_one] at this

theorem count_floor_steps (a : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) (N : ℕ) :
    (((Finset.range N).filter (fun n : ℕ => ⌊a * n⌋ < ⌊a * (n + 1)⌋)).card : ℤ) = ⌊a * N⌋ := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    have hs := floor_step a (a * N) h0 h1
    have e : a * ((N : ℝ) + 1) = a * N + a := by ring
    push_cast
    rw [e]
    split_ifs with h
    · rw [Finset.card_insert_of_notMem (by simp), Nat.cast_add, ih]
      push_cast; omega
    · rw [ih]
      omega

theorem block_shift (h g k n a : ℕ) (hn1 : h ≤ n) (hn2 : n + k ≤ g + 1) (ha : a < k) :
    h ≤ n + a ∧ n + a ≤ g := by omega

theorem block_shift_top (g k : ℕ) (hk : k ≤ g + 1) : (g + 1 - k) + k = g + 1 := by omega

theorem interior_shift (h g r n a : ℤ) (hn1 : h + r ≤ n) (hn2 : n ≤ g - r) (ha : |a| ≤ r) :
    h ≤ n + a ∧ n + a ≤ g := by
  have := abs_le.mp ha
  constructor <;> linarith [this.1, this.2]

theorem log_ratio (r x y : ℝ) (hr : 0 ≤ r) (_hx : 0 ≤ x) (h : (r + 1) * x ≤ y) :
    r / (r + 1) * y ≤ y - x := by
  have hr1 : 0 < r + 1 := by linarith
  rw [div_mul_eq_mul_div, div_le_iff₀ hr1]
  nlinarith

end NineDepthSets
end PG
