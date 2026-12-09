import LeanCheck.ThreePrimesEliminationM71

/-!
# ThreePrimesFullWindowM72: the full witness-free window of a pair of levels (ThreePrimesIII, 3.15)

Claude, Tuesday 2026-12-08 (Phoenix).

* `full_window`: if `0 < r`, `r u ≤ 1 - r`, then every `y` with `r q ≤ y ≤ (1 - r) u q` lies in a dead
  zone of the level `q` (of some order) or in the dead zone of order `0` of the level `u q`.
* `full_window_ext`: if moreover `i + r ≤ (1 - r) u` for a natural number `i`, the same holds for every
  `y` with `r q ≤ y ≤ (i + 1 - r) q` (the window continues to the end of the zone of order `i` of `q`).
* `window_ratio`: with `K r ≤ (1 - r) u`, the whole window `[r q, K r q]` is covered so.

Together with M71 (`dead_zone`, `zone_cover`, `candidate_identity`, the graph step) this is the
statement behind the full-window paragraph and Table 9 of ThreePrimesIII.  Not in Lean: the certified
numerical enclosures of `u` (window_ratio.py).  No `sorry`, no new axiom.
-/

namespace ThreePrimesFullWindowM72

open ThreePrimesEliminationM71

theorem full_window {q r u y : ℝ} (hq : 0 < q) (_hr0 : 0 < r) (hr1 : r < 1)
    (hu : r * u ≤ 1 - r) (hy1 : r * q ≤ y) (hy2 : y ≤ (1 - r) * u * q) :
    (∀ n : ℤ, r * q ≤ |y - n * q|) ∨ (∀ n : ℤ, r * (u * q) ≤ |y - n * (u * q)|) := by
  by_cases hdead : ∀ n : ℤ, r * q ≤ |y - n * q|
  · exact Or.inl hdead
  right
  push Not at hdead
  obtain ⟨n, hn⟩ := hdead
  have hlt := (abs_lt.mp hn)
  -- the multiple `n q` close to `y` has `n ≥ 1`
  have hn1 : (1 : ℝ) ≤ n := by
    by_contra hcon
    push Not at hcon
    have hn0 : n ≤ 0 := by
      have : (n : ℝ) < 1 := hcon
      exact_mod_cast (show n < 1 by exact_mod_cast this) |> Int.lt_add_one_iff.mp
    have : (n : ℝ) ≤ 0 := by exact_mod_cast hn0
    have : (n : ℝ) * q ≤ 0 := mul_nonpos_of_nonpos_of_nonneg this hq.le
    linarith [hlt.2]
  have hy3 : (1 - r) * q < y := by
    have : (1 : ℝ) * q ≤ (n : ℝ) * q := mul_le_mul_of_nonneg_right hn1 hq.le
    linarith [hlt.1]
  have hupos : 0 < u := by
    by_contra h
    push Not at h
    have : (1 - r) * u * q ≤ 0 := by
      have h1 : (1 - r) * u ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by linarith) h
      exact mul_nonpos_of_nonpos_of_nonneg h1 hq.le
    nlinarith
  have huq : 0 < u * q := mul_pos hupos hq
  have c1 : (((0 : ℕ) : ℝ) + r) * (u * q) ≤ y := by
    have : r * u * q ≤ (1 - r) * q := mul_le_mul_of_nonneg_right hu hq.le
    push_cast
    nlinarith
  have c2 : y ≤ (((0 : ℕ) : ℝ) + 1 - r) * (u * q) := by
    push_cast
    nlinarith
  exact dead_zone huq c1 c2

theorem full_window_ext {q r u y : ℝ} {i : ℕ} (hq : 0 < q) (hr0 : 0 < r) (hr1 : r < 1)
    (hu : r * u ≤ 1 - r) (hi : (i : ℝ) + r ≤ (1 - r) * u)
    (hy1 : r * q ≤ y) (hy2 : y ≤ ((i : ℝ) + 1 - r) * q) :
    (∀ n : ℤ, r * q ≤ |y - n * q|) ∨ (∀ n : ℤ, r * (u * q) ≤ |y - n * (u * q)|) := by
  by_cases h : y ≤ (1 - r) * u * q
  · exact full_window hq hr0 hr1 hu hy1 h
  · left
    push Not at h
    have : ((i : ℝ) + r) * q ≤ (1 - r) * u * q := mul_le_mul_of_nonneg_right hi hq.le
    exact dead_zone hq (by linarith) hy2

theorem window_ratio {q r u K y : ℝ} (hq : 0 < q) (hr0 : 0 < r) (hr1 : r < 1)
    (hu : r * u ≤ 1 - r) (hK : K * r ≤ (1 - r) * u)
    (hy1 : r * q ≤ y) (hy2 : y ≤ K * (r * q)) :
    (∀ n : ℤ, r * q ≤ |y - n * q|) ∨ (∀ n : ℤ, r * (u * q) ≤ |y - n * (u * q)|) := by
  have : K * (r * q) ≤ (1 - r) * u * q := by
    have := mul_le_mul_of_nonneg_right hK hq.le
    nlinarith
  exact full_window hq hr0 hr1 hu hy1 (hy2.trans this)

end ThreePrimesFullWindowM72
