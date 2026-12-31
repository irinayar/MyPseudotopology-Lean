import Mathlib

/-!
# TwoPrimesVIIIRankCover: the exceptions of the rank-`j` formula

Claude, Wednesday 2026-12-30 (Phoenix). For TwoPrimes VIII, Section 3, subsection
"The first corner decided by a pair": Theorems 3.14, 3.15, Lemma 3.16 and Theorem 3.17
(results of Codex, verified independently).

`P_D = {uv : 1 ≤ u, v ≤ D}`; the distinct `t` with `t, t+1 ∈ P_D` are ranked decreasingly.

* `pair_identity`, `amgm_four`: an extra pair written as `h(h-s)` and `(h-b)(h-c)` has
  `bc = rh + e` with `r = b+c-s`; and `4(h-b)(h-c) ≤ (2h-b-c)^2`.
* `group_step`, `sep_odd`, `sep_even`, `odd_group_value`, `U_sub_V`, `U_sub_xsq`,
  `odd_group_smallest`: the identities of the proof of Theorem 3.14 (products `(D-a)(D-c)`
  grouped by `s = a+c`).
* `last_exception`: at `D = n^2+1`, `D(D-2n+1) - (D-n)^2 = 1` (the last failure, and
  `J(D) = n` in Theorem 3.17).
* `not_sq_of_between`: an integer strictly between `k^2` and `(k+1)^2` is not a square.
* `odd_block_*`, `even_block_*`: the constructions of Lemma 3.16 for `H ≥ 38`
  (`b = m-a`, `c = m+d+a`), with the windows that give `⌊√T⌋ = z-1` (or `z`) and a nonsquare
  upper member, and the excluded signs with a square upper member.
* `rows`, `row_sound`, `cover_small`: the 15-row table of Lemma 3.16, each row an extra pair
  of the family `bc = h ± 1`, `b + c ≤ h`, and the covering lemma for `3 ≤ H ≤ 37`:
  `H - ⌊√T⌋ ≤ k` for every `k` with `k^2 ≥ 2H-1`, that is `H - ⌊√T⌋ ≤ ⌈√(2H-1)⌉`.

Not formalized: the wait estimates for `H ≥ 38` (checked numerically to `H = 120000`), the
assembly of Theorems 3.14 and 3.15, and the analytic part of Theorem 3.17.

No `sorry`, no new axiom.
-/

namespace TwoPrimesVIIIRankCover

/-! ## The reduction of an extra pair -/

theorem pair_identity (h b c s : ℤ) :
    (h - b) * (h - c) - h * (h - s) = b * c - (b + c - s) * h := by ring

/-- The lower and upper members of the family `bc = h ± 1` differ by `bc - h`. -/
theorem family_identity (h b c : ℤ) :
    (h - b) * (h - c) - h * (h - b - c + 1) = b * c - h := by ring

theorem amgm_four (h b c : ℤ) : 4 * ((h - b) * (h - c)) ≤ (2 * h - b - c) ^ 2 := by
  nlinarith [sq_nonneg (b - c)]

/-! ## Identities of the proof of the exact ranks -/

theorem group_step (D s a : ℤ) :
    (D - (a + 1)) * (D - s + (a + 1)) - (D - a) * (D - s + a) = s - 2 * a - 1 := by ring

theorem sep_odd (D k : ℤ) : D * (D - (2 * k - 1)) - (D - k) ^ 2 = D - k ^ 2 := by ring

theorem sep_even (D k : ℤ) : D * (D - 2 * k) - (D - k) * (D - k - 1) = D - k * (k + 1) := by
  ring

theorem odd_group_value (x b : ℤ) : (x + 1 + b) * (x - b) = x * (x + 1) - b * (b + 1) := by
  ring

theorem U_sub_V (D j b : ℤ) :
    D * (D - 2 * j + 2) - ((D - j) * (D - j + 1) - b * (b + 1)) = D - j ^ 2 + j + b * (b + 1) := by
  ring

theorem U_sub_xsq (D j : ℤ) : D * (D - 2 * j + 2) - (D - j) ^ 2 = 2 * D - j ^ 2 := by ring

theorem odd_group_smallest (D j : ℤ) :
    (D - j) * (D - j + 1) - (j - 1) * j = (D - j) ^ 2 + D - j ^ 2 := by ring

theorem last_exception_general (D n : ℤ) : D * (D - 2 * n + 1) - (D - n) ^ 2 = D - n ^ 2 := by
  ring

theorem last_exception (n : ℤ) :
    (n ^ 2 + 1) * (n ^ 2 + 1 - 2 * n + 1) - (n ^ 2 + 1 - n) ^ 2 = 1 := by ring

/-! ## Nonsquares -/

theorem not_sq_of_between {k n : ℤ} (hk : 0 ≤ k) (h1 : k ^ 2 < n) (h2 : n < (k + 1) ^ 2) :
    ¬ ∃ r : ℤ, n = r ^ 2 := by
  rintro ⟨r, rfl⟩
  have ht : 0 ≤ |r| := abs_nonneg r
  have hsq : r ^ 2 = |r| ^ 2 := (sq_abs r).symm
  rw [hsq] at h1 h2
  rcases le_or_gt |r| k with h | h
  · nlinarith
  · have : k + 1 ≤ |r| := h
    nlinarith

/-! ## The constructions of the covering lemma, `H ≥ 38` -/

/-- Odd block `d = 1`: `b = m-a`, `c = m+1+a`. -/
theorem odd_block_bc (m a : ℤ) : (m - a) * (m + 1 + a) = m * (m + 1) - a * (a + 1) := by ring

theorem odd_block_C (m a h : ℤ) :
    (h - (m - a)) * (h - (m + 1 + a)) = (h - m) * (h - m - 1) - a * (a + 1) := by ring

/-- Both members `C-1, C, C+1` lie strictly between `(z-1)^2` and `z^2`. -/
theorem odd_block_window (z a : ℤ) (ha : 0 ≤ a) (hz : a * (a + 1) + 2 < z) :
    (z - 1) ^ 2 < z * (z - 1) - a * (a + 1) - 1 ∧ z * (z - 1) - a * (a + 1) + 1 < z ^ 2 := by
  constructor <;> nlinarith

/-- Even block `d = 0`: `b = m-a`, `c = m+a`. -/
theorem even_block_bc (m a : ℤ) : (m - a) * (m + a) = m ^ 2 - a ^ 2 := by ring

theorem even_block_C (m a h : ℤ) : (h - (m - a)) * (h - (m + a)) = (h - m) ^ 2 - a ^ 2 := by ring

/-- `a ≥ 2`: both signs work. -/
theorem even_block_window (z a : ℤ) (ha : 2 ≤ a) (hz : a ^ 2 + 1 < 2 * z - 1) :
    (z - 1) ^ 2 < z ^ 2 - a ^ 2 - 1 ∧ z ^ 2 - a ^ 2 + 1 < z ^ 2 := by
  constructor <;> nlinarith

/-- `a = 0`, `h = m^2+1`: the pair is `(z^2, z^2+1)`, upper member nonsquare, `⌊√T⌋ = z`. -/
theorem even_block_a0 (z : ℤ) (hz : 1 ≤ z) : ¬ ∃ r : ℤ, z ^ 2 + 1 = r ^ 2 :=
  not_sq_of_between (k := z) (by linarith) (by linarith) (by nlinarith)

/-- `a = 1`, `h = m^2-2`: the pair is `(z^2-2, z^2-1)`, upper member nonsquare,
`⌊√T⌋ = z-1`. -/
theorem even_block_a1 (z : ℤ) (hz : 2 ≤ z) :
    (z - 1) ^ 2 ≤ z ^ 2 - 2 ∧ z ^ 2 - 2 < z ^ 2 ∧ ¬ ∃ r : ℤ, z ^ 2 - 1 = r ^ 2 :=
  ⟨by nlinarith, by linarith,
    not_sq_of_between (k := z - 1) (by linarith) (by nlinarith) (by nlinarith)⟩

/-- The excluded signs: at `a = 0`, `h = m^2-1`, and at `a = 1`, `h = m^2`, the upper member
of the pair is the square `z^2`. -/
theorem even_block_excluded (m h : ℤ) :
    (h - (m - 0)) * (h - (m + 0)) = (h - m) ^ 2 ∧
      (h - (m - 1)) * (h - (m + 1)) + 1 = (h - m) ^ 2 := by
  constructor <;> ring

/-! ## The table of the covering lemma, `3 ≤ H ≤ 37` -/

/-- A row: height `h`, last covered `H = B`, factors `b ≤ c`, lower member `T`,
`s = ⌊√T⌋`. -/
structure Row where
  h : ℕ
  B : ℕ
  b : ℕ
  c : ℕ
  T : ℕ
  s : ℕ

def rows : List Row :=
  [⟨3, 4, 1, 2, 2, 1⟩, ⟨5, 6, 2, 2, 9, 3⟩, ⟨7, 9, 2, 3, 20, 4⟩, ⟨10, 12, 3, 3, 49, 7⟩,
   ⟨13, 14, 3, 4, 90, 9⟩, ⟨15, 16, 2, 7, 104, 10⟩, ⟨17, 20, 4, 4, 169, 13⟩,
   ⟨21, 22, 4, 5, 272, 16⟩, ⟨23, 24, 4, 6, 322, 17⟩, ⟨25, 25, 3, 8, 374, 19⟩,
   ⟨26, 28, 5, 5, 441, 21⟩, ⟨29, 30, 5, 6, 551, 23⟩, ⟨31, 33, 5, 6, 650, 25⟩,
   ⟨34, 36, 5, 7, 782, 27⟩, ⟨37, 37, 6, 6, 961, 31⟩]

def rowOK (r : Row) : Bool :=
  (r.h == r.b * r.c + 1 || r.h + 1 == r.b * r.c) && decide (1 ≤ r.b) && decide (r.b ≤ r.c) &&
  decide (r.b + r.c ≤ r.h) &&
  ((r.T == r.h * (r.h + 1 - r.b - r.c) && r.T + 1 == (r.h - r.b) * (r.h - r.c)) ||
    (r.T == (r.h - r.b) * (r.h - r.c) && r.T + 1 == r.h * (r.h + 1 - r.b - r.c))) &&
  decide (r.s * r.s ≤ r.T) && decide (r.T < (r.s + 1) * (r.s + 1)) &&
  (r.T + 1 != (r.s + 1) * (r.s + 1))

theorem rows_ok : rows.all rowOK = true := by decide

/-- What a row says: an extra pair of the family `bc = h ± 1`, `b + c ≤ h`, both members
products of two factors at most `h`, with `⌊√T⌋ = s` and `T + 1` not a square. -/
theorem row_sound (r : Row) (hr : rowOK r = true) :
    (r.h = r.b * r.c + 1 ∨ r.h + 1 = r.b * r.c) ∧ 1 ≤ r.b ∧ r.b ≤ r.c ∧ r.b + r.c ≤ r.h ∧
    ((r.T = r.h * (r.h + 1 - r.b - r.c) ∧ r.T + 1 = (r.h - r.b) * (r.h - r.c)) ∨
      (r.T = (r.h - r.b) * (r.h - r.c) ∧ r.T + 1 = r.h * (r.h + 1 - r.b - r.c))) ∧
    r.s = Nat.sqrt r.T ∧ ¬ ∃ q, q * q = r.T + 1 := by
  simp only [rowOK, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, decide_eq_true_eq,
    bne_iff_ne, ne_eq] at hr
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := hr
  refine ⟨h1, h2, h3, h4, h5, Nat.eq_sqrt.2 ⟨h6, h7⟩, ?_⟩
  rintro ⟨q, hq⟩
  have hlt : r.s * r.s < q * q := by omega
  have hle : q * q ≤ (r.s + 1) * (r.s + 1) := by omega
  have a1 : r.s < q := Nat.mul_self_lt_mul_self_iff.1 hlt
  have a2 : q ≤ r.s + 1 := Nat.mul_self_le_mul_self_iff.1 hle
  have : q = r.s + 1 := by omega
  subst this
  exact h8 hq.symm

def covers (H : ℕ) (r : Row) : Bool :=
  decide (r.h ≤ H) && decide (H ≤ r.B) &&
    (List.range H).all (fun k => !decide (2 * H - 1 ≤ k * k) || decide (H ≤ r.s + k))

theorem cover_check : (List.range' 3 35).all (fun H => rows.any (covers H)) = true := by decide

/-- The covering lemma for `3 ≤ H ≤ 37`: some row has height at most `H` and
`H - ⌊√T⌋ ≤ k` for every `k` with `k^2 ≥ 2H-1`. -/
theorem cover_small (H : ℕ) (h3 : 3 ≤ H) (h37 : H ≤ 37) :
    ∃ r ∈ rows, rowOK r = true ∧ r.h ≤ H ∧ H ≤ r.B ∧ ∀ k, 2 * H - 1 ≤ k * k → H ≤ r.s + k := by
  have hc := cover_check
  rw [List.all_eq_true] at hc
  have hH : H ∈ List.range' 3 35 := by
    rw [List.mem_range']; exact ⟨H - 3, by omega, by omega⟩
  have := hc H hH
  rw [List.any_eq_true] at this
  obtain ⟨r, hr, hcov⟩ := this
  have hok : rowOK r = true := List.all_eq_true.1 rows_ok r hr
  simp only [covers, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, not_le] at hcov
  obtain ⟨⟨hh, hB⟩, hk⟩ := hcov
  refine ⟨r, hr, hok, hh, hB, fun k hk2 => ?_⟩
  rcases lt_or_ge k H with hkH | hkH
  · rcases hk k hkH with h | h
    · omega
    · exact h
  · omega

end TwoPrimesVIIIRankCover
