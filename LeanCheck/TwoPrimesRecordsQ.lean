import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-!
# TwoPrimesVII: the lemmas on records of one-sided approximations, and the constants `C_q`, `C'_q`

Subsection `subsec:records` of TwoPrimesVII, the elementary steps:

* `basis_lemma` (Lemma `lem:basis`): for a unimodular pair `(P₀,Q₀)`, `(P₁,Q₁)` with `Q₀,Q₁ ≥ 0`, `e₀ > 0 > e₁`
  (`e(P,Q) = P - Q α`), every `(L,A)` with `1 ≤ A < Q₀+Q₁` and `e(L,A) > 0` has `e(L,A) ≥ e₀`, with equality only for
  `(L,A) = (P₀,Q₀)`.
* `half_lemma` (Lemma `lem:half`): from `q_{k+1} |e_k| + q_k |e_{k+1}| = 1`, `q_{k+1} ≥ 2 q_k > 0` and `|e_{k+1}| > 0`:
  `(q_{k+1} - q_k) (|e_k| + |e_{k+1}|) > 1/2`.
* `run_gap`, `run_gap_pos`, `first_run_gap`, `first_run_gap_nonneg` (Lemma `lem:half` (i), (ii)): the identity
  `f(a-1) - f(0) = (a-1)((q_k - q_{k-1})|e_k| + q_k|e_{k+1}|)`, `> 0` for `a ≥ 2`, `q_{k-1} < q_k`, `|e_k| > 0`, and
  `f(a-1) - f(1) = (a-2)(1 - a|e_0|) ≥ 0` in the first run.
* `concave_run` (Lemma `lem:half`, concavity): `f(j) = (a + j b)(c - j d)` with `b, d ≥ 0` satisfies
  `f(j) ≥ min (f 0) (f m)` for `0 ≤ j ≤ m`.
* the arithmetic of the constants `C_q` (maps `T_q`, `q = 5,…,17`) and `C'_q` (maps `U_q`, `q = 3,…,17`) of
  Corollaries `cor:qxquad`, `cor:qxminus` from the cut-down least values of the tables.

Not formalized: continued fractions and the Stern-Brocot descent, the numerical certification of the partial quotients,
and the computer searches. No cited theorem is used.
-/

namespace TwoPrimesQ

/-- Lemma `lem:basis`. -/
theorem basis_lemma (α : ℝ) (P0 Q0 P1 Q1 L A : ℤ) (ε : ℤ) (hε : ε = 1 ∨ ε = -1)
    (hdet : P0 * Q1 - P1 * Q0 = ε) (hQ0 : 0 ≤ Q0) (hQ1 : 0 ≤ Q1)
    (he0 : 0 < (P0 : ℝ) - Q0 * α) (he1 : (P1 : ℝ) - Q1 * α < 0)
    (hA1 : 1 ≤ A) (hA2 : A < Q0 + Q1) (he : 0 < (L : ℝ) - A * α) :
    (P0 : ℝ) - Q0 * α ≤ (L : ℝ) - A * α ∧ ((L : ℝ) - A * α = (P0 : ℝ) - Q0 * α → L = P0 ∧ A = Q0) := by
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> subst h <;> norm_num
  set u : ℤ := ε * (L * Q1 - A * P1) with hu
  set v : ℤ := -ε * (L * Q0 - A * P0) with hv
  have hL : L = u * P0 + v * P1 := by
    have : u * P0 + v * P1 = ε * (P0 * Q1 - P1 * Q0) * L := by rw [hu, hv]; ring
    rw [hdet] at this
    rw [this]; linear_combination (-L) * hε2
  have hA : A = u * Q0 + v * Q1 := by
    have : u * Q0 + v * Q1 = ε * (P0 * Q1 - P1 * Q0) * A := by rw [hu, hv]; ring
    rw [hdet] at this
    rw [this]; linear_combination (-A) * hε2
  have hee : (L : ℝ) - A * α = u * ((P0 : ℝ) - Q0 * α) + v * ((P1 : ℝ) - Q1 * α) := by
    have h1 : (L : ℝ) = u * P0 + v * P1 := by exact_mod_cast hL
    have h2 : (A : ℝ) = u * Q0 + v * Q1 := by exact_mod_cast hA
    rw [h1, h2]; ring
  set e0 : ℝ := (P0 : ℝ) - Q0 * α with he0def
  set e1 : ℝ := (P1 : ℝ) - Q1 * α with he1def
  have hQ0r : (0 : ℝ) ≤ Q0 := by exact_mod_cast hQ0
  have hQ1r : (0 : ℝ) ≤ Q1 := by exact_mod_cast hQ1
  rcases le_or_gt u 0 with hu0 | hu0
  · rcases le_or_gt v 0 with hv0 | hv0
    · exfalso
      have : A ≤ 0 := by
        rw [hA]; nlinarith
      omega
    · exfalso
      have hur : (u : ℝ) ≤ 0 := by exact_mod_cast hu0
      have hvr : (0 : ℝ) < v := by exact_mod_cast hv0
      nlinarith
  · rcases le_or_gt v 0 with hv0 | hv0
    · have hur : (1 : ℝ) ≤ u := by exact_mod_cast hu0
      have hvr : (v : ℝ) ≤ 0 := by exact_mod_cast hv0
      have key : 0 ≤ ((u : ℝ) - 1) * e0 + (-(v : ℝ)) * (-e1) := by
        have : 0 ≤ ((u : ℝ) - 1) * e0 := by nlinarith
        have : 0 ≤ (-(v : ℝ)) * (-e1) := by nlinarith
        linarith
      refine ⟨by rw [hee]; nlinarith, ?_⟩
      intro heq
      rw [hee] at heq
      have h3 : ((u : ℝ) - 1) * e0 = 0 := by
        have a1 : 0 ≤ ((u : ℝ) - 1) * e0 := by nlinarith
        have a2 : 0 ≤ (-(v : ℝ)) * (-e1) := by nlinarith
        nlinarith
      have h4 : (-(v : ℝ)) * (-e1) = 0 := by
        have a1 : 0 ≤ ((u : ℝ) - 1) * e0 := by nlinarith
        have a2 : 0 ≤ (-(v : ℝ)) * (-e1) := by nlinarith
        nlinarith
      have hu1 : (u : ℝ) = 1 := by
        rcases mul_eq_zero.mp h3 with h | h
        · linarith
        · linarith
      have hv1 : (v : ℝ) = 0 := by
        rcases mul_eq_zero.mp h4 with h | h
        · linarith
        · linarith
      have hu1' : u = 1 := by exact_mod_cast hu1
      have hv1' : v = 0 := by exact_mod_cast hv1
      constructor
      · rw [hL, hu1', hv1']; ring
      · rw [hA, hu1', hv1']; ring
    · exfalso
      have hur : (1 : ℝ) ≤ u := by exact_mod_cast hu0
      have hvr : (1 : ℝ) ≤ v := by exact_mod_cast hv0
      have : Q0 + Q1 ≤ A := by
        rw [hA]
        have h1 : 1 ≤ u := hu0
        have h2 : 1 ≤ v := hv0
        nlinarith
      omega

/-- Lemma `lem:half` (the value next to the end of a run exceeds `1/2`). With `A = q_k`, `B = q_{k+1}`,
`x = |e_k|`, `y = |e_{k+1}|`: `B x + A y = 1`, `B ≥ 2 A`, `A > 0`, `y > 0`. -/
theorem half_lemma (A B x y : ℝ) (hA : 0 < A) (hB : 2 * A ≤ B) (hx : 0 ≤ x) (hy : 0 < y)
    (hid : B * x + A * y = 1) : 1 / 2 < (B - A) * (x + y) := by
  have hB0 : 0 < B := by linarith
  have h1 : (B - A) * (x + y) = 1 - A * x + (B - 2 * A) * y := by
    have : (B - A) * (x + y) = B * x + A * y + (-A * x - 2 * A * y + B * y) := by ring
    rw [this, hid]; ring
  have hxlt : B * x < 1 := by nlinarith
  have h2 : A * x < 1 / 2 := by
    by_contra hcon
    push Not at hcon
    have : 2 * A * x ≥ 1 := by linarith
    nlinarith
  nlinarith

/-- Lemma `lem:half` (i): the gap `f(a-1) - f(0)` of a run with `k ≥ 2`. With `u = q_{k-1}`, `v = q_k`,
`x = |e_k|`, `y = |e_{k+1}|`, `|e_{k-1}| = y + a x`:
`(u + (a-1) v)(x + y) - u (y + a x) = (a-1) ((v - u) x + v y)`. -/
theorem run_gap (u v x y a : ℝ) :
    (u + (a - 1) * v) * (x + y) - u * (y + a * x) = (a - 1) * ((v - u) * x + v * y) := by ring

/-- `f(a-1) > f(0)` for `a ≥ 2`, `q_{k-1} < q_k`, `|e_k| > 0`, `|e_{k+1}| ≥ 0`. -/
theorem run_gap_pos (u v x y a : ℝ) (ha : 2 ≤ a) (huv : u < v) (hu : 0 ≤ u) (hx : 0 < x) (hy : 0 ≤ y) :
    u * (y + a * x) < (u + (a - 1) * v) * (x + y) := by
  have h := run_gap u v x y a
  have h1 : 0 < (a - 1) := by linarith
  have h2 : 0 < (v - u) * x + v * y := by
    have : 0 < (v - u) * x := mul_pos (by linarith) hx
    have : 0 ≤ v * y := mul_nonneg (by linarith) hy
    linarith
  have := mul_pos h1 h2
  linarith

/-- Same for `q_{k-1} ≤ q_k` (the case `q_1 = q_0 = 1` on the side below, `a_1 = 1`): positivity comes from `q_k > 0` and `|e_{k+1}| > 0`. -/
theorem run_gap_pos_le (u v x y a : ℝ) (ha : 2 ≤ a) (huv : u ≤ v) (hv : 0 < v) (hx : 0 ≤ x) (hy : 0 < y) :
    u * (y + a * x) < (u + (a - 1) * v) * (x + y) := by
  have h := run_gap u v x y a
  have h1 : 0 < a - 1 := by linarith
  have h2 : 0 < (v - u) * x + v * y := by
    have : 0 ≤ (v - u) * x := mul_nonneg (by linarith) hx
    have : 0 < v * y := mul_pos hv hy
    linarith
  have := mul_pos h1 h2
  linarith

/-- Lemma `lem:half` (ii): the first run, `f(j) = j (1 - j d)`, `d = |e_0|`: `f(a-1) - f(1) = (a-2)(1 - a d)`. -/
theorem first_run_gap (a d : ℝ) :
    (a - 1) * (1 - (a - 1) * d) - 1 * (1 - 1 * d) = (a - 2) * (1 - a * d) := by ring

/-- `f(a-1) ≥ f(1)` in the first run when `a ≥ 2` and `a d < 1`. -/
theorem first_run_gap_nonneg (a d : ℝ) (ha : 2 ≤ a) (hd : a * d < 1) :
    1 * (1 - 1 * d) ≤ (a - 1) * (1 - (a - 1) * d) := by
  have h := first_run_gap a d
  have : 0 ≤ (a - 2) * (1 - a * d) := mul_nonneg (by linarith) (by linarith)
  linarith

/-- Concavity along a run: `f(j) = (a + j b)(c - j d)` with `b, d ≥ 0`: `m f(j) ≥ (m-j) f(0) + j f(m)`. -/
theorem concave_run (a b c d m j : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) (hj : 0 ≤ j) (hjm : j ≤ m) :
    (m - j) * ((a + 0 * b) * (c - 0 * d)) + j * ((a + m * b) * (c - m * d))
      ≤ m * ((a + j * b) * (c - j * d)) := by
  have hid : m * ((a + j * b) * (c - j * d)) - ((m - j) * ((a + 0 * b) * (c - 0 * d)) + j * ((a + m * b) * (c - m * d)))
      = b * d * m * j * (m - j) := by ring
  have hm : 0 ≤ m := le_trans hj hjm
  have : 0 ≤ b * d * m * j * (m - j) := by
    have : 0 ≤ m - j := by linarith
    positivity
  linarith

/-- `f(j) ≥ min (f 0) (f m)` on `[0, m]`, `m > 0`. -/
theorem concave_min (a b c d m j : ℝ) (hb : 0 ≤ b) (hd : 0 ≤ d) (hm : 0 < m) (hj : 0 ≤ j) (hjm : j ≤ m) :
    min ((a + 0 * b) * (c - 0 * d)) ((a + m * b) * (c - m * d)) ≤ (a + j * b) * (c - j * d) := by
  have h := concave_run a b c d m j hb hd hj hjm
  set f0 := (a + 0 * b) * (c - 0 * d)
  set fm := (a + m * b) * (c - m * d)
  set fj := (a + j * b) * (c - j * d)
  have h0 : min f0 fm ≤ f0 := min_le_left _ _
  have h1 : min f0 fm ≤ fm := min_le_right _ _
  by_contra hcon
  push Not at hcon
  have : m * fj < m * min f0 fm := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h0 (show 0 ≤ m - j by linarith),
    mul_le_mul_of_nonneg_left h1 hj]

/-! The constants of Corollaries `cor:qxquad` (maps `T_q`) and `cor:qxminus` (maps `U_q`):
`C_q ≥ 1/(q c)` and `C'_q ≥ 1/(q c) + 1/q` for the cut-down least values `c`; in cleared form
`1 < C q c` and `1 + c < C' q c`. -/

example : (1 : ℚ) < 396 * (5 * (5058 / 10 ^ 7)) := by norm_num
example : (1 : ℚ) < 175 * (7 * (8203 / 10 ^ 7)) := by norm_num
example : (1 : ℚ) < 310 * (9 * (3593 / 10 ^ 7)) := by norm_num
example : (1 : ℚ) < 36 * (11 * (2527 / 10 ^ 6)) := by norm_num
example : (1 : ℚ) < 71 * (13 * (1087 / 10 ^ 6)) := by norm_num
example : (1 : ℚ) < 226 * (15 * (2954 / 10 ^ 7)) := by norm_num
example : (1 : ℚ) < 50 * (17 * (1196 / 10 ^ 6)) := by norm_num

example : (1 : ℚ) + 2875 / 10 ^ 6 < 117 * (3 * (2875 / 10 ^ 6)) := by norm_num
example : (1 : ℚ) + 1284 / 10 ^ 7 < 1558 * (5 * (1284 / 10 ^ 7)) := by norm_num
example : (1 : ℚ) + 3398 / 10 ^ 7 < 421 * (7 * (3398 / 10 ^ 7)) := by norm_num
example : (1 : ℚ) + 1437 / 10 ^ 6 < 78 * (9 * (1437 / 10 ^ 6)) := by norm_num
example : (1 : ℚ) + 1039 / 10 ^ 6 < 88 * (11 * (1039 / 10 ^ 6)) := by norm_num
example : (1 : ℚ) + 1346 / 10 ^ 7 < 572 * (13 * (1346 / 10 ^ 7)) := by norm_num
example : (1 : ℚ) + 177 / 10 ^ 7 < 3767 * (15 * (177 / 10 ^ 7)) := by norm_num
example : (1 : ℚ) + 1964 / 10 ^ 8 < 2996 * (17 * (1964 / 10 ^ 8)) := by norm_num

/-! The constants to about 1000 digits (Subsection `subsec:qthousand`) that differ from the ones above. -/

example : (1 : ℚ) < 591 * (5 * (3387 / 10 ^ 7)) := by norm_num
example : (1 : ℚ) < 653 * (7 * (2188 / 10 ^ 7)) := by norm_num
example : (1 : ℚ) < 742 * (11 * (1226 / 10 ^ 7)) := by norm_num
example : (1 : ℚ) < 265 * (17 * (2226 / 10 ^ 7)) := by norm_num
example : (1 : ℚ) + 1314 / 10 ^ 6 < 85 * (9 * (1314 / 10 ^ 6)) := by norm_num

end TwoPrimesQ
