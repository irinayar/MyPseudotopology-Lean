import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# TwoPrimesCollatzRhin: the logical backbone of Theorem `thm:rhin`, after the 17 December repair

Claude, Thursday 2026-12-17 (Phoenix). First Lean module for TwoPrimesCollatzII.

Formalizes `thm:rhin` of TwoPrimesCollatzII.tex (the sharper explicit bound for `q = 3`,
after Rhin, quoted via Simons-de Weger) in its form after the two 17 December 2026
repairs: the floor/ceiling case split on the nearest convergent of `A * log_2 3`, with
Lemma `lem:rhinraw` (the raw two-logarithm estimate, reconstructed from [SdW], restricted
to `H ≥ 2` after a referee found the unrestricted form false at `H = 1`) supplied here as
a named hypothesis, not proved -- exactly as the article itself flags it: a reconstruction
from [SdW]'s own derivation, not a reading of Rhin's own paper.

Not formalized here, deliberately: the final numeric reduction of `H ^ (-13.3)` to the
article's closed form `exp (-13.3 * (0.46057 + log A))` via `H ≤ A * c`; that chain is a
separate, already Python-verified computation (`rhin_bridge_check.py`,
`rhin_bound_tightness.py`), not new logical content. This module's scope is the part that
was actually found broken and repaired: the domain restriction on Lemma `rhinraw` and the
floor/ceiling case split that makes every use of it valid.

No `sorry`. One named hypothesis (`Rhinraw`, matching Lemma `lem:rhinraw`) -- no new Lean
`axiom`.
-/

namespace TwoPrimesCollatzRhin

/-- `log_2 3`, as `log 3 / log 2`. -/
noncomputable def alpha : ℝ := Real.log 3 / Real.log 2

noncomputable def Lminus (A : ℕ) : ℕ := ⌊(A : ℝ) * alpha⌋₊

noncomputable def Lplus (A : ℕ) : ℕ := ⌈(A : ℝ) * alpha⌉₊

/-- `δ₋(A) = A ln 3 - L₋ ln 2`, following the article's own definition. -/
noncomputable def deltaMinus (A : ℕ) : ℝ :=
  (A : ℝ) * Real.log 3 - (Lminus A : ℝ) * Real.log 2

/-- `δ₊(A) = L₊ ln 2 - A ln 3`. -/
noncomputable def deltaPlus (A : ℕ) : ℝ :=
  (Lplus A : ℝ) * Real.log 2 - (A : ℝ) * Real.log 3

/-- Lemma `lem:rhinraw`: the raw two-logarithm estimate behind Lemma 12 of [SdW],
reconstructed from its proof, restricted to `H ≥ 2` after the 17 December referee repair
(the unrestricted form is false at `H = 1`: `(u, v) = (-1, 1)` gives `log 3 - log 2 < 1`).
Stated here as a hypothesis, exactly as the article treats it: not read from Rhin's own
paper, only reconstructed. -/
def Rhinraw : Prop :=
  ∀ u v : ℤ, (u ≠ 0 ∨ v ≠ 0) → 2 ≤ max u.natAbs v.natAbs →
    (((max u.natAbs v.natAbs : ℕ) : ℝ)) ^ (-13.3 : ℝ) <
      |(u : ℝ) * Real.log 2 + (v : ℝ) * Real.log 3|

theorem log2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)

theorem alpha_pos : 0 < alpha := div_pos (Real.log_pos (by norm_num)) log2_pos

/-- `log_2 3` lies strictly between `1` and `2`: `log 2 < log 3 < log 4 = 2 log 2`. -/
theorem alpha_between : 1 < alpha ∧ alpha < 2 := by
  have h23 : Real.log 2 < Real.log 3 := Real.log_lt_log (by norm_num) (by norm_num)
  have h34 : Real.log 3 < Real.log 4 := Real.log_lt_log (by norm_num) (by norm_num)
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    have h : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h, Real.log_pow]; push_cast; ring
  constructor
  · rw [alpha, lt_div_iff₀ log2_pos]; linarith
  · rw [alpha, div_lt_iff₀ log2_pos]; linarith

/-- `3/2 < log_2 3`, from `log 8 < log 9`, i.e. `8 < 9`. Sharper than `alpha_between`;
exactly the fact the floor-case domain repair needs. -/
theorem alpha_gt_three_halves : (3 : ℝ) / 2 < alpha := by
  have h89 : Real.log 8 < Real.log 9 := Real.log_lt_log (by norm_num) (by norm_num)
  have h9 : Real.log 9 = 2 * Real.log 3 := by
    have h : (9 : ℝ) = 3 ^ 2 := by norm_num
    rw [h, Real.log_pow]; push_cast; ring
  have h8 : Real.log 8 = 3 * Real.log 2 := by
    have h : (8 : ℝ) = 2 ^ 3 := by norm_num
    rw [h, Real.log_pow]; push_cast; ring
  rw [alpha, lt_div_iff₀ log2_pos]
  nlinarith

theorem alpha_nonneg : (0 : ℝ) ≤ alpha := alpha_pos.le

theorem Lminus_one : Lminus 1 = 1 := by
  have h := alpha_between
  unfold Lminus
  rw [Nat.floor_eq_iff (by simpa using alpha_nonneg)]
  push_cast
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

theorem Lplus_one : Lplus 1 = 2 := by
  have h := alpha_between
  unfold Lplus
  rw [Nat.ceil_eq_iff (by norm_num)]
  push_cast
  exact ⟨by linarith [h.1], by linarith [h.2]⟩

/-- `L₋(A) · log 2 ≤ A · log 3` always (the defining floor inequality, cleared of division). -/
theorem Lminus_mul_le (A : ℕ) : (Lminus A : ℝ) * Real.log 2 ≤ (A : ℝ) * Real.log 3 := by
  have hnn : (0 : ℝ) ≤ (A : ℝ) * alpha := mul_nonneg (Nat.cast_nonneg A) alpha_nonneg
  have h : (Lminus A : ℝ) ≤ (A : ℝ) * alpha := Nat.floor_le hnn
  have h2 : (Lminus A : ℝ) * Real.log 2 ≤ (A : ℝ) * alpha * Real.log 2 :=
    mul_le_mul_of_nonneg_right h log2_pos.le
  have heq : (A : ℝ) * alpha * Real.log 2 = (A : ℝ) * Real.log 3 := by
    rw [alpha]; field_simp
  rwa [heq] at h2

/-- `A · log 3 ≤ L₊(A) · log 2` always (the defining ceiling inequality, cleared of division). -/
theorem Lplus_mul_le (A : ℕ) : (A : ℝ) * Real.log 3 ≤ (Lplus A : ℝ) * Real.log 2 := by
  have h : (A : ℝ) * alpha ≤ (Lplus A : ℝ) := Nat.le_ceil _
  have h2 : (A : ℝ) * alpha * Real.log 2 ≤ (Lplus A : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_right h log2_pos.le
  have heq : (A : ℝ) * alpha * Real.log 2 = (A : ℝ) * Real.log 3 := by
    rw [alpha]; field_simp
  rwa [heq] at h2

theorem deltaMinus_nonneg (A : ℕ) : 0 ≤ deltaMinus A := by
  unfold deltaMinus; linarith [Lminus_mul_le A]

theorem deltaPlus_nonneg (A : ℕ) : 0 ≤ deltaPlus A := by
  unfold deltaPlus; linarith [Lplus_mul_le A]

/-- The 17 December referee-caught domain fact: for `A ≥ 2`, `L₋(A) ≥ A + 1 ≥ 3`, so
`H := L₋(A) ≥ 2` and Lemma `Rhinraw` may safely be invoked -- unlike at `A = 1`, where
`L₋(1) = 1 = H`, exactly the excluded case (this is the floor case's repair). -/
theorem Lminus_ge (A : ℕ) (hA : 2 ≤ A) : A + 1 ≤ Lminus A := by
  have key : ((A + 1 : ℕ) : ℝ) ≤ (A : ℝ) * alpha := by
    have hA2 : (2 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    push_cast
    nlinarith [alpha_gt_three_halves]
  exact Nat.le_floor key

/-- For every `A ≥ 1`, `L₊(A) ≥ A + 1 ≥ 2`: Lemma `Rhinraw` is *always* validly invoked
in the ceiling case, unlike the floor case. -/
theorem Lplus_ge (A : ℕ) (hA : 1 ≤ A) : A + 1 ≤ Lplus A := by
  have hgt : (A : ℝ) < (A : ℝ) * alpha := by
    have hA1 : (1 : ℝ) ≤ (A : ℝ) := by exact_mod_cast hA
    nlinarith [alpha_between.1]
  have hle : (A : ℝ) * alpha ≤ (Lplus A : ℝ) := Nat.le_ceil _
  have hlt : (A : ℝ) < (Lplus A : ℝ) := lt_of_lt_of_le hgt hle
  have : A < Lplus A := by exact_mod_cast hlt
  omega

/-- The floor case of `thm:rhin`, `A ≥ 2`: given Lemma `Rhinraw`, `δ₋(A) > L₋(A) ^ (-13.3)`.
This is the valid use the article's proof makes; the remaining reduction to the closed
form in `A` alone is not formalized here (see the module docstring). -/
theorem floor_bound (hR : Rhinraw) (A : ℕ) (hA : 2 ≤ A) :
    ((Lminus A : ℝ)) ^ (-13.3 : ℝ) < deltaMinus A := by
  have hge : A + 1 ≤ Lminus A := Lminus_ge A hA
  have hH : max (Lminus A) A = Lminus A := max_eq_left (by omega)
  set u : ℤ := -(Lminus A : ℤ) with hu
  set v : ℤ := (A : ℤ) with hv
  have hupos : 1 ≤ Lminus A := by omega
  have hune : u ≠ 0 ∨ v ≠ 0 := by
    left
    have h0 : (Lminus A : ℤ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hupos
    simpa [hu] using neg_ne_zero.mpr h0
  have huabs : u.natAbs = Lminus A := by simp [hu, Int.natAbs_neg]
  have hvabs : v.natAbs = A := by simp [hv]
  have hmax2 : 2 ≤ max u.natAbs v.natAbs := by rw [huabs, hvabs, hH]; omega
  have hlem := hR u v hune hmax2
  rw [huabs, hvabs, hH] at hlem
  have heq : (u : ℝ) * Real.log 2 + (v : ℝ) * Real.log 3 = deltaMinus A := by
    simp only [hu, hv, deltaMinus]; push_cast; ring
  rw [heq, abs_of_nonneg (deltaMinus_nonneg A)] at hlem
  exact hlem

/-- The ceiling case of `thm:rhin`, `A ≥ 1`: given Lemma `Rhinraw`, `δ₊(A) > L₊(A) ^ (-13.3)`.
Unlike the floor case, no special treatment of `A = 1` is needed here, since
`Lplus_ge` already gives `H = L₊(A) ≥ 2` for every `A ≥ 1`. -/
theorem ceiling_bound (hR : Rhinraw) (A : ℕ) (hA : 1 ≤ A) :
    ((Lplus A : ℝ)) ^ (-13.3 : ℝ) < deltaPlus A := by
  have hge : A + 1 ≤ Lplus A := Lplus_ge A hA
  have hH : max (Lplus A) A = Lplus A := max_eq_left (by omega)
  set u : ℤ := (Lplus A : ℤ) with hu
  set v : ℤ := -(A : ℤ) with hv
  have hupos : 1 ≤ Lplus A := by omega
  have hune : u ≠ 0 ∨ v ≠ 0 := by
    left
    have h0 : (Lplus A : ℤ) ≠ 0 := by exact_mod_cast Nat.one_le_iff_ne_zero.mp hupos
    simpa [hu] using h0
  have huabs : u.natAbs = Lplus A := by simp [hu]
  have hvabs : v.natAbs = A := by simp [hv, Int.natAbs_neg]
  have hmax2 : 2 ≤ max u.natAbs v.natAbs := by rw [huabs, hvabs, hH]; omega
  have hlem := hR u v hune hmax2
  rw [huabs, hvabs, hH] at hlem
  have heq : (u : ℝ) * Real.log 2 + (v : ℝ) * Real.log 3 = deltaPlus A := by
    simp only [hu, hv, deltaPlus]; push_cast; ring
  rw [heq, abs_of_nonneg (deltaPlus_nonneg A)] at hlem
  exact hlem

/-- The floor case of `thm:rhin` at `A = 1`, checked directly, not via Lemma `Rhinraw`
(which the floor case's domain fix excludes exactly here): `δ₋(1) = log 3 - log 2`. -/
theorem delta_minus_one : deltaMinus 1 = Real.log 3 - Real.log 2 := by
  unfold deltaMinus; rw [Lminus_one]; push_cast; ring

/-- The ceiling case of `thm:rhin` at `A = 1`: `δ₊(1) = 2 log 2 - log 3`. -/
theorem delta_plus_one : deltaPlus 1 = 2 * Real.log 2 - Real.log 3 := by
  unfold deltaPlus; rw [Lplus_one]; push_cast; ring

end TwoPrimesCollatzRhin
