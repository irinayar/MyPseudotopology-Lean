import Mathlib

/-!
# PVGthree, Section 4.8: the windows of the exponents matter

The example after Theorem 4.23 of `PVGthree.tex`. Let `L 1 = 2` and `L k = 4^k + 4k` for `k ≥ 2`.
Write `W_h` for the set of the integers `L k - e` with `k ≥ 1` and `1 ≤ e ≤ h`.

* `OldServes L h n Q`: `m^2 - n^2 + p ∉ W_h` for all `p ∈ Q` and all `m > n` (the notion "served at width
  `h` by `n`" of Theorem 4.17).
* `KServesLit L K h n Q`: `p ≤ n^2 + K` for `p ∈ Q`, and `m^2 - n^2 + p ≠ L k - e` for `p ∈ Q`, `m ≥ 1`,
  `k ≥ K`, `1 ≤ e ≤ min(h, n^2 - p)` (the notion "`K`-serves `Q` at width `h`" before Theorem 4.23).
  The indices are those of the article; the module `PVGThreeSqueeze` uses the shifted indices `n+1`, `K+1`.

`lex_oldServes`: every `n` serves `{1}` at width `1`. `lex_not_kServes`: no `n ≥ 2` `1`-serves `{1}` at
width `1`. So the old notion does not imply the new one for a set that meets `W_h` (here `1 = L 1 - 1`).
-/

namespace PVG
namespace Three

/-- The window set `W_h`. -/
def WinSet (L : ℕ → ℤ) (h : ℕ) : Set ℤ :=
  {x | ∃ k : ℕ, 1 ≤ k ∧ ∃ e : ℕ, 1 ≤ e ∧ e ≤ h ∧ x = L k - e}

/-- `n` serves `Q` at width `h` (old notion). -/
def OldServes (L : ℕ → ℤ) (h n : ℕ) (Q : Finset ℕ) : Prop :=
  ∀ p ∈ Q, ∀ m : ℕ, n < m → ((m : ℤ) ^ 2 - (n : ℤ) ^ 2 + p) ∉ WinSet L h

/-- `n` `K`-serves `Q` at width `h` (new notion), with the indices of the article. -/
def KServesLit (L : ℕ → ℤ) (K h n : ℕ) (Q : Finset ℕ) : Prop :=
  (∀ p ∈ Q, p ≤ n ^ 2 + K) ∧
    ∀ p ∈ Q, ∀ m : ℕ, 1 ≤ m → ∀ k : ℕ, K ≤ k → ∀ e : ℕ, 1 ≤ e → e ≤ h →
      (e : ℤ) ≤ (n : ℤ) ^ 2 - p → ((m : ℤ) ^ 2 - (n : ℤ) ^ 2 + p) ≠ L k - e

/-- `L 1 = 2` and `L k = 4^k + 4 k` for `k ≥ 2`. -/
def Lex (k : ℕ) : ℤ := if k = 1 then 2 else 4 ^ k + 4 * k

lemma sq_sub_sq_mod_four (a b : ℤ) : (a ^ 2 - b ^ 2) % 4 ≠ 2 := by
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    simp [pow_two, Int.sub_emod, Int.mul_emod, ha, hb]

/-- Every `n` serves `{1}` at width `1`. -/
theorem lex_oldServes (n : ℕ) : OldServes Lex 1 n {1} := by
  intro p hp m hnm hmem
  have hp1 : p = 1 := by simpa using hp
  subst hp1
  obtain ⟨k, hk, e, he1, he2, hx⟩ := hmem
  have he : e = 1 := by omega
  subst he
  by_cases hk1 : k = 1
  · subst hk1
    simp [Lex] at hx
    have hmn : (m : ℤ) ^ 2 = (n : ℤ) ^ 2 := by linarith
    have : (m : ℤ) = n := by
      have h0 : (0 : ℤ) ≤ m := by positivity
      have h1 : (0 : ℤ) ≤ n := by positivity
      nlinarith [hmn]
    omega
  · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    have hj : j ≠ 0 := by omega
    have hL : Lex (j + 1) = 4 ^ (j + 1) + 4 * ((j + 1 : ℕ) : ℤ) := by
      simp [Lex, hj]
    rw [hL] at hx
    have h4 : (4 : ℤ) ^ (j + 1) = 4 * 4 ^ j := by ring
    have hmod := sq_sub_sq_mod_four (m : ℤ) (n : ℤ)
    have hxx : (m : ℤ) ^ 2 - (n : ℤ) ^ 2 = 4 * 4 ^ j + 4 * ((j + 1 : ℕ) : ℤ) - 2 := by
      push_cast at hx ⊢; rw [h4] at hx; linarith
    rw [hxx] at hmod
    omega

/-- No `n ≥ 2` `1`-serves `{1}` at width `1`. -/
theorem lex_not_kServes (n : ℕ) (hn : 2 ≤ n) : ¬ KServesLit Lex 1 1 n {1} := by
  intro h
  have hn2 : (4 : ℤ) ≤ (n : ℤ) ^ 2 := by
    have : (2 : ℤ) ≤ n := by exact_mod_cast hn
    nlinarith
  have := h.2 1 (by simp) n (by omega) 1 le_rfl 1 le_rfl le_rfl (by push_cast; linarith)
  simp [Lex] at this

end Three
end PVG
