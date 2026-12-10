import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Order.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.GCongr

/-!
# ThreePrimesChainsM74: chains of linked levels (ThreePrimesIII, Proposition 3.47 (a))

Claude, Wednesday 2026-12-09 (Phoenix).  Let `0 < r < 1/2`, `ρ = (1 - r)/r > 1`, and let the levels
be `q = p ^ (j ^ 2)` for the three bases `p`.  Two levels `q < q'` are *linked* if `q' ≤ ρ q`.  A chain
is a finite sequence of levels, strictly increasing, each linked to the next.

* `chain_no_same_base_near`: if the first level of the chain exceeds a number `Q0` with the property
  `hQ0` (every level `p ^ (a ^ 2)` of a base whose step `p ^ (2 a + 1)` does not exceed `ρ ^ 3` is at most
  `Q0`; the number `q_0(r)` of the article has this property by its definition), two levels of the
  chain which are at most three steps apart do not have the same base.
* `chain_le_three`: such a chain has at most three elements (pigeonhole on the three bases), and
  `chain_distinct_bases`: its elements have distinct bases.
* `chain_span`: for a chain with at most three elements, `ρ q_m ≤ ρ ^ 3 q_1`, that is
  `(1 - r) q_m / (r q_1) ≤ ρ ^ 3`, which is the statement that the union of the zones lies in
  `[r q_1, (1 - r) q_m]` with ratio at most `ρ ^ 3`.

Parts (b), (c) of the proposition (the window, and the effective bound for the length of the free
interval by a lower bound for linear forms in logarithms) are not formalised here.
No `sorry`, no new axiom.
-/

namespace ThreePrimesChainsM74

/-- the level `p ^ (j ^ 2)` of the `i`-th element of a chain, as a real number -/
noncomputable def lev (p : Fin 3 → ℕ) (b : ℕ → Fin 3) (j : ℕ → ℕ) (i : ℕ) : ℝ :=
  ((p (b i) : ℕ) : ℝ) ^ (j i ^ 2)

theorem ratio_le {ρ : ℝ} (hρ : 1 ≤ ρ) (q : ℕ → ℝ) (m : ℕ)
    (hlink : ∀ i, i + 1 < m → q (i + 1) ≤ ρ * q i) :
    ∀ d i, i + d < m → q (i + d) ≤ ρ ^ d * q i := by
  intro d
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 := hlink (i + d) (by omega)
    have h0 : (0 : ℝ) ≤ ρ := by linarith
    calc q (i + (d + 1)) = q ((i + d) + 1) := rfl
      _ ≤ ρ * q (i + d) := h2
      _ ≤ ρ * (ρ ^ d * q i) := by gcongr
      _ = ρ ^ (d + 1) * q i := by ring

theorem mono_le (q : ℕ → ℝ) (m : ℕ) (hinc : ∀ i, i + 1 < m → q i < q (i + 1)) :
    ∀ d i, i + d < m → q i ≤ q (i + d) := by
  intro d
  induction d with
  | zero => intro i _; simp
  | succ d ih =>
    intro i hi
    have h1 := ih i (by omega)
    have h2 := hinc (i + d) (by omega)
    calc q i ≤ q (i + d) := h1
      _ ≤ q (i + (d + 1)) := le_of_lt h2

theorem chain_no_same_base_near {ρ Q0 : ℝ} (hρ : 1 ≤ ρ) (p : Fin 3 → ℕ) (hp : ∀ c, 2 ≤ p c)
    (hQ0 : ∀ (c : Fin 3) (a : ℕ), 1 ≤ a → ((p c : ℕ) : ℝ) ^ (2 * a + 1) ≤ ρ ^ 3 →
      ((p c : ℕ) : ℝ) ^ (a ^ 2) ≤ Q0)
    (m : ℕ) (b : ℕ → Fin 3) (j : ℕ → ℕ) (hj : ∀ i, 1 ≤ j i)
    (hinc : ∀ i, i + 1 < m → lev p b j i < lev p b j (i + 1))
    (hlink : ∀ i, i + 1 < m → lev p b j (i + 1) ≤ ρ * lev p b j i)
    (h0 : 0 < m → Q0 < lev p b j 0)
    {i k : ℕ} (hik : i < k) (hk3 : k ≤ i + 3) (hkm : k < m) : b i ≠ b k := by
  intro hb
  have hm0 : 0 < m := by omega
  set P : ℝ := ((p (b i) : ℕ) : ℝ) with hPdef
  have hP2 : (2 : ℝ) ≤ P := by
    have := hp (b i)
    rw [hPdef]; exact_mod_cast this
  have hP1 : (1 : ℝ) ≤ P := by linarith
  have hPpos : 0 < P := by linarith
  have hlk : lev p b j k = P ^ (j k ^ 2) := by
    unfold lev; rw [← hb]
  have hli : lev p b j i = P ^ (j i ^ 2) := rfl
  -- strict increase from i to k
  have hmono := mono_le (lev p b j) m hinc (k - 1 - i) i (by omega)
  have hstep := hinc (k - 1) (by omega)
  have hlt : lev p b j i < lev p b j k := by
    have e1 : i + (k - 1 - i) = k - 1 := by omega
    have e2 : k - 1 + 1 = k := by omega
    rw [e1] at hmono
    rw [e2] at hstep
    exact lt_of_le_of_lt hmono hstep
  rw [hlk, hli] at hlt
  -- exponents
  have hexp : j i ^ 2 < j k ^ 2 := by
    by_contra hcon
    have hle : j k ^ 2 ≤ j i ^ 2 := by omega
    have := pow_le_pow_right₀ hP1 hle
    linarith
  have hjlt : j i < j k := by
    by_contra hcon
    have hle : j k ≤ j i := by omega
    have : j k ^ 2 ≤ j i ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hsq : j i ^ 2 + (2 * j i + 1) ≤ j k ^ 2 := by nlinarith
  -- upper bound by the links
  have hrat := ratio_le hρ (lev p b j) m hlink (k - i) i (by omega)
  have e3 : i + (k - i) = k := by omega
  rw [e3] at hrat
  have hrho : ρ ^ (k - i) ≤ ρ ^ 3 := pow_le_pow_right₀ hρ (by omega)
  have hlevpos : 0 < P ^ (j i ^ 2) := pow_pos hPpos _
  have hlow : P ^ (j i ^ 2) * P ^ (2 * j i + 1) ≤ P ^ (j k ^ 2) := by
    rw [← pow_add]; exact pow_le_pow_right₀ hP1 hsq
  have hup : P ^ (j k ^ 2) ≤ ρ ^ 3 * P ^ (j i ^ 2) := by
    rw [hlk, hli] at hrat
    calc P ^ (j k ^ 2) ≤ ρ ^ (k - i) * P ^ (j i ^ 2) := hrat
      _ ≤ ρ ^ 3 * P ^ (j i ^ 2) := by gcongr
  have hstepP : P ^ (2 * j i + 1) ≤ ρ ^ 3 := by
    have h3 : P ^ (j i ^ 2) * P ^ (2 * j i + 1) ≤ P ^ (j i ^ 2) * ρ ^ 3 := by
      calc P ^ (j i ^ 2) * P ^ (2 * j i + 1) ≤ P ^ (j k ^ 2) := hlow
        _ ≤ ρ ^ 3 * P ^ (j i ^ 2) := hup
        _ = P ^ (j i ^ 2) * ρ ^ 3 := by ring
    exact le_of_mul_le_mul_left h3 hlevpos
  have hle0 : lev p b j 0 ≤ lev p b j i := by
    have := mono_le (lev p b j) m hinc i 0 (by omega)
    simpa using this
  have hQ := hQ0 (b i) (j i) (hj i) hstepP
  have h00 := h0 hm0
  have hlev0 : lev p b j i = P ^ (j i ^ 2) := rfl
  linarith

theorem chain_le_three {ρ Q0 : ℝ} (hρ : 1 ≤ ρ) (p : Fin 3 → ℕ) (hp : ∀ c, 2 ≤ p c)
    (hQ0 : ∀ (c : Fin 3) (a : ℕ), 1 ≤ a → ((p c : ℕ) : ℝ) ^ (2 * a + 1) ≤ ρ ^ 3 →
      ((p c : ℕ) : ℝ) ^ (a ^ 2) ≤ Q0)
    (m : ℕ) (b : ℕ → Fin 3) (j : ℕ → ℕ) (hj : ∀ i, 1 ≤ j i)
    (hinc : ∀ i, i + 1 < m → lev p b j i < lev p b j (i + 1))
    (hlink : ∀ i, i + 1 < m → lev p b j (i + 1) ≤ ρ * lev p b j i)
    (h0 : 0 < m → Q0 < lev p b j 0) : m ≤ 3 := by
  by_contra hcon
  have h4 : 4 ≤ m := by omega
  obtain ⟨x, y, hxy, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun x : Fin 4 => b x.val) (by simp)
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hxy) with hlt | hlt
  · exact chain_no_same_base_near hρ p hp hQ0 m b j hj hinc hlink h0 hlt (by have := y.2; omega)
      (by have := y.2; omega) hf
  · exact chain_no_same_base_near hρ p hp hQ0 m b j hj hinc hlink h0 hlt (by have := x.2; omega)
      (by have := x.2; omega) hf.symm

theorem chain_distinct_bases {ρ Q0 : ℝ} (hρ : 1 ≤ ρ) (p : Fin 3 → ℕ) (hp : ∀ c, 2 ≤ p c)
    (hQ0 : ∀ (c : Fin 3) (a : ℕ), 1 ≤ a → ((p c : ℕ) : ℝ) ^ (2 * a + 1) ≤ ρ ^ 3 →
      ((p c : ℕ) : ℝ) ^ (a ^ 2) ≤ Q0)
    (m : ℕ) (b : ℕ → Fin 3) (j : ℕ → ℕ) (hj : ∀ i, 1 ≤ j i)
    (hinc : ∀ i, i + 1 < m → lev p b j i < lev p b j (i + 1))
    (hlink : ∀ i, i + 1 < m → lev p b j (i + 1) ≤ ρ * lev p b j i)
    (h0 : 0 < m → Q0 < lev p b j 0) :
    ∀ i k, i < k → k < m → b i ≠ b k := by
  intro i k hik hkm
  have hm3 := chain_le_three hρ p hp hQ0 m b j hj hinc hlink h0
  exact chain_no_same_base_near hρ p hp hQ0 m b j hj hinc hlink h0 hik (by omega) hkm

theorem chain_span {ρ : ℝ} (hρ : 1 ≤ ρ) (q : ℕ → ℝ) (m : ℕ) (hm : 0 < m) (hm3 : m ≤ 3)
    (hq0 : 0 < q 0) (hlink : ∀ i, i + 1 < m → q (i + 1) ≤ ρ * q i) :
    ρ * q (m - 1) ≤ ρ ^ 3 * q 0 := by
  have h := ratio_le hρ q m hlink (m - 1) 0 (by omega)
  have e : 0 + (m - 1) = m - 1 := by omega
  rw [e] at h
  have h0 : (0 : ℝ) ≤ ρ := by linarith
  calc ρ * q (m - 1) ≤ ρ * (ρ ^ (m - 1) * q 0) := by gcongr
    _ = ρ ^ m * q 0 := by
      have : ρ ^ m = ρ * ρ ^ (m - 1) := by
        rw [← pow_succ']; congr 1; omega
      rw [this]; ring
    _ ≤ ρ ^ 3 * q 0 := by gcongr

end ThreePrimesChainsM74
