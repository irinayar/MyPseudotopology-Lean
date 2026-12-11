import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# TwoPrimesCollatz: the exact windows of a cycle (Proposition "least number of odd elements")

A cycle of `T_q` with `A ≥ 1` odd elements `n i`, halvings `v i` and successor permutation `σ`:
`2^(v i) · n (σ i) = q · n i + 1`, all `n i ≥ 1`. Then, with `L = Σ v i`,
`q^A < 2^L ≤ (q+1)^A` (`window_T`). For `U_q` (`q · n i = 2^(v i) · n (σ i) + 1`): `(q-1)^A ≤ 2^L < q^A` (`window_U`).

Proof (as in the draft): multiply the `A` relations; `Π n (σ i) = Π n i` since `σ` is a bijection; compare
`q n_i < q n_i + 1 ≤ (q+1) n_i`, resp. `(q-1) n_i ≤ q n_i - 1 < q n_i`, factor by factor.
No cited theorem is used.
-/

open Finset

namespace TwoPrimesWindowsQ

/-- A product of positive naturals is strictly increased if one factor is strictly increased and the others do not decrease. -/
theorem strict_prod {ι : Type*} [DecidableEq ι] (s : Finset ι) (i0 : ι) (hi0 : i0 ∈ s) (f g : ι → ℕ)
    (hf : ∀ i, 0 < f i) (hfg : ∀ i, f i ≤ g i) (h0 : f i0 < g i0) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  rw [← Finset.mul_prod_erase s f hi0, ← Finset.mul_prod_erase s g hi0]
  have hPf : 0 < ∏ i ∈ s.erase i0, f i := Finset.prod_pos (fun i _ => hf i)
  have hle : ∏ i ∈ s.erase i0, f i ≤ ∏ i ∈ s.erase i0, g i := Finset.prod_le_prod (fun i _ => hfg i)
  calc f i0 * ∏ i ∈ s.erase i0, f i < g i0 * ∏ i ∈ s.erase i0, f i := by nlinarith
    _ ≤ g i0 * ∏ i ∈ s.erase i0, g i := Nat.mul_le_mul_left _ hle

theorem window_T {A : ℕ} (hA : 0 < A) (q : ℕ) (hq : 0 < q) (n v : Fin A → ℕ) (σ : Equiv.Perm (Fin A))
    (hn : ∀ i, 0 < n i) (h : ∀ i, 2 ^ v i * n (σ i) = q * n i + 1) :
    q ^ A < 2 ^ (∑ i, v i) ∧ 2 ^ (∑ i, v i) ≤ (q + 1) ^ A := by
  have hP : 0 < ∏ i, n i := Finset.prod_pos (fun i _ => hn i)
  have hprod : (∏ i, (2 ^ v i * n (σ i))) = 2 ^ (∑ i, v i) * ∏ i, n i := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Equiv.prod_comp σ n
  have heq : (∏ i, (2 ^ v i * n (σ i))) = ∏ i, (q * n i + 1) := Finset.prod_congr rfl (fun i _ => h i)
  have hlo : (∏ i, (q * n i)) < ∏ i, (q * n i + 1) :=
    strict_prod Finset.univ ⟨0, hA⟩ (Finset.mem_univ _) _ _ (fun i => Nat.mul_pos hq (hn i))
      (fun i => Nat.le_succ _) (Nat.lt_succ_self _)
  have hhi : (∏ i, (q * n i + 1)) ≤ ∏ i, ((q + 1) * n i) :=
    Finset.prod_le_prod (fun i _ => by have := hn i; nlinarith)
  have e1 : (∏ i, (q * n i)) = q ^ A * ∏ i, n i := by
    rw [Finset.prod_mul_distrib]; simp
  have e2 : (∏ i, ((q + 1) * n i)) = (q + 1) ^ A * ∏ i, n i := by
    rw [Finset.prod_mul_distrib]; simp
  rw [e1, ← heq, hprod] at hlo
  rw [← heq, hprod, e2] at hhi
  exact ⟨Nat.lt_of_mul_lt_mul_right hlo, Nat.le_of_mul_le_mul_right hhi hP⟩

theorem window_U {A : ℕ} (hA : 0 < A) (q : ℕ) (hq : 0 < q) (n v : Fin A → ℕ) (σ : Equiv.Perm (Fin A))
    (hn : ∀ i, 0 < n i) (h : ∀ i, q * n i = 2 ^ v i * n (σ i) + 1) :
    (q - 1) ^ A ≤ 2 ^ (∑ i, v i) ∧ 2 ^ (∑ i, v i) < q ^ A := by
  have hP : 0 < ∏ i, n i := Finset.prod_pos (fun i _ => hn i)
  have hprod : (∏ i, (2 ^ v i * n (σ i))) = 2 ^ (∑ i, v i) * ∏ i, n i := by
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum]
    congr 1
    exact Equiv.prod_comp σ n
  have hlo : (∏ i, ((q - 1) * n i)) ≤ ∏ i, (2 ^ v i * n (σ i)) :=
    Finset.prod_le_prod (fun i _ => by
      have h1 := h i
      have h2 := hn i
      have hsub : (q - 1) * n i + n i = q * n i := by
        calc (q - 1) * n i + n i = (q - 1 + 1) * n i := by ring
          _ = q * n i := by rw [Nat.sub_add_cancel hq]
      omega)
  have hhi : (∏ i, (2 ^ v i * n (σ i))) < ∏ i, (q * n i) :=
    strict_prod Finset.univ ⟨0, hA⟩ (Finset.mem_univ _) _ _
      (fun i => Nat.mul_pos (Nat.two_pow_pos _) (hn _))
      (fun i => by have := h i; omega) (by have := h ⟨0, hA⟩; omega)
  have e1 : (∏ i, ((q - 1) * n i)) = (q - 1) ^ A * ∏ i, n i := by
    rw [Finset.prod_mul_distrib]; simp
  have e2 : (∏ i, (q * n i)) = q ^ A * ∏ i, n i := by
    rw [Finset.prod_mul_distrib]; simp
  rw [e1, hprod] at hlo
  rw [hprod, e2] at hhi
  exact ⟨Nat.le_of_mul_le_mul_right hlo hP, Nat.lt_of_mul_lt_mul_right hhi⟩

end TwoPrimesWindowsQ
