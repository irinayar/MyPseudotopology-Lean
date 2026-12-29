import LeanCheck.PVGEightSupport
import Mathlib.Algebra.BigOperators.Fin

/-!
# A boundary law exists for every even number of sites

The uniform law on all balanced patterns.
-/

open Finset

namespace PVGEight

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- All balanced sign patterns. -/
def bal (V : Type*) [Fintype V] [DecidableEq V] : Finset (V → ℤ) :=
  (Fintype.piFinset fun _ => ({1, -1} : Finset ℤ)).filter fun x => ∑ v, x v = 0

theorem mem_bal {x : V → ℤ} : x ∈ bal V ↔ (∀ v, x v = 1 ∨ x v = -1) ∧ ∑ v, x v = 0 := by
  simp [bal, Fintype.mem_piFinset]

/-- Exchanging two sites does not change sums over all balanced patterns. -/
theorem bal_swap (a b : V) (f : (V → ℤ) → ℝ) :
    ∑ x ∈ bal V, f (x ∘ Equiv.swap a b) = ∑ x ∈ bal V, f x := by
  have m : ∀ x ∈ bal V, x ∘ Equiv.swap a b ∈ bal V := by
    intro x hx
    obtain ⟨h1, h2⟩ := mem_bal.mp hx
    exact mem_bal.mpr ⟨fun v => h1 _, by rw [← h2]; exact Equiv.sum_comp (Equiv.swap a b) x⟩
  have i : ∀ x : V → ℤ, (x ∘ Equiv.swap a b) ∘ Equiv.swap a b = x := by
    intro x; funext v; simp
  exact sum_nbij' (fun x => x ∘ Equiv.swap a b) (fun x => x ∘ Equiv.swap a b) m m
    (fun x _ => i x) (fun x _ => i x) (fun x _ => rfl)

/-- The uniform law on all balanced patterns is a boundary law. -/
theorem bal_law (hV : 2 ≤ Fintype.card V) (ne : (bal V).Nonempty) :
    IsBoundaryLaw (bal V) fun _ => 1 / ((bal V).card : ℝ) := by
  have c0 : (0 : ℝ) < (bal V).card := by exact_mod_cast card_pos.mpr ne
  have hm : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hV
  refine ⟨fun _ _ => by positivity, fun x hx => (mem_bal.mp hx).1, ?_, ?_, ?_⟩
  · rw [sum_const, nsmul_eq_mul]; field_simp
  · intro v
    rw [← mul_sum]
    have eq : ∀ u, ∑ x ∈ bal V, (x u : ℝ) = ∑ x ∈ bal V, (x v : ℝ) := by
      intro u
      rw [← bal_swap u v fun x => (x u : ℝ)]
      exact sum_congr rfl fun x _ => by simp
    have z : ∑ u, ∑ x ∈ bal V, (x u : ℝ) = 0 := by
      rw [sum_comm]
      exact sum_eq_zero fun x hx => by exact_mod_cast (mem_bal.mp hx).2
    rw [sum_congr rfl fun u _ => eq u, sum_const, card_univ, nsmul_eq_mul] at z
    rw [(mul_eq_zero.mp z).resolve_left (by linarith), mul_zero]
  · intro u v huv
    rw [← mul_sum]
    have eq : ∀ t ∈ univ.erase u, ∑ x ∈ bal V, (x u : ℝ) * (x t : ℝ)
        = ∑ x ∈ bal V, (x u : ℝ) * (x v : ℝ) := by
      intro t ht
      rw [← bal_swap t v fun x => (x u : ℝ) * (x t : ℝ)]
      refine sum_congr rfl fun x _ => ?_
      simp [Equiv.swap_apply_of_ne_of_ne (ne_of_mem_erase ht).symm huv]
    have z : ∑ t, ∑ x ∈ bal V, (x u : ℝ) * (x t : ℝ) = 0 := by
      rw [sum_comm]
      refine sum_eq_zero fun x hx => ?_
      rw [← mul_sum]
      have : ∑ t, (x t : ℝ) = 0 := by exact_mod_cast (mem_bal.mp hx).2
      rw [this, mul_zero]
    have d : ∑ x ∈ bal V, (x u : ℝ) * (x u : ℝ) = (bal V).card := by
      rw [card_eq_sum_ones]; push_cast
      refine sum_congr rfl fun x hx => ?_
      rcases (mem_bal.mp hx).1 u with h | h <;> simp [h]
    rw [← add_sum_erase _ _ (mem_univ u), d, sum_congr rfl eq, sum_const,
      card_erase_of_mem (mem_univ u), card_univ, nsmul_eq_mul, Nat.cast_sub (by omega),
      Nat.cast_one] at z
    have h1 : (Fintype.card V : ℝ) - 1 ≠ 0 := by linarith
    field_simp
    linarith

/-- For every even number of sites there is a boundary law. -/
theorem hasLaw_even {m : ℕ} (hm : 1 ≤ m) : ∃ k, HasLaw (Fin (2 * m)) k := by
  refine ⟨_, bal _, _, bal_law (by rw [Fintype.card_fin]; omega) ?_, le_refl _⟩
  refine ⟨fun v => (-1) ^ (v : ℕ), mem_bal.mpr ⟨fun v => neg_one_pow_eq_or ℤ _, ?_⟩⟩
  rw [Fin.sum_univ_eq_sum_range (fun i => (-1 : ℤ) ^ i)]
  induction m with
  | zero => simp
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | h
    · simp [sum_range_succ]
    · rw [show 2 * (m + 1) = 2 * m + 1 + 1 by ring, sum_range_succ, sum_range_succ, ih h]
      simp [pow_succ, pow_mul]

/-- For an odd number of sites there is none. -/
theorem IsBoundaryLaw.even_card {s : Finset (V → ℤ)} {p : (V → ℤ) → ℝ} (h : IsBoundaryLaw s p)
    (hV : 2 ≤ Fintype.card V) : Even (Fintype.card V) := by
  obtain ⟨x, hx⟩ : s.Nonempty := by
    by_contra hn
    have := h.total
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at this
    exact zero_ne_one this
  have b := h.balanced hV hx
  have : (2 : ℤ) ∣ ∑ v, (x v + 1) := dvd_sum fun v _ => by
    rcases h.sign x hx v with h | h <;> rw [h] <;> norm_num
  rw [sum_add_distrib, b, sum_const, card_univ, nsmul_eq_mul] at this
  rw [Nat.even_iff]; omega

end PVGEight
