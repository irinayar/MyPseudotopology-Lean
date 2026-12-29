import Mathlib

/-!
# PGeight, Theorem `thm:iterpersist`: elementary steps

* `digits_eq`: two base-`b` expansions with digits `< b` and the same value have the same digits
  (used to exclude degree `l ≥ 2`).
* `mulIter D B j`: the set `D^j B` of products `d₁ ⋯ d_j c`, `dᵢ ∈ D`, `c ∈ B`.
* `four_pow_dvd`: if every element of `D` is divisible by `4`, every element of `D^j B` is
  divisible by `4^j`.
* `iInter_empty`: if moreover `0 ∉ B`, no integer lies in every `D^j B`.
* `mul_mem_succ`: `c ∈ D^j B` and `d ∈ D` give `d * c ∈ D^(j+1) B` (the easy inclusion).
-/

namespace PG
namespace EightIterPersist

open Finset

theorem digits_eq (b : ℕ) (e f : ℕ → ℕ) (he : ∀ i, e i < b) (hf : ∀ i, f i < b) :
    ∀ N : ℕ, ∑ i ∈ range N, e i * b ^ i = ∑ i ∈ range N, f i * b ^ i → ∀ i < N, e i = f i := by
  intro N
  induction N generalizing e f with
  | zero => intro _ i hi; omega
  | succ N ih =>
    intro hsum i hi
    rw [sum_range_succ', sum_range_succ'] at hsum
    simp only [pow_zero, mul_one] at hsum
    have hfac : ∀ g : ℕ → ℕ, ∑ k ∈ range N, g (k + 1) * b ^ (k + 1) =
        b * ∑ k ∈ range N, g (k + 1) * b ^ k := by
      intro g
      rw [mul_sum]
      refine sum_congr rfl fun k _ => by ring
    rw [hfac e, hfac f] at hsum
    have h0 : e 0 = f 0 := by
      have := congrArg (· % b) hsum
      simp only [Nat.mul_add_mod] at this
      rwa [Nat.mod_eq_of_lt (he 0), Nat.mod_eq_of_lt (hf 0)] at this
    have hb : 0 < b := lt_of_le_of_lt (Nat.zero_le _) (he 0)
    have hrest : ∑ k ∈ range N, e (k + 1) * b ^ k = ∑ k ∈ range N, f (k + 1) * b ^ k := by
      rw [h0] at hsum
      have := Nat.add_right_cancel hsum
      exact Nat.eq_of_mul_eq_mul_left hb this
    rcases i with _ | i
    · exact h0
    · exact ih (fun k => e (k + 1)) (fun k => f (k + 1)) (fun k => he _) (fun k => hf _)
        hrest i (by omega)

/-- `D^j B`. -/
def mulIter (D B : Set ℤ) : ℕ → Set ℤ
  | 0 => B
  | j + 1 => {x | ∃ d ∈ D, ∃ c ∈ mulIter D B j, x = d * c}

theorem mul_mem_succ (D B : Set ℤ) (j : ℕ) {c d : ℤ} (hc : c ∈ mulIter D B j) (hd : d ∈ D) :
    d * c ∈ mulIter D B (j + 1) :=
  ⟨d, hd, c, hc, rfl⟩

theorem four_pow_dvd (D B : Set ℤ) (hD : ∀ d ∈ D, (4 : ℤ) ∣ d) :
    ∀ j : ℕ, ∀ x ∈ mulIter D B j, (4 : ℤ) ^ j ∣ x := by
  intro j
  induction j with
  | zero => intro x _; simp
  | succ j ih =>
    rintro x ⟨d, hd, c, hc, rfl⟩
    rw [pow_succ, mul_comm ((4 : ℤ) ^ j) 4]
    exact mul_dvd_mul (hD d hd) (ih c hc)

theorem ne_zero_mem (D B : Set ℤ) (hD : ∀ d ∈ D, d ≠ 0) (hB : (0 : ℤ) ∉ B) :
    ∀ j : ℕ, ∀ x ∈ mulIter D B j, x ≠ 0 := by
  intro j
  induction j with
  | zero => intro x hx h; exact hB (h ▸ hx)
  | succ j ih =>
    rintro x ⟨d, hd, c, hc, rfl⟩
    exact mul_ne_zero (hD d hd) (ih c hc)

theorem iInter_empty (D B : Set ℤ) (hD : ∀ d ∈ D, (4 : ℤ) ∣ d) (hD0 : ∀ d ∈ D, d ≠ 0)
    (hB : (0 : ℤ) ∉ B) : (⋂ j, mulIter D B j) = ∅ := by
  ext x
  simp only [Set.mem_iInter, Set.mem_empty_iff_false, iff_false, not_forall]
  by_contra h
  push Not at h
  have hx0 : x ≠ 0 := ne_zero_mem D B hD0 hB 0 x (h 0)
  have hdvd := four_pow_dvd D B hD x.natAbs.succ x (h _)
  have hle := Int.le_of_dvd (by exact_mod_cast Int.natAbs_pos.2 hx0) ((Int.dvd_natAbs).2 hdvd)
  have hlt : (x.natAbs : ℤ) < (4 : ℤ) ^ x.natAbs.succ := by
    have : x.natAbs < 4 ^ x.natAbs.succ :=
      lt_of_lt_of_le (Nat.lt_succ_self _) (le_of_lt (Nat.lt_pow_self (by norm_num)))
    exact_mod_cast this
  omega

end EightIterPersist
end PG
