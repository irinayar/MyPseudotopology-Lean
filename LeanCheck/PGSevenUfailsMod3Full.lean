import Mathlib
import LeanCheck.PGSevenUfailsMod3

/-!
# PGseven, Proposition `prop:Ufailsmod3`: the full statement

Building on `PGSevenUfailsMod3.one_mod_three_of_dvd_sq_add_mul_add_sq` (the core
number-theoretic fact) and on an abstract combinatorial engine for the Chinese-remainder
avoidance step (`PG.SevenAudit.pairs`, instantiated here against the concrete quadratic forms),
this proves the proposition in full: if `P` is a set of
primes with `3 ∈ P` such that only finitely many primes `≡ 1 (mod 3)` are missing from `P`, then
for every bound there is a `b` with `3 ∣ b` and `n_b = 3b^2-3b+1 > ` the bound, such that every
prime factor of `n_b` and of `n_b + 2` lies in `P`.

The only part of the article's Proposition not covered here is turning "for every bound, such a
`b` exists" into the stated "infinitely many pairs `(n_b, n_b+2)`" (an easy consequence, since the
`n_b` produced grow past any bound) and the positivity/parity remarks, which do not affect the
divisibility conclusion.
-/

set_option autoImplicit false

namespace PG
namespace SevenAudit

/-- `period t = ∏_{a ∈ t} (a+1)`. -/
def period : List Nat → Nat
  | [] => 1
  | a :: t => (a + 1) * period t

theorem period_pos (t : List Nat) : 0 < period t := by
  induction t with
  | nil => decide
  | cons a t ih => exact Nat.mul_pos (Nat.succ_pos _) ih

theorem period_dvd (t : List Nat) (a : Nat) (ha : a ∈ t) : a + 1 ∣ period t := by
  induction t with
  | nil => simp at ha
  | cons b t ih =>
    rcases List.mem_cons.mp ha with h | h
    · subst b; exact Nat.dvd_mul_right _ _
    · exact Nat.dvd_trans (ih h) (Nat.dvd_mul_left _ _)

/-- `N b = 3b^2 - 3b + 1 = 3 \cdot b \cdot (b-1) + 1`, matching the article's `n_b`. -/
def N (b : Nat) := 3 * (b * (b - 1)) + 1

/-- The Chinese-remainder avoidance step, in the abstract: given a list `F` of `p - 1` for every
exceptional prime `p`, and the number-theoretic fact `core` as a black box, there is, past any
bound, a `b` making both `N b` and `N b + 2` have all their prime factors in `P`. -/
theorem pairs (prime P : Nat → Prop) (F : List Nat)
    (gt : ∀ p, prime p → 1 < p)
    (three : P 3)
    (almost : ∀ p, prime p → p % 3 = 1 → ¬ P p → p - 1 ∈ F)
    (core : ∀ b p, 3 ∣ b → prime p → (p ∣ N b ∨ p ∣ N b + 2) → p = 3 ∨ p % 3 = 1)
    (limit : Nat) :
    ∃ b, 3 ∣ b ∧ limit < N b ∧ ∀ p, prime p → (p ∣ N b ∨ p ∣ N b + 2) → P p := by
  let b := 3 * (period F * (limit + 2))
  have h3 : 3 ∣ b := Nat.dvd_mul_right _ _
  have hb : limit + 2 ≤ b :=
    Nat.le_trans (Nat.le_mul_of_pos_left _ (period_pos F))
      (Nat.le_mul_of_pos_left _ (by decide : 0 < 3))
  refine ⟨b, h3, ?_, ?_⟩
  · have h := Nat.le_mul_of_pos_right b (show 0 < b - 1 by omega)
    unfold N; omega
  · intro p hp hd
    have hp1 := gt p hp
    rcases core b p h3 hp hd with e | e
    · rw [e]; exact three
    by_cases ok : P p
    · exact ok
    exfalso
    have u := period_dvd F _ (almost p hp e ok)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ p)] at u
    have v : p ∣ b :=
      Nat.dvd_trans u (Nat.dvd_trans (Nat.dvd_mul_right _ (limit + 2)) (Nat.dvd_mul_left _ 3))
    have w : p ∣ 3 * (b * (b - 1)) :=
      Nat.dvd_trans v (Nat.dvd_trans (Nat.dvd_mul_right _ _) (Nat.dvd_mul_left _ _))
    unfold N at hd
    rcases hd with h | h
    · have := Nat.dvd_one.mp ((Nat.dvd_add_right w).mp h); omega
    · rw [Nat.add_assoc] at h
      have hle := Nat.le_of_dvd (by decide : 0 < 1 + 2) ((Nat.dvd_add_right w).mp h)
      omega

/-- The concrete core fact: for `3 ∣ b`, a prime dividing `N b` or `N b + 2` is `3` or
`≡ 1 (mod 3)`. Derived from `PGSevenUfailsMod3.one_mod_three_of_dvd_sq_add_mul_add_sq`. -/
theorem core_mod3 (b p : Nat) (h3b : 3 ∣ b) (hp : p.Prime)
    (hd : p ∣ N b ∨ p ∣ N b + 2) : p = 3 ∨ p % 3 = 1 := by
  by_cases hp3 : p = 3
  · exact Or.inl hp3
  right
  rcases Nat.eq_zero_or_pos b with hb0 | hbpos
  · subst hb0
    simp only [N] at hd
    rcases hd with h | h
    · exact absurd (Nat.le_of_dvd one_pos h) (by have := hp.two_le; omega)
    · exfalso; exact hp3 ((Nat.prime_dvd_prime_iff_eq hp (by norm_num)).mp h)
  · have hfp : Fact p.Prime := ⟨hp⟩
    have hcast : ((N b : ℕ) : ℤ) = ((b : ℤ) - 1) ^ 2 + ((b : ℤ) - 1) * (b : ℤ) + (b : ℤ) ^ 2 := by
      unfold N
      push_cast [Nat.cast_sub hbpos]
      ring
    have hcop : ¬ ((p : ℤ) ∣ ((b : ℤ) - 1) ∧ (p : ℤ) ∣ (b : ℤ)) := by
      rintro ⟨h1, h2⟩
      have : (p : ℤ) ∣ 1 := by
        have := dvd_sub h2 h1
        simpa using this
      have hp2 := hp.two_le
      have hle := Int.le_of_dvd one_pos this
      have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
      omega
    rcases hd with h | h
    · have hz : (p : ℤ) ∣ ((b : ℤ) - 1) ^ 2 + ((b : ℤ) - 1) * (b : ℤ) + (b : ℤ) ^ 2 := by
        rw [← hcast]; exact_mod_cast h
      by_cases hyb : (p : ℤ) ∣ (b : ℤ)
      · -- p ∤ (b - 1), use the lemma with coordinates swapped: Q(b, b-1) = Q(b-1, b)
        have hynot : ¬ (p : ℤ) ∣ ((b : ℤ) - 1) := fun h1 => hcop ⟨h1, hyb⟩
        have hz' : (p : ℤ) ∣ (b : ℤ) ^ 2 + (b : ℤ) * ((b : ℤ) - 1) + ((b : ℤ) - 1) ^ 2 := by
          have heq : (b : ℤ) ^ 2 + (b : ℤ) * ((b : ℤ) - 1) + ((b : ℤ) - 1) ^ 2
              = ((b : ℤ) - 1) ^ 2 + ((b : ℤ) - 1) * (b : ℤ) + (b : ℤ) ^ 2 := by ring
          rw [heq]; exact hz
        exact SevenUfailsMod3.one_mod_three_of_dvd_sq_add_mul_add_sq hp hp3
          (b : ℤ) ((b : ℤ) - 1) hynot hz'
      · exact SevenUfailsMod3.one_mod_three_of_dvd_sq_add_mul_add_sq hp hp3
          ((b : ℤ) - 1) (b : ℤ) hyb hz
    · have hcast2 : ((N b + 2 : ℕ) : ℤ) = 3 * ((b : ℤ) ^ 2 - (b : ℤ) + 1) := by
        have : ((N b + 2 : ℕ) : ℤ) = ((N b : ℕ) : ℤ) + 2 := by push_cast; ring
        rw [this, hcast]; ring
      have hz3 : (p : ℤ) ∣ 3 * ((b : ℤ) ^ 2 - (b : ℤ) + 1) := by
        rw [← hcast2]; exact_mod_cast h
      have hz : (p : ℤ) ∣ (b : ℤ) ^ 2 - (b : ℤ) + 1 := by
        rcases (Int.Prime.dvd_mul' (by exact_mod_cast hp) hz3) with h' | h'
        · exfalso; apply hp3
          have hp2 : (0 : ℤ) < 3 := by norm_num
          have hle := Int.le_of_dvd hp2 h'
          have hppos : (0 : ℤ) < p := by exact_mod_cast hp.pos
          have hp3eq : (p : ℤ) = 3 := by
            have hge : (1:ℤ) ≤ p := by exact_mod_cast hp.one_le
            interval_cases (p : ℤ) <;> omega
          exact_mod_cast hp3eq
        · exact h'
      have hQ : (b : ℤ) ^ 2 - (b : ℤ) + 1 = (b : ℤ) ^ 2 + (b : ℤ) * (-1 : ℤ) + (-1 : ℤ) ^ 2 := by
        ring
      have hy0 : ¬ (p : ℤ) ∣ (-1 : ℤ) := by
        intro hdvd
        have h1 : (p : ℤ) ∣ 1 := dvd_neg.mp hdvd
        have h2 := Int.le_of_dvd one_pos h1
        have hp2 : (2 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp.two_le
        omega
      rw [hQ] at hz
      exact SevenUfailsMod3.one_mod_three_of_dvd_sq_add_mul_add_sq hp hp3
        (b : ℤ) (-1 : ℤ) hy0 hz

/-- The full proposition for discriminant `-3`: if `3 ∈ P` and only finitely many primes
`≡ 1 (mod 3)` are missing from `P` (witnessed by the list `F` of their predecessors), then past
any bound there is a `b` with `3 ∣ b` such that `N b` and `N b + 2` both have all their prime
factors in `P`. -/
theorem ufailsmod3_full (P : Nat → Prop) (F : List Nat) (three : P 3)
    (almost : ∀ p, p.Prime → p % 3 = 1 → ¬ P p → p - 1 ∈ F) (limit : Nat) :
    ∃ b, 3 ∣ b ∧ limit < N b ∧ ∀ p, p.Prime → (p ∣ N b ∨ p ∣ N b + 2) → P p :=
  pairs Nat.Prime P F (fun _ hp => hp.one_lt) three almost core_mod3 limit

end SevenAudit
end PG
