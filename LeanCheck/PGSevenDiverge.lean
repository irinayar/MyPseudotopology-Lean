import Mathlib
import LeanCheck.PGSevenSieve

/-!
# PGseven, Remark 3.19: a set of odd primes with property (U) omits primes with divergent reciprocal sum

For a set `P` of odd primes let `InC P t` mean `t ≠ 0` and every prime factor of `t` lies in `P`
(that is, `t = ±∏ p^a` with `p ∈ P`, including `t = ±1`). Property (U): for every `δ ≠ 0` there are only
finitely many pairs `(t, t')` in `C(P)` with `t' - t = δ`.

If the omitted odd primes had a summable reciprocal family, the sieve (`PG.SevenSieve.sieve_core`, with
`M = 2` and the shifts `1`, `3`) would give arbitrarily large odd `y` such that `y` and `y + 2` have no
omitted prime factor, so (U) fails for `δ = 2`. This needs no set-theoretic hypothesis.
-/

namespace PG
namespace SevenDiverge

/-- `t = ±∏ p^a` with `p ∈ P`: nonzero, all prime factors in `P`. -/
def InC (P : Set ℕ) (t : ℤ) : Prop := t ≠ 0 ∧ ∀ q : ℕ, q.Prime → (q : ℤ) ∣ t → q ∈ P

/-- Property (U). -/
def HasU (P : Set ℕ) : Prop :=
  ∀ δ : ℤ, δ ≠ 0 → {z : ℤ × ℤ | InC P z.1 ∧ InC P z.2 ∧ z.2 - z.1 = δ}.Finite

/-- **Remark 3.19 of PGseven.** If `P` is a set of natural numbers (for the article, odd primes) and the reciprocals of
the odd primes outside `P` form a summable family, then `P` does not have property (U). The case that no odd
prime is omitted is included (the empty family is summable). -/
theorem not_hasU_of_summable (P : Set ℕ)
    (hsum : Summable fun q : {q : ℕ | q.Prime ∧ q ≠ 2 ∧ q ∉ P} => (1 : ℝ) / ((q : ℕ) : ℝ)) :
    ¬ HasU P := by
  intro hU
  have hfin := hU 2 (by norm_num)
  obtain ⟨b, hb⟩ := (hfin.image Prod.fst).bddAbove
  have hq3 : ∀ q ∈ {q : ℕ | q.Prime ∧ q ≠ 2 ∧ q ∉ P}, 3 ≤ q := by
    intro q hq
    have h2 := hq.1.two_le
    have := hq.2.1
    omega
  have hres : ∀ q ∈ {q : ℕ | q.Prime ∧ q ≠ 2 ∧ q ∉ P},
      ∃ t : ℤ, ∀ α ∈ ({1, 3} : Finset ℤ), ¬ (q : ℤ) ∣ α + (2 : ℕ) * t := by
    intro q hq
    have hqp := hq.1
    have hcard : (({1, 3} : Finset ℤ).image fun α : ℤ => (α : ZMod q)).card < q := by
      calc (({1, 3} : Finset ℤ).image fun α : ℤ => (α : ZMod q)).card
          ≤ ({1, 3} : Finset ℤ).card := Finset.card_image_le
        _ ≤ 2 := Finset.card_le_two
        _ < q := by have := hq3 q hq; omega
    refine PG.SevenSieve.exists_avoid hqp (M := 2) ?_ _ hcard
    intro h
    have := (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).1 h
    exact hq.2.1 this
  obtain ⟨t, ht, hts⟩ := PG.SevenSieve.sieve_core 2 (by norm_num) ({1, 3} : Finset ℤ)
    {q : ℕ | q.Prime ∧ q ≠ 2 ∧ q ∉ P} (fun q hq => hq.1)
    (fun q hq hdvd => hq.2.1 ((Nat.prime_dvd_prime_iff_eq hq.1 Nat.prime_two).1 hdvd)) hsum hres b.toNat
  have h1 := hts 1 (by simp)
  have h3 := hts 3 (by simp)
  have key : ∀ (n : ℤ), n = 1 + 2 * (t : ℤ) ∨ n = 3 + 2 * (t : ℤ) →
      ∀ q : ℕ, q.Prime → (q : ℤ) ∣ n → q ∈ P := by
    intro n hn q hq hdvd
    by_contra hqP
    have hq2 : q ≠ 2 := by
      rintro rfl
      rcases hn with rfl | rfl <;> omega
    have hqQ : q ∈ {q : ℕ | q.Prime ∧ q ≠ 2 ∧ q ∉ P} := ⟨hq, hq2, hqP⟩
    rcases hn with rfl | rfl
    · exact h1.2 q hqQ (by simpa using hdvd)
    · exact h3.2 q hqQ (by simpa using hdvd)
  have hmem : ((1 + 2 * (t : ℤ), 3 + 2 * (t : ℤ)) : ℤ × ℤ) ∈
      {z : ℤ × ℤ | InC P z.1 ∧ InC P z.2 ∧ z.2 - z.1 = 2} := by
    refine ⟨⟨by omega, key _ (Or.inl rfl)⟩, ⟨by omega, key _ (Or.inr rfl)⟩, by ring⟩
  have hle := hb ⟨_, hmem, rfl⟩
  simp only at hle
  have : (b.toNat : ℤ) < t := by exact_mod_cast ht
  have := Int.self_le_toNat b
  omega

end SevenDiverge
end PG
