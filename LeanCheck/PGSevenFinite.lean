import Mathlib
import LeanCheck.PGSixPrimes

/-!
# PGseven: finitely many exceptional primes (Lean check of `prop:tpfinite`)

For a set `P` of primes let `T_P` be the odd integers with a prime factor outside `P`, and
`E ∪ {0} = 2ℤ ∪ T_P` (`PG.PrimesSix.EP`). The module `PGSixPrimes` shows that `V_E` is not the vicinity
filter of a pseudotopological group convergence on `ℤ` when `P` contains every prime `p ∤ d` for which
`-d` is a square modulo `p` and omits an odd prime `q ∤ d`.

Here the hypothesis is weakened: it suffices that `P` contains all but finitely many such primes. The
witnesses are `X = {d (2^i)^2}` and `Y = {(m^j)^2}` with `m = q * (product of the exceptional primes)`: every
prime factor of `m` divides `b = m^j`, so an exceptional prime cannot divide `b^2 + d a^2`, and the
argument of `PGSixPrimes` applies to all the other primes.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

set_option autoImplicit false

open Set Filter

namespace PG
namespace SevenFinite

open PG.PrimesSix

/-- A prime dividing `q * ∏ F` is `q` or lies in `F` (all members of `F` prime). -/
theorem prime_dvd_mul_prod {q : ℕ} (hq : q.Prime) (F : Finset ℕ) (hF : ∀ x ∈ F, x.Prime) {p : ℕ}
    (hp : p.Prime) (h : p ∣ q * ∏ x ∈ F, x) : p = q ∨ p ∈ F := by
  rcases (Nat.Prime.dvd_mul hp).mp h with h1 | h2
  · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp hq).mp h1)
  · obtain ⟨x, hx, hpx⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) _).mp h2
    exact Or.inr (by rwa [(Nat.prime_dvd_prime_iff_eq hp (hF x hx)).mp hpx])

variable {Conv : Filter ℤ → ℤ → Prop}

/-- **`prop:tpfinite`**: let `d ≠ 0`. If all but finitely many primes `p ≠ 2` with `p ∤ d` for which `-d`
is a square modulo `p` lie in `P`, and `P` omits a prime `q ≠ 2` with `q ∤ d`, then `V_E` is not the
vicinity filter of a pseudotopological group convergence on `ℤ`. -/
theorem tpfinite (hC : IsPGConv Conv) {P : Set ℕ} {d : ℤ} (hd : d ≠ 0)
    (hfin : {p : ℕ | p.Prime ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ d ∧ IsSquare (-(d : ZMod p)) ∧ p ∉ P}.Finite)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqd : ¬ (q : ℤ) ∣ d) (hqP : q ∉ P) :
    ¬ CrossSix.IsVicinityOf Conv (EP P) := by
  classical
  set F : Finset ℕ := hfin.toFinset with hFdef
  have hFmem : ∀ p : ℕ, p ∈ F ↔ (p.Prime ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ d ∧ IsSquare (-(d : ZMod p)) ∧ p ∉ P) := by
    intro p; simp [hFdef]
  have hFprime : ∀ x ∈ F, x.Prime := fun x hx => ((hFmem x).mp hx).1
  set m : ℕ := q * ∏ x ∈ F, x with hmdef
  have hdm : ∀ p : ℕ, p.Prime → p ∣ m → p = q ∨ p ∈ F := fun p hp h =>
    prime_dvd_mul_prod hq F hFprime hp h
  have hqm : q ∣ m := Dvd.intro _ rfl
  have hm2 : 2 ≤ m := by
    have hpos : 0 < ∏ x ∈ F, x := Finset.prod_pos (fun x hx => (hFprime x hx).pos)
    calc 2 ≤ q := hq.two_le
      _ ≤ q * ∏ x ∈ F, x := Nat.le_mul_of_pos_right q hpos
  have hm_odd : ¬ 2 ∣ m := by
    intro h2
    rcases hdm 2 Nat.prime_two h2 with h | h
    · exact hq2 h.symm
    · exact ((hFmem 2).mp h).2.1 rfl
  have hmodd : Odd (m : ℤ) := by
    have : Odd m := Nat.odd_iff.mpr (by omega)
    exact_mod_cast this
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hE0 : (0 : ℤ) ∉ EP P := fun h => h.1 rfl
  refine CrossSix.one_sided hC hE0 id (fun F hF => by simpa using hF)
    (X := Set.range fun i : ℕ => d * ((2 : ℤ) ^ (i + 1)) ^ 2)
    (Y := Set.range fun j : ℕ => ((m : ℤ) ^ (j + 1)) ^ 2) ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    refine ⟨mul_ne_zero hd (pow_ne_zero _ (pow_ne_zero _ two_ne_zero)), Or.inl ?_⟩
    exact Even.mul_left (Int.even_pow.mpr ⟨Int.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩,
      two_ne_zero⟩) d
  · rintro _ ⟨j, rfl⟩
    refine ⟨pow_ne_zero _ (pow_ne_zero _ hm0), Or.inr ⟨(hmodd.pow).pow, q, hq, hqP, ?_⟩⟩
    have hqm' : (q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hqm
    exact dvd_pow (dvd_pow hqm' (Nat.succ_ne_zero _)) two_ne_zero
  · apply Set.infinite_range_of_injective
    intro i j h
    have h1 : ((2 : ℤ) ^ (i + 1)) ^ 2 = ((2 : ℤ) ^ (j + 1)) ^ 2 := mul_left_cancel₀ hd h
    have h' : (2 : ℤ) ^ ((i + 1) * 2) = 2 ^ ((j + 1) * 2) := by
      rw [pow_mul, pow_mul]; exact h1
    have h'' : (2 : ℕ) ^ ((i + 1) * 2) = 2 ^ ((j + 1) * 2) := by exact_mod_cast h'
    have := Nat.pow_right_injective (le_refl 2) h''
    omega
  · apply Set.infinite_range_of_injective
    intro i j h
    have h' : (m : ℤ) ^ ((i + 1) * 2) = m ^ ((j + 1) * 2) := by
      rw [pow_mul, pow_mul]; exact h
    have h'' : m ^ ((i + 1) * 2) = m ^ ((j + 1) * 2) := by exact_mod_cast h'
    have := Nat.pow_right_injective hm2 h''
    omega
  · rintro _ ⟨i, rfl⟩
    refine (Set.finite_empty).subset ?_
    rintro _ ⟨⟨j, rfl⟩, hmem⟩
    have hodd : Odd (d * ((2 : ℤ) ^ (i + 1)) ^ 2 + ((m : ℤ) ^ (j + 1)) ^ 2) := by
      have hev : Even (d * ((2 : ℤ) ^ (i + 1)) ^ 2) :=
        Even.mul_left (Int.even_pow.mpr ⟨Int.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩,
          two_ne_zero⟩) d
      exact hev.add_odd (hmodd.pow).pow
    refine not_mem_EP hodd ?_ (by simpa using hmem)
    intro p hp hdvd
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (by exact_mod_cast hdvd))
    have hdvd' : (p : ℤ) ∣ ((m : ℤ) ^ (j + 1)) ^ 2 + d * ((2 : ℤ) ^ (i + 1)) ^ 2 := by
      rwa [add_comm] at hdvd
    have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpb : (p : ℤ) ∣ ((m : ℤ) ^ (j + 1)) ^ 2 → p ∣ m := by
      intro h
      have : (p : ℤ) ∣ (m : ℤ) := hpr.dvd_of_dvd_pow (hpr.dvd_of_dvd_pow h)
      exact Int.natCast_dvd_natCast.mp this
    have hpd : ¬ (p : ℤ) ∣ d := by
      intro hpd
      have hb : (p : ℤ) ∣ ((m : ℤ) ^ (j + 1)) ^ 2 :=
        (dvd_add_left (dvd_mul_of_dvd_left hpd _)).mp hdvd'
      rcases hdm p hp (hpb hb) with h | h
      · subst h; exact hqd hpd
      · exact ((hFmem p).mp h).2.2.1 hpd
    by_contra hpP
    have hsq := isSquare_of_dvd_sq_add hp _ _ d (not_dvd_two_pow hp hp2 _) hdvd'
    have hpF : p ∈ F := (hFmem p).mpr ⟨hp, hp2, hpd, hsq, hpP⟩
    have hpm : p ∣ m := by
      have : p ∣ q * ∏ x ∈ F, x := by
        rw [Nat.Prime.dvd_mul hp]
        exact Or.inr ((Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) _).mpr ⟨p, hpF, dvd_rfl⟩)
      exact this
    have hpm' : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hpm
    have hb : (p : ℤ) ∣ ((m : ℤ) ^ (j + 1)) ^ 2 := dvd_pow (dvd_pow hpm' (Nat.succ_ne_zero _)) two_ne_zero
    have hda : (p : ℤ) ∣ d * ((2 : ℤ) ^ (i + 1)) ^ 2 := (dvd_add_right hb).mp hdvd'
    rcases hpr.dvd_or_dvd hda with h | h
    · exact hpd h
    · exact not_dvd_two_pow hp hp2 _ (hpr.dvd_of_dvd_pow h)

/-- **`prop:tppowers`**: let `k ≥ 0`. If only finitely many primes `p` with `2 ^ (k+1) ∣ p - 1` lie
outside `P`, and `P` omits a prime `q ≠ 2`, then `V_E` is not the vicinity filter of a pseudotopological
group convergence on `ℤ`. -/
theorem tppowers_finite (hC : IsPGConv Conv) {P : Set ℕ} (k : ℕ)
    (hfin : {p : ℕ | p.Prime ∧ 2 ^ (k + 1) ∣ p - 1 ∧ p ∉ P}.Finite)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqP : q ∉ P) :
    ¬ CrossSix.IsVicinityOf Conv (EP P) := by
  classical
  set F : Finset ℕ := hfin.toFinset with hFdef
  have hFmem : ∀ p : ℕ, p ∈ F ↔ (p.Prime ∧ 2 ^ (k + 1) ∣ p - 1 ∧ p ∉ P) := by
    intro p; simp [hFdef]
  have hFprime : ∀ x ∈ F, x.Prime := fun x hx => ((hFmem x).mp hx).1
  have hF2 : ∀ x ∈ F, x ≠ 2 := by
    intro x hx h2
    have := ((hFmem x).mp hx).2.1
    subst h2
    simp at this
  set m : ℕ := q * ∏ x ∈ F, x with hmdef
  have hdm : ∀ p : ℕ, p.Prime → p ∣ m → p = q ∨ p ∈ F := fun p hp h =>
    prime_dvd_mul_prod hq F hFprime hp h
  have hqm : q ∣ m := Dvd.intro _ rfl
  have hm2 : 2 ≤ m := by
    have hpos : 0 < ∏ x ∈ F, x := Finset.prod_pos (fun x hx => (hFprime x hx).pos)
    calc 2 ≤ q := hq.two_le
      _ ≤ q * ∏ x ∈ F, x := Nat.le_mul_of_pos_right q hpos
  have hm_odd : ¬ 2 ∣ m := by
    intro h2
    rcases hdm 2 Nat.prime_two h2 with h | h
    · exact hq2 h.symm
    · exact hF2 2 h rfl
  have hmodd : Odd (m : ℤ) := by
    have : Odd m := Nat.odd_iff.mpr (by omega)
    exact_mod_cast this
  have hm0 : (m : ℤ) ≠ 0 := by exact_mod_cast (by omega : m ≠ 0)
  have hN : 2 ^ k ≠ 0 := (pow_pos two_pos k).ne'
  have hE0 : (0 : ℤ) ∉ EP P := fun h => h.1 rfl
  refine CrossSix.one_sided hC hE0 id (fun F hF => by simpa using hF)
    (X := Set.range fun i : ℕ => ((2 : ℤ) ^ (i + 1)) ^ (2 ^ k))
    (Y := Set.range fun j : ℕ => ((m : ℤ) ^ (j + 1)) ^ (2 ^ k)) ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    refine ⟨pow_ne_zero _ (pow_ne_zero _ two_ne_zero), Or.inl ?_⟩
    exact Int.even_pow.mpr ⟨Int.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩, hN⟩
  · rintro _ ⟨j, rfl⟩
    refine ⟨pow_ne_zero _ (pow_ne_zero _ hm0), Or.inr ⟨(hmodd.pow).pow, q, hq, hqP, ?_⟩⟩
    have hqm' : (q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hqm
    exact dvd_pow (dvd_pow hqm' (Nat.succ_ne_zero _)) hN
  · apply Set.infinite_range_of_injective
    intro i j h
    have h' : (2 : ℤ) ^ ((i + 1) * 2 ^ k) = 2 ^ ((j + 1) * 2 ^ k) := by
      rw [pow_mul, pow_mul]; exact h
    have h'' : (2 : ℕ) ^ ((i + 1) * 2 ^ k) = 2 ^ ((j + 1) * 2 ^ k) := by exact_mod_cast h'
    have := Nat.pow_right_injective (le_refl 2) h''
    have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero hN
    have := Nat.eq_of_mul_eq_mul_right hpos this
    omega
  · apply Set.infinite_range_of_injective
    intro i j h
    have h' : (m : ℤ) ^ ((i + 1) * 2 ^ k) = m ^ ((j + 1) * 2 ^ k) := by
      rw [pow_mul, pow_mul]; exact h
    have h'' : m ^ ((i + 1) * 2 ^ k) = m ^ ((j + 1) * 2 ^ k) := by exact_mod_cast h'
    have := Nat.pow_right_injective hm2 h''
    have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero hN
    have := Nat.eq_of_mul_eq_mul_right hpos this
    omega
  · rintro _ ⟨i, rfl⟩
    refine (Set.finite_empty).subset ?_
    rintro _ ⟨⟨j, rfl⟩, hmem⟩
    have hodd : Odd (((2 : ℤ) ^ (i + 1)) ^ (2 ^ k) + ((m : ℤ) ^ (j + 1)) ^ (2 ^ k)) := by
      have hev : Even (((2 : ℤ) ^ (i + 1)) ^ (2 ^ k)) :=
        Int.even_pow.mpr ⟨Int.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩, hN⟩
      exact hev.add_odd (hmodd.pow).pow
    refine not_mem_EP hodd ?_ (by simpa using hmem)
    intro p hp hdvd
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (by exact_mod_cast hdvd))
    have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hnb : ¬ (p : ℤ) ∣ (m : ℤ) ^ (j + 1) := by
      intro hb
      have hbN : (p : ℤ) ∣ ((m : ℤ) ^ (j + 1)) ^ (2 ^ k) := dvd_pow hb hN
      have haN : (p : ℤ) ∣ ((2 : ℤ) ^ (i + 1)) ^ (2 ^ k) := (dvd_add_left hbN).mp hdvd
      have ha : (p : ℤ) ∣ (2 : ℤ) ^ (i + 1) := hpr.dvd_of_dvd_pow haN
      exact not_dvd_two_pow hp hp2 _ ha
    by_contra hpP
    have hord : 2 ^ (k + 1) ∣ p - 1 :=
      prime_dvd_pow_add hp hp2 k ((2 : ℤ) ^ (i + 1)) ((m : ℤ) ^ (j + 1)) hnb
        (by simpa using hdvd)
    have hpF : p ∈ F := (hFmem p).mpr ⟨hp, hord, hpP⟩
    have hpm : p ∣ m := by
      have : p ∣ q * ∏ x ∈ F, x := by
        rw [Nat.Prime.dvd_mul hp]
        exact Or.inr ((Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) _).mpr ⟨p, hpF, dvd_rfl⟩)
      exact this
    have hpm' : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hpm
    exact hnb (dvd_pow hpm' (Nat.succ_ne_zero _))

end SevenFinite
end PG
