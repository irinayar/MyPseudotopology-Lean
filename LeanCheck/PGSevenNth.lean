import Mathlib
import LeanCheck.PGSevenFinite

/-!
# PGseven: classes of `N`-th power residues (Lean check of `prop:tpnth`)

For a set `P` of primes let `T_P` be the odd integers with a prime factor outside `P`, and
`E ∪ {0} = 2ℤ ∪ T_P` (`PG.PrimesSix.EP`). For coprime integers `u ≠ 0` and `v` odd, and `N ≥ 1`, let
`C(N; u, v)` be the set of primes `p ≠ 2` not dividing `u v` for which `u t ^ N = -v` has a solution `t`
modulo `p`.

If only finitely many primes of `C(N; u, v)` lie outside `P`, and `P` omits a prime `q ≠ 2` not dividing
`u v`, then `V_E` is not the vicinity filter of a pseudotopological group convergence on `ℤ`.

The witnesses are `X = {u (2^i)^N}` and `Y = {v (m^j)^N}` with `m = q * (product of the exceptional primes)`.
The cases `N = 2`, `(u, v) = (d, 1)` and `N = 2^k`, `(u, v) = (1, 1)` are `PGSevenFinite.tpfinite` and
`PGSevenFinite.tppowers_finite`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

set_option autoImplicit false

open Set Filter

namespace PG
namespace SevenNth

open PG.PrimesSix PG.SevenFinite

/-- A prime `p` dividing `u a ^ N + v b ^ N` with `p ∤ b` makes `u t ^ N = -v` solvable modulo `p`. -/
theorem exists_nth_of_dvd {p : ℕ} (hp : p.Prime) (N : ℕ) (a b u v : ℤ) (hb : ¬ (p : ℤ) ∣ b)
    (h : (p : ℤ) ∣ u * a ^ N + v * b ^ N) : ∃ t : ZMod p, (u : ZMod p) * t ^ N = -(v : ZMod p) := by
  have : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ZMod p) ≠ 0 := fun h0 => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0)
  have h0 : ((u * a ^ N + v * b ^ N : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  push_cast at h0
  have hbN : (b : ZMod p) ^ N ≠ 0 := pow_ne_zero _ hb0
  refine ⟨(a : ZMod p) * (b : ZMod p)⁻¹, ?_⟩
  have hua : (u : ZMod p) * (a : ZMod p) ^ N = -((v : ZMod p) * (b : ZMod p) ^ N) := by
    linear_combination h0
  rw [mul_pow, inv_pow, ← mul_assoc, hua, neg_mul, mul_assoc, mul_inv_cancel₀ hbN, mul_one]

variable {Conv : Filter ℤ → ℤ → Prop}

/-- **`prop:tpnth`**: let `N ≠ 0`, `u ≠ 0`, `v` odd, `u` and `v` coprime. If all but finitely many primes
`p ≠ 2` with `p ∤ u v` for which `u t ^ N = -v` is solvable modulo `p` lie in `P`, and `P` omits a prime
`q ≠ 2` with `q ∤ u v`, then `V_E` is not the vicinity filter of a pseudotopological group convergence
on `ℤ`. -/
theorem tpnth (hC : IsPGConv Conv) {P : Set ℕ} {N : ℕ} (hN : N ≠ 0) {u v : ℤ} (hu : u ≠ 0) (hv : v ≠ 0)
    (hvodd : Odd v) (hcop : IsCoprime u v)
    (hfin : {p : ℕ | p.Prime ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ u * v ∧
      (∃ t : ZMod p, (u : ZMod p) * t ^ N = -(v : ZMod p)) ∧ p ∉ P}.Finite)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hquv : ¬ (q : ℤ) ∣ u * v) (hqP : q ∉ P) :
    ¬ CrossSix.IsVicinityOf Conv (EP P) := by
  classical
  set F : Finset ℕ := hfin.toFinset with hFdef
  have hFmem : ∀ p : ℕ, p ∈ F ↔ (p.Prime ∧ p ≠ 2 ∧ ¬ (p : ℤ) ∣ u * v ∧
      (∃ t : ZMod p, (u : ZMod p) * t ^ N = -(v : ZMod p)) ∧ p ∉ P) := by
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
  have hNpos : 0 < N := Nat.pos_of_ne_zero hN
  refine CrossSix.one_sided hC hE0 id (fun F hF => by simpa using hF)
    (X := Set.range fun i : ℕ => u * ((2 : ℤ) ^ (i + 1)) ^ N)
    (Y := Set.range fun j : ℕ => v * ((m : ℤ) ^ (j + 1)) ^ N) ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    refine ⟨mul_ne_zero hu (pow_ne_zero _ (pow_ne_zero _ two_ne_zero)), Or.inl ?_⟩
    exact Even.mul_left (Int.even_pow.mpr ⟨Int.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩, hN⟩) u
  · rintro _ ⟨j, rfl⟩
    refine ⟨mul_ne_zero hv (pow_ne_zero _ (pow_ne_zero _ hm0)),
      Or.inr ⟨hvodd.mul ((hmodd.pow).pow), q, hq, hqP, ?_⟩⟩
    have hqm' : (q : ℤ) ∣ (m : ℤ) := by exact_mod_cast hqm
    exact dvd_mul_of_dvd_right (dvd_pow (dvd_pow hqm' (Nat.succ_ne_zero _)) hN) v
  · apply Set.infinite_range_of_injective
    intro i j h
    have h1 : ((2 : ℤ) ^ (i + 1)) ^ N = ((2 : ℤ) ^ (j + 1)) ^ N := mul_left_cancel₀ hu h
    have h' : (2 : ℤ) ^ ((i + 1) * N) = 2 ^ ((j + 1) * N) := by
      rw [pow_mul, pow_mul]; exact h1
    have h'' : (2 : ℕ) ^ ((i + 1) * N) = 2 ^ ((j + 1) * N) := by exact_mod_cast h'
    have := Nat.pow_right_injective (le_refl 2) h''
    have := Nat.eq_of_mul_eq_mul_right hNpos this
    omega
  · apply Set.infinite_range_of_injective
    intro i j h
    have h1 : ((m : ℤ) ^ (i + 1)) ^ N = ((m : ℤ) ^ (j + 1)) ^ N := mul_left_cancel₀ hv h
    have h' : (m : ℤ) ^ ((i + 1) * N) = m ^ ((j + 1) * N) := by
      rw [pow_mul, pow_mul]; exact h1
    have h'' : m ^ ((i + 1) * N) = m ^ ((j + 1) * N) := by exact_mod_cast h'
    have := Nat.pow_right_injective hm2 h''
    have := Nat.eq_of_mul_eq_mul_right hNpos this
    omega
  · rintro _ ⟨i, rfl⟩
    refine (Set.finite_empty).subset ?_
    rintro _ ⟨⟨j, rfl⟩, hmem⟩
    have hodd : Odd (u * ((2 : ℤ) ^ (i + 1)) ^ N + v * ((m : ℤ) ^ (j + 1)) ^ N) := by
      have hev : Even (u * ((2 : ℤ) ^ (i + 1)) ^ N) :=
        Even.mul_left (Int.even_pow.mpr ⟨Int.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩, hN⟩) u
      exact hev.add_odd (hvodd.mul ((hmodd.pow).pow))
    refine not_mem_EP hodd ?_ (by simpa using hmem)
    intro p hp hdvd
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (by exact_mod_cast hdvd))
    have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    have hpb : (p : ℤ) ∣ ((m : ℤ) ^ (j + 1)) ^ N → p ∣ m := by
      intro h
      have : (p : ℤ) ∣ (m : ℤ) := hpr.dvd_of_dvd_pow (hpr.dvd_of_dvd_pow h)
      exact Int.natCast_dvd_natCast.mp this
    have hpa : ¬ (p : ℤ) ∣ ((2 : ℤ) ^ (i + 1)) ^ N := fun h =>
      not_dvd_two_pow hp hp2 _ (hpr.dvd_of_dvd_pow h)
    have hnu : ¬ (p : ℤ) ∣ u := by
      intro hpu
      have hpvb : (p : ℤ) ∣ v * ((m : ℤ) ^ (j + 1)) ^ N :=
        (dvd_add_right (dvd_mul_of_dvd_left hpu _)).mp hdvd
      rcases hpr.dvd_or_dvd hpvb with hpv | hpb'
      · obtain ⟨s, t, hst⟩ := hcop
        have : (p : ℤ) ∣ 1 := by
          rw [← hst]; exact dvd_add (dvd_mul_of_dvd_right hpu _) (dvd_mul_of_dvd_right hpv _)
        exact hpr.not_dvd_one this
      · rcases hdm p hp (hpb hpb') with h | h
        · subst h; exact hquv (dvd_mul_of_dvd_left hpu v)
        · exact ((hFmem p).mp h).2.2.1 (dvd_mul_of_dvd_left hpu v)
    have hnv : ¬ (p : ℤ) ∣ v := by
      intro hpv
      have hpua : (p : ℤ) ∣ u * ((2 : ℤ) ^ (i + 1)) ^ N :=
        (dvd_add_left (dvd_mul_of_dvd_left hpv _)).mp hdvd
      rcases hpr.dvd_or_dvd hpua with h | h
      · exact hnu h
      · exact hpa h
    have hnuv : ¬ (p : ℤ) ∣ u * v := fun h => (hpr.dvd_or_dvd h).elim hnu hnv
    have hnb : ¬ (p : ℤ) ∣ (m : ℤ) ^ (j + 1) := by
      intro hb
      have hbN : (p : ℤ) ∣ v * ((m : ℤ) ^ (j + 1)) ^ N := dvd_mul_of_dvd_right (dvd_pow hb hN) v
      have hua : (p : ℤ) ∣ u * ((2 : ℤ) ^ (i + 1)) ^ N := (dvd_add_left hbN).mp hdvd
      rcases hpr.dvd_or_dvd hua with h | h
      · exact hnu h
      · exact hpa h
    by_contra hpP
    have hsol := exists_nth_of_dvd hp N ((2 : ℤ) ^ (i + 1)) ((m : ℤ) ^ (j + 1)) u v hnb hdvd
    have hpF : p ∈ F := (hFmem p).mpr ⟨hp, hp2, hnuv, hsol, hpP⟩
    have hpm : p ∣ m := by
      have : p ∣ q * ∏ x ∈ F, x := by
        rw [Nat.Prime.dvd_mul hp]
        exact Or.inr ((Prime.dvd_finsetProd_iff (Nat.Prime.prime hp) _).mpr ⟨p, hpF, dvd_rfl⟩)
      exact this
    have hpm' : (p : ℤ) ∣ (m : ℤ) := by exact_mod_cast hpm
    exact hnb (dvd_pow hpm' (Nat.succ_ne_zero _))

end SevenNth
end PG
