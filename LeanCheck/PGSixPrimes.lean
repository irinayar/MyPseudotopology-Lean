import Mathlib
import LeanCheck.PGSixCross

/-!
# PGsix: the sets `T_P` and the prime test (Lean check of `prop:tpfails`, `prop:tpgen`, `prop:tpmod3`)

For a set `P` of primes let `T_P` be the odd integers with a prime factor outside `P`, and let
`E ∪ {0} = 2ℤ ∪ T_P`. Two families of witnesses show that `V_E` is not the vicinity filter of a
pseudotopological group convergence on `ℤ`.

* `tpgen`: if every prime `p` with `2 ^ (k+1) ∣ p - 1` lies in `P`, and an odd prime `q ∉ P` exists,
  then `X = {(2^i) ^ (2^k)}` and `Y = {(q^j) ^ (2^k)}` violate the one-sided test of `CrossSix`,
  because an odd prime divisor of `a ^ (2^k) + b ^ (2^k)` with `p ∤ b` is `≡ 1 (mod 2^(k+1))`
  (the quotient `a / b` has order exactly `2^(k+1)` modulo `p`). For `k = 1`, `q = 3` this is
  Proposition `tpfails` (sums of two squares).
* `tpmod3`: if every prime `p ≡ 1 (mod 3)` lies in `P`, and a prime `q ∉ P`, `q ≠ 2, 3` exists, then
  `X = {3 (2^i)^2}` and `Y = {(q^j)^2}` violate it, because a prime `p ≠ 2, 3` dividing
  `b ^ 2 + 3 a ^ 2` with `p ∤ a` has `(b/a - 1)/2` of order `3` modulo `p`.

A Lean proof verifies its formal statement under its hypotheses; the correspondence with the article
requires mathematical review.
-/

set_option autoImplicit false

open Set Filter

namespace PG
namespace PrimesSix

/-- `T_P`: the odd integers with a prime factor outside `P`. -/
def TP (P : Set ℕ) : Set ℤ := {x | Odd x ∧ ∃ q : ℕ, q.Prime ∧ q ∉ P ∧ (q : ℤ) ∣ x}

/-- `E`: the nonzero elements of `2ℤ ∪ T_P`. -/
def EP (P : Set ℕ) : Set ℤ := {x | x ≠ 0 ∧ (Even x ∨ x ∈ TP P)}

/-- An odd integer all of whose prime factors lie in `P` is not in `E ∪ {0}`. -/
theorem not_mem_EP {P : Set ℕ} {s : ℤ} (hs : Odd s)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ s → p ∈ P) : s ∉ insert 0 (EP P) := by
  intro hmem
  simp only [Set.mem_insert_iff, EP, TP] at hmem
  rcases hmem with h0 | ⟨_, hev | ⟨_, q, hq, hqP, hdvd⟩⟩
  · rw [h0] at hs
    simp at hs
  · exact (Int.not_even_iff_odd.mpr hs) hev
  · exact hqP (h q hq hdvd)

/-- An odd prime does not divide a power of two. -/
theorem not_dvd_two_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (n : ℕ) : ¬ (p : ℤ) ∣ (2 : ℤ) ^ n := by
  intro h
  have h' : (p : ℤ) ∣ ((2 ^ n : ℕ) : ℤ) := by exact_mod_cast h
  have h'' : p ∣ 2 ^ n := Int.natCast_dvd_natCast.mp h'
  exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h''))

/-- If `z ^ (2^k) = -1` in `ZMod p`, `p` an odd prime, then `2 ^ (k+1) ∣ p - 1`. -/
theorem two_pow_succ_dvd {p : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ) (z : ZMod p)
    (hz : z ^ (2 ^ k) = -1) : 2 ^ (k + 1) ∣ p - 1 := by
  have hnot : ¬ z ^ (2 ^ k) = 1 := by
    rw [hz]
    intro h
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have : (2 : ZMod p) = 0 := by linear_combination -h
      exact_mod_cast this
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp hd)
  have hfin : z ^ (2 ^ (k + 1)) = 1 := by
    rw [pow_succ, pow_mul, hz]
    norm_num
  have hord : orderOf z = 2 ^ (k + 1) := orderOf_eq_prime_pow hnot hfin
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, zero_pow (by positivity)] at hz
    have h1 : (1 : ZMod p) = 0 := by linear_combination hz
    exact one_ne_zero h1
  rw [← hord]
  exact ZMod.orderOf_dvd_card_sub_one hz0

/-- An odd prime divisor `p` of `a ^ (2^k) + b ^ (2^k)` with `p ∤ b` is `≡ 1 (mod 2^(k+1))`. -/
theorem prime_dvd_pow_add {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (k : ℕ) (a b : ℤ)
    (hb : ¬ (p : ℤ) ∣ b) (h : (p : ℤ) ∣ a ^ (2 ^ k) + b ^ (2 ^ k)) : 2 ^ (k + 1) ∣ p - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hb0 : (b : ZMod p) ≠ 0 := fun h0 => hb ((ZMod.intCast_zmod_eq_zero_iff_dvd b p).mp h0)
  have h0 : ((a ^ (2 ^ k) + b ^ (2 ^ k) : ℤ) : ZMod p) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  push_cast at h0
  apply two_pow_succ_dvd hp2 k ((a : ZMod p) * (b : ZMod p)⁻¹)
  have hbN : (b : ZMod p) ^ (2 ^ k) ≠ 0 := pow_ne_zero _ hb0
  have hneg : (a : ZMod p) ^ (2 ^ k) = -(b : ZMod p) ^ (2 ^ k) := eq_neg_of_add_eq_zero_left h0
  rw [mul_pow, hneg, inv_pow, neg_mul, mul_inv_cancel₀ hbN]

/-- An odd prime divisor `p ≠ 3` of `b ^ 2 + 3 a ^ 2` with `p ∤ a` is `≡ 1 (mod 3)`. -/
theorem prime_dvd_sq_add_three_sq {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hp3 : p ≠ 3) (a b : ℤ)
    (ha : ¬ (p : ℤ) ∣ a) (h : (p : ℤ) ∣ b ^ 2 + 3 * a ^ 2) : p % 3 = 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := fun h0 => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  have h0 : ((b ^ 2 + 3 * a ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  push_cast at h0
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h2
    have h2' : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h2
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp h2'))
  set t : ZMod p := (b : ZMod p) * (a : ZMod p)⁻¹ with ht
  have ht2 : t ^ 2 = -3 := by
    have hb2 : (b : ZMod p) ^ 2 = -3 * (a : ZMod p) ^ 2 := by linear_combination h0
    rw [ht, mul_pow, hb2, inv_pow]
    field_simp
  set z : ZMod p := (t - 1) * 2⁻¹ with hzdef
  have hz : z ^ 2 + z + 1 = 0 := by
    rw [hzdef]
    field_simp
    linear_combination ht2
  have hz1 : z ≠ 1 := by
    intro hz1
    have ht3 : t = 3 := by
      have : (t - 1) * 2⁻¹ = 1 := hz1
      field_simp at this
      linear_combination this
    have h12 : (12 : ZMod p) = 0 := by
      rw [ht3] at ht2
      linear_combination ht2
    have h12' : ((12 : ℕ) : ZMod p) = 0 := by exact_mod_cast h12
    have hd : p ∣ 2 ^ 2 * 3 := by
      have := (ZMod.natCast_eq_zero_iff 12 p).mp h12'
      simpa using this
    rcases (Nat.Prime.dvd_mul hp).mp hd with h4 | h3
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp (hp.dvd_of_dvd_pow h4))
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp h3)
  have hz3 : z ^ 3 = 1 := by linear_combination (z - 1) * hz
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  have hord : orderOf z = 3 := orderOf_eq_prime hz3 hz1
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0] at hz
    norm_num at hz
  have hdvd : 3 ∣ p - 1 := by
    rw [← hord]
    exact ZMod.orderOf_dvd_card_sub_one hz0
  obtain ⟨c, hc⟩ := hdvd
  have := hp.two_le
  omega

variable {Conv : Filter ℤ → ℤ → Prop}

/-- **`prop:tpgen`** (and `prop:tpfails` for `k = 1`, `q = 3`): if `P` contains every prime
`p ≡ 1 (mod 2^(k+1))` and omits an odd prime `q`, then `V_E` for `E ∪ {0} = 2ℤ ∪ T_P` is not the
vicinity filter of a pseudotopological group convergence on `ℤ`. -/
theorem tpgen (hC : IsPGConv Conv) {P : Set ℕ} (k : ℕ)
    (hP : ∀ p : ℕ, p.Prime → 2 ^ (k + 1) ∣ p - 1 → p ∈ P)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqP : q ∉ P) :
    ¬ CrossSix.IsVicinityOf Conv (EP P) := by
  have hN : 2 ^ k ≠ 0 := (pow_pos two_pos k).ne'
  have hqodd : Odd (q : ℤ) := by exact_mod_cast hq.odd_of_ne_two hq2
  have hE0 : (0 : ℤ) ∉ EP P := fun h => h.1 rfl
  refine CrossSix.one_sided hC hE0 id (fun F hF => by simpa using hF)
    (X := Set.range fun i : ℕ => ((2 : ℤ) ^ (i + 1)) ^ (2 ^ k))
    (Y := Set.range fun j : ℕ => ((q : ℤ) ^ (j + 1)) ^ (2 ^ k)) ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    refine ⟨pow_ne_zero _ (pow_ne_zero _ two_ne_zero), Or.inl ?_⟩
    exact Int.even_pow.mpr ⟨Int.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩, hN⟩
  · rintro _ ⟨j, rfl⟩
    have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
    refine ⟨pow_ne_zero _ (pow_ne_zero _ hq0), Or.inr ⟨(hqodd.pow).pow, q, hq, hqP, ?_⟩⟩
    exact dvd_pow (dvd_pow_self _ (Nat.succ_ne_zero _)) hN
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
    have h' : (q : ℤ) ^ ((i + 1) * 2 ^ k) = q ^ ((j + 1) * 2 ^ k) := by
      rw [pow_mul, pow_mul]; exact h
    have h'' : q ^ ((i + 1) * 2 ^ k) = q ^ ((j + 1) * 2 ^ k) := by exact_mod_cast h'
    have := Nat.pow_right_injective hq.two_le h''
    have hpos : 0 < 2 ^ k := Nat.pos_of_ne_zero hN
    have := Nat.eq_of_mul_eq_mul_right hpos this
    omega
  · rintro _ ⟨i, rfl⟩
    refine (Set.finite_empty).subset ?_
    rintro _ ⟨⟨j, rfl⟩, hmem⟩
    have hodd : Odd (((2 : ℤ) ^ (i + 1)) ^ (2 ^ k) + ((q : ℤ) ^ (j + 1)) ^ (2 ^ k)) := by
      have hev : Even (((2 : ℤ) ^ (i + 1)) ^ (2 ^ k)) :=
        Int.even_pow.mpr ⟨Int.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩, hN⟩
      exact hev.add_odd (hqodd.pow).pow
    refine not_mem_EP hodd ?_ (by simpa using hmem)
    intro p hp hdvd
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (by exact_mod_cast hdvd))
    apply hP p hp
    refine prime_dvd_pow_add hp hp2 k ((q : ℤ) ^ (j + 1)) ((2 : ℤ) ^ (i + 1))
      (not_dvd_two_pow hp hp2 _) ?_
    rwa [add_comm] at hdvd

/-- **`prop:tpmod3`** (the necessary condition of `cor:tpnec` is not sufficient): if `P` contains
every prime `p ≡ 1 (mod 3)` and omits a prime `q ≠ 2, 3`, then `V_E` is not the vicinity filter
of a pseudotopological group convergence on `ℤ`. -/
theorem tpmod3 (hC : IsPGConv Conv) {P : Set ℕ}
    (hP : ∀ p : ℕ, p.Prime → p % 3 = 1 → p ∈ P)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq3 : q ≠ 3) (hqP : q ∉ P) :
    ¬ CrossSix.IsVicinityOf Conv (EP P) := by
  have hqodd : Odd (q : ℤ) := by exact_mod_cast hq.odd_of_ne_two hq2
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hE0 : (0 : ℤ) ∉ EP P := fun h => h.1 rfl
  refine CrossSix.one_sided hC hE0 id (fun F hF => by simpa using hF)
    (X := Set.range fun i : ℕ => 3 * ((2 : ℤ) ^ (i + 1)) ^ 2)
    (Y := Set.range fun j : ℕ => ((q : ℤ) ^ (j + 1)) ^ 2) ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    refine ⟨by positivity, Or.inl ?_⟩
    exact (Even.mul_left (Int.even_pow.mpr ⟨Int.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩,
      two_ne_zero⟩) 3)
  · rintro _ ⟨j, rfl⟩
    refine ⟨pow_ne_zero _ (pow_ne_zero _ hq0), Or.inr ⟨(hqodd.pow).pow, q, hq, hqP, ?_⟩⟩
    exact dvd_pow (dvd_pow_self _ (Nat.succ_ne_zero _)) two_ne_zero
  · apply Set.infinite_range_of_injective
    intro i j h
    have h' : (2 : ℤ) ^ ((i + 1) * 2) = 2 ^ ((j + 1) * 2) := by
      rw [pow_mul, pow_mul]; linarith
    have h'' : (2 : ℕ) ^ ((i + 1) * 2) = 2 ^ ((j + 1) * 2) := by exact_mod_cast h'
    have := Nat.pow_right_injective (le_refl 2) h''
    omega
  · apply Set.infinite_range_of_injective
    intro i j h
    have h' : (q : ℤ) ^ ((i + 1) * 2) = q ^ ((j + 1) * 2) := by
      rw [pow_mul, pow_mul]; exact h
    have h'' : q ^ ((i + 1) * 2) = q ^ ((j + 1) * 2) := by exact_mod_cast h'
    have := Nat.pow_right_injective hq.two_le h''
    omega
  · rintro _ ⟨i, rfl⟩
    refine (Set.finite_empty).subset ?_
    rintro _ ⟨⟨j, rfl⟩, hmem⟩
    have hodd : Odd (3 * ((2 : ℤ) ^ (i + 1)) ^ 2 + ((q : ℤ) ^ (j + 1)) ^ 2) := by
      have hev : Even (3 * ((2 : ℤ) ^ (i + 1)) ^ 2) :=
        Even.mul_left (Int.even_pow.mpr ⟨Int.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩,
          two_ne_zero⟩) 3
      exact hev.add_odd (hqodd.pow).pow
    refine not_mem_EP hodd ?_ (by simpa using hmem)
    intro p hp hdvd
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (by exact_mod_cast hdvd))
    have hdvd' : (p : ℤ) ∣ ((q : ℤ) ^ (j + 1)) ^ 2 + 3 * ((2 : ℤ) ^ (i + 1)) ^ 2 := by
      rwa [add_comm] at hdvd
    have hp3 : p ≠ 3 := by
      rintro rfl
      have hdvd'' : (3 : ℤ) ∣ ((q : ℤ) ^ (j + 1)) ^ 2 + 3 * ((2 : ℤ) ^ (i + 1)) ^ 2 := by
        exact_mod_cast hdvd'
      have h3 : (3 : ℤ) ∣ ((q : ℤ) ^ (j + 1)) ^ 2 :=
        (dvd_add_left (dvd_mul_right (3 : ℤ) (((2 : ℤ) ^ (i + 1)) ^ 2))).mp hdvd''
      have h3q : ((3 : ℕ) : ℤ) ∣ (q : ℤ) := by
        have := Int.prime_three.dvd_of_dvd_pow (Int.prime_three.dvd_of_dvd_pow h3)
        exact_mod_cast this
      exact hq3 ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp
        (Int.natCast_dvd_natCast.mp h3q)).symm
    exact hP p hp (prime_dvd_sq_add_three_sq hp hp2 hp3 _ _ (not_dvd_two_pow hp hp2 _) hdvd')

/-- A prime divisor `p ∤ a` of `b ^ 2 + d * a ^ 2` makes `-d` a square modulo `p`. -/
theorem isSquare_of_dvd_sq_add {p : ℕ} (hp : p.Prime) (a b d : ℤ) (ha : ¬ (p : ℤ) ∣ a)
    (h : (p : ℤ) ∣ b ^ 2 + d * a ^ 2) : IsSquare (-(d : ZMod p)) := by
  have : Fact p.Prime := ⟨hp⟩
  have ha0 : (a : ZMod p) ≠ 0 := fun h0 => ha ((ZMod.intCast_zmod_eq_zero_iff_dvd a p).mp h0)
  have h0 : ((b ^ 2 + d * a ^ 2 : ℤ) : ZMod p) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr h
  push_cast at h0
  refine ⟨(b : ZMod p) * (a : ZMod p)⁻¹, ?_⟩
  have hb2 : (b : ZMod p) ^ 2 = -(d : ZMod p) * (a : ZMod p) ^ 2 := by linear_combination h0
  have hsq : (b : ZMod p) * (a : ZMod p)⁻¹ * ((b : ZMod p) * (a : ZMod p)⁻¹)
      = (b : ZMod p) ^ 2 * ((a : ZMod p) ^ 2)⁻¹ := by
    rw [← inv_pow]; ring
  rw [hsq, hb2]
  field_simp

/-- **`prop:tpquad`** (the quadratic forms `b ^ 2 + d a ^ 2`; `d = 1` is `prop:tpfails`, `d = 3`
is `prop:tpmod3`): let `d ≠ 0`. If `P` contains every prime `p ≠ 2` with `p ∤ d` for which `-d` is a
square modulo `p`, and omits a prime `q ≠ 2` with `q ∤ d`, then `V_E` is not the vicinity filter
of a pseudotopological group convergence on `ℤ`. -/
theorem tpquad (hC : IsPGConv Conv) {P : Set ℕ} {d : ℤ} (hd : d ≠ 0)
    (hP : ∀ p : ℕ, p.Prime → p ≠ 2 → ¬ (p : ℤ) ∣ d → IsSquare (-(d : ZMod p)) → p ∈ P)
    {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hqd : ¬ (q : ℤ) ∣ d) (hqP : q ∉ P) :
    ¬ CrossSix.IsVicinityOf Conv (EP P) := by
  have hqodd : Odd (q : ℤ) := by exact_mod_cast hq.odd_of_ne_two hq2
  have hq0 : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne_zero
  have hE0 : (0 : ℤ) ∉ EP P := fun h => h.1 rfl
  have hev2 : Even (((2 : ℤ) ^ (1 : ℕ)) ^ 2) := by
    exact Int.even_pow.mpr ⟨Int.even_pow.mpr ⟨even_two, one_ne_zero⟩, two_ne_zero⟩
  refine CrossSix.one_sided hC hE0 id (fun F hF => by simpa using hF)
    (X := Set.range fun i : ℕ => d * ((2 : ℤ) ^ (i + 1)) ^ 2)
    (Y := Set.range fun j : ℕ => ((q : ℤ) ^ (j + 1)) ^ 2) ?_ ?_ ?_ ?_ ?_
  · rintro _ ⟨i, rfl⟩
    refine ⟨mul_ne_zero hd (pow_ne_zero _ (pow_ne_zero _ two_ne_zero)), Or.inl ?_⟩
    exact Even.mul_left (Int.even_pow.mpr ⟨Int.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩,
      two_ne_zero⟩) d
  · rintro _ ⟨j, rfl⟩
    refine ⟨pow_ne_zero _ (pow_ne_zero _ hq0), Or.inr ⟨(hqodd.pow).pow, q, hq, hqP, ?_⟩⟩
    exact dvd_pow (dvd_pow_self _ (Nat.succ_ne_zero _)) two_ne_zero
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
    have h' : (q : ℤ) ^ ((i + 1) * 2) = q ^ ((j + 1) * 2) := by
      rw [pow_mul, pow_mul]; exact h
    have h'' : q ^ ((i + 1) * 2) = q ^ ((j + 1) * 2) := by exact_mod_cast h'
    have := Nat.pow_right_injective hq.two_le h''
    omega
  · rintro _ ⟨i, rfl⟩
    refine (Set.finite_empty).subset ?_
    rintro _ ⟨⟨j, rfl⟩, hmem⟩
    have hodd : Odd (d * ((2 : ℤ) ^ (i + 1)) ^ 2 + ((q : ℤ) ^ (j + 1)) ^ 2) := by
      have hev : Even (d * ((2 : ℤ) ^ (i + 1)) ^ 2) :=
        Even.mul_left (Int.even_pow.mpr ⟨Int.even_pow.mpr ⟨even_two, Nat.succ_ne_zero _⟩,
          two_ne_zero⟩) d
      exact hev.add_odd (hqodd.pow).pow
    refine not_mem_EP hodd ?_ (by simpa using hmem)
    intro p hp hdvd
    have hp2 : p ≠ 2 := by
      rintro rfl
      exact (Int.not_even_iff_odd.mpr hodd) (even_iff_two_dvd.mpr (by exact_mod_cast hdvd))
    have hdvd' : (p : ℤ) ∣ ((q : ℤ) ^ (j + 1)) ^ 2 + d * ((2 : ℤ) ^ (i + 1)) ^ 2 := by
      rwa [add_comm] at hdvd
    have hpd : ¬ (p : ℤ) ∣ d := by
      intro hpd
      have hpb : (p : ℤ) ∣ ((q : ℤ) ^ (j + 1)) ^ 2 :=
        (dvd_add_left (dvd_mul_of_dvd_left hpd _)).mp hdvd'
      have hpr : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
      have hpq : (p : ℤ) ∣ (q : ℤ) := hpr.dvd_of_dvd_pow (hpr.dvd_of_dvd_pow hpb)
      have hpq' : p = q := (Nat.prime_dvd_prime_iff_eq hp hq).mp (Int.natCast_dvd_natCast.mp hpq)
      subst hpq'
      exact hqd hpd
    exact hP p hp hp2 hpd (isSquare_of_dvd_sq_add hp _ _ d (not_dvd_two_pow hp hp2 _) hdvd')

end PrimesSix
end PG
