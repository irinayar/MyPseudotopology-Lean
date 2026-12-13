import Mathlib
import LeanCheck.PGSevenSieve

/-!
# PGseven, Proposition 3.13 (easy half) and Corollary 3.14

`PosBanach A` : the integer set `A` has positive upper Banach density, i.e. there is `δ > 0` such that
for arbitrarily large `L` some window `[a, a + L)` contains at least `δ L` elements of `A`.

* `not_posBanach_of_not_summable` : if `A` has no element divisible by a prime of a set `Q` whose
  reciprocal family is not summable, then `A` does not have positive upper Banach density.
* `cor314` : Corollary 3.14. If the odd integers with no prime factor outside `P` ... (see the statement):
  positive upper Banach density of `C = {odd n, no odd prime outside P divides n}` implies that `V_E` is not the
  vicinity filter of a pseudotopological group convergence on `ℤ`.
-/

namespace PG
namespace SevenBanach

open Finset

/-- Positive upper Banach density (window form). -/
def PosBanach (A : Set ℤ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ L0 : ℕ, ∃ L : ℕ, L0 ≤ L ∧ ∃ a : ℤ,
    δ * (L : ℝ) ≤ ((A ∩ Set.Ico a (a + (L : ℤ))).ncard : ℝ)

/-- A window of length `L` contains at most `φ(m) (L/m + 1)` integers coprime to `m`. -/
theorem window_count (J : Finset ℕ) (hJ : ∀ q ∈ J, q.Prime) (A : Set ℤ)
    (hA : ∀ n ∈ A, ∀ q ∈ J, ¬ (q : ℤ) ∣ n) (a : ℤ) (L : ℕ) :
    (A ∩ Set.Ico a (a + (L : ℤ))).ncard ≤ Nat.totient (∏ q ∈ J, q) * (L / (∏ q ∈ J, q) + 1) := by
  classical
  set m : ℕ := ∏ q ∈ J, q with hm
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hJ q hq).ne_zero)
  have hmpos : (0 : ℤ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  set s : ℤ := (m : ℤ) * |a| with hs
  have ha' : 0 ≤ a + s := by
    have : |a| ≤ (m : ℤ) * |a| := by
      have h1 : (1 : ℤ) ≤ m := by exact_mod_cast Nat.pos_of_ne_zero hm0
      nlinarith [abs_nonneg a]
    have := neg_abs_le a
    linarith
  set k : ℕ := (a + s).toNat with hk
  have hkk : ((k : ℕ) : ℤ) = a + s := Int.toNat_of_nonneg ha'
  let f : ℤ → ℕ := fun n => (n + s).toNat
  have hmem : ∀ n ∈ A ∩ Set.Ico a (a + (L : ℤ)), f n ∈
      ((Finset.Ico k (k + L)).filter fun x => m.Coprime x : Finset ℕ) := by
    intro n hn
    obtain ⟨hnA, hn1, hn2⟩ := hn
    have hpos : 0 ≤ n + s := by linarith
    have hfn : ((f n : ℕ) : ℤ) = n + s := Int.toNat_of_nonneg hpos
    simp only [Finset.mem_filter, Finset.mem_Ico]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · have : (k : ℤ) ≤ (f n : ℤ) := by rw [hfn, hkk]; linarith
      exact_mod_cast this
    · have : (f n : ℤ) < (k : ℤ) + L := by rw [hfn, hkk]; linarith
      exact_mod_cast this
    · apply Nat.coprime_of_dvd
      intro p hp hpm hpx
      have hpJ : p ∈ J := by
        have := (Prime.dvd_finsetProd_iff hp.prime _).1 hpm
        obtain ⟨q, hq, hpq⟩ := this
        have := (Nat.prime_dvd_prime_iff_eq hp (hJ q hq)).1 hpq
        rw [this]; exact hq
      have hdvd : (p : ℤ) ∣ n + s := by rw [← hfn]; exact_mod_cast hpx
      have hps : (p : ℤ) ∣ s := by
        rw [hs]
        exact Dvd.dvd.mul_right (by exact_mod_cast hpm) _
      exact hA n hnA p hpJ ((dvd_add_left hps).1 hdvd)
  have hinj : Set.InjOn f (A ∩ Set.Ico a (a + (L : ℤ))) := by
    intro n hn n' hn' h
    have h1 : 0 ≤ n + s := by have := hn.2.1; linarith
    have h2 : 0 ≤ n' + s := by have := hn'.2.1; linarith
    have := congrArg (fun x : ℕ => (x : ℤ)) h
    simp only [f, Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h2] at this
    linarith
  calc (A ∩ Set.Ico a (a + (L : ℤ))).ncard
      ≤ (((Finset.Ico k (k + L)).filter fun x => m.Coprime x : Finset ℕ) : Set ℕ).ncard :=
        Set.ncard_le_ncard_of_injOn f (fun n hn => hmem n hn) hinj (Finset.finite_toSet _)
    _ = ((Finset.Ico k (k + L)).filter fun x => m.Coprime x).card := Set.ncard_coe_finset _
    _ ≤ Nat.totient m * (L / m + 1) := Nat.Ico_filter_coprime_le k L hm0

/-- `φ(∏ q) / ∏ q ≤ exp (-∑ 1/q)` for a finite set of primes. -/
theorem totient_ratio_le (J : Finset ℕ) (hJ : ∀ q ∈ J, q.Prime) :
    (Nat.totient (∏ q ∈ J, q) : ℝ) / ((∏ q ∈ J, q : ℕ) : ℝ) ≤ Real.exp (-(∑ q ∈ J, (1 : ℝ) / q)) := by
  classical
  have hm0 : (∏ q ∈ J, q) ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hJ q hq).ne_zero)
  have h := Nat.totient_mul_prod_primeFactors (∏ q ∈ J, q)
  rw [Nat.primeFactors_prod hJ] at h
  have h2 : Nat.totient (∏ q ∈ J, q) = ∏ q ∈ J, (q - 1) := by
    have : (Nat.totient (∏ q ∈ J, q)) * (∏ q ∈ J, q) = (∏ q ∈ J, q) * ∏ q ∈ J, (q - 1) := h
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hm0)
      (by linarith [this] : (∏ q ∈ J, q) * Nat.totient (∏ q ∈ J, q) = (∏ q ∈ J, q) * ∏ q ∈ J, (q - 1))
  rw [h2]
  push_cast
  rw [← Finset.prod_div_distrib]
  rw [show -(∑ q ∈ J, (1 : ℝ) / q) = ∑ q ∈ J, -((1 : ℝ) / q) by rw [Finset.sum_neg_distrib],
    Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro q hq
    have : (1 : ℝ) ≤ q := by exact_mod_cast (hJ q hq).one_lt.le
    have h1q : (1 : ℝ) ≤ (q : ℝ) := this
    apply div_nonneg
    · have : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
        rw [Nat.cast_sub (hJ q hq).one_lt.le]; try simp
      rw [this]; linarith
    · linarith
  · intro q hq
    have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (hJ q hq).one_lt.le
    have hq0 : (0 : ℝ) < q := by linarith
    have : ((q - 1 : ℕ) : ℝ) = (q : ℝ) - 1 := by
      rw [Nat.cast_sub (hJ q hq).one_lt.le]; try simp
    rw [this, div_le_iff₀ hq0]
    have := Real.add_one_le_exp (-(1 / (q : ℝ)))
    have h3 : (q : ℝ) - 1 = (1 + (-(1 / (q : ℝ)))) * q := by field_simp; ring
    rw [h3]
    apply mul_le_mul_of_nonneg_right _ hq0.le
    linarith

/-- If no element of `A` is divisible by a prime of `Q` and `∑_{q ∈ Q} 1/q` diverges, `A` has no positive
upper Banach density. -/
theorem not_posBanach_of_not_summable (Q : Set ℕ) (hQ : ∀ q ∈ Q, q.Prime)
    (hnot : ¬ Summable fun q : Q => (1 : ℝ) / ((q : ℕ) : ℝ)) (A : Set ℤ)
    (hA : ∀ n ∈ A, ∀ q ∈ Q, ¬ (q : ℤ) ∣ n) : ¬ PosBanach A := by
  classical
  rintro ⟨δ, hδ, h⟩
  set c : ℝ := Real.log (2 / δ) with hc
  have hex : ∃ u : Finset Q, c < ∑ q ∈ u, (1 : ℝ) / ((q : ℕ) : ℝ) := by
    by_contra hcon
    push_neg at hcon
    exact hnot (summable_of_sum_le (fun q => by positivity) hcon)
  obtain ⟨u, hu⟩ := hex
  set J : Finset ℕ := u.image (fun q : Q => (q : ℕ)) with hJdef
  have hJQ : ∀ q ∈ J, q ∈ Q := by
    intro q hq
    simp only [hJdef, Finset.mem_image] at hq
    obtain ⟨x, _, rfl⟩ := hq
    exact x.2
  have hJ : ∀ q ∈ J, q.Prime := fun q hq => hQ q (hJQ q hq)
  have hsumJ : ∑ q ∈ J, (1 : ℝ) / q = ∑ q ∈ u, (1 : ℝ) / ((q : ℕ) : ℝ) := by
    rw [hJdef, Finset.sum_image]
    intro x _ y _ hxy
    exact Subtype.ext hxy
  set m : ℕ := ∏ q ∈ J, q with hm
  have hm0 : m ≠ 0 := Finset.prod_ne_zero_iff.mpr (fun q hq => (hJ q hq).ne_zero)
  have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
  have hrat : (Nat.totient m : ℝ) / m < δ / 2 := by
    refine lt_of_le_of_lt (totient_ratio_le J hJ) ?_
    have hlt : Real.exp (-(∑ q ∈ J, (1 : ℝ) / q)) < Real.exp (-c) := by
      apply Real.exp_lt_exp.2
      rw [hsumJ]; linarith
    refine lt_of_lt_of_le hlt ?_
    rw [hc, Real.exp_neg, Real.exp_log (by positivity)]
    rw [inv_div]
  obtain ⟨L, hL0, a, hLa⟩ := h (⌈2 * (Nat.totient m : ℝ) / δ⌉₊ + 1)
  have hcount := window_count J hJ A (fun n hn q hq => hA n hn q (hJQ q hq)) a L
  have hcountR : (((A ∩ Set.Ico a (a + (L : ℤ))).ncard : ℕ) : ℝ) ≤
      (Nat.totient m : ℝ) * ((L / m : ℕ) + 1) := by exact_mod_cast hcount
  have hdiv : (((L / m : ℕ)) : ℝ) ≤ (L : ℝ) / m := Nat.cast_div_le
  have hLreal : 2 * (Nat.totient m : ℝ) / δ ≤ (L : ℝ) := by
    have hceil : ⌈2 * (Nat.totient m : ℝ) / δ⌉₊ ≤ L := by omega
    have h1 : (⌈2 * (Nat.totient m : ℝ) / δ⌉₊ : ℝ) ≤ (L : ℝ) := Nat.cast_le.2 hceil
    exact le_trans (Nat.le_ceil _) h1
  have hφ : (Nat.totient m : ℝ) * ((L : ℝ) / m) < (δ / 2) * L := by
    have : (Nat.totient m : ℝ) * ((L : ℝ) / m) = ((Nat.totient m : ℝ) / m) * L := by ring
    rw [this]
    apply mul_lt_mul_of_pos_right hrat
    have : (0 : ℝ) ≤ 2 * (Nat.totient m : ℝ) / δ := by positivity
    have hLpos : (0 : ℝ) < L := by
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
      linarith
    exact hLpos
  have hφ2 : (Nat.totient m : ℝ) ≤ (δ / 2) * L := by
    have := (div_le_iff₀ hδ).1 hLreal
    linarith
  have hfin : δ * (L : ℝ) ≤ (δ / 2) * L + (δ / 2) * L := by
    calc δ * (L : ℝ) ≤ (((A ∩ Set.Ico a (a + (L : ℤ))).ncard : ℕ) : ℝ) := hLa
      _ ≤ (Nat.totient m : ℝ) * ((L / m : ℕ) + 1) := hcountR
      _ = (Nat.totient m : ℝ) * ((L / m : ℕ)) + (Nat.totient m : ℝ) := by ring
      _ ≤ (Nat.totient m : ℝ) * ((L : ℝ) / m) + (Nat.totient m : ℝ) := by
          have := mul_le_mul_of_nonneg_left hdiv (Nat.cast_nonneg (Nat.totient m) : (0 : ℝ) ≤ _)
          linarith
      _ ≤ (δ / 2) * L + (δ / 2) * L := by linarith
  have hLpos : (0 : ℝ) < L := by
    have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (by omega : 1 ≤ L)
    linarith
  nlinarith

open PG.PrimesSix in
/-- **Corollary 3.14 of PGseven** (Question 5.46 of PGsix for the sets `T_P` with `Q ≠ ∅`): if the odd integers
outside `T_P` (those with no prime factor outside `P`) have positive upper Banach density, then `V_E` for
`E ∪ {0} = 2ℤ ∪ T_P` is not the vicinity filter of a pseudotopological group convergence on `ℤ`.  The hypothesis
`q0 ∉ P` is that the set `Q` of the omitted odd primes is nonempty (`q0 ≠ 2`, prime). -/
theorem cor314 {Conv : Filter ℤ → ℤ → Prop} (hC : IsPGConv Conv) {P : Set ℕ} {q0 : ℕ} (hq0 : q0.Prime)
    (hq02 : q0 ≠ 2) (hq0P : q0 ∉ P) (hpos : PosBanach {n : ℤ | Odd n ∧ n ∉ TP P}) :
    ¬ CrossSix.IsVicinityOf Conv (EP P) := by
  refine PG.SevenSieve.qdiverges hC hq0 hq02 hq0P ?_
  by_contra hns
  refine not_posBanach_of_not_summable {q : ℕ | q.Prime ∧ q ≠ 2 ∧ q ∉ P} (fun q hq => hq.1) hns
    {n : ℤ | Odd n ∧ n ∉ TP P} ?_ hpos
  intro n hn q hq hdvd
  exact hn.2 ⟨hn.1, q, hq.1, hq.2.2, hdvd⟩

end SevenBanach
end PG
