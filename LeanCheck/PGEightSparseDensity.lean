import Mathlib

/-!
# PGeight, Proposition `prop:sparsedensity`: the two elementary steps

* `one_sub_sum_le_prod`: `1 - ∑ aₖ ≤ ∏ (1 - aₖ)` for `aₖ ∈ [0,1]`.
* `half_prod_gt`: if `q k > 2^(k+1) / (1 - 2δ)` for all `k` (and `0 < δ < 1/2`), then
  `δ < (1/2) ∏_{k<n} (1 - 1/q k)` for every `n`; these products are the densities of the
  periodic sets `C_J` of Proposition 3.13 of PGseven, whose infimum is the density of `C`.
* `long_gap`: for every infinite set `Q` of odd primes and every `L` there is an odd `n` such
  that each of `n, n+2, …, n+2(L-1)` has a prime factor in `Q`.

Not formalized: the density statement of Proposition 3.13 of PGseven itself.
-/

namespace PG
namespace EightSparseDensity

theorem one_sub_sum_le_prod {ι : Type*} (s : Finset ι) (a : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ a i) (h1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [Finset.sum_insert hj, Finset.prod_insert hj]
    have h0' : ∀ i ∈ s, 0 ≤ a i := fun i hi => h0 i (Finset.mem_insert_of_mem hi)
    have h1' : ∀ i ∈ s, a i ≤ 1 := fun i hi => h1 i (Finset.mem_insert_of_mem hi)
    have hP := ih h0' h1'
    have hPle : ∏ i ∈ s, (1 - a i) ≤ 1 :=
      Finset.prod_le_one₀ (fun i hi => by linarith [h1' i hi]) (fun i hi => by linarith [h0' i hi])
    have hj0 := h0 j (Finset.mem_insert_self j s)
    have hj1 := h1 j (Finset.mem_insert_self j s)
    nlinarith

theorem half_prod_gt (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (q : ℕ → ℝ)
    (hq : ∀ k, 2 ^ (k + 1) / (1 - 2 * δ) < q k) (n : ℕ) :
    δ < 1 / 2 * ∏ k ∈ Finset.range n, (1 - 1 / q k) := by
  have hε : 0 < 1 - 2 * δ := by linarith
  have hqpos : ∀ k, 0 < q k := fun k => lt_trans (by positivity) (hq k)
  have hbound : ∀ k, 1 / q k < (1 - 2 * δ) * (1 / 2) ^ (k + 1) := by
    intro k
    have h := hq k
    rw [div_lt_iff₀ hε] at h
    rw [div_lt_iff₀ (hqpos k)]
    have : (1 / 2 : ℝ) ^ (k + 1) * 2 ^ (k + 1) = 1 := by
      rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1)]
  have hsum : ∑ k ∈ Finset.range n, 1 / q k ≤ (1 - 2 * δ) * (1 - (1 / 2) ^ n) := by
    calc ∑ k ∈ Finset.range n, 1 / q k
        ≤ ∑ k ∈ Finset.range n, (1 - 2 * δ) * (1 / 2) ^ (k + 1) :=
          Finset.sum_le_sum fun k _ => (hbound k).le
      _ = (1 - 2 * δ) * (1 - (1 / 2) ^ n) := by
          rw [← Finset.mul_sum]
          congr 1
          induction n with
          | zero => simp
          | succ n ih => rw [Finset.sum_range_succ, ih]; ring
  have hprod := one_sub_sum_le_prod (Finset.range n) (fun k => 1 / q k)
    (fun k _ => (one_div_pos.2 (hqpos k)).le)
    (fun k _ => by
      have := hbound k
      have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      nlinarith)
  have hpow : 0 < (1 / 2 : ℝ) ^ n := by positivity
  nlinarith

/-- Uniform margin: all finite products stay at least `δ + c` with `c > 0` independent of `n`,
so their infimum (the density of `C`, Proposition 3.13 of PGseven) is strictly greater than `δ`. -/
theorem half_prod_margin (δ : ℝ) (hδ0 : 0 < δ) (hδ : δ < 1 / 2) (q : ℕ → ℝ)
    (hq : ∀ k, 2 ^ (k + 1) / (1 - 2 * δ) < q k) :
    0 < (1 - 2 * δ) / 2 - 1 / q 0 ∧
    ∀ n, δ + ((1 - 2 * δ) / 2 - 1 / q 0) / 2 ≤ 1 / 2 * ∏ k ∈ Finset.range n, (1 - 1 / q k) := by
  have hε : 0 < 1 - 2 * δ := by linarith
  have hqpos : ∀ k, 0 < q k := fun k => lt_trans (by positivity) (hq k)
  have hbound : ∀ k, 1 / q k < (1 - 2 * δ) * (1 / 2) ^ (k + 1) := by
    intro k
    have h := hq k
    rw [div_lt_iff₀ hε] at h
    rw [div_lt_iff₀ (hqpos k)]
    have : (1 / 2 : ℝ) ^ (k + 1) * 2 ^ (k + 1) = 1 := by
      rw [← mul_pow]; norm_num
    nlinarith [pow_pos (by norm_num : (0 : ℝ) < 1 / 2) (k + 1)]
  have h0 : 0 < (1 - 2 * δ) / 2 - 1 / q 0 := by
    have := hbound 0; norm_num at this ⊢; linarith
  refine ⟨h0, fun n => ?_⟩
  have hle1 : ∀ k, 1 / q k ≤ 1 := fun k => by
    have := hbound k
    have : (1 / 2 : ℝ) ^ (k + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    nlinarith
  have hsum : ∑ k ∈ Finset.range n, 1 / q k ≤ 1 / q 0 + (1 - 2 * δ) / 2 := by
    cases n with
    | zero => simp; linarith [inv_pos.2 (hqpos 0)]
    | succ m =>
      rw [Finset.sum_range_succ']
      have hgeo : ∑ k ∈ Finset.range m, (1 - 2 * δ) * (1 / 2) ^ (k + 2)
          = (1 - 2 * δ) / 2 * (1 - (1 / 2) ^ m) := by
        induction m with
        | zero => simp
        | succ m ih => rw [Finset.sum_range_succ, ih]; ring
      have := Finset.sum_le_sum (s := Finset.range m) fun k (_ : k ∈ Finset.range m) =>
        (hbound (k + 1)).le
      have hpow : 0 < (1 / 2 : ℝ) ^ m := by positivity
      simp only [show ∀ k : ℕ, k + 1 + 1 = k + 2 from fun k => rfl] at this
      nlinarith
  have hprod := one_sub_sum_le_prod (Finset.range n) (fun k => 1 / q k)
    (fun k _ => (one_div_pos.2 (hqpos k)).le) (fun k _ => hle1 k)
  linarith

/-- Long gaps: `n, n+2, …, n+2(L-1)` each have a prime factor in `Q`. -/
theorem long_gap (Q : Set ℕ) (hQ : Q.Infinite) (hQp : ∀ q ∈ Q, q.Prime ∧ q ≠ 2) (L : ℕ) :
    ∃ n : ℕ, Odd n ∧ ∀ i < L, ∃ q ∈ Q, q ∣ n + 2 * i := by
  classical
  let q : ℕ → ℕ := Nat.nth (· ∈ Q)
  have hqQ : ∀ i, q i ∈ Q := fun i => Nat.nth_mem_of_infinite hQ i
  have hqinj : Function.Injective q := (Nat.nth_strictMono hQ).injective
  let s : ℕ → ℕ := fun j => if j = 0 then 2 else q (j - 1)
  let a : ℕ → ℕ := fun j => if j = 0 then 1 else q (j - 1) - 2 * (j - 1) % q (j - 1)
  have hs0 : ∀ j ∈ Finset.range (L + 1), s j ≠ 0 := by
    intro j _
    by_cases hj : j = 0
    · simp [s, hj]
    · simp only [s, hj, if_false]; exact (hQp _ (hqQ _)).1.ne_zero
  have hcop : Set.Pairwise (↑(Finset.range (L + 1)) : Set ℕ) (fun x y => Nat.Coprime (s x) (s y)) := by
    intro i _ j _ hij
    simp only [s]
    by_cases hi : i = 0
    · have hj : j ≠ 0 := fun h => hij (hi.trans h.symm)
      simp only [hi, hj, if_true, if_false]
      exact (Nat.coprime_primes Nat.prime_two (hQp _ (hqQ _)).1).2 (hQp _ (hqQ _)).2.symm
    · by_cases hj : j = 0
      · simp only [hi, hj, if_true, if_false]
        exact (Nat.coprime_primes (hQp _ (hqQ _)).1 Nat.prime_two).2 (hQp _ (hqQ _)).2
      · simp only [hi, hj, if_false]
        refine (Nat.coprime_primes (hQp _ (hqQ _)).1 (hQp _ (hqQ _)).1).2 ?_
        intro h; apply hij; have := hqinj h; omega
  obtain ⟨k, hk⟩ := Nat.chineseRemainderOfFinset a s (Finset.range (L + 1)) hs0 hcop
  refine ⟨k, ?_, fun i hi => ⟨q i, hqQ i, ?_⟩⟩
  · have h := hk 0 (by simp)
    simp only [a, s, if_true] at h
    exact Nat.odd_iff.2 h
  · have h := hk (i + 1) (by simp; omega)
    simp only [a, s, Nat.add_sub_cancel, Nat.succ_ne_zero, if_false] at h
    set Q' := q i
    have hpos : 0 < Q' := (hQp _ (hqQ i)).1.pos
    have hr : 2 * i % Q' < Q' := Nat.mod_lt _ hpos
    have hdm := Nat.mod_add_div (2 * i) Q'
    have hdvd : Q' ∣ Q' - 2 * i % Q' + 2 * i := by
      have : Q' - 2 * i % Q' + 2 * i = Q' * (1 + 2 * i / Q') := by
        rw [Nat.mul_add, Nat.mul_one]; omega
      rw [this]; exact Dvd.intro _ rfl
    exact (Nat.modEq_zero_iff_dvd).1 ((h.add_right (2 * i)).trans
      ((Nat.modEq_zero_iff_dvd).2 hdvd))

end EightSparseDensity
end PG
