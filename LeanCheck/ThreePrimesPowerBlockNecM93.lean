import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import LeanCheck.ThreePrimesPowerBlockM88
import LeanCheck.ThreePrimesPowerBlockSuffM92

/-!
# ThreePrimesPowerBlockNecM93: the necessity half of the block-equality criterion
(`ThreePrimesIV.tex`, §5.9, Corollary "the prime-power generalisation")

Claude, Wednesday 2026-12-23 (Phoenix). Completes `ThreePrimesPowerBlockSuffM92`'s sufficiency
direction with the harder necessity direction: `B(z) = 0` for `z` a primitive `p^(n+1)`-th root of
unity forces the coefficients of `B` to be periodic with period `m = p^n`. Together, these two
modules give the full criterion of the article's corollary.

The proof follows the same minimal-polynomial route as `ThreePrimesGridRigidityM87`: the minimal
polynomial of `z` is `cyclotomic (p^(n+1)) ℚ`, which equals the article's own `F` (by
`ThreePrimesPowerBlockM88.geomF_eq_cyclotomic`); since `B(z) = 0`, `F ∣ B`; comparing degrees (`F`
monic, of degree `(p-1)*m`, `B` of degree `< p*m`) gives `B = F * Q` for a `Q` of degree `< m`;
expanding this product via `ThreePrimesPowerBlockSuffM92.sum_range_mul` and reading off
coefficients (`Polynomial.coeff` of an explicit sum of monomials) gives exactly `b (i + k*m) = b i`
for `i < m`, `k < p`.

No `sorry`, no new axiom.
-/

namespace ThreePrimesPowerBlockNecM93

open Finset Polynomial ThreePrimesPowerBlockM88 ThreePrimesPowerBlockSuffM92

/-- Coefficient extraction from an explicit sum of monomials: the `i'`-th coefficient of
`∑_{i<N} c i • X^i` is `c i'`, for `i' < N`. -/
theorem coeff_sum_monomials (c : ℕ → ℚ) (N i' : ℕ) (hi' : i' < N) :
    (∑ i ∈ range N, c i • (X : Polynomial ℚ) ^ i).coeff i' = c i' := by
  rw [Polynomial.finsetSum_coeff]
  have hterm : ∀ j ∈ range N, (c j • (X : Polynomial ℚ) ^ j).coeff i'
      = if j = i' then c j else 0 := by
    intro j _
    rw [Polynomial.coeff_smul, Polynomial.coeff_X_pow]
    by_cases hji : j = i'
    · subst hji; simp
    · simp [hji, Ne.symm hji]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (range N) i' c, if_pos (Finset.mem_range.mpr hi')]

/-- Necessity: if `B(z) = 0` for `z` a primitive `p^(n+1)`-th root of unity (`m = p^n`), then `B`'s
coefficients are periodic with period `m`: `b (i + k*m) = b i` for every `i < m`, `k < p`. -/
theorem necessity {p : ℕ} (hp : p.Prime) (n : ℕ) (b : ℕ → ℚ) {z : ℂ}
    (hz : IsPrimitiveRoot z (p ^ (n + 1)))
    (hB0 : Polynomial.aeval z (∑ i ∈ range (p * p ^ n), b i • (X : Polynomial ℚ) ^ i) = 0) :
    ∀ i < p ^ n, ∀ k < p, b (i + k * p ^ n) = b i := by
  set m := p ^ n with hm
  by_cases hball : ∀ i ∈ range (p * m), b i = 0
  · intro i hi k hk
    have hi' : i < p * m := by nlinarith
    have hik' : i + k * m < p * m := by nlinarith
    rw [hball i (Finset.mem_range.mpr hi'), hball (i + k * m) (Finset.mem_range.mpr hik')]
  · push_neg at hball
    obtain ⟨i0, hi0mem, hi0ne⟩ := hball
    have hB_ne : (∑ i ∈ range (p * m), b i • (X : Polynomial ℚ) ^ i) ≠ 0 := by
      intro hcon
      apply hi0ne
      have := coeff_sum_monomials b (p * m) i0 (Finset.mem_range.mp hi0mem)
      rw [hcon] at this
      simpa using this.symm
    have hppos : 0 < p := hp.pos
    have hmin : cyclotomic (p ^ (n + 1)) ℚ = minpoly ℚ z :=
      cyclotomic_eq_minpoly_rat hz (pow_pos hppos (n + 1))
    have hdvd0 : minpoly ℚ z ∣ (∑ i ∈ range (p * m), b i • (X : Polynomial ℚ) ^ i) :=
      minpoly.dvd ℚ z hB0
    have hFdvd : (∑ k ∈ range p, (X : Polynomial ℚ) ^ (k * m)) ∣
        (∑ i ∈ range (p * m), b i • (X : Polynomial ℚ) ^ i) := by
      rw [geomF_eq_cyclotomic hp n, hmin]; exact hdvd0
    obtain ⟨Q, hQ⟩ := hFdvd
    have hFmonic : (∑ k ∈ range p, (X : Polynomial ℚ) ^ (k * m)).Monic := by
      rw [geomF_eq_cyclotomic hp n]; exact cyclotomic.monic _ ℚ
    have hQne : Q ≠ 0 := by
      intro hcon; apply hB_ne; rw [hQ, hcon, mul_zero]
    have hFdeg : (∑ k ∈ range p, (X : Polynomial ℚ) ^ (k * m)).natDegree = (p - 1) * m := by
      rw [geomF_eq_cyclotomic hp n, natDegree_cyclotomic,
          Nat.totient_prime_pow hp (Nat.succ_pos n)]
      simp only [Nat.succ_sub_one]
      rw [hm]; ring
    have hBdeg : (∑ i ∈ range (p * m), b i • (X : Polynomial ℚ) ^ i).natDegree < p * m := by
      have hmpos : 0 < m := by rw [hm]; exact pow_pos hppos n
      have hle : (∑ i ∈ range (p * m), b i • (X : Polynomial ℚ) ^ i).natDegree ≤ p * m - 1 := by
        apply Polynomial.natDegree_sum_le_of_forall_le
        intro i hi
        simp only [Finset.mem_range] at hi
        exact le_trans (Polynomial.natDegree_smul_le _ _)
          (le_trans (Polynomial.natDegree_X_pow_le i) (by omega))
      have : 0 < p * m := by positivity
      omega
    have hdegsum : (∑ i ∈ range (p * m), b i • (X : Polynomial ℚ) ^ i).natDegree
        = (∑ k ∈ range p, (X : Polynomial ℚ) ^ (k * m)).natDegree + Q.natDegree :=
      hQ ▸ hFmonic.natDegree_mul' hQne
    have hQdeg : Q.natDegree < m := by
      rw [hFdeg] at hdegsum
      have hpm : p * m = (p - 1) * m + m := by
        have h1 : 1 ≤ p := hp.pos
        have : (p - 1) * m + m = (p - 1 + 1) * m := by ring
        rw [this]
        congr 1
        omega
      omega
    intro i hi k hk
    have hcoeffB : ∀ n' < p * m,
        (∑ i ∈ range (p * m), b i • (X : Polynomial ℚ) ^ i).coeff n' = b n' :=
      fun n' hn' => coeff_sum_monomials b (p * m) n' hn'
    have hQsum : Q = ∑ i ∈ range m, Q.coeff i • (X : Polynomial ℚ) ^ i := by
      conv_lhs => rw [Polynomial.as_sum_range' Q m hQdeg]
      exact Finset.sum_congr rfl (fun i _ => (Polynomial.smul_X_eq_monomial).symm)
    have hFQ : (∑ k ∈ range p, (X : Polynomial ℚ) ^ (k * m)) * Q
        = ∑ n' ∈ range (p * m), Q.coeff (n' % m) • (X : Polynomial ℚ) ^ n' := by
      conv_lhs => rw [hQsum]
      rw [sum_range_mul p m (fun n' => Q.coeff (n' % m) • (X : Polynomial ℚ) ^ n'),
          Finset.sum_mul_sum]
      refine Finset.sum_congr rfl (fun kk hkk => ?_)
      refine Finset.sum_congr rfl (fun ii hii => ?_)
      simp only [Finset.mem_range] at hii
      have hmod : (ii + kk * m) % m = ii := by
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hii]
      rw [hmod, Polynomial.smul_eq_C_mul, Polynomial.smul_eq_C_mul, pow_add]
      ring
    have hik : i + k * m < p * m := by nlinarith
    have e1 : b (i + k * m) = Q.coeff ((i + k * m) % m) := by
      rw [← hcoeffB (i + k * m) hik, hQ, hFQ]
      exact (coeff_sum_monomials (fun n' => Q.coeff (n' % m)) (p * m) (i + k * m) hik)
    have e2 : b i = Q.coeff (i % m) := by
      have hi' : i < p * m := by nlinarith
      rw [← hcoeffB i hi', hQ, hFQ]
      exact (coeff_sum_monomials (fun n' => Q.coeff (n' % m)) (p * m) i hi')
    have hmod1 : (i + k * m) % m = i := by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
    have hmod2 : i % m = i := Nat.mod_eq_of_lt hi
    rw [e1, e2, hmod1, hmod2]

end ThreePrimesPowerBlockNecM93
