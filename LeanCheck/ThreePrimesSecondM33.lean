import LeanCheck.ThreePrimesNrCritM32

/-!
# ThreePrimesSecondM33: the second independent ball vector

Lattice coordinates and the box norm are those of `ThreePrimesNrCritM32`. Let `v1` be a lattice
vector of norm `mu`, `0 < mu < 1`, such that every lattice vector of norm less than `1` is either
an integer multiple of `v1` or independent of it.

* `second_criterion`: if `T mu > m ^ c`, there is a lattice vector of norm less than `1` which is
  not an integer multiple of `v1`. Minkowski's second theorem is a hypothesis: independent
  lattice vectors with norms bounded by `lam k` and `∏ lam k ≤ m ^ c / T`.
* `second_bound`: contrapositively, if there is no such vector, then `T mu ≤ m ^ c`. At the height
  of the first ball element whose vector is independent of `v1` this is the bound
  `T ≤ m ^ c / mu`.
* `second_condition`: the hypothesis `T mu (1 - mu/2) ^ c > m ^ c` of the projection argument
  implies `T mu > m ^ c`, so the same conclusion holds under it (again with Minkowski's second
  theorem; the projection argument itself is not formalised here).
* `least_not_dvd`: the criterion for `N_r`. If `r` divides the first multiplier `s1` and every
  ball multiplier below `T2` is a multiple of `s1`, then a ball multiplier not divisible by `r`
  is at least `T2`.

The existence of the first independent ball element, and the passage from ball elements to
complete vectors, are not formalised.
-/

namespace LeanCheck
namespace TVGPlus

open MixedPrime

/-- Minkowski's second theorem and the absence of a further short vector give `mu ≤ m^c / T`. -/
theorem second_bound {c : ℕ} (q : Fin c → ℤ) (D m T mu : ℝ) (hT : 0 < T) (hmu0 : 0 < mu)
    (hmu1 : mu < 1)
    (v1 : Fin (c + 1) → ℤ)
    (hline : ∀ z : Fin (c + 1) → ℤ, z ≠ 0 →
      (∀ t, |coordM32 q D m T (fun u => (z u : ℝ)) t| < 1) →
        (∃ n : ℤ, z = n • v1) ∧ ∃ t, mu ≤ |coordM32 q D m T (fun u => (z u : ℝ)) t|)
    (b : Fin (c + 1) → Fin (c + 1) → ℤ)
    (hli : LinearIndependent ℝ (fun k => fun u => (b k u : ℝ)))
    (lam : Fin (c + 1) → ℝ)
    (hb : ∀ k t, |coordM32 q D m T (fun u => (b k u : ℝ)) t| ≤ lam k)
    (hMink : ∏ k, lam k ≤ m ^ c / T) :
    T * mu ≤ m ^ c := by
  classical
  have hbne : ∀ k, b k ≠ 0 := by
    intro k h
    have h0 : (fun u => (b k u : ℝ)) = 0 := by funext u; rw [h]; simp
    exact hli.ne_zero k h0
  -- at most one of the independent vectors has all coordinates below `1`
  have hone : ∀ k l, lam k < 1 → lam l < 1 → k = l := by
    intro k l hk hl
    by_contra hkl
    obtain ⟨⟨n, hn⟩, -⟩ := hline (b k) (hbne k) fun t => lt_of_le_of_lt (hb k t) hk
    obtain ⟨⟨n', hn'⟩, -⟩ := hline (b l) (hbne l) fun t => lt_of_le_of_lt (hb l t) hl
    have hn'0 : (n' : ℝ) ≠ 0 := by
      have : n' ≠ 0 := by
        intro h
        exact hbne l (by rw [hn', h, zero_smul])
      exact_mod_cast this
    have hpair := (hli.comp ![k, l] (by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [eq_comm]))
    have h := Fintype.linearIndependent_iff.mp hpair ![(n' : ℝ), -(n : ℝ)] (by
      funext u
      simp only [Fin.sum_univ_two, Function.comp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [hn, hn']
      simp only [Pi.smul_apply, smul_eq_mul]
      push_cast
      ring) 0
    exact hn'0 (by simpa using h)
  -- every norm bound is at least `mu`
  have hge : ∀ k, mu ≤ lam k := by
    intro k
    by_cases hk : lam k < 1
    · obtain ⟨-, t, ht⟩ := hline (b k) (hbne k) fun t => lt_of_le_of_lt (hb k t) hk
      exact le_trans ht (hb k t)
    · exact le_trans (le_of_lt hmu1) (not_lt.mp hk)
  have hprod : mu ≤ ∏ k, lam k := by
    by_cases hsmall : ∃ k, lam k < 1
    · obtain ⟨k, hk⟩ := hsmall
      have hrest : (1 : ℝ) ≤ ∏ l ∈ Finset.univ.erase k, lam l := by
        have h := Finset.prod_le_prod₀ (s := Finset.univ.erase k) (f := fun _ => (1 : ℝ))
          (g := lam) (fun _ _ => zero_le_one) (fun l hl => by
            by_contra hlt
            exact (Finset.mem_erase.mp hl).1 (hone l k (lt_of_not_ge hlt) hk))
        rwa [Finset.prod_const_one] at h
      have hk0 : 0 ≤ lam k := le_trans (le_of_lt hmu0) (hge k)
      calc mu ≤ lam k * 1 := by rw [mul_one]; exact hge k
        _ ≤ lam k * ∏ l ∈ Finset.univ.erase k, lam l := mul_le_mul_of_nonneg_left hrest hk0
        _ = ∏ l, lam l := Finset.mul_prod_erase _ _ (Finset.mem_univ k)
    · have h := Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ => (1 : ℝ)) (g := lam)
        (fun _ _ => zero_le_one) (fun l _ => not_lt.mp fun h => hsmall ⟨l, h⟩)
      rw [Finset.prod_const_one] at h
      exact le_trans (le_of_lt hmu1) h
  have h := le_trans hprod hMink
  rw [le_div_iff₀ hT] at h
  linarith

/-- **The criterion**: `T mu > m^c` gives a further short lattice vector. -/
theorem second_criterion {c : ℕ} (q : Fin c → ℤ) (D m T mu : ℝ) (hT : 0 < T) (hmu0 : 0 < mu)
    (hmu1 : mu < 1) (v1 : Fin (c + 1) → ℤ)
    (hmin : ∀ z : Fin (c + 1) → ℤ, z ≠ 0 → (∃ n : ℤ, z = n • v1) →
      ∃ t, mu ≤ |coordM32 q D m T (fun u => (z u : ℝ)) t|)
    (b : Fin (c + 1) → Fin (c + 1) → ℤ)
    (hli : LinearIndependent ℝ (fun k => fun u => (b k u : ℝ)))
    (lam : Fin (c + 1) → ℝ)
    (hb : ∀ k t, |coordM32 q D m T (fun u => (b k u : ℝ)) t| ≤ lam k)
    (hMink : ∏ k, lam k ≤ m ^ c / T) (hbig : m ^ c < T * mu) :
    ∃ z : Fin (c + 1) → ℤ, (∀ t, |coordM32 q D m T (fun u => (z u : ℝ)) t| < 1) ∧
      ¬ ∃ n : ℤ, z = n • v1 := by
  by_contra hcon
  have h := second_bound q D m T mu hT hmu0 hmu1 v1 (fun z hz hshort => by
    have hmul : ∃ n : ℤ, z = n • v1 := by
      by_contra hn
      exact hcon ⟨z, hshort, hn⟩
    exact ⟨hmul, hmin z hz hmul⟩) b hli lam hb hMink
  linarith

/-- The condition of the projection argument is stronger than `T mu > m^c`. -/
theorem second_condition (c : ℕ) (m T mu : ℝ) (hT : 0 < T) (hmu0 : 0 < mu) (hmu1 : mu < 1)
    (h : m ^ c < T * mu * (1 - mu / 2) ^ c) : m ^ c < T * mu := by
  refine lt_of_lt_of_le h ?_
  have hrho : (1 - mu / 2) ^ c ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  exact le_trans (mul_le_mul_of_nonneg_left hrho (le_of_lt (mul_pos hT hmu0)))
    (le_of_eq (mul_one _))

/-- The bound `T2 ≤ m^c / mu` and its strict comparison with `m^c / (mu (1 - mu/2)^c)`. -/
theorem second_compare (c : ℕ) (hc : c ≠ 0) (m T mu : ℝ) (hm : 0 < m) (hmu0 : 0 < mu)
    (hmu1 : mu < 1) (h : T * mu ≤ m ^ c) :
    T ≤ m ^ c / mu ∧ m ^ c / mu < m ^ c / (mu * (1 - mu / 2) ^ c) := by
  have hrho0 : 0 < 1 - mu / 2 := by linarith
  have hrho1 : (1 - mu / 2) ^ c < 1 := pow_lt_one₀ (le_of_lt hrho0) (by linarith) hc
  refine ⟨(le_div_iff₀ hmu0).mpr h, ?_⟩
  refine div_lt_div_of_pos_left (pow_pos hm c) (mul_pos hmu0 (pow_pos hrho0 c)) ?_
  calc mu * (1 - mu / 2) ^ c < mu * 1 := mul_lt_mul_of_pos_left hrho1 hmu0
    _ = mu := mul_one _

/-- The criterion for `N_r`: below `T2` every ball multiplier is a multiple of `s1`. -/
theorem least_not_dvd (Ball : ℤ → Prop) (r s1 T2 : ℤ) (hrs1 : r ∣ s1)
    (hline : ∀ s, 0 < s → s < T2 → Ball s → s1 ∣ s) :
    (∀ s, 0 < s → Ball s → ¬ r ∣ s → T2 ≤ s) ∧
      (0 < T2 → Ball T2 → ¬ r ∣ T2 →
        IsLeast {s : ℤ | 0 < s ∧ Ball s ∧ ¬ r ∣ s} T2) ∧
      (r ∣ T2 → ∀ s, 0 < s → Ball s → ¬ r ∣ s → T2 < s) := by
  have h1 : ∀ s, 0 < s → Ball s → ¬ r ∣ s → T2 ≤ s := by
    intro s hs hB hr
    by_contra h
    exact hr (dvd_trans hrs1 (hline s hs (lt_of_not_ge h) hB))
  refine ⟨h1, fun h0 hB hr => ⟨⟨h0, hB, hr⟩, fun s hs => h1 s hs.1 hs.2.1 hs.2.2⟩, ?_⟩
  intro hT s hs hB hr
  refine lt_of_le_of_ne (h1 s hs hB hr) ?_
  intro e
  exact hr (e ▸ hT)

end TVGPlus
end LeanCheck
