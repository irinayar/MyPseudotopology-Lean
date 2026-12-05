import LeanCheck.TwoPrimesSmallSol

/-!
# TwoPrimes: the interval form of the quantitative subspace theorem, as a hypothesis

`IntervalThm S` is **a hypothesis** wherever it is used; it is not proved here.  It is a weakened
form of Theorem 2.3 of Evertse and Ferretti (*A further improvement of the quantitative Subspace
Theorem*, arXiv:1008.2340), over the rationals and for integer points:

* the forms have coefficients which are quotients of integers of size at most `B`, with
  `B ≥ max(k, 2)`;
* the exceptional subspace of that theorem is given by integer equations `A z = 0` with entries at
  most `B ^ 16 ^ k` (the Plücker coordinates of `T` give such equations, with
  `h(T) ≤ (max h(L)) ^ 4 ^ k`);
* the lower end `max(H^(1/R), k^(1/δ))` of the intervals and the factor `Δ^(1/k)` are absorbed in
  one explicit height `B ^ (4 k² (k (|S|+3))^k / δ)`;
* the factors of the twisted height at the primes outside `S` are at most `1` for integer points,
  and are left out.

`weighted` turns bounds for the sizes of the forms into weights and applies the hypothesis at
`Q = exp(C Y)`.
-/

namespace TwoPrimesFlag

open Finset Real

/-- A rational number which is a quotient of integers of size at most `B`. -/
def Small (B : ℕ) (q : ℚ) : Prop :=
  ∃ n d : ℤ, d ≠ 0 ∧ |d| ≤ (B : ℤ) ∧ |n| ≤ (B : ℤ) ∧ q = (n : ℚ) / (d : ℚ)

def IntervalThm (S : Finset ℕ) : Prop :=
  (∀ r ∈ S, r.Prime) → ∀ k : ℕ, 2 ≤ k →
    ∀ (Linf : Fin k → Fin k → ℚ) (Lp : ℕ → Fin k → Fin k → ℚ),
      LinearIndependent ℚ Linf → (∀ r ∈ S, LinearIndependent ℚ (Lp r)) →
      ∀ B : ℕ, k ≤ B → 2 ≤ B → (∀ t j, Small B (Linf t j)) →
        (∀ r ∈ S, ∀ t j, Small B (Lp r t j)) →
      ∀ (cinf : Fin k → ℝ) (cp : ℕ → Fin k → ℝ), ∑ t, cinf t = 0 → (∀ r ∈ S, ∑ t, cp r t = 0) →
      ∀ (Minf : ℝ) (Mp : ℕ → ℝ), (∀ t, cinf t ≤ Minf) → (∀ r ∈ S, ∀ t, cp r t ≤ Mp r) →
        Minf + ∑ r ∈ S, Mp r ≤ 1 →
      ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∃ (m : ℕ) (A : Matrix (Fin m) (Fin k) ℤ), (∃ i j, A i j ≠ 0) ∧
        (∀ i j, |A i j| ≤ ((B ^ 16 ^ k : ℕ) : ℤ)) ∧
        ∃ qs : Finset ℝ, (∀ q ∈ qs, 1 ≤ q) ∧
          (qs.card : ℝ) ≤ 100000 * 2 ^ (2 * k) * (k : ℝ) ^ 10 / δ ^ 2
            * log (3 * ((k : ℝ) * (S.card + 2)) / δ) ∧
          ∀ Q : ℝ, (B : ℝ) ^ (((4 * k ^ 2 * (k * (S.card + 3)) ^ k : ℕ) : ℝ) / δ) ≤ Q →
            (∀ q ∈ qs, ¬(q ≤ Q ∧ Q < q ^ (log (3 * ((k : ℝ) * (S.card + 2))) / δ))) →
            ∀ (z : Fin k → ℤ) (Binf : ℝ) (Bp : ℕ → ℝ),
              (∀ t, |(ev (Linf t) z : ℝ)| * Q ^ (-cinf t) ≤ Binf) →
              (∀ r ∈ S, ∀ t, (padicNorm r (ev (Lp r t) z) : ℝ) * Q ^ (-cp r t) ≤ Bp r) →
              Binf * ∏ r ∈ S, Bp r ≤ Q ^ (-(2 * δ)) →
              ∀ i, ∑ j, (A i j : ℚ) * (z j : ℚ) = 0

/-- The hypothesis applied to forms whose values have the sizes `exp(κ Y)`. -/
lemma weighted (S : Finset ℕ) (hS : ∀ r ∈ S, r.Prime) (hIT : IntervalThm S) (k : ℕ) (hk : 2 ≤ k)
    (Linf : Fin k → Fin k → ℚ) (Lp : ℕ → Fin k → Fin k → ℚ)
    (hli : LinearIndependent ℚ Linf) (hlip : ∀ r ∈ S, LinearIndependent ℚ (Lp r))
    (B : ℕ) (hkB : k ≤ B) (hB2 : 2 ≤ B) (hsm : ∀ t j, Small B (Linf t j))
    (hsmp : ∀ r ∈ S, ∀ t j, Small B (Lp r t j))
    (ainf : Fin k → ℝ) (ap : ℕ → Fin k → ℝ) (C9 ε : ℝ) (hC9 : 0 ≤ C9) (hε0 : 0 < ε)
    (hεC : ε ≤ 2 * (C9 + 1))
    (hainf : ∀ t, |ainf t| ≤ C9 + 1) (hap : ∀ r ∈ S, ∀ t, |ap r t| ≤ C9 + 1)
    (hsum : ∑ t, ainf t + ∑ r ∈ S, ∑ t, ap r t ≤ -(ε / 2)) :
    ∃ (m : ℕ) (A : Matrix (Fin m) (Fin k) ℤ) (ys : Finset ℝ),
      (∃ i j, A i j ≠ 0) ∧ (∀ i j, |A i j| ≤ ((B ^ 16 ^ k : ℕ) : ℤ)) ∧ (∀ y ∈ ys, 0 ≤ y) ∧
      (ys.card : ℝ) ≤ 100000 * 2 ^ (2 * k) * (k : ℝ) ^ 10
          / (ε / (4 * k * (2 * (C9 + 1) * (S.card + 1)))) ^ 2
          * log (3 * ((k : ℝ) * (S.card + 2)) / (ε / (4 * k * (2 * (C9 + 1) * (S.card + 1))))) ∧
      ∀ Y : ℝ, 0 ≤ Y →
        ((4 * k ^ 2 * (k * (S.card + 3)) ^ k : ℕ) : ℝ) * log B
            / (ε / (4 * k * (2 * (C9 + 1) * (S.card + 1))))
          ≤ (2 * (C9 + 1) * (S.card + 1)) * Y →
        (∀ y ∈ ys, ¬(y ≤ Y ∧ Y < log (3 * ((k : ℝ) * (S.card + 2)))
            / (ε / (4 * k * (2 * (C9 + 1) * (S.card + 1)))) * y)) →
        ∀ z : Fin k → ℤ, (∀ t, |(ev (Linf t) z : ℝ)| ≤ exp (ainf t * Y)) →
          (∀ r ∈ S, ∀ t, (padicNorm r (ev (Lp r t) z) : ℝ) ≤ exp (ap r t * Y)) →
          ∀ i, ∑ j, (A i j : ℚ) * (z j : ℚ) = 0 := by
  classical
  set C11 : ℝ := 2 * (C9 + 1) * (S.card + 1) with hC11
  set δ : ℝ := ε / (4 * k * C11) with hδ
  have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0 : ℝ) < k := by linarith
  have hcardR : (0 : ℝ) ≤ (S.card : ℝ) := Nat.cast_nonneg _
  have hC11pos : 0 < C11 := by
    rw [hC11]; exact mul_pos (by linarith) (by linarith)
  have hC11ge : 2 * (C9 + 1) ≤ C11 := by
    rw [hC11]
    exact le_mul_of_one_le_right (by linarith) (by linarith)
  have hδ0 : 0 < δ := div_pos hε0 (mul_pos (by linarith) hC11pos)
  have hδ1 : δ ≤ 1 := by
    rw [hδ, div_le_one (mul_pos (by linarith) hC11pos)]
    have h1 : ε ≤ C11 := hεC.trans hC11ge
    have h2 : C11 ≤ 4 * k * C11 := le_mul_of_one_le_left hC11pos.le (by linarith)
    exact h1.trans h2
  set minf : ℝ := (∑ t, ainf t) / k with hminf
  set mp : ℕ → ℝ := fun r => (∑ t, ap r t) / k with hmp
  set cinf : Fin k → ℝ := fun t => (ainf t - minf) / C11 with hcinf
  set cp : ℕ → Fin k → ℝ := fun r t => (ap r t - mp r) / C11 with hcp
  have hmean : ∀ a : Fin k → ℝ, ∑ t, (a t - (∑ u, a u) / k) / C11 = 0 := by
    intro a
    rw [← sum_div, sum_sub_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
      mul_div_cancel₀ _ hk0.ne', sub_self, zero_div]
  have hmabs : ∀ a : Fin k → ℝ, (∀ t, |a t| ≤ C9 + 1) → ∀ t,
      (a t - (∑ u, a u) / k) / C11 ≤ 2 * (C9 + 1) / C11 := by
    intro a ha t
    refine div_le_div_of_nonneg_right ?_ hC11pos.le
    have h1 : -(C9 + 1) ≤ (∑ u, a u) / k := by
      rw [le_div_iff₀ hk0]
      have h2 : ∑ _u : Fin k, -(C9 + 1) ≤ ∑ u, a u :=
        sum_le_sum fun u _ => (abs_le.1 (ha u)).1
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
      linarith
    have h3 := (abs_le.1 (ha t)).2
    linarith
  have hM : 2 * (C9 + 1) / C11 + ∑ _r ∈ S, 2 * (C9 + 1) / C11 ≤ 1 := by
    rw [sum_const, nsmul_eq_mul]
    have e : 2 * (C9 + 1) / C11 + (S.card : ℝ) * (2 * (C9 + 1) / C11) = 1 := by
      have e1 : 2 * (C9 + 1) / C11 + (S.card : ℝ) * (2 * (C9 + 1) / C11) = C11 / C11 := by
        rw [hC11]; ring
      rw [e1, div_self hC11pos.ne']
    rw [e]
  obtain ⟨m, A, hA0, hAb, qs, hqs1, hqscard, hmain⟩ :=
    hIT hS k hk Linf Lp hli hlip B hkB hB2 hsm hsmp cinf cp (hmean ainf)
      (fun r _ => hmean (ap r)) (2 * (C9 + 1) / C11) (fun _ => 2 * (C9 + 1) / C11)
      (hmabs ainf hainf) (fun r hr => hmabs (ap r) (hap r hr)) hM δ hδ0 hδ1
  refine ⟨m, A, qs.image (fun q => log q / C11), hA0, hAb, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨q, hq, rfl⟩ := mem_image.1 hy
    exact div_nonneg (log_nonneg (hqs1 q hq)) hC11pos.le
  · refine le_trans ?_ hqscard
    exact_mod_cast card_image_le
  · intro Y hY0 hthr hout z hzinf hzp
    have hBR : (0 : ℝ) < B := by exact_mod_cast lt_of_lt_of_le (by norm_num) hB2
    set Q : ℝ := exp (C11 * Y) with hQ
    have hQpow : ∀ c : ℝ, Q ^ c = exp (C11 * Y * c) := fun c => by
      rw [hQ, ← exp_mul]
    have hQthr : (B : ℝ) ^ (((4 * k ^ 2 * (k * (S.card + 3)) ^ k : ℕ) : ℝ) / δ) ≤ Q := by
      rw [rpow_def_of_pos hBR, hQ, exp_le_exp, ← mul_div_assoc, mul_comm (log (B : ℝ))]
      exact hthr
    have hQout : ∀ q ∈ qs, ¬(q ≤ Q ∧ Q < q ^ (log (3 * ((k : ℝ) * (S.card + 2))) / δ)) := by
      intro q hq h
      have hq0 : (0 : ℝ) < q := lt_of_lt_of_le one_pos (hqs1 q hq)
      refine hout _ (mem_image_of_mem _ hq) ⟨?_, ?_⟩
      · have h1 : log q ≤ C11 * Y := (log_le_iff_le_exp hq0).2 h.1
        rw [div_le_iff₀ hC11pos, mul_comm]
        exact h1
      · have h2 := h.2
        rw [rpow_def_of_pos hq0, hQ, exp_lt_exp] at h2
        rw [← mul_div_assoc, lt_div_iff₀ hC11pos]
        linarith
    refine hmain Q hQthr hQout z (exp (minf * Y)) (fun r => exp (mp r * Y)) ?_ ?_ ?_
    · intro t
      rw [hQpow]
      refine (mul_le_mul_of_nonneg_right (hzinf t) (exp_pos _).le).trans (le_of_eq ?_)
      rw [← exp_add]
      congr 1
      simp only [hcinf]
      field_simp
      ring
    · intro r hr t
      rw [hQpow]
      refine (mul_le_mul_of_nonneg_right (hzp r hr t) (exp_pos _).le).trans (le_of_eq ?_)
      rw [← exp_add]
      congr 1
      simp only [hcp]
      field_simp
      ring
    · rw [← exp_sum, ← exp_add, hQpow, exp_le_exp]
      have h1 : minf * Y + ∑ r ∈ S, mp r * Y
          = (∑ t, ainf t + ∑ r ∈ S, ∑ t, ap r t) / k * Y := by
        rw [← sum_mul]
        simp only [hminf, hmp]
        rw [← sum_div]
        ring
      have h2 : C11 * Y * -(2 * δ) = -(ε / 2) / k * Y := by
        simp only [hδ]
        field_simp
        ring
      rw [h1, h2]
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hsum hk0.le) hY0

end TwoPrimesFlag
