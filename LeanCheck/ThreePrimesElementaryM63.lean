import LeanCheck.ThreePrimesAllBlocksM54

/-!
# ThreePrimesElementaryM63: several short statements

* `group_records`, `group_records_finite`: one complete list of a ball confirms several
  consecutive records; the second form needs no record sequence beyond the group.
* `one_block_phase`: one block alone cannot contract a frequency when `T / q` is small.
* `three_ratios`: an identity for three differences `K (ρ - 1/ρ)`.
* `dvd_of_norm_small`: if all terms `‖d / p^(j^2)‖` are small, then `p^(K^2)` divides `d`.
* `spacing`: hence the successful parameters of finitely many affine tests lie in one class.
* `zero_prefix_two`, `zero_prefix_three`: forcing exact zeros at the low squares and bounding
  the other squares by size cannot certify less than `3/8` for `{2,3}`, `1/2` for `{2,3,5}`.
No `sorry`, no new axiom.
-/

namespace ThreePrimesElementaryM63

open Finset Real ThreePrimesAllBlocksM54

/-! ### Records -/

/-- `k` is the sequence of the records of `P` -/
def Records (P : ℕ → ℝ) (k : ℕ → ℕ) : Prop :=
  k 1 = 1 ∧ ∀ i, 1 ≤ i → IsLeast {x | 0 < x ∧ P x < P (k i)} (k (i + 1))

theorem group_records (P : ℕ → ℝ) (k r : ℕ → ℕ) (hk : Records P k) (j J : ℕ) (hj : 2 ≤ j)
    (hr : ∀ i, j ≤ i → i ≤ J → r i ≤ r J)
    (hd : ∀ a b, j - 1 ≤ a → a ≤ b → b ≤ J → P (r b) ≤ P (r a))
    (hstart : r (j - 1) = k (j - 1))
    (htest : ∀ i, j ≤ i → i ≤ J →
      IsLeast {x | 0 < x ∧ x ≤ r J ∧ P x < P (r (j - 1)) ∧ P x < P (r (i - 1))} (r i)) :
    ∀ i, j - 1 ≤ i → i ≤ J → r i = k i := by
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => intro _; exact hstart
  | succ n hn ih =>
    intro hnJ
    have hn1 : 1 ≤ n := by omega
    have hih := ih (by omega)
    have h1 := htest (n + 1) (by omega) hnJ
    rw [Nat.add_sub_cancel] at h1
    have h2 : IsLeast {x | 0 < x ∧ P x < P (k n)} (r (n + 1)) := by
      rw [← hih]
      refine ⟨⟨h1.1.1, h1.1.2.2.2⟩, fun x hx => ?_⟩
      by_contra hc
      push Not at hc
      have h3 : x ≤ r J := le_trans hc.le (hr (n + 1) (by omega) hnJ)
      have h4 : P x < P (r (j - 1)) :=
        lt_of_lt_of_le hx.2 (hd (j - 1) n le_rfl hn (by omega))
      exact absurd (h1.2 ⟨hx.1, h3, h4, hx.2⟩) (not_le.mpr hc)
    exact h2.unique (hk.2 n hn1)

/-- The same without any record sequence beyond the group: each `r i` is the next record after
`r (i - 1)`. -/
theorem group_records_finite (P : ℕ → ℝ) (r : ℕ → ℕ) (j J : ℕ)
    (hr : ∀ i, j ≤ i → i ≤ J → r i ≤ r J)
    (hd : ∀ a b, j - 1 ≤ a → a ≤ b → b ≤ J → P (r b) ≤ P (r a))
    (htest : ∀ i, j ≤ i → i ≤ J →
      IsLeast {x | 0 < x ∧ x ≤ r J ∧ P x < P (r (j - 1)) ∧ P x < P (r (i - 1))} (r i)) :
    ∀ i, j ≤ i → i ≤ J → IsLeast {x | 0 < x ∧ P x < P (r (i - 1))} (r i) := by
  intro i hi hiJ
  have h1 := htest i hi hiJ
  refine ⟨⟨h1.1.1, h1.1.2.2.2⟩, fun x hx => ?_⟩
  by_contra hc
  push Not at hc
  have h3 : x ≤ r J := le_trans hc.le (hr i hi hiJ)
  have h4 : P x < P (r (j - 1)) :=
    lt_of_lt_of_le hx.2 (hd (j - 1) (i - 1) le_rfl (by omega) (by omega))
  exact absurd (h1.2 ⟨hx.1, h3, h4, hx.2⟩) (not_le.mpr hc)

/-! ### One block alone -/

theorem one_block_phase (T q : ℕ) (hq : 3 ≤ q) (hT : 2 * (T - 1) ≤ q) (hT1 : 1 ≤ T)
    (ν : ℕ → ℝ) (hν : ∀ t, 0 ≤ ν t) (hsum : ∑ t ∈ range T, ν t = 1) :
    cos (π * ((T : ℝ) - 1) / q) ≤ ‖∑ t ∈ range T, (ν t : ℂ) * e ((t : ℝ) / q)‖ := by
  have hqr : (0 : ℝ) < q := by
    have : 0 < q := by omega
    exact_mod_cast this
  set c : ℝ := ((T : ℝ) - 1) / (2 * q) with hc
  set S := ∑ t ∈ range T, (ν t : ℂ) * e ((t : ℝ) / q) with hS
  have h1 : (e (-c) * S).re = ∑ t ∈ range T, ν t * cos (2 * π * ((t : ℝ) / q - c)) := by
    rw [hS, mul_sum, Complex.re_sum]
    refine sum_congr rfl (fun t _ => ?_)
    have h2 : e (-c) * ((ν t : ℂ) * e ((t : ℝ) / q)) = (ν t : ℂ) * e ((t : ℝ) / q - c) := by
      rw [show (t : ℝ) / q - c = -c + (t : ℝ) / q by ring, e_add]
      ring
    rw [h2, Complex.re_ofReal_mul, e_as_I, mul_comm Complex.I, Complex.exp_ofReal_mul_I_re]
  have h3 : ∀ t ∈ range T, cos (π * ((T : ℝ) - 1) / q) ≤ cos (2 * π * ((t : ℝ) / q - c)) := by
    intro t ht
    rw [mem_range] at ht
    have htr : (t : ℝ) ≤ (T : ℝ) - 1 := by
      have : t + 1 ≤ T := ht
      have : (t : ℝ) + 1 ≤ T := by exact_mod_cast this
      linarith
    have hTr : (T : ℝ) - 1 ≤ q / 2 := by
      have h4 : ((2 * (T - 1) : ℕ) : ℝ) ≤ q := by exact_mod_cast hT
      rw [Nat.cast_mul, Nat.cast_sub hT1] at h4
      push_cast at h4
      linarith
    have e1 : 2 * π * ((t : ℝ) / q - c) = π * (2 * (t : ℝ) - ((T : ℝ) - 1)) / q := by
      rw [hc]
      field_simp
    have h5 : |2 * π * ((t : ℝ) / q - c)| ≤ π * ((T : ℝ) - 1) / q := by
      rw [e1, abs_div, abs_of_pos hqr, abs_mul, abs_of_pos pi_pos]
      refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ pi_pos.le) hqr.le
      rw [abs_le]
      constructor <;> linarith [Nat.cast_nonneg (α := ℝ) t]
    have h6 : π * ((T : ℝ) - 1) / q ≤ π := by
      rw [div_le_iff₀ hqr]
      exact mul_le_mul_of_nonneg_left (by linarith) pi_pos.le
    rw [← cos_abs (2 * π * ((t : ℝ) / q - c))]
    exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) h6 h5
  have h7 : cos (π * ((T : ℝ) - 1) / q) ≤ (e (-c) * S).re := by
    rw [h1]
    have h8 : cos (π * ((T : ℝ) - 1) / q)
        = ∑ t ∈ range T, ν t * cos (π * ((T : ℝ) - 1) / q) := by
      rw [← sum_mul, hsum, one_mul]
    rw [h8]
    exact sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (h3 t ht) (hν t))
  refine le_trans h7 (le_trans (Complex.re_le_norm _) (le_of_eq ?_))
  rw [norm_mul, norm_e, one_mul]

/-! ### Three differences -/

theorem three_ratios (K ρ σ : ℝ) (hK : K ≠ 0) (hρ : 1 < ρ) (hσ : 1 < σ) :
    let d := K * (ρ - ρ⁻¹)
    let d' := K * (σ - σ⁻¹)
    let e' := K * (ρ * σ - (ρ * σ)⁻¹)
    0 < (e' ^ 2 - d ^ 2 - d' ^ 2) ^ 2 - 4 * d ^ 2 * d' ^ 2
      ∧ K ^ 2 = d ^ 2 * d' ^ 2 * e' ^ 2 / ((e' ^ 2 - d ^ 2 - d' ^ 2) ^ 2 - 4 * d ^ 2 * d' ^ 2) := by
  intro d d' e'
  have hρ0 : 0 < ρ := lt_trans one_pos hρ
  have hσ0 : 0 < σ := lt_trans one_pos hσ
  have hpos : ∀ x : ℝ, 1 < x → 0 < x - x⁻¹ := by
    intro x hx
    have h1 : x⁻¹ < 1 := inv_lt_one_of_one_lt₀ hx
    linarith
  have hρσ : 1 < ρ * σ := one_lt_mul_of_lt_of_le hρ hσ.le
  have hx := hpos ρ hρ
  have hy := hpos σ hσ
  have hz := hpos (ρ * σ) hρσ
  have hden : (e' ^ 2 - d ^ 2 - d' ^ 2) ^ 2 - 4 * d ^ 2 * d' ^ 2
      = K ^ 4 * (ρ - ρ⁻¹) ^ 2 * (σ - σ⁻¹) ^ 2 * (ρ * σ - (ρ * σ)⁻¹) ^ 2 := by
    simp only [d, d', e']
    field_simp
    ring
  have hK2 : 0 < K ^ 2 := by positivity
  have hK4 : 0 < K ^ 4 := by
    have : K ^ 4 = (K ^ 2) ^ 2 := by ring
    rw [this]
    positivity
  have hdenpos : 0 < (e' ^ 2 - d ^ 2 - d' ^ 2) ^ 2 - 4 * d ^ 2 * d' ^ 2 := by
    rw [hden]
    exact mul_pos (mul_pos (mul_pos hK4 (pow_pos hx 2)) (pow_pos hy 2)) (pow_pos hz 2)
  refine ⟨hdenpos, ?_⟩
  rw [eq_div_iff hdenpos.ne', hden]
  simp only [d, d', e']
  ring

/-! ### Forced divisibility -/

lemma nd_neg (x : ℝ) : nd (-x) = nd x := by
  have key : ∀ y : ℝ, nd (-y) ≤ nd y := by
    intro y
    refine le_trans (nd_le (-y) (-round y)) (le_of_eq ?_)
    unfold nd
    rw [← abs_neg]
    congr 1
    push_cast
    ring
  refine le_antisymm (key x) ?_
  have := key (-x)
  rwa [neg_neg] at this

theorem dvd_of_norm_small (p K : ℕ) (hp : 2 ≤ p) (hK : 1 ≤ K) (ε : ℝ)
    (hε : ε ≤ 1 / (p : ℝ) ^ (2 * K - 1)) (d : ℤ)
    (h : ∀ j, 1 ≤ j → nd ((d : ℝ) / (p : ℝ) ^ (j ^ 2)) < ε) : (p : ℤ) ^ (K ^ 2) ∣ d := by
  have hp0 : 0 < p := by omega
  have hpr : (1 : ℝ) ≤ p := by exact_mod_cast (show 1 ≤ p by omega)
  have key : ∀ j, j ≤ K → (p : ℤ) ^ (j ^ 2) ∣ d := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      obtain ⟨m, hm⟩ := ih (by omega)
      have hsq : (j + 1) ^ 2 = j ^ 2 + (2 * j + 1) := by ring
      by_contra hc
      have hndvd : ¬(p : ℤ) ^ (2 * j + 1) ∣ m := by
        intro hd
        refine hc ?_
        rw [hm, hsq, pow_add]
        exact mul_dvd_mul_left _ hd
      have hq : 0 < p ^ (2 * j + 1) := pow_pos hp0 _
      have hnat : ¬p ^ (2 * j + 1) ∣ m.natAbs := by
        intro hd
        refine hndvd ?_
        rw [← Int.dvd_natAbs]
        exact_mod_cast hd
      have h1 := nd_ge_inv hq hnat
      have h2 : nd (((m.natAbs : ℕ) : ℝ) / ((p ^ (2 * j + 1) : ℕ) : ℝ))
          = nd ((d : ℝ) / (p : ℝ) ^ ((j + 1) ^ 2)) := by
        have h3 : (d : ℝ) / (p : ℝ) ^ ((j + 1) ^ 2) = (m : ℝ) / (p : ℝ) ^ (2 * j + 1) := by
          have hpj : (p : ℝ) ^ (j ^ 2) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hp0.ne')
          rw [hm, hsq, pow_add]
          push_cast
          exact mul_div_mul_left _ _ hpj
        have h4 : ((m.natAbs : ℕ) : ℝ) = |(m : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
        rw [h3, h4, Nat.cast_pow]
        rcases abs_cases (m : ℝ) with ⟨e1, _⟩ | ⟨e1, _⟩
        · rw [e1]
        · rw [e1, neg_div, nd_neg]
      rw [h2] at h1
      have h5 := lt_of_le_of_lt h1 (h (j + 1) (by omega))
      have h6 : 1 / (p : ℝ) ^ (2 * K - 1) ≤ 1 / ((p ^ (2 * j + 1) : ℕ) : ℝ) := by
        rw [Nat.cast_pow]
        refine one_div_le_one_div_of_le (pow_pos (lt_of_lt_of_le one_pos hpr) _) ?_
        exact pow_le_pow_right₀ hpr (by omega)
      linarith
  exact key K le_rfl

/-- successful parameters of finitely many affine tests lie in one residue class -/
theorem spacing (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (a b s : ℕ → ℤ) (ha : ∀ p ∈ S, a p ≠ 0)
    (ε : ℕ → ℝ) (K : ℕ → ℕ)
    (hK : ∀ p ∈ S, K p = 0 ∨ ε p ≤ 1 / (p : ℝ) ^ (2 * K p - 1)) (t t' : ℤ)
    (ht : ∀ p ∈ S, ∀ j, 1 ≤ j → nd (((a p * t + b p - s p : ℤ) : ℝ) / (p : ℝ) ^ (j ^ 2)) < ε p)
    (ht' : ∀ p ∈ S, ∀ j, 1 ≤ j → nd (((a p * t' + b p - s p : ℤ) : ℝ) / (p : ℝ) ^ (j ^ 2)) < ε p) :
    ((∏ p ∈ S, p ^ (K p ^ 2 - multiplicity (p : ℤ) (a p)) : ℕ) : ℤ) ∣ t - t' := by
  rw [Nat.cast_prod]
  refine Finset.prod_dvd_of_coprime (fun p hp q hq hpq => ?_) (fun p hp => ?_)
  · rw [Function.onFun]
    have h1 : Nat.Coprime p q := (Nat.coprime_primes (hS p hp) (hS q hq)).mpr hpq
    exact (Nat.Coprime.pow _ _ h1).isCoprime
  · have hpp := hS p hp
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hpp
    have hdvd : (p : ℤ) ^ (K p ^ 2) ∣ a p * (t - t') := by
      rcases Nat.eq_zero_or_pos (K p) with h0 | h0
      · rw [h0]
        simp
      have hε : ε p ≤ 1 / (p : ℝ) ^ (2 * K p - 1) := by
        rcases hK p hp with h | h
        · omega
        · exact h
      have h1 := dvd_of_norm_small p (K p) hpp.two_le h0 (ε p) hε _ (ht p hp)
      have h2 := dvd_of_norm_small p (K p) hpp.two_le h0 (ε p) hε _ (ht' p hp)
      have h3 := dvd_sub h1 h2
      have e : a p * t + b p - s p - (a p * t' + b p - s p) = a p * (t - t') := by ring
      rwa [e] at h3
    have hfin : FiniteMultiplicity (p : ℤ) (a p) :=
      Int.finiteMultiplicity_iff.mpr ⟨by
        rw [Int.natAbs_natCast]
        exact hpp.ne_one, ha p hp⟩
    obtain ⟨a', ha', hna'⟩ := hfin.exists_eq_pow_mul_and_not_dvd
    set h := multiplicity (p : ℤ) (a p) with hh
    rw [Nat.cast_pow]
    rcases le_or_gt (K p ^ 2) h with hle | hlt
    · rw [Nat.sub_eq_zero_of_le hle, pow_zero]
      exact one_dvd _
    have h1 : (p : ℤ) ^ (K p ^ 2) = (p : ℤ) ^ h * (p : ℤ) ^ (K p ^ 2 - h) := by
      rw [← pow_add]
      congr 1
      omega
    rw [h1, ha', mul_assoc] at hdvd
    have h2 := (mul_dvd_mul_iff_left (pow_ne_zero h hpz.ne_zero)).mp hdvd
    exact hpz.pow_dvd_of_dvd_mul_left _ hna' h2

/-! ### Exact zeros at the low squares -/

/-- two bases: the least bound is `3/8` -/
theorem zero_prefix_two (x y : ℕ) :
    (3 : ℝ) / 8 ≤ max (((2 ^ (x ^ 2) * 3 ^ (y ^ 2) : ℕ) : ℝ) / (2 : ℝ) ^ ((x + 1) ^ 2))
      (((2 ^ (x ^ 2) * 3 ^ (y ^ 2) : ℕ) : ℝ) / (3 : ℝ) ^ ((y + 1) ^ 2)) := by
  set Qn : ℕ := 2 ^ (x ^ 2) * 3 ^ (y ^ 2) with hQ
  have hQ0 : 0 < Qn := Nat.mul_pos (pow_pos two_pos _) (pow_pos (by norm_num) _)
  by_contra hc
  push Not at hc
  rw [max_lt_iff] at hc
  obtain ⟨h1, h2⟩ := hc
  have half : ∀ (B : ℕ), 0 < B → ((Qn : ℝ) / (B : ℝ) < 3 / 8) → 2 * Qn ≤ B := by
    intro B hB h
    have hBr : (0 : ℝ) < B := by exact_mod_cast hB
    rw [div_lt_iff₀ hBr] at h
    have h3 : (2 : ℝ) * Qn ≤ B := by linarith
    exact_mod_cast h3
  have k1 := half (2 ^ ((x + 1) ^ 2)) (pow_pos two_pos _) (by
    rw [Nat.cast_pow]
    exact h1)
  have k2 := half (3 ^ ((y + 1) ^ 2)) (pow_pos (by norm_num) _) (by
    rw [Nat.cast_pow]
    exact h2)
  have hexp : ∀ n : ℕ, 2 * (2 * n + 1) ≤ n ^ 2 + 6 := by
    intro n
    rcases le_or_gt n 2 with h | h
    · interval_cases n <;> norm_num
    · have : 4 * n ≤ n ^ 2 + 4 := by
        have h3 : 3 * n ≤ n ^ 2 := by
          rw [sq]
          exact Nat.mul_le_mul_right n h
        have h4 : n * 4 ≤ n * n + 4 := by
          rcases eq_or_lt_of_le (show 3 ≤ n from h) with h5 | h5
          · subst h5
            norm_num
          · have := Nat.mul_le_mul_left n (show 4 ≤ n from h5)
            omega
        rw [sq]
        omega
      omega
  have h3 : 4 * Qn ≤ 2 ^ (2 * x + 1) * 3 ^ (2 * y + 1) := by
    have h4 := Nat.mul_le_mul k1 k2
    have e : 2 ^ ((x + 1) ^ 2) * 3 ^ ((y + 1) ^ 2)
        = Qn * (2 ^ (2 * x + 1) * 3 ^ (2 * y + 1)) := by
      rw [hQ, show (x + 1) ^ 2 = x ^ 2 + (2 * x + 1) by ring,
        show (y + 1) ^ 2 = y ^ 2 + (2 * y + 1) by ring, pow_add, pow_add]
      ring
    rw [e, show 2 * Qn * (2 * Qn) = Qn * (4 * Qn) by ring] at h4
    exact Nat.le_of_mul_le_mul_left h4 hQ0
  have h5 : Qn ≤ 2916 := by
    have h6 := Nat.mul_le_mul h3 h3
    have h7 : 2 ^ (2 * x + 1) * 3 ^ (2 * y + 1) * (2 ^ (2 * x + 1) * 3 ^ (2 * y + 1))
        ≤ Qn * (2 ^ 6 * 3 ^ 6) := by
      have a1 : 2 ^ (2 * (2 * x + 1)) ≤ 2 ^ (x ^ 2 + 6) :=
        Nat.pow_le_pow_right two_pos (hexp x)
      have a2 : 3 ^ (2 * (2 * y + 1)) ≤ 3 ^ (y ^ 2 + 6) :=
        Nat.pow_le_pow_right (by norm_num) (hexp y)
      have e1 : 2 ^ (2 * x + 1) * 3 ^ (2 * y + 1) * (2 ^ (2 * x + 1) * 3 ^ (2 * y + 1))
          = 2 ^ (2 * (2 * x + 1)) * 3 ^ (2 * (2 * y + 1)) := by
        rw [two_mul (2 * x + 1), two_mul (2 * y + 1), pow_add, pow_add]
        ring
      have e2 : 2 ^ (x ^ 2 + 6) * 3 ^ (y ^ 2 + 6) = Qn * (2 ^ 6 * 3 ^ 6) := by
        rw [hQ, pow_add, pow_add]
        ring
      rw [e1, ← e2]
      exact Nat.mul_le_mul a1 a2
    have h8 := le_trans h6 h7
    rw [show 4 * Qn * (4 * Qn) = Qn * (16 * Qn) by ring] at h8
    have := Nat.le_of_mul_le_mul_left h8 hQ0
    omega
  have hx : x ≤ 3 := by
    by_contra h
    have h9 : 2 ^ 16 ≤ Qn := by
      refine le_trans (Nat.pow_le_pow_right two_pos ?_) (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _))
      exact Nat.pow_le_pow_left (show 4 ≤ x by omega) 2
    omega
  have hy : y ≤ 2 := by
    by_contra h
    have h9 : 3 ^ 9 ≤ Qn := by
      refine le_trans (Nat.pow_le_pow_right (by norm_num) ?_) (Nat.le_mul_of_pos_left _ (pow_pos two_pos _))
      exact Nat.pow_le_pow_left (show 3 ≤ y by omega) 2
    omega
  rw [hQ] at h1 h2
  revert h1 h2
  interval_cases x <;> interval_cases y <;> norm_num

theorem zero_prefix_two_attained :
    max (((2 ^ (1 ^ 2) * 3 ^ (1 ^ 2) : ℕ) : ℝ) / (2 : ℝ) ^ ((1 + 1) ^ 2))
      (((2 ^ (1 ^ 2) * 3 ^ (1 ^ 2) : ℕ) : ℝ) / (3 : ℝ) ^ ((1 + 1) ^ 2)) = 3 / 8 := by
  norm_num

/-- three bases: the least bound is `1/2` -/
theorem zero_prefix_three (x y z : ℕ) :
    (1 : ℝ) / 2 ≤ max (((2 ^ (x ^ 2) * 3 ^ (y ^ 2) * 5 ^ (z ^ 2) : ℕ) : ℝ) / (2 : ℝ) ^ ((x + 1) ^ 2))
      (max (((2 ^ (x ^ 2) * 3 ^ (y ^ 2) * 5 ^ (z ^ 2) : ℕ) : ℝ) / (3 : ℝ) ^ ((y + 1) ^ 2))
        (((2 ^ (x ^ 2) * 3 ^ (y ^ 2) * 5 ^ (z ^ 2) : ℕ) : ℝ) / (5 : ℝ) ^ ((z + 1) ^ 2))) := by
  set Qn : ℕ := 2 ^ (x ^ 2) * 3 ^ (y ^ 2) * 5 ^ (z ^ 2) with hQ
  have hQ0 : 0 < Qn :=
    Nat.mul_pos (Nat.mul_pos (pow_pos two_pos _) (pow_pos (by norm_num) _)) (pow_pos (by norm_num) _)
  by_contra hc
  push Not at hc
  rw [max_lt_iff, max_lt_iff] at hc
  obtain ⟨h1, h2, h2'⟩ := hc
  have half : ∀ (B : ℕ), 0 < B → ((Qn : ℝ) / (B : ℝ) < 1 / 2) → 2 * Qn ≤ B := by
    intro B hB h
    have hBr : (0 : ℝ) < B := by exact_mod_cast hB
    rw [div_lt_iff₀ hBr] at h
    have h3 : (2 : ℝ) * Qn ≤ B := by linarith
    exact_mod_cast h3
  have k1 := half (2 ^ ((x + 1) ^ 2)) (pow_pos two_pos _) (by
    rw [Nat.cast_pow]
    exact h1)
  have k2 := half (3 ^ ((y + 1) ^ 2)) (pow_pos (by norm_num) _) (by
    rw [Nat.cast_pow]
    exact h2)
  have k3 := half (5 ^ ((z + 1) ^ 2)) (pow_pos (by norm_num) _) (by
    rw [Nat.cast_pow]
    exact h2')
  have hexp : ∀ n : ℕ, 2 * (2 * n + 1) ≤ n ^ 2 + 6 := by
    intro n
    rcases le_or_gt n 3 with h | h
    · interval_cases n <;> norm_num
    · have h3 := Nat.mul_le_mul_right n (show 4 ≤ n from h)
      rw [← sq] at h3
      omega
  set W : ℕ := 2 ^ (2 * x + 1) * 3 ^ (2 * y + 1) * 5 ^ (2 * z + 1) with hW
  have h3 : 8 * Qn ^ 2 ≤ W := by
    have h4 := Nat.mul_le_mul (Nat.mul_le_mul k1 k2) k3
    have e : 2 ^ ((x + 1) ^ 2) * 3 ^ ((y + 1) ^ 2) * 5 ^ ((z + 1) ^ 2) = Qn * W := by
      rw [hQ, hW, show (x + 1) ^ 2 = x ^ 2 + (2 * x + 1) by ring,
        show (y + 1) ^ 2 = y ^ 2 + (2 * y + 1) by ring,
        show (z + 1) ^ 2 = z ^ 2 + (2 * z + 1) by ring, pow_add, pow_add, pow_add]
      ring
    rw [e, show 2 * Qn * (2 * Qn) * (2 * Qn) = Qn * (8 * Qn ^ 2) by ring] at h4
    exact Nat.le_of_mul_le_mul_left h4 hQ0
  have h5 : Qn ≤ 225 := by
    have h6 := Nat.mul_le_mul h3 h3
    have h7 : W * W ≤ Qn * (2 ^ 6 * 3 ^ 6 * 5 ^ 6) := by
      have a1 : 2 ^ (2 * (2 * x + 1)) ≤ 2 ^ (x ^ 2 + 6) :=
        Nat.pow_le_pow_right two_pos (hexp x)
      have a2 : 3 ^ (2 * (2 * y + 1)) ≤ 3 ^ (y ^ 2 + 6) :=
        Nat.pow_le_pow_right (by norm_num) (hexp y)
      have a3 : 5 ^ (2 * (2 * z + 1)) ≤ 5 ^ (z ^ 2 + 6) :=
        Nat.pow_le_pow_right (by norm_num) (hexp z)
      have e1 : W * W = 2 ^ (2 * (2 * x + 1)) * 3 ^ (2 * (2 * y + 1)) * 5 ^ (2 * (2 * z + 1)) := by
        rw [hW, two_mul (2 * x + 1), two_mul (2 * y + 1), two_mul (2 * z + 1), pow_add, pow_add,
          pow_add]
        ring
      have e2 : 2 ^ (x ^ 2 + 6) * 3 ^ (y ^ 2 + 6) * 5 ^ (z ^ 2 + 6)
          = Qn * (2 ^ 6 * 3 ^ 6 * 5 ^ 6) := by
        rw [hQ, pow_add, pow_add, pow_add]
        ring
      rw [e1, ← e2]
      exact Nat.mul_le_mul (Nat.mul_le_mul a1 a2) a3
    have h8 := le_trans h6 h7
    rw [show 8 * Qn ^ 2 * (8 * Qn ^ 2) = Qn * (64 * Qn ^ 3) by ring] at h8
    have h9 := Nat.le_of_mul_le_mul_left h8 hQ0
    by_contra hcc
    have h10 : 226 ^ 3 ≤ Qn ^ 3 := Nat.pow_le_pow_left (by omega) 3
    omega
  have hx : x ≤ 2 := by
    by_contra h
    have h9 : 2 ^ 9 ≤ Qn := by
      refine le_trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_left (show 3 ≤ x by omega) 2)) ?_
      rw [hQ, mul_assoc]
      exact Nat.le_mul_of_pos_right _ (Nat.mul_pos (pow_pos (by norm_num) _) (pow_pos (by norm_num) _))
    omega
  have hy : y ≤ 2 := by
    by_contra h
    have h9 : 3 ^ 9 ≤ Qn := by
      refine le_trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_left (show 3 ≤ y by omega) 2)) ?_
      rw [hQ]
      exact le_trans (Nat.le_mul_of_pos_left _ (pow_pos two_pos _))
        (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _))
    omega
  have hz : z ≤ 1 := by
    by_contra h
    have h9 : 5 ^ 4 ≤ Qn := by
      refine le_trans (Nat.pow_le_pow_right (by norm_num)
        (Nat.pow_le_pow_left (show 2 ≤ z by omega) 2)) ?_
      rw [hQ]
      exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (pow_pos two_pos _) (pow_pos (by norm_num) _))
    omega
  rw [hQ] at h1 h2 h2'
  revert h1 h2 h2'
  interval_cases x <;> interval_cases y <;> interval_cases z <;> norm_num

theorem zero_prefix_three_attained :
    max (((2 ^ (0 ^ 2) * 3 ^ (0 ^ 2) * 5 ^ (0 ^ 2) : ℕ) : ℝ) / (2 : ℝ) ^ ((0 + 1) ^ 2))
      (max (((2 ^ (0 ^ 2) * 3 ^ (0 ^ 2) * 5 ^ (0 ^ 2) : ℕ) : ℝ) / (3 : ℝ) ^ ((0 + 1) ^ 2))
        (((2 ^ (0 ^ 2) * 3 ^ (0 ^ 2) * 5 ^ (0 ^ 2) : ℕ) : ℝ) / (5 : ℝ) ^ ((0 + 1) ^ 2)))
      = 1 / 2 := by
  norm_num

end ThreePrimesElementaryM63
