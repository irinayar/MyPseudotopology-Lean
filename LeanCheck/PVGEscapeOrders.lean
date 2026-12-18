import Mathlib.NumberTheory.Multiplicity

/-!
# Orders across the two bases, for the PVG escape lemma

Formalizes the two valuation facts behind `Lemma~\ref{lem:orders}` of
`PVGsixJournal.tex` ("Orders across the two bases"): the 2-adic valuation
of `3^m - 1` for even `m`, and the 3-adic valuation of `4^m - 1` for every
`m`. These are the two instances of the lifting-the-exponent lemma the
article proves from scratch; here they are derived instead from Mathlib's
own `padicValNat.pow_two_sub_one` and `padicValNat.pow_sub_pow`.
-/

/-- `v_2(3^m - 1) = v_2(m) + 2` for every even `m ≠ 0`. -/
theorem pvgEscape_padicValNat_two_pow3sub1 (m : ℕ) (hm : m ≠ 0) (hmeven : Even m) :
    padicValNat 2 (3 ^ m - 1) = padicValNat 2 m + 2 := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have h := padicValNat.pow_two_sub_one (x := 3) (n := m) (by norm_num) (by norm_num) hm hmeven
  have h4 : padicValNat 2 4 = 2 := by
    have e : (4 : ℕ) = 2 ^ 2 := by norm_num
    rw [e, padicValNat.pow, padicValNat_self]
  norm_num at h
  omega

/-- `v_3(4^m - 1) = v_3(m) + 1` for every `m ≠ 0`. -/
theorem pvgEscape_padicValNat_three_pow4sub1 (m : ℕ) (hm : m ≠ 0) :
    padicValNat 3 (4 ^ m - 1) = padicValNat 3 m + 1 := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have h := padicValNat.pow_sub_pow (p := 3) (x := 4) (y := 1) (by decide : Odd 3)
    (by decide) (by decide) (by decide) hm
  norm_num at h
  omega

/-- Corollary: `2^{w+2} ∣ 3^m - 1` for even `m` iff `2^w ∣ m`, `w ≥ 1`. -/
theorem pvgEscape_dvd_iff_two (w m : ℕ) (_hw : 1 ≤ w) (hm : m ≠ 0) (hmeven : Even m) :
    2 ^ (w + 2) ∣ 3 ^ m - 1 ↔ 2 ^ w ∣ m := by
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have hpos : 0 < 3 ^ m - 1 := by
    have : 1 < 3 ^ m := Nat.one_lt_pow hm (by decide)
    omega
  rw [padicValNat_dvd_iff_le hpos.ne', pvgEscape_padicValNat_two_pow3sub1 m hm hmeven,
    padicValNat_dvd_iff_le hm]
  omega

/-- Corollary: `3^{v+1} ∣ 4^m - 1` iff `3^v ∣ m`. -/
theorem pvgEscape_dvd_iff_three (v m : ℕ) (hm : m ≠ 0) :
    3 ^ (v + 1) ∣ 4 ^ m - 1 ↔ 3 ^ v ∣ m := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  have hpos : 0 < 4 ^ m - 1 := by
    have : 1 < 4 ^ m := Nat.one_lt_pow hm (by decide)
    omega
  rw [padicValNat_dvd_iff_le hpos.ne', pvgEscape_padicValNat_three_pow4sub1 m hm,
    padicValNat_dvd_iff_le hm]
  omega

/-- Multiplicative order: `ord_{2^{w+2}} 3 = 2^w`, `w ≥ 1`, in minimal-exponent form. -/
theorem pvgEscape_order_three (w : ℕ) (hw : 1 ≤ w) :
    (3 : ℕ) ^ (2 ^ w) ≡ 1 [MOD 2 ^ (w + 2)] ∧
      ∀ e, 0 < e → e < 2 ^ w → ¬ (3 : ℕ) ^ e ≡ 1 [MOD 2 ^ (w + 2)] := by
  have h2wpos : (0:ℕ) < 2 ^ w := pow_pos (by norm_num) w
  have h2weven : Even ((2:ℕ) ^ w) := by
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hw
    refine ⟨2 ^ k, ?_⟩
    rw [hk]
    ring
  constructor
  · have hdvd := (pvgEscape_dvd_iff_two w (2 ^ w) hw h2wpos.ne' h2weven).mpr dvd_rfl
    have hpos : 1 ≤ (3 : ℕ) ^ (2 ^ w) := Nat.one_le_pow _ _ (by norm_num)
    exact ((Nat.modEq_iff_dvd' hpos).mpr hdvd).symm
  · intro e he0 helt heq
    rcases Nat.even_or_odd e with heven | hodd
    · have hpos : 1 ≤ (3 : ℕ) ^ e := Nat.one_le_pow _ _ (by norm_num)
      have hdvd : 2 ^ (w + 2) ∣ 3 ^ e - 1 := (Nat.modEq_iff_dvd' hpos).mp heq.symm
      have hdvdm := (pvgEscape_dvd_iff_two w e hw he0.ne' heven).mp hdvd
      have := Nat.le_of_dvd he0 hdvdm
      omega
    · have h4dvd : (4 : ℕ) ∣ 2 ^ (w + 2) := by
        have : (2 : ℕ) ^ 2 ∣ 2 ^ (w + 2) := pow_dvd_pow 2 (by omega)
        simpa using this
      have heq4 : (3 : ℕ) ^ e ≡ 1 [MOD 4] := heq.of_dvd h4dvd
      obtain ⟨k, hk⟩ := hodd
      have h32 : (3 : ℕ) ^ 2 ≡ 1 [MOD 4] := by decide
      have hstep : (3 : ℕ) ^ e ≡ 3 [MOD 4] := by
        rw [hk, pow_add, pow_mul, pow_one]
        calc ((3 : ℕ) ^ 2) ^ k * 3 ≡ 1 ^ k * 3 [MOD 4] := (h32.pow k).mul_right 3
        _ = 3 := by ring
      exact absurd (hstep.symm.trans heq4) (by decide)

/-- Multiplicative order: `ord_{3^{v+1}} 2 = 2·3^v`, in minimal-exponent form. -/
theorem pvgEscape_order_two (v : ℕ) :
    (2 : ℕ) ^ (2 * 3 ^ v) ≡ 1 [MOD 3 ^ (v + 1)] ∧
      ∀ e, 0 < e → e < 2 * 3 ^ v → ¬ (2 : ℕ) ^ e ≡ 1 [MOD 3 ^ (v + 1)] := by
  have h3vpos : (0:ℕ) < 3 ^ v := pow_pos (by norm_num) v
  constructor
  · have hm : (3:ℕ) ^ v ≠ 0 := h3vpos.ne'
    have hdvd := (pvgEscape_dvd_iff_three v (3 ^ v) hm).mpr dvd_rfl
    have heq4 : (2 : ℕ) ^ (2 * 3 ^ v) = 4 ^ (3 ^ v) := by rw [pow_mul]; norm_num
    have hpos : 1 ≤ (4 : ℕ) ^ (3 ^ v) := Nat.one_le_pow _ _ (by norm_num)
    rw [heq4]
    exact ((Nat.modEq_iff_dvd' hpos).mpr hdvd).symm
  · intro e he0 helt heq
    rcases Nat.even_or_odd e with heven | hodd
    · obtain ⟨j, hj⟩ := heven
      have hj0 : j ≠ 0 := by omega
      have heq2j : e = 2 * j := by omega
      have heq4 : (2 : ℕ) ^ e = 4 ^ j := by rw [heq2j, pow_mul]; norm_num
      rw [heq4] at heq
      have hpos : 1 ≤ (4 : ℕ) ^ j := Nat.one_le_pow _ _ (by norm_num)
      have hdvd : 3 ^ (v + 1) ∣ 4 ^ j - 1 := (Nat.modEq_iff_dvd' hpos).mp heq.symm
      have hdvdm := (pvgEscape_dvd_iff_three v j hj0).mp hdvd
      have := Nat.le_of_dvd (by omega) hdvdm
      omega
    · have h3dvd : (3 : ℕ) ∣ 3 ^ (v + 1) := dvd_pow_self 3 (by omega)
      have heq3 : (2 : ℕ) ^ e ≡ 1 [MOD 3] := heq.of_dvd h3dvd
      obtain ⟨k, hk⟩ := hodd
      have h22 : (2 : ℕ) ^ 2 ≡ 1 [MOD 3] := by decide
      have hstep : (2 : ℕ) ^ e ≡ 2 [MOD 3] := by
        rw [hk, pow_add, pow_mul, pow_one]
        calc ((2 : ℕ) ^ 2) ^ k * 2 ≡ 1 ^ k * 2 [MOD 3] := (h22.pow k).mul_right 2
        _ = 2 := by ring
      exact absurd (hstep.symm.trans heq3) (by decide)

#print axioms pvgEscape_padicValNat_two_pow3sub1
#print axioms pvgEscape_padicValNat_three_pow4sub1
#print axioms pvgEscape_dvd_iff_two
#print axioms pvgEscape_dvd_iff_three
#print axioms pvgEscape_order_three
#print axioms pvgEscape_order_two
