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

#print axioms pvgEscape_padicValNat_two_pow3sub1
#print axioms pvgEscape_padicValNat_three_pow4sub1
#print axioms pvgEscape_dvd_iff_two
#print axioms pvgEscape_dvd_iff_three
