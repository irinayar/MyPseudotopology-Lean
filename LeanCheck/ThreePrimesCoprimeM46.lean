import LeanCheck.TwoPrimesEffective

/-!
# ThreePrimesCoprimeM46: coprimality is necessary; prescribed remainders from density

`Small p ε k` says that every `k / p ^ n ^ 2` is within less than `ε` of an integer.

* `eq_of_common_M46`: if a prime divides both `p` and `q`, the targets `a`, `b` can be
  approximated to every accuracy exactly when `a = b`.
* `separated_M46`: if moreover `a - b = 1`, no `k` is within `1 / max p q` of both.
* `coprime_of_dense_M46`: if all integer target tuples can be approximated, the bases are
  pairwise coprime.
* `residue_of_dense_M46`: density gives a witness in a prescribed residue class modulo a
  number coprime to the bases.
-/

namespace ThreePrimesCoprimeM46

open TwoPrimesEffective

lemma dvd_of_small {p n : ℕ} (hp : 2 ≤ p) {z : ℤ} {s : ℝ}
    (hs : s ≤ 1 / (p : ℝ) ^ (n ^ 2)) (h : Small p s z) : (p : ℤ) ^ (n ^ 2) ∣ z := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  set Q : ℝ := (p : ℝ) ^ (n ^ 2) with hQ
  have hQ0 : 0 < Q := by positivity
  have h1 : |(z : ℝ) / Q - round ((z : ℝ) / Q)| < 1 / Q := lt_of_lt_of_le (h n) hs
  set m : ℤ := round ((z : ℝ) / Q) with hm
  have h2 : |(z : ℝ) - m * Q| < 1 := by
    have e : (z : ℝ) - m * Q = ((z : ℝ) / Q - m) * Q := by
      field_simp
    rw [e, abs_mul, abs_of_pos hQ0]
    calc |(z : ℝ) / Q - m| * Q < 1 / Q * Q := mul_lt_mul_of_pos_right h1 hQ0
      _ = 1 := by field_simp
  have h3 : |z - m * (p : ℤ) ^ (n ^ 2)| < 1 := by
    have : |((z - m * (p : ℤ) ^ (n ^ 2) : ℤ) : ℝ)| < 1 := by
      push_cast
      rw [← hQ]
      exact h2
    exact_mod_cast this
  have h4 : z - m * (p : ℤ) ^ (n ^ 2) = 0 := Int.abs_lt_one_iff.1 h3
  exact ⟨m, by rw [mul_comm]; omega⟩

lemma small_zero (p : ℕ) {s : ℝ} (hs : 0 < s) : Small p s 0 := by
  intro n
  simpa using hs

theorem eq_of_common_M46 (p q ℓ : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hl : ℓ.Prime)
    (hlp : ℓ ∣ p) (hlq : ℓ ∣ q) (a b : ℤ) :
    (∀ ε : ℝ, 0 < ε → ∃ k : ℤ, Small p ε (k - a) ∧ Small q ε (k - b)) ↔ a = b := by
  constructor
  · intro h
    by_contra hab
    set d : ℕ := (a - b).natAbs with hd
    set m : ℕ := d + 1 with hm
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
    have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
    set ε : ℝ := min (1 / (p : ℝ) ^ (m ^ 2)) (1 / (q : ℝ) ^ (m ^ 2)) with hε
    have hε0 : 0 < ε := lt_min (by positivity) (by positivity)
    obtain ⟨k, hk1, hk2⟩ := h ε hε0
    have d1 := dvd_of_small hp (min_le_left _ _) hk1
    have d2 := dvd_of_small hq (min_le_right _ _) hk2
    have hmm : m ≤ m ^ 2 := by
      rw [pow_two]; exact Nat.le_mul_self m
    have e1 : (ℓ : ℤ) ^ m ∣ k - a := by
      refine dvd_trans ?_ d1
      have : (ℓ : ℤ) ∣ (p : ℤ) := by exact_mod_cast hlp
      exact dvd_trans (pow_dvd_pow _ hmm) (pow_dvd_pow_of_dvd this _)
    have e2 : (ℓ : ℤ) ^ m ∣ k - b := by
      refine dvd_trans ?_ d2
      have : (ℓ : ℤ) ∣ (q : ℤ) := by exact_mod_cast hlq
      exact dvd_trans (pow_dvd_pow _ hmm) (pow_dvd_pow_of_dvd this _)
    have e3 : (ℓ : ℤ) ^ m ∣ a - b := by
      have := dvd_sub e2 e1
      have e : k - b - (k - a) = a - b := by ring
      rwa [e] at this
    have e4 : ℓ ^ m ∣ d := by
      have := Int.natAbs_dvd_natAbs.2 e3
      simpa [Int.natAbs_pow] using this
    have hd0 : 0 < d := by
      rw [hd]; exact Int.natAbs_pos.2 (sub_ne_zero.2 hab)
    have e5 : ℓ ^ m ≤ d := Nat.le_of_dvd hd0 e4
    have e6 : m < ℓ ^ m := Nat.lt_pow_self hl.one_lt
    omega
  · rintro rfl ε hε
    refine ⟨a, ?_, ?_⟩
    · rw [sub_self]; exact small_zero p hε
    · rw [sub_self]; exact small_zero q hε

theorem separated_M46 (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q) (hg : ¬ Nat.Coprime p q)
    (a b k : ℤ) (hab : a - b = 1) :
    ¬ (Small p (1 / (max p q : ℕ)) (k - a) ∧ Small q (1 / (max p q : ℕ)) (k - b)) := by
  rintro ⟨h1, h2⟩
  have hp0 : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by omega)
  have s1 : (1 : ℝ) / (max p q : ℕ) ≤ 1 / (p : ℝ) ^ (1 ^ 2) := by
    rw [one_pow, pow_one]
    exact one_div_le_one_div_of_le hp0 (by exact_mod_cast le_max_left p q)
  have s2 : (1 : ℝ) / (max p q : ℕ) ≤ 1 / (q : ℝ) ^ (1 ^ 2) := by
    rw [one_pow, pow_one]
    exact one_div_le_one_div_of_le hq0 (by exact_mod_cast le_max_right p q)
  have d1 := dvd_of_small hp s1 h1
  have d2 := dvd_of_small hq s2 h2
  rw [one_pow, pow_one] at d1 d2
  have g1 : (Nat.gcd p q : ℤ) ∣ k - a :=
    dvd_trans (by exact_mod_cast Nat.gcd_dvd_left p q) d1
  have g2 : (Nat.gcd p q : ℤ) ∣ k - b :=
    dvd_trans (by exact_mod_cast Nat.gcd_dvd_right p q) d2
  have g3 : (Nat.gcd p q : ℤ) ∣ 1 := by
    have := dvd_sub g2 g1
    have e : k - b - (k - a) = 1 := by omega
    rwa [e] at this
  have g4 : Nat.gcd p q ∣ 1 := by exact_mod_cast g3
  exact hg (Nat.dvd_one.1 g4)

theorem coprime_of_dense_M46 {s : ℕ} (p : Fin s → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hD : ∀ (b : Fin s → ℤ) (ε : ℝ), 0 < ε → ∃ k : ℤ, ∀ i, Small (p i) ε (k - b i)) :
    ∀ i j, i ≠ j → Nat.Coprime (p i) (p j) := by
  intro i j hij
  by_contra hc
  set b : Fin s → ℤ := Function.update (fun _ => (0 : ℤ)) i 1 with hb
  have bi : b i = 1 := by simp [hb]
  have bj : b j = 0 := by
    rw [hb, Function.update_of_ne hij.symm]
  have hm : (0 : ℝ) < 1 / (max (p i) (p j) : ℕ) := by
    have : 0 < max (p i) (p j) := lt_of_lt_of_le (by have := hp i; omega) (le_max_left _ _)
    have : (0 : ℝ) < (max (p i) (p j) : ℕ) := by exact_mod_cast this
    positivity
  obtain ⟨k, hk⟩ := hD b _ hm
  exact separated_M46 (p i) (p j) (hp i) (hp j) hc (b i) (b j) k (by rw [bi, bj]; ring)
    ⟨hk i, hk j⟩

lemma small_nsmul {p q : ℕ} (hq : 1 ≤ q) {s : ℝ} {a : ℤ} (ha : Small p s a) :
    Small p ((q : ℝ) * s) ((q : ℤ) * a) := by
  intro n
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  set x : ℝ := (a : ℝ) / (p : ℝ) ^ (n ^ 2) with hx
  have e : (((q : ℤ) * a : ℤ) : ℝ) / (p : ℝ) ^ (n ^ 2) = (q : ℝ) * x := by
    rw [hx]; push_cast; ring
  rw [e]
  have h1 : |(q : ℝ) * x - round ((q : ℝ) * x)| ≤ |(q : ℝ) * x - ((q : ℤ) * round x : ℤ)| :=
    round_le _ _
  have h2 : (q : ℝ) * x - (((q : ℤ) * round x : ℤ) : ℝ) = (q : ℝ) * (x - round x) := by
    push_cast; ring
  rw [h2, abs_mul, abs_of_pos hq0] at h1
  exact lt_of_le_of_lt h1 (mul_lt_mul_of_pos_left (ha n) hq0)

theorem residue_of_dense_M46 {s : ℕ} (p : Fin s → ℕ) (hp : ∀ i, 2 ≤ p i)
    (q : ℕ) (hq : 1 ≤ q) (hco : ∀ i, Nat.Coprime q (p i))
    (hD : ∀ (b : Fin s → ℤ) (ε : ℝ), 0 < ε → ∃ k : ℤ, ∀ i, Small (p i) ε (k - b i))
    (b : Fin s → ℤ) (c : ℤ) (ε : ℝ) (hε : 0 < ε) :
    ∃ k : ℤ, k ≡ c [ZMOD q] ∧ ∀ i, Small (p i) ε (k - b i) := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  obtain ⟨n0, hn0⟩ : ∃ n0 : ℕ, (1 / 2 : ℝ) ^ n0 < ε / 2 / q :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  have hz : ∀ i, ∃ w : ℤ, Small (p i) (ε / 2) (c + q * w - b i) := by
    intro i
    set P : ℤ := (p i : ℤ) ^ (n0 ^ 2) with hP
    have hcop : IsCoprime P (q : ℤ) := by
      have h1 : Nat.Coprime (p i ^ (n0 ^ 2)) q := (hco i).symm.pow_left _
      have h2 := Nat.isCoprime_iff_coprime.2 h1
      simpa [hP] using h2
    obtain ⟨u, v, huv⟩ := hcop
    set t : ℤ := ((c - b i) * u) % (q : ℤ) with ht
    have hqz : (0 : ℤ) < q := by exact_mod_cast hq
    have ht0 : 0 ≤ t := Int.emod_nonneg _ (ne_of_gt hqz)
    have ht1 : t < q := Int.emod_lt_of_pos _ hqz
    have hdvd : (q : ℤ) ∣ b i + P * t - c := by
      have h1 : (q : ℤ) ∣ t - (c - b i) * u := by
        have := Int.dvd_self_sub_of_emod_eq (show ((c - b i) * u) % (q : ℤ) = t from ht.symm)
        have := dvd_neg.2 this
        simpa [neg_sub] using this
      have h2 : b i + P * t - c = P * (t - (c - b i) * u) - (c - b i) * (v * q) := by
        have : P * u = 1 - v * q := by linear_combination huv
        linear_combination (c - b i) * this
      rw [h2]
      exact dvd_sub (dvd_mul_of_dvd_right h1 _) (dvd_mul_of_dvd_right (dvd_mul_left _ _) _)
    obtain ⟨w, hw⟩ := hdvd
    refine ⟨w, ?_⟩
    have e : c + q * w - b i = P * t := by omega
    rw [e]
    intro n
    have hpi : (0 : ℝ) < p i := by exact_mod_cast (show 0 < p i by have := hp i; omega)
    have hpi1 : (1 : ℝ) ≤ p i := by exact_mod_cast (show 1 ≤ p i by have := hp i; omega)
    rcases le_or_gt n n0 with hn | hn
    · have hsq : n ^ 2 ≤ n0 ^ 2 := Nat.pow_le_pow_left hn 2
      have hint : ((P * t : ℤ) : ℝ) / (p i : ℝ) ^ (n ^ 2)
          = (((p i : ℤ) ^ (n0 ^ 2 - n ^ 2) * t : ℤ) : ℝ) := by
        have hsplit : (p i : ℝ) ^ (n0 ^ 2)
            = (p i : ℝ) ^ (n0 ^ 2 - n ^ 2) * (p i : ℝ) ^ (n ^ 2) := by
          rw [← pow_add, Nat.sub_add_cancel hsq]
        rw [hP]; push_cast; rw [hsplit]
        have : (p i : ℝ) ^ (n ^ 2) ≠ 0 := by positivity
        field_simp
      rw [hint, round_intCast, sub_self, abs_zero]
      positivity
    · have hsq : n0 ^ 2 + (2 * n0 + 1) ≤ n ^ 2 := by
        have : (n0 + 1) ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hn 2
        nlinarith
      set x : ℝ := ((P * t : ℤ) : ℝ) / (p i : ℝ) ^ (n ^ 2) with hx
      have hx0 : 0 ≤ x := by
        rw [hx]
        have : (0 : ℤ) ≤ P * t := mul_nonneg (by rw [hP]; positivity) ht0
        have : (0 : ℝ) ≤ ((P * t : ℤ) : ℝ) := by exact_mod_cast this
        positivity
      have hr : |x - round x| ≤ |x| := by
        have := round_le x 0
        simpa using this
      refine lt_of_le_of_lt hr ?_
      rw [abs_of_nonneg hx0]
      have h2n : (2 : ℝ) ^ n0 ≤ (p i : ℝ) ^ (2 * n0 + 1) := by
        have h1 : (2 : ℝ) ^ n0 ≤ (p i : ℝ) ^ n0 :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hp i) _
        exact h1.trans (pow_le_pow_right₀ hpi1 (by omega))
      have hbig : (p i : ℝ) ^ (n0 ^ 2) * (2 : ℝ) ^ n0 ≤ (p i : ℝ) ^ (n ^ 2) := by
        calc (p i : ℝ) ^ (n0 ^ 2) * (2 : ℝ) ^ n0
            ≤ (p i : ℝ) ^ (n0 ^ 2) * (p i : ℝ) ^ (2 * n0 + 1) :=
              mul_le_mul_of_nonneg_left h2n (by positivity)
          _ = (p i : ℝ) ^ (n0 ^ 2 + (2 * n0 + 1)) := (pow_add _ _ _).symm
          _ ≤ (p i : ℝ) ^ (n ^ 2) := pow_le_pow_right₀ hpi1 hsq
      have htR : (t : ℝ) ≤ q := by exact_mod_cast ht1.le
      have hxle : x ≤ (q : ℝ) * (1 / 2) ^ n0 := by
        rw [hx, div_le_iff₀ (by positivity)]
        have h3 : (q : ℝ) * (1 / 2) ^ n0 * ((p i : ℝ) ^ (n0 ^ 2) * (2 : ℝ) ^ n0)
            = (p i : ℝ) ^ (n0 ^ 2) * q := by
          have : ((1 : ℝ) / 2) ^ n0 * (2 : ℝ) ^ n0 = 1 := by
            rw [← mul_pow]; norm_num
          linear_combination ((q : ℝ) * (p i : ℝ) ^ (n0 ^ 2)) * this
        calc ((P * t : ℤ) : ℝ) = (p i : ℝ) ^ (n0 ^ 2) * t := by rw [hP]; push_cast; ring
          _ ≤ (p i : ℝ) ^ (n0 ^ 2) * q := mul_le_mul_of_nonneg_left htR (by positivity)
          _ = _ := h3.symm
          _ ≤ (q : ℝ) * (1 / 2) ^ n0 * (p i : ℝ) ^ (n ^ 2) :=
              mul_le_mul_of_nonneg_left hbig (by positivity)
      refine lt_of_le_of_lt hxle ?_
      have := mul_lt_mul_of_pos_left hn0 hq0
      calc (q : ℝ) * (1 / 2) ^ n0 < q * (ε / 2 / q) := this
        _ = ε / 2 := by field_simp
  choose w hw using hz
  obtain ⟨m, hm⟩ := hD w (ε / 2 / q) (by positivity)
  refine ⟨c + q * m, ?_, fun i => ?_⟩
  · refine (Int.modEq_iff_dvd.2 ?_)
    have e : c - (c + q * m) = -((q : ℤ) * m) := by ring
    rw [e]
    exact dvd_neg.2 (dvd_mul_right _ _)
  · have h1 := small_nsmul hq (hm i)
    have h2 := h1.add (hw i)
    have e1 : (q : ℤ) * (m - w i) + (c + q * w i - b i) = c + q * m - b i := by ring
    have e2 : (q : ℝ) * (ε / 2 / q) + ε / 2 = ε := by field_simp; ring
    rwa [e1, e2] at h2

end ThreePrimesCoprimeM46
