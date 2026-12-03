import Mathlib

/-!
# TwoPrimes: the truncations of the idempotent stay away from fractions

Let `2 ≤ p < q` be coprime.  For a natural number `V` let `n = Nat.log p V`, `m = Nat.log q V`
(so `n = ⌊log V / log p⌋`), and let `u` be an inverse of `q ^ m` modulo `p ^ n`.

* `window_denominator`: if `N ≥ 1`, `M ≥ N²`, `d ≥ 1` and `p d ≤ M`, then there is `V` between `N`
  and `M` at which `d u / p ^ n` has a distance at least `1 / (q + 1)` from every integer `k`.

With `N = ⌊exp Y⌋` and `M = ⌊exp (2 Y)⌋` this is a statement about the heights between `Y` and `2 Y`.
-/

namespace TwoPrimesTwoWindow

/-- A logarithm grows by at most one in a step, and it grows only at a power of the base. -/
lemma log_step (b V : ℕ) (hb : 1 < b) (_hV : V ≠ 0) :
    Nat.log b (V + 1) = Nat.log b V ∨
      (Nat.log b (V + 1) = Nat.log b V + 1 ∧ V + 1 = b ^ (Nat.log b V + 1)) := by
  have h1 : Nat.log b V ≤ Nat.log b (V + 1) := Nat.log_mono_right (by omega)
  have h2 : b ^ Nat.log b (V + 1) ≤ V + 1 := Nat.pow_log_le_self b (by omega)
  have h3 : V < b ^ (Nat.log b V + 1) := Nat.lt_pow_succ_log_self hb V
  rcases Nat.eq_or_lt_of_le h1 with h | h
  · exact Or.inl h.symm
  · right
    have h4 : b ^ (Nat.log b V + 1) ≤ b ^ Nat.log b (V + 1) :=
      Nat.pow_le_pow_right (by omega) (by omega)
    have h5 : V + 1 = b ^ (Nat.log b V + 1) := by omega
    refine ⟨?_, h5⟩
    have h6 : b ^ Nat.log b (V + 1) ≤ b ^ (Nat.log b V + 1) := by omega
    have h7 := (Nat.pow_le_pow_iff_right hb).mp h6
    omega

/-- The two logarithms never grow in the same step. -/
lemma not_both (p q a b : ℕ) (hp : 1 < p) (hco : Nat.Coprime p q) (h : p ^ (a + 1) = q ^ (b + 1)) :
    False := by
  have h1 : p ∣ q ^ (b + 1) := h ▸ dvd_pow_self p (Nat.succ_ne_zero a)
  have h2 : Nat.Coprime p (q ^ (b + 1)) := hco.pow_right _
  have h3 : p = 1 := h2.eq_one_of_dvd h1
  omega

/-- Cancel a power of `q` modulo a power of `p`. -/
lemma cancel (p q n m : ℕ) (hco : Nat.Coprime p q) (x : ℤ)
    (h : (p : ℤ) ^ n ∣ x * (q : ℤ) ^ m) : (p : ℤ) ^ n ∣ x := by
  have h1 : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hco
  exact (h1.pow (m := n) (n := m)).dvd_of_dvd_mul_right h

lemma zero_of_dvd (M x : ℤ) (h : M ∣ x) (hx : |x| < M) : x = 0 :=
  Int.eq_zero_of_abs_lt_dvd h hx

/-- The inverse exists. -/
lemma exists_inverse (p q n m : ℕ) (hco : Nat.Coprime p q) :
    ∃ u : ℤ, (p : ℤ) ^ n ∣ u * (q : ℤ) ^ m - 1 := by
  have h1 : IsCoprime (p : ℤ) (q : ℤ) := Nat.isCoprime_iff_coprime.mpr hco
  obtain ⟨a, b, hab⟩ := h1.pow (m := n) (n := m)
  refine ⟨b, -a, ?_⟩
  linear_combination hab

theorem window_denominator (p q N M d : ℕ) (hp : 2 ≤ p) (hpq : p < q) (hco : Nat.Coprime p q)
    (hN : 1 ≤ N) (hM : N * N ≤ M) (hd : 1 ≤ d) (hdM : p * d ≤ M) :
    ∃ V, N ≤ V ∧ V ≤ M ∧ (∃ u : ℤ, (p : ℤ) ^ Nat.log p V ∣ u * (q : ℤ) ^ Nat.log q V - 1) ∧
      ∀ u k : ℤ, (p : ℤ) ^ Nat.log p V ∣ u * (q : ℤ) ^ Nat.log q V - 1 →
        (p : ℤ) ^ Nat.log p V ≤ ((q : ℤ) + 1) * |(d : ℤ) * u - k * (p : ℤ) ^ Nat.log p V| := by
  by_contra hcon
  have hNM : N ≤ M := le_trans (Nat.le_mul_self N) hM
  have hq1 : 1 < q := by omega
  have hp1 : 1 < p := by omega
  have hex : ∀ V, ∃ w : ℤ, N ≤ V → V ≤ M →
      (p : ℤ) ^ Nat.log p V ∣ w * (q : ℤ) ^ Nat.log q V - d ∧
        ((q : ℤ) + 1) * |w| < (p : ℤ) ^ Nat.log p V := by
    intro V
    by_cases hV : N ≤ V ∧ V ≤ M
    · have hbad : ∃ u k : ℤ, (p : ℤ) ^ Nat.log p V ∣ u * (q : ℤ) ^ Nat.log q V - 1 ∧
          ((q : ℤ) + 1) * |(d : ℤ) * u - k * (p : ℤ) ^ Nat.log p V| < (p : ℤ) ^ Nat.log p V := by
        by_contra hno
        refine hcon ⟨V, hV.1, hV.2, exists_inverse p q _ _ hco, fun u k hu => ?_⟩
        by_contra hlt
        exact hno ⟨u, k, hu, not_le.mp hlt⟩
      obtain ⟨u, k, hu, hlt⟩ := hbad
      refine ⟨(d : ℤ) * u - k * (p : ℤ) ^ Nat.log p V, fun _ _ => ⟨?_, hlt⟩⟩
      have e : ((d : ℤ) * u - k * (p : ℤ) ^ Nat.log p V) * (q : ℤ) ^ Nat.log q V - d
          = (d : ℤ) * (u * (q : ℤ) ^ Nat.log q V - 1)
            - (p : ℤ) ^ Nat.log p V * (k * (q : ℤ) ^ Nat.log q V) := by ring
      rw [e]
      exact dvd_sub (hu.mul_left _) (dvd_mul_right _ _)
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hV⟩
  choose w hw using hex
  have hqZ : (2 : ℤ) ≤ (q : ℤ) := by exact_mod_cast (show 2 ≤ q by omega)
  have hpqZ : (p : ℤ) + 1 ≤ (q : ℤ) := by exact_mod_cast hpq
  have inv : ∀ V, N ≤ V → V ≤ M → w N = (q : ℤ) ^ (Nat.log q V - Nat.log q N) * w V := by
    intro V hNV
    induction V, hNV using Nat.le_induction with
    | base => intro _; simp
    | succ V hV ih =>
      intro hVM
      have hVM' : V ≤ M := by omega
      have hV0 : V ≠ 0 := by omega
      obtain ⟨d1, b1⟩ := hw V hV hVM'
      obtain ⟨d2, b2⟩ := hw (V + 1) (by omega) hVM
      have hm0 : Nat.log q N ≤ Nat.log q V := Nat.log_mono_right hV
      have hpos : (0 : ℤ) < (p : ℤ) ^ Nat.log p V := by
        have : (0 : ℤ) < (p : ℤ) := by exact_mod_cast (show 0 < p by omega)
        exact pow_pos this _
      have a1 := abs_nonneg (w V)
      have a2 := abs_nonneg (w (V + 1))
      rw [ih hVM']
      rcases log_step p V hp1 hV0 with hP | ⟨hP, hPpow⟩ <;>
        rcases log_step q V hq1 hV0 with hQ | ⟨hQ, hQpow⟩
      · rw [hP, hQ] at d2
        rw [hP] at b2
        rw [hQ]
        have h1 : (p : ℤ) ^ Nat.log p V ∣ (w V - w (V + 1)) * (q : ℤ) ^ Nat.log q V := by
          have := dvd_sub d1 d2
          have e : (w V - w (V + 1)) * (q : ℤ) ^ Nat.log q V
              = (w V * (q : ℤ) ^ Nat.log q V - d) - (w (V + 1) * (q : ℤ) ^ Nat.log q V - d) := by
            ring
          rw [e]; exact this
        have h2 := cancel p q _ _ hco _ h1
        have h3 : |w V - w (V + 1)| < (p : ℤ) ^ Nat.log p V := by
          have t := abs_sub (w V) (w (V + 1))
          nlinarith
        have h4 := zero_of_dvd _ _ h2 h3
        have h5 : w V = w (V + 1) := by omega
        rw [h5]
      · rw [hP, hQ] at d2
        rw [hP] at b2
        rw [hQ]
        have d2' : (p : ℤ) ^ Nat.log p V ∣ (w (V + 1) * (q : ℤ)) * (q : ℤ) ^ Nat.log q V - d := by
          have e : (w (V + 1) * (q : ℤ)) * (q : ℤ) ^ Nat.log q V
              = w (V + 1) * (q : ℤ) ^ (Nat.log q V + 1) := by ring
          rw [e]; exact d2
        have h1 : (p : ℤ) ^ Nat.log p V
            ∣ ((q : ℤ) * w (V + 1) - w V) * (q : ℤ) ^ Nat.log q V := by
          have := dvd_sub d2' d1
          have e : ((q : ℤ) * w (V + 1) - w V) * (q : ℤ) ^ Nat.log q V
              = ((w (V + 1) * (q : ℤ)) * (q : ℤ) ^ Nat.log q V - d)
                - (w V * (q : ℤ) ^ Nat.log q V - d) := by ring
          rw [e]; exact this
        have h2 := cancel p q _ _ hco _ h1
        have h3 : |(q : ℤ) * w (V + 1) - w V| < (p : ℤ) ^ Nat.log p V := by
          have t := abs_sub ((q : ℤ) * w (V + 1)) (w V)
          rw [abs_mul, abs_of_nonneg (show (0 : ℤ) ≤ (q : ℤ) by omega)] at t
          have s1 : (q : ℤ) * (((q : ℤ) + 1) * |w (V + 1)|) < (q : ℤ) * (p : ℤ) ^ Nat.log p V :=
            mul_lt_mul_of_pos_left b2 (by omega)
          have s2 : ((q : ℤ) + 1) * ((q : ℤ) * |w (V + 1)| + |w V|)
              < ((q : ℤ) + 1) * (p : ℤ) ^ Nat.log p V := by nlinarith
          have s3 := lt_of_mul_lt_mul_left s2 (show (0 : ℤ) ≤ (q : ℤ) + 1 by omega)
          exact lt_of_le_of_lt t s3
        have h4 := zero_of_dvd _ _ h2 h3
        have h5 : w V = (q : ℤ) * w (V + 1) := by omega
        have e : Nat.log q V + 1 - Nat.log q N = (Nat.log q V - Nat.log q N) + 1 := by omega
        rw [h5, e, pow_succ, mul_assoc]
      · rw [hP, hQ] at d2
        rw [hP] at b2
        rw [hQ]
        have d2' : (p : ℤ) ^ Nat.log p V ∣ w (V + 1) * (q : ℤ) ^ Nat.log q V - d :=
          dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) d2
        have h1 : (p : ℤ) ^ Nat.log p V ∣ (w V - w (V + 1)) * (q : ℤ) ^ Nat.log q V := by
          have := dvd_sub d1 d2'
          have e : (w V - w (V + 1)) * (q : ℤ) ^ Nat.log q V
              = (w V * (q : ℤ) ^ Nat.log q V - d) - (w (V + 1) * (q : ℤ) ^ Nat.log q V - d) := by
            ring
          rw [e]; exact this
        have h2 := cancel p q _ _ hco _ h1
        have h3 : |w V - w (V + 1)| < (p : ℤ) ^ Nat.log p V := by
          have t := abs_sub (w V) (w (V + 1))
          rw [pow_succ] at b2
          have s1 : (p : ℤ) ^ Nat.log p V * ((p : ℤ) + 1) ≤ (p : ℤ) ^ Nat.log p V * (q : ℤ) :=
            mul_le_mul_of_nonneg_left hpqZ hpos.le
          have s2 : ((q : ℤ) + 1) * (|w V| + |w (V + 1)|)
              < ((q : ℤ) + 1) * (p : ℤ) ^ Nat.log p V := by nlinarith
          have s3 := lt_of_mul_lt_mul_left s2 (show (0 : ℤ) ≤ (q : ℤ) + 1 by omega)
          exact lt_of_le_of_lt t s3
        have h4 := zero_of_dvd _ _ h2 h3
        have h5 : w V = w (V + 1) := by omega
        rw [h5]
      · exact (not_both p q _ _ hp1 hco (hPpow.symm.trans hQpow)).elim
  have hfin := inv M hNM le_rfl
  obtain ⟨d0, b0⟩ := hw N le_rfl hNM
  obtain ⟨d9, _⟩ := hw M hNM le_rfl
  have hm : Nat.log q N ≤ Nat.log q M := Nat.log_mono_right hNM
  by_cases h0 : w M = 0
  · rw [h0, zero_mul, zero_sub, dvd_neg] at d9
    have h1 : p ^ Nat.log p M ∣ d := by exact_mod_cast d9
    have h2 : p ^ Nat.log p M ≤ d := Nat.le_of_dvd (by omega) h1
    have h3 : M < p ^ (Nat.log p M + 1) := Nat.lt_pow_succ_log_self hp1 M
    rw [pow_succ] at h3
    have h4 : p ^ Nat.log p M * p ≤ d * p := Nat.mul_le_mul_right p h2
    rw [Nat.mul_comm d p] at h4
    omega
  · have h1 : (1 : ℤ) ≤ |w M| := Int.one_le_abs h0
    have hqk : (0 : ℤ) < (q : ℤ) ^ (Nat.log q M - Nat.log q N) := pow_pos (by omega) _
    have h2 : (q : ℤ) ^ (Nat.log q M - Nat.log q N) ≤ |w N| := by
      rw [hfin, abs_mul, abs_of_pos hqk]
      exact le_mul_of_one_le_right hqk.le h1
    have h3 : (p : ℤ) ^ Nat.log p N ≤ (N : ℤ) := by
      exact_mod_cast Nat.pow_log_le_self p (show N ≠ 0 by omega)
    have h4 : ((q : ℤ) + 1) * (q : ℤ) ^ (Nat.log q M - Nat.log q N) < (N : ℤ) :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left h2 (by omega)) (lt_of_lt_of_le b0 h3)
    have h5 : M < q ^ (Nat.log q M + 1) := Nat.lt_pow_succ_log_self hq1 M
    have h6 : q ^ Nat.log q N ≤ N := Nat.pow_log_le_self q (show N ≠ 0 by omega)
    have h7 : q ^ (Nat.log q M + 1)
        = q ^ (Nat.log q M - Nat.log q N) * q * q ^ Nat.log q N := by
      rw [← pow_succ, ← pow_add]
      congr 1
      omega
    have h8 : N * N < q ^ (Nat.log q M - Nat.log q N) * q * N := by
      calc N * N ≤ M := hM
        _ < q ^ (Nat.log q M + 1) := h5
        _ = q ^ (Nat.log q M - Nat.log q N) * q * q ^ Nat.log q N := h7
        _ ≤ q ^ (Nat.log q M - Nat.log q N) * q * N := Nat.mul_le_mul_left _ h6
    have h9 : N < q ^ (Nat.log q M - Nat.log q N) * q := Nat.lt_of_mul_lt_mul_right h8
    have h10 : (N : ℤ) < (q : ℤ) ^ (Nat.log q M - Nat.log q N) * (q : ℤ) := by exact_mod_cast h9
    nlinarith

end TwoPrimesTwoWindow
