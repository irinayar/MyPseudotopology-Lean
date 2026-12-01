import LeanCheck.TwoPrimesInfOften

/-!
# TwoPrimes: three bases, every block `[A, 2A]` has a height without a short relation

Notation as in `TwoPrimesInfOften`.  If `0 ≤ a`, `2 * Pm ^ 2 * a ^ 2 < 1` and `0 ≤ A`, then there is
`Y` in `[A, 2 * A]` at which every integer relation `r ≠ 0` has an entry of modulus larger than
`a * exp (Y / 2)`.  This is part (a) of the proposition `prop:gaps` of TwoPrimesIV, here for every
`A ≥ 0`.
-/

namespace TwoPrimesGaps

open TwoPrimesInfOften

variable {p : Fin 3 → ℕ} {Pm : ℕ}

/-- A short relation cannot use only two of the three numbers. -/
lemma two_term' (hp : ∀ i, 2 ≤ p i) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    {a B X : ℝ} (hsmall : 2 * (Pm : ℝ) ^ 2 * a ^ 2 < 1) {N : ℕ} (hX : 1 ≤ X)
    {j k : Fin 3} (hXQ : X < (Q p N k : ℝ) * Pm) (hjk : j ≠ k) {x y : ℤ}
    (h : x * Q p N j + y * Q p N k = 0) (hne : x ≠ 0 ∨ y ≠ 0) (hx : |(x : ℝ)| ≤ B)
    (hB2 : B ^ 2 = a ^ 2 * X) : False := by
  have hx0 : x ≠ 0 := by
    intro h0
    rw [h0, zero_mul, zero_add] at h
    have hy : y = 0 := (mul_eq_zero.mp h).resolve_right (Q_pos hp N k).ne'
    rcases hne with hne | hne
    · exact hne h0
    · exact hne hy
  have hdvd : Q p N k ∣ x := by
    have h1 : Q p N k ∣ x * Q p N j := by
      have e : x * Q p N j = (-y) * Q p N k := by linear_combination h
      rw [e]; exact dvd_mul_left _ _
    exact (Q_coprime hco N hjk.symm).dvd_of_dvd_mul_right h1
  have hle : Q p N k ≤ |x| := Int.le_of_dvd (abs_pos.mpr hx0) ((dvd_abs _ _).mpr hdvd)
  have hleR : (Q p N k : ℝ) ≤ B := le_trans (by exact_mod_cast hle) hx
  have hPm : (0 : ℝ) ≤ Pm := by positivity
  have hlt : X < B * Pm := lt_of_lt_of_le hXQ (mul_le_mul_of_nonneg_right hleR hPm)
  have hsq : X ^ 2 < (B * Pm) ^ 2 := pow_lt_pow_left₀ hlt (by linarith) two_ne_zero
  rw [mul_pow, hB2] at hsq
  nlinarith [mul_lt_mul_of_pos_right hsmall (show (0 : ℝ) < X by linarith)]

/-- One step: relations at `N` and `N + 1` with small enough bounds have proportional `r i * Q i`. -/
lemma step (hp : ∀ i, 2 ≤ p i) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hP : ∀ i, p i ≤ Pm)
    {a : ℝ} (hsmall : 2 * (Pm : ℝ) ^ 2 * a ^ 2 < 1) {N : ℕ} (hNne : N ≠ 0)
    {r s : Fin 3 → ℤ} {B B' : ℝ}
    (hr : r 0 * Q p N 0 + r 1 * Q p N 1 + r 2 * Q p N 2 = 0)
    (hs : s 0 * Q p (N + 1) 0 + s 1 * Q p (N + 1) 1 + s 2 * Q p (N + 1) 2 = 0)
    (hrb : ∀ i, |(r i : ℝ)| ≤ B) (hsb : ∀ i, |(s i : ℝ)| ≤ B') (hB : 0 ≤ B) (hBB : B ≤ B')
    (hB' : B' ^ 2 = a ^ 2 * ((N + 1 : ℕ) : ℝ)) :
    Par (fun i => r i * Q p N i) (fun i => s i * Q p (N + 1) i) := by
  have hlog := fun i => log_step (hp i) hNne
  obtain ⟨μ, r', hμ1, hμP, hrel', hw', hb'⟩ : ∃ μ : ℕ, ∃ r' : Fin 3 → ℤ, 1 ≤ μ ∧ μ ≤ Pm ∧
      r' 0 * Q p (N + 1) 0 + r' 1 * Q p (N + 1) 1 + r' 2 * Q p (N + 1) 2 = 0 ∧
      (∀ i, r' i * Q p (N + 1) i = μ * (r i * Q p N i)) ∧ ∀ i, |(r' i : ℝ)| ≤ μ * B := by
    by_cases h : ∃ k, Nat.log (p k) (N + 1) ≠ Nat.log (p k) N
    · obtain ⟨k, hk⟩ := h
      have hk' := (hlog k).resolve_left hk
      have hothers : ∀ i, i ≠ k → Nat.log (p i) (N + 1) = Nat.log (p i) N := by
        intro i hik
        rcases hlog i with h1 | ⟨h1, _⟩
        · exact h1
        exfalso
        have hc : Nat.Coprime (p i ^ (Nat.log (p i) N + 1)) (p k ^ (Nat.log (p k) N + 1)) :=
          (hco i k hik).pow _ _
        rw [← h1, ← hk'.1, Nat.coprime_self] at hc
        omega
      have hQ : ∀ i, Q p (N + 1) i = if i = k then (p k : ℤ) * Q p N i else Q p N i := by
        intro i
        split_ifs with hik
        · subst hik
          unfold Q
          rw [hk'.2, pow_succ]; ring
        · unfold Q
          rw [hothers i hik]
      have hw : ∀ i, (if i = k then r i else (p k : ℤ) * r i) * Q p (N + 1) i
          = (p k : ℤ) * (r i * Q p N i) := by
        intro i
        rw [hQ i]
        split_ifs <;> ring
      refine ⟨p k, fun i => if i = k then r i else (p k : ℤ) * r i,
        by have := hp k; omega, hP k, ?_, hw, ?_⟩
      · show (if (0 : Fin 3) = k then r 0 else (p k : ℤ) * r 0) * Q p (N + 1) 0
            + (if (1 : Fin 3) = k then r 1 else (p k : ℤ) * r 1) * Q p (N + 1) 1
            + (if (2 : Fin 3) = k then r 2 else (p k : ℤ) * r 2) * Q p (N + 1) 2 = 0
        rw [hw 0, hw 1, hw 2]
        linear_combination (p k : ℤ) * hr
      · intro i
        have hpk : (1 : ℝ) ≤ (p k : ℝ) := by
          exact_mod_cast (show 1 ≤ p k by have := hp k; omega)
        show |(((if i = k then r i else (p k : ℤ) * r i) : ℤ) : ℝ)| ≤ (p k : ℝ) * B
        split_ifs
        · exact le_trans (hrb i) (le_mul_of_one_le_left hB hpk)
        · push_cast
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul_of_nonneg_left (hrb i) (by positivity)
    · push Not at h
      have hQ : ∀ i, Q p (N + 1) i = Q p N i := fun i => by unfold Q; rw [h i]
      refine ⟨1, r, le_rfl, by have := hP 0; have := hp 0; omega, ?_, ?_, ?_⟩
      · rw [hQ 0, hQ 1, hQ 2]; exact hr
      · intro i
        rw [hQ i, Nat.cast_one, one_mul]
      · intro i
        rw [Nat.cast_one, one_mul]; exact hrb i
  have hpar : Par r' s := by
    refine par_of_small hp hco hrel' hs hb' hsb ?_
    have hB's : 0 ≤ B' := le_trans hB hBB
    have hPmpos : (0 : ℝ) < Pm := by
      exact_mod_cast (show 0 < Pm by have := hP 0; have := hp 0; omega)
    have hμR : (μ : ℝ) ≤ Pm := by exact_mod_cast hμP
    have h1 : 2 * ((μ : ℝ) * B) * B' ≤ 2 * Pm * B' ^ 2 := by
      have h2 : (μ : ℝ) * B ≤ Pm * B' := mul_le_mul hμR hBB hB hPmpos.le
      nlinarith [mul_le_mul_of_nonneg_right h2 hB's]
    have hNQ : ((N + 1 : ℕ) : ℝ) < (Q p (N + 1) 0 : ℝ) * Pm := by
      exact_mod_cast N_lt_Q hp hP (N + 1) 0
    have h3 : 2 * Pm * B' ^ 2 * Pm < (Q p (N + 1) 0 : ℝ) * Pm := by
      rw [hB']
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      nlinarith [mul_lt_mul_of_pos_right hsmall hpos]
    exact lt_of_le_of_lt h1 (lt_of_mul_lt_mul_right h3 hPmpos.le)
  intro i j
  have hμ0 : (μ : ℤ) ≠ 0 := by exact_mod_cast (show μ ≠ 0 by omega)
  have h : (μ : ℤ) * ((r i * Q p N i) * (s j * Q p (N + 1) j)
      - (r j * Q p N j) * (s i * Q p (N + 1) i)) = 0 := by
    have e := hpar i j
    have hi := hw' i
    have hj := hw' j
    linear_combination Q p (N + 1) i * Q p (N + 1) j * e
      - (s j * Q p (N + 1) j) * hi + (s i * Q p (N + 1) i) * hj
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h hμ0
  · linarith

/-- Every block `[A, 2A]` has a height without a relation below `a * exp (Y / 2)`. -/
theorem short_height_in_block (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hP : ∀ i, p i ≤ Pm) (a : ℝ) (ha : 0 ≤ a)
    (hsmall : 2 * (Pm : ℝ) ^ 2 * a ^ 2 < 1) (A : ℝ) (hA : 0 ≤ A) :
    ∃ Y, A ≤ Y ∧ Y ≤ 2 * A ∧ ∀ r : Fin 3 → ℤ, r ≠ 0 →
      (∑ i, r i * (p i : ℤ) ^ ⌊Y / Real.log (p i)⌋₊) = 0 →
      ∃ i, a * Real.exp (Y / 2) < |(r i : ℝ)| := by
  by_contra hcon
  push Not at hcon
  set N0 : ℕ := ⌊Real.exp A⌋₊ with hN0def
  set N1 : ℕ := ⌊Real.exp (2 * A)⌋₊ with hN1def
  have hA2 : A ≤ 2 * A := by linarith
  have hN01 : 1 ≤ N0 := by
    rw [hN0def]; exact Nat.le_floor (by simpa using Real.one_le_exp hA)
  have hN0N1 : N0 ≤ N1 := Nat.floor_le_floor (Real.exp_le_exp.mpr hA2)
  have hN0le : (N0 : ℝ) ≤ Real.exp A := Nat.floor_le (Real.exp_pos _).le
  have hN1le : (N1 : ℝ) ≤ Real.exp (2 * A) := Nat.floor_le (Real.exp_pos _).le
  -- the height at which the relation for the integer height `N` is taken
  let h : ℕ → ℝ := fun N => max A (Real.log N)
  have hge : ∀ N, A ≤ h N := fun N => le_max_left _ _
  have hle : ∀ N, 1 ≤ N → N ≤ N1 → h N ≤ 2 * A := by
    intro N hN hN1'
    refine max_le hA2 ?_
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.log_le_iff_le_exp hNpos]
    exact le_trans (by exact_mod_cast hN1') hN1le
  have hfloor : ∀ N, N0 ≤ N → ⌊Real.exp (h N)⌋₊ = N := by
    intro N hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (le_trans hN01 hN)
    have e : Real.exp (h N) = max (Real.exp A) N := by
      show Real.exp (max A (Real.log N)) = _
      rw [Real.exp_monotone.map_max, Real.exp_log hNpos]
    rw [e, Nat.floor_mono.map_max, Nat.floor_natCast, ← hN0def]
    exact max_eq_right hN
  have hexps : ∀ N, N0 ≤ N → ∀ i, ⌊h N / Real.log (p i)⌋₊ = Nat.log (p i) N := by
    intro N hN i
    have h0 : 0 ≤ h N := le_trans hA (hge N)
    have h1 : (1 : ℝ) ≤ Real.exp (h N) := Real.one_le_exp h0
    have h2 : Real.logb (p i) (Real.exp (h N)) = h N / Real.log (p i) := by
      rw [Real.logb, Real.log_exp]
    have h3 : ⌊Real.logb (p i) (Real.exp (h N))⌋ = (Nat.log (p i) N : ℤ) := by
      rw [Real.floor_logb_natCast (Real.exp_pos _).le, Int.log_of_one_le_right _ h1, hfloor N hN]
    rw [← h2, ← Int.floor_toNat, h3, Int.toNat_natCast]
  have key : ∀ N, N0 ≤ N → N ≤ N1 → ∃ r : Fin 3 → ℤ, r ≠ 0 ∧
      r 0 * Q p N 0 + r 1 * Q p N 1 + r 2 * Q p N 2 = 0 ∧
      ∀ i, |(r i : ℝ)| ≤ a * Real.exp (h N / 2) := by
    intro N hN hN1'
    obtain ⟨r, hr0, hrs, hrb⟩ := hcon (h N) (hge N) (hle N (le_trans hN01 hN) hN1')
    refine ⟨r, hr0, ?_, hrb⟩
    simpa [Fin.sum_univ_three, hexps N hN, Q] using hrs
  have pick : ∀ N, ∃ r : Fin 3 → ℤ, N0 ≤ N → N ≤ N1 → r ≠ 0 ∧
      r 0 * Q p N 0 + r 1 * Q p N 1 + r 2 * Q p N 2 = 0 ∧
      ∀ i, |(r i : ℝ)| ≤ a * Real.exp (h N / 2) := by
    intro N
    by_cases hN : N0 ≤ N ∧ N ≤ N1
    · obtain ⟨r, hr⟩ := key N hN.1 hN.2
      exact ⟨r, fun _ _ => hr⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ hN⟩
  choose r hr using pick
  let B : ℕ → ℝ := fun N => a * Real.exp (h N / 2)
  have hB0 : ∀ N, 0 ≤ B N := fun N => mul_nonneg ha (Real.exp_pos _).le
  have hB2 : ∀ N, B N ^ 2 = a ^ 2 * Real.exp (h N) := by
    intro N
    have e : Real.exp (h N / 2) ^ 2 = Real.exp (h N) := by rw [sq, ← Real.exp_add, add_halves]
    show (a * Real.exp (h N / 2)) ^ 2 = _
    rw [mul_pow, e]
  let w : ℕ → Fin 3 → ℤ := fun N i => r N i * Q p N i
  have wne : ∀ N, N0 ≤ N → N ≤ N1 → w N ≠ 0 := by
    intro N hN hN1'
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (hr N hN hN1').1
    exact Function.ne_iff.mpr ⟨k, mul_ne_zero hk (Q_pos hp N k).ne'⟩
  have hstep : ∀ N, N0 ≤ N → N < N1 → Par (w N) (w (N + 1)) := by
    intro N hN hNlt
    have hN' : N0 ≤ N + 1 := by omega
    have hA1 : A ≤ Real.log ((N + 1 : ℕ) : ℝ) := by
      have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
      rw [Real.le_log_iff_exp_le hpos]
      have h1 : Real.exp A < (N0 : ℝ) + 1 := by rw [hN0def]; exact Nat.lt_floor_add_one _
      have h2 : (N0 : ℝ) ≤ N := by exact_mod_cast hN
      push_cast
      linarith
    have hS : h (N + 1) = Real.log ((N + 1 : ℕ) : ℝ) := max_eq_right hA1
    have hBmono : B N ≤ B (N + 1) := by
      refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) ha
      have : h N ≤ h (N + 1) := by
        refine max_le_max le_rfl (Real.log_le_log ?_ ?_)
        · exact_mod_cast (le_trans hN01 hN)
        · exact_mod_cast Nat.le_succ N
      linarith
    have hBS : B (N + 1) ^ 2 = a ^ 2 * ((N + 1 : ℕ) : ℝ) := by
      rw [hB2, hS, Real.exp_log (by positivity)]
    exact step hp hco hP hsmall (by omega) (hr N hN hNlt.le).2.1 (hr (N + 1) hN' hNlt).2.1
      (hr N hN hNlt.le).2.2 (hr (N + 1) hN' hNlt).2.2 (hB0 N) hBmono hBS
  have inv : ∀ N, N0 ≤ N → N ≤ N1 → Par (w N0) (w N) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => intro _ i j; ring
    | succ N hN ih =>
      intro hN1'
      exact (ih (by omega)).trans (hstep N hN (by omega)) (wne N hN (by omega))
  -- no entry of `w N0` vanishes
  have hgt0 : h N0 = A := by
    refine max_eq_left ?_
    have : (0 : ℝ) < N0 := by exact_mod_cast hN01
    rw [Real.log_le_iff_le_exp this]
    exact hN0le
  have hz : ∀ l, w N0 l ≠ 0 := by
    intro l hl
    have hrl : r N0 l = 0 := (mul_eq_zero.mp hl).resolve_right (Q_pos hp N0 l).ne'
    obtain ⟨hne, hrel, hb⟩ := hr N0 le_rfl hN0N1
    have hXQ : ∀ k, Real.exp A < (Q p N0 k : ℝ) * Pm := by
      intro k
      have h1 : Real.exp A < (N0 : ℝ) + 1 := by rw [hN0def]; exact Nat.lt_floor_add_one _
      have h2 : (N0 : ℤ) + 1 ≤ Q p N0 k * Pm := by
        have := N_lt_Q hp hP N0 k
        omega
      have h3 : (N0 : ℝ) + 1 ≤ (Q p N0 k : ℝ) * Pm := by exact_mod_cast h2
      linarith
    have two : ∀ j k : Fin 3, j ≠ k → r N0 j * Q p N0 j + r N0 k * Q p N0 k = 0 →
        (∀ i, i ≠ j → i ≠ k → r N0 i = 0) → False := by
      intro j k hjk hsum hrest
      refine two_term' hp hco hsmall (Real.one_le_exp hA) (hXQ k) hjk hsum ?_ (hb j) ?_
      · by_contra hc
        push Not at hc
        apply hne
        funext i
        by_cases hij : i = j
        · rw [hij]; exact hc.1
        by_cases hik : i = k
        · rw [hik]; exact hc.2
        exact hrest i hij hik
      · have := hB2 N0
        rw [hgt0] at this
        simpa [B] using this
    fin_cases l
    · simp at hrl
      refine two 1 2 (by decide) (by simpa [hrl] using hrel) ?_
      intro i h1 h2
      fin_cases i <;> simp_all
    · simp at hrl
      refine two 0 2 (by decide) (by simpa [hrl] using hrel) ?_
      intro i h1 h2
      fin_cases i <;> simp_all
    · simp at hrl
      refine two 0 1 (by decide) (by simpa [hrl] using hrel) ?_
      intro i h1 h2
      fin_cases i <;> simp_all
  -- `w N0 = g * c` with `c` primitive, and `w N1 = lam * c`
  set g12 : ℤ := (Int.gcd (w N0 1) (w N0 2) : ℤ) with hg12
  set g : ℤ := (Int.gcd (w N0 0) g12 : ℤ) with hg
  have hg0 : g ∣ w N0 0 := Int.gcd_dvd_left _ _
  have hg1 : g ∣ w N0 1 := dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_left _ _)
  have hg2 : g ∣ w N0 2 := dvd_trans (Int.gcd_dvd_right _ _) (Int.gcd_dvd_right _ _)
  have hgne : g ≠ 0 := by
    intro h0
    rw [h0] at hg0
    exact hz 0 (zero_dvd_iff.mp hg0)
  have hgpos : 0 < g := lt_of_le_of_ne (Int.natCast_nonneg _) (Ne.symm hgne)
  obtain ⟨c0, hc0⟩ := hg0
  obtain ⟨c1, hc1⟩ := hg1
  obtain ⟨c2, hc2⟩ := hg2
  set c : Fin 3 → ℤ := ![c0, c1, c2] with hc
  have hwc : ∀ i, w N0 i = g * c i := by
    intro i
    fin_cases i
    · simpa [hc] using hc0
    · simpa [hc] using hc1
    · simpa [hc] using hc2
  obtain ⟨x0, x1, x2, hbez⟩ : ∃ x0 x1 x2 : ℤ, c 0 * x0 + c 1 * x1 + c 2 * x2 = 1 := by
    obtain ⟨s', t', e1⟩ : ∃ s t : ℤ, g12 = w N0 1 * s + w N0 2 * t :=
      ⟨_, _, Int.gcd_eq_gcd_ab _ _⟩
    obtain ⟨u, v, e2⟩ : ∃ u v : ℤ, g = w N0 0 * u + g12 * v :=
      ⟨_, _, Int.gcd_eq_gcd_ab _ _⟩
    refine ⟨u, s' * v, t' * v, ?_⟩
    have e4 : g = w N0 0 * u + (w N0 1 * s' + w N0 2 * t') * v := by
      rw [← e1]; exact e2
    have e3 : g * 1 = g * (c 0 * u + c 1 * (s' * v) + c 2 * (t' * v)) := by
      rw [mul_one]
      refine e4.trans ?_
      rw [hwc 0, hwc 1, hwc 2]
      ring
    exact (mul_left_cancel₀ hgne e3).symm
  have hpar1 := inv N1 hN0N1 le_rfl
  set lam : ℤ := w N1 0 * x0 + w N1 1 * x1 + w N1 2 * x2 with hlam
  have hprop : ∀ i j, w N1 i * c j = w N1 j * c i := by
    intro i j
    have h1 := hpar1 j i
    rw [hwc j, hwc i] at h1
    have h2 : g * (w N1 i * c j) = g * (w N1 j * c i) := by linear_combination h1
    exact mul_left_cancel₀ hgne h2
  have hlamc : ∀ j, w N1 j = lam * c j := by
    intro j
    have h0 := hprop 0 j
    have h1 := hprop 1 j
    have h2 := hprop 2 j
    rw [hlam]
    linear_combination (-(w N1 j)) * hbez - x0 * h0 - x1 * h1 - x2 * h2
  have hlam0 : lam ≠ 0 := by
    intro h0
    apply wne N1 hN0N1 le_rfl
    funext j
    rw [hlamc j, h0, zero_mul]; rfl
  have hcne : ∀ i, c i ≠ 0 := by
    intro i h0
    exact hz i (by rw [hwc i, h0, mul_zero])
  -- the three powers at `N1` divide `lam * (c 0 * c 1 * c 2)`
  have hdvd : ∀ i, Q p N1 i ∣ lam * c i := by
    intro i
    rw [← hlamc i]
    exact dvd_mul_left _ _
  set Pi : ℤ := lam * (c 0 * c 1 * c 2) with hPi
  have d0 : Q p N1 0 ∣ Pi := by
    have e : Pi = (lam * c 0) * (c 1 * c 2) := by rw [hPi]; ring
    rw [e]; exact dvd_mul_of_dvd_left (hdvd 0) _
  have d1 : Q p N1 1 ∣ Pi := by
    have e : Pi = (lam * c 1) * (c 0 * c 2) := by rw [hPi]; ring
    rw [e]; exact dvd_mul_of_dvd_left (hdvd 1) _
  have d2 : Q p N1 2 ∣ Pi := by
    have e : Pi = (lam * c 2) * (c 0 * c 1) := by rw [hPi]; ring
    rw [e]; exact dvd_mul_of_dvd_left (hdvd 2) _
  have dall : Q p N1 0 * Q p N1 1 * Q p N1 2 ∣ Pi := by
    refine IsCoprime.mul_dvd ?_ ?_ d2
    · exact IsCoprime.mul_left (Q_coprime hco N1 (show (0 : Fin 3) ≠ 2 by decide))
        (Q_coprime hco N1 (show (1 : Fin 3) ≠ 2 by decide))
    · exact (Q_coprime hco N1 (show (0 : Fin 3) ≠ 1 by decide)).mul_dvd d0 d1
  have hPine : Pi ≠ 0 := mul_ne_zero hlam0 (mul_ne_zero (mul_ne_zero (hcne 0) (hcne 1)) (hcne 2))
  have hleZ : Q p N1 0 * Q p N1 1 * Q p N1 2 ≤ |Pi| :=
    Int.le_of_dvd (abs_pos.mpr hPine) ((dvd_abs _ _).mpr dall)
  -- the largest entry of `c`
  obtain ⟨k, -, hk⟩ := Finset.exists_max_image Finset.univ (fun i => |c i|) Finset.univ_nonempty
  set C : ℝ := |(c k : ℝ)| with hCdef
  have hCmax : ∀ i, |(c i : ℝ)| ≤ C := by
    intro i
    have := hk i (Finset.mem_univ i)
    rw [hCdef]; exact_mod_cast this
  have hC0 : 0 ≤ C := abs_nonneg _
  have hlamC : |(lam : ℝ)| * C ≤ a * Real.exp (A) * Real.exp (2 * A) := by
    have h1 : |(w N1 k : ℝ)| = |(lam : ℝ)| * C := by
      rw [hlamc k, Int.cast_mul, abs_mul]
    have hb := (hr N1 hN0N1 le_rfl).2.2 k
    have hQle : |(Q p N1 k : ℝ)| ≤ Real.exp (2 * A) := by
      have hQpos : (0 : ℝ) < (Q p N1 k : ℝ) := by exact_mod_cast Q_pos hp N1 k
      rw [abs_of_pos hQpos]
      have h2 : p k ^ Nat.log (p k) N1 ≤ N1 := Nat.pow_log_le_self _ (by omega)
      have h3 : (Q p N1 k : ℝ) ≤ N1 := by unfold Q; exact_mod_cast h2
      exact le_trans h3 hN1le
    have hexp : Real.exp (h N1 / 2) ≤ Real.exp A :=
      Real.exp_le_exp.mpr (by linarith [hle N1 (le_trans hN01 hN0N1) le_rfl])
    rw [← h1]
    have e : (w N1 k : ℝ) = (r N1 k : ℝ) * (Q p N1 k : ℝ) := by simp [w]
    rw [e, abs_mul]
    exact mul_le_mul (le_trans hb (mul_le_mul_of_nonneg_left hexp ha)) hQle (abs_nonneg _)
      (mul_nonneg ha (Real.exp_pos _).le)
  have hCle : C ≤ a * Real.exp (A / 2) * Real.exp A := by
    have h1 : C ≤ |(w N0 k : ℝ)| := by
      rw [hwc k, Int.cast_mul, abs_mul]
      refine le_mul_of_one_le_left hC0 ?_
      have : (1 : ℤ) ≤ g := hgpos
      have h2 : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast this
      exact le_trans h2 (le_abs_self _)
    have hb := (hr N0 le_rfl hN0N1).2.2 k
    rw [hgt0] at hb
    have hQle : |(Q p N0 k : ℝ)| ≤ Real.exp A := by
      have hQpos : (0 : ℝ) < (Q p N0 k : ℝ) := by exact_mod_cast Q_pos hp N0 k
      rw [abs_of_pos hQpos]
      have h2 : p k ^ Nat.log (p k) N0 ≤ N0 := Nat.pow_log_le_self _ (by omega)
      have h3 : (Q p N0 k : ℝ) ≤ N0 := by unfold Q; exact_mod_cast h2
      exact le_trans h3 hN0le
    have e : (w N0 k : ℝ) = (r N0 k : ℝ) * (Q p N0 k : ℝ) := by simp [w]
    rw [e, abs_mul] at h1
    exact le_trans h1 (mul_le_mul hb hQle (abs_nonneg _) (mul_nonneg ha (Real.exp_pos _).le))
  have hupper : (Q p N1 0 : ℝ) * (Q p N1 1 : ℝ) * (Q p N1 2 : ℝ)
      ≤ a ^ 3 * Real.exp (6 * A) := by
    have h1 : (Q p N1 0 : ℝ) * (Q p N1 1 : ℝ) * (Q p N1 2 : ℝ) ≤ |(Pi : ℝ)| := by
      exact_mod_cast hleZ
    have h2 : |(Pi : ℝ)| = |(lam : ℝ)| * (|(c 0 : ℝ)| * |(c 1 : ℝ)| * |(c 2 : ℝ)|) := by
      rw [hPi]; push_cast; rw [abs_mul, abs_mul, abs_mul]
    have h3 : |(c 0 : ℝ)| * |(c 1 : ℝ)| * |(c 2 : ℝ)| ≤ C * C * C :=
      mul_le_mul (mul_le_mul (hCmax 0) (hCmax 1) (abs_nonneg _) hC0) (hCmax 2) (abs_nonneg _)
        (mul_nonneg hC0 hC0)
    have h4 : |(lam : ℝ)| * (C * C * C) = (|(lam : ℝ)| * C) * (C * C) := by ring
    have h5 : (|(lam : ℝ)| * C) * (C * C)
        ≤ (a * Real.exp A * Real.exp (2 * A))
          * ((a * Real.exp (A / 2) * Real.exp A) * (a * Real.exp (A / 2) * Real.exp A)) := by
      have hX : 0 ≤ a * Real.exp (A / 2) * Real.exp A :=
        mul_nonneg (mul_nonneg ha (Real.exp_pos _).le) (Real.exp_pos _).le
      exact mul_le_mul hlamC (mul_le_mul hCle hCle hC0 hX) (mul_nonneg hC0 hC0)
        (mul_nonneg (mul_nonneg ha (Real.exp_pos _).le) (Real.exp_pos _).le)
    have h6 : (a * Real.exp A * Real.exp (2 * A))
          * ((a * Real.exp (A / 2) * Real.exp A) * (a * Real.exp (A / 2) * Real.exp A))
        = a ^ 3 * Real.exp (6 * A) := by
      have e : Real.exp (6 * A) = Real.exp A * Real.exp (2 * A)
          * (Real.exp (A / 2) * Real.exp A) * (Real.exp (A / 2) * Real.exp A) := by
        simp only [← Real.exp_add]
        congr 1; ring
      rw [e]; ring
    have h7 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (lam : ℝ))
    rw [h2] at h1
    linarith
  have hlow : ∀ i, Real.exp (2 * A) < (Q p N1 i : ℝ) * Pm := by
    intro i
    have h1 : Real.exp (2 * A) < (N1 : ℝ) + 1 := by rw [hN1def]; exact Nat.lt_floor_add_one _
    have h2 : (N1 : ℤ) + 1 ≤ Q p N1 i * Pm := by
      have := N_lt_Q hp hP N1 i
      omega
    have h3 : (N1 : ℝ) + 1 ≤ (Q p N1 i : ℝ) * Pm := by exact_mod_cast h2
    linarith
  have hprodlow : Real.exp (6 * A)
      < ((Q p N1 0 : ℝ) * Pm) * ((Q p N1 1 : ℝ) * Pm) * ((Q p N1 2 : ℝ) * Pm) := by
    have e : Real.exp (6 * A) = Real.exp (2 * A) * Real.exp (2 * A) * Real.exp (2 * A) := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [e]
    have h01 := mul_lt_mul'' (hlow 0) (hlow 1) (Real.exp_pos _).le (Real.exp_pos _).le
    exact mul_lt_mul'' h01 (hlow 2) (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      (Real.exp_pos _).le
  have haP : a * Pm < 1 := by
    have h1 : (a * Pm) ^ 2 < 1 := by
      have e : 2 * (a * (Pm : ℝ)) ^ 2 = 2 * (Pm : ℝ) ^ 2 * a ^ 2 := by ring
      nlinarith [sq_nonneg (a * (Pm : ℝ))]
    nlinarith
  have haP0 : 0 ≤ a * (Pm : ℝ) := mul_nonneg ha (by positivity)
  have haP3 : (a * (Pm : ℝ)) ^ 3 ≤ 1 := pow_le_one₀ haP0 haP.le
  have hPm0 : (0 : ℝ) ≤ (Pm : ℝ) ^ 3 := by positivity
  have h8 := mul_le_mul_of_nonneg_right hupper hPm0
  have h9 : ((Q p N1 0 : ℝ) * Pm) * ((Q p N1 1 : ℝ) * Pm) * ((Q p N1 2 : ℝ) * Pm)
      = ((Q p N1 0 : ℝ) * (Q p N1 1 : ℝ) * (Q p N1 2 : ℝ)) * (Pm : ℝ) ^ 3 := by ring
  have h10 : a ^ 3 * Real.exp (6 * A) * (Pm : ℝ) ^ 3 = (a * (Pm : ℝ)) ^ 3 * Real.exp (6 * A) := by
    ring
  have h11 := mul_le_mul_of_nonneg_right haP3 (Real.exp_pos (6 * A)).le
  rw [one_mul] at h11
  linarith

end TwoPrimesGaps
