import Mathlib

/-!
# TwoPrimes: three bases, heights without a short relation keep occurring

Let `p 0`, `p 1`, `p 2` be pairwise coprime bases, each at least `2` and at most `Pm`, and put
`P_i(Y) = p_i ^ ⌊Y / log p_i⌋`.  If `0 ≤ a` and `2 * Pm ^ 2 * a ^ 2 < 1` (that is `a < 1 / (√2 * Pm)`),
then there are arbitrarily large `Y` at which every integer relation `r ≠ 0` with
`r 0 * P_0(Y) + r 1 * P_1(Y) + r 2 * P_2(Y) = 0` has an entry of modulus larger than `a * exp (Y / 2)`.

This is the proposition of TwoPrimesIV which says `limsup H(Y) e^(-Y/2) ≥ 1 / (√2 P)`.
-/

namespace TwoPrimesInfOften

/-- The largest power of `p i` which is at most `N`, as an integer. -/
def Q (p : Fin 3 → ℕ) (N : ℕ) (i : Fin 3) : ℤ := (p i : ℤ) ^ Nat.log (p i) N

/-- `u` and `v` are proportional. -/
def Par (u v : Fin 3 → ℤ) : Prop := ∀ i j, u i * v j = u j * v i

variable {p : Fin 3 → ℕ} {Pm : ℕ}

lemma Q_pos (hp : ∀ i, 2 ≤ p i) (N : ℕ) (i : Fin 3) : 0 < Q p N i := by
  have h : (0 : ℤ) < p i := by exact_mod_cast (show 0 < p i by have := hp i; omega)
  exact pow_pos h _

lemma Q_coprime (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (N : ℕ) {i j : Fin 3} (h : i ≠ j) :
    IsCoprime (Q p N i) (Q p N j) :=
  (Nat.isCoprime_iff_coprime.mpr (hco i j h)).pow

lemma N_lt_Q (hp : ∀ i, 2 ≤ p i) (hP : ∀ i, p i ≤ Pm) (N : ℕ) (i : Fin 3) :
    (N : ℤ) < Q p N i * Pm := by
  have h1 : N < p i ^ (Nat.log (p i) N + 1) :=
    Nat.lt_pow_succ_log_self (by have := hp i; omega) N
  have h2 : p i ^ (Nat.log (p i) N + 1) ≤ p i ^ Nat.log (p i) N * Pm := by
    rw [pow_succ]; exact Nat.mul_le_mul_left _ (hP i)
  unfold Q
  exact_mod_cast lt_of_lt_of_le h1 h2

lemma Par.trans {u v t : Fin 3 → ℤ} (h1 : Par u v) (h2 : Par v t) (hv : v ≠ 0) : Par u t := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hv
  intro i j
  have h : v k * (u i * t j - u j * t i) = 0 := by
    linear_combination u i * h2 k j - u j * h2 k i + t k * h1 i j
  rcases mul_eq_zero.mp h with h | h
  · exact absurd h hk
  · linarith

/-- Two relations whose bounds have a small product are proportional. -/
lemma par_of_small (hp : ∀ i, 2 ≤ p i) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) {N : ℕ}
    {r s : Fin 3 → ℤ} (hr : r 0 * Q p N 0 + r 1 * Q p N 1 + r 2 * Q p N 2 = 0)
    (hs : s 0 * Q p N 0 + s 1 * Q p N 1 + s 2 * Q p N 2 = 0) {A B : ℝ}
    (hA : ∀ i, |(r i : ℝ)| ≤ A) (hB : ∀ i, |(s i : ℝ)| ≤ B) (h : 2 * A * B < (Q p N 0 : ℝ)) :
    Par r s := by
  have e1 : (r 1 * s 2 - r 2 * s 1) * Q p N 1 = (r 2 * s 0 - r 0 * s 2) * Q p N 0 := by
    linear_combination s 2 * hr - r 2 * hs
  have e2 : (r 1 * s 2 - r 2 * s 1) * Q p N 2 = (r 0 * s 1 - r 1 * s 0) * Q p N 0 := by
    linear_combination r 1 * hs - s 1 * hr
  have hdvd : Q p N 0 ∣ r 1 * s 2 - r 2 * s 1 := by
    have h1 : Q p N 0 ∣ (r 1 * s 2 - r 2 * s 1) * Q p N 1 := by
      rw [e1]; exact dvd_mul_left _ _
    exact (Q_coprime hco N (show (0 : Fin 3) ≠ 1 by decide)).dvd_of_dvd_mul_right h1
  have hA0 : 0 ≤ A := le_trans (abs_nonneg _) (hA 0)
  have c0 : r 1 * s 2 - r 2 * s 1 = 0 := by
    by_contra hne
    have hle : Q p N 0 ≤ |r 1 * s 2 - r 2 * s 1| :=
      Int.le_of_dvd (abs_pos.mpr hne) ((dvd_abs _ _).mpr hdvd)
    have hleR : (Q p N 0 : ℝ) ≤ |(r 1 : ℝ) * s 2 - r 2 * s 1| := by exact_mod_cast hle
    have h12 : |(r 1 : ℝ) * s 2| ≤ A * B := by
      rw [abs_mul]; exact mul_le_mul (hA 1) (hB 2) (abs_nonneg _) hA0
    have h21 : |(r 2 : ℝ) * s 1| ≤ A * B := by
      rw [abs_mul]; exact mul_le_mul (hA 2) (hB 1) (abs_nonneg _) hA0
    have := abs_sub ((r 1 : ℝ) * s 2) (r 2 * s 1)
    linarith
  have hQ0 : Q p N 0 ≠ 0 := (Q_pos hp N 0).ne'
  have c1 : r 2 * s 0 - r 0 * s 2 = 0 := by
    rw [c0, zero_mul] at e1
    exact (mul_eq_zero.mp e1.symm).resolve_right hQ0
  have c2 : r 0 * s 1 - r 1 * s 0 = 0 := by
    rw [c0, zero_mul] at e2
    exact (mul_eq_zero.mp e2.symm).resolve_right hQ0
  intro i j
  fin_cases i <;> fin_cases j <;> simp <;> linarith

/-- From `N` to `N + 1` an exponent is unchanged, or `N + 1` is the next power. -/
lemma log_step {b N : ℕ} (hb : 2 ≤ b) (hN : N ≠ 0) :
    Nat.log b (N + 1) = Nat.log b N ∨
      (N + 1 = b ^ (Nat.log b N + 1) ∧ Nat.log b (N + 1) = Nat.log b N + 1) := by
  have h1 : b ^ Nat.log b N ≤ N := Nat.pow_log_le_self b hN
  have h2 : N < b ^ (Nat.log b N + 1) := Nat.lt_pow_succ_log_self (by omega) N
  rcases Nat.lt_or_ge (N + 1) (b ^ (Nat.log b N + 1)) with h | h
  · left
    exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) h
  · right
    have e : N + 1 = b ^ (Nat.log b N + 1) := by omega
    refine ⟨e, ?_⟩
    conv_lhs => rw [e]
    exact Nat.log_pow (by omega) _

/-- A short relation cannot use only two of the three numbers. -/
lemma two_term (hp : ∀ i, 2 ≤ p i) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (hP : ∀ i, p i ≤ Pm) {a B : ℝ} (hsmall : 2 * (Pm : ℝ) ^ 2 * a ^ 2 < 1) {N : ℕ} (hN : 1 ≤ N)
    {j k : Fin 3} (hjk : j ≠ k) {x y : ℤ} (h : x * Q p N j + y * Q p N k = 0)
    (hne : x ≠ 0 ∨ y ≠ 0) (hx : |(x : ℝ)| ≤ B) (hB2 : B ^ 2 = a ^ 2 * N) : False := by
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
  have hNQ : (N : ℝ) < (Q p N k : ℝ) * Pm := by exact_mod_cast N_lt_Q hp hP N k
  have hPm : (0 : ℝ) ≤ Pm := by positivity
  have hlt : (N : ℝ) < B * Pm := lt_of_lt_of_le hNQ (mul_le_mul_of_nonneg_right hleR hPm)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hsq : (N : ℝ) ^ 2 < (B * Pm) ^ 2 := pow_lt_pow_left₀ hlt (by positivity) two_ne_zero
  rw [mul_pow, hB2] at hsq
  nlinarith [mul_lt_mul_of_pos_right hsmall (show (0 : ℝ) < N by linarith)]

/-- There are arbitrarily large heights without a relation below `a * exp (Y / 2)`. -/
theorem frequently_no_short_relation (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hP : ∀ i, p i ≤ Pm) (a : ℝ) (ha : 0 ≤ a)
    (hsmall : 2 * (Pm : ℝ) ^ 2 * a ^ 2 < 1) (Y0 : ℝ) :
    ∃ Y, Y0 ≤ Y ∧ ∀ r : Fin 3 → ℤ, r ≠ 0 →
      (∑ i, r i * (p i : ℤ) ^ ⌊Y / Real.log (p i)⌋₊) = 0 →
      ∃ i, a * Real.exp (Y / 2) < |(r i : ℝ)| := by
  by_contra hcon
  push Not at hcon
  obtain ⟨N0, hN0e, hN01⟩ : ∃ N0 : ℕ, Real.exp Y0 ≤ N0 ∧ 1 ≤ N0 := by
    refine ⟨⌈Real.exp Y0⌉₊ + 1, ?_, by omega⟩
    push_cast
    linarith [Nat.le_ceil (Real.exp Y0)]
  have key : ∀ N, N0 ≤ N → ∃ r : Fin 3 → ℤ, ∃ B : ℝ, r ≠ 0 ∧
      r 0 * Q p N 0 + r 1 * Q p N 1 + r 2 * Q p N 2 = 0 ∧ 0 ≤ B ∧ B ^ 2 = a ^ 2 * N ∧
      ∀ i, |(r i : ℝ)| ≤ B := by
    intro N hN
    have hN1 : 1 ≤ N := le_trans hN01 hN
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hY : Y0 ≤ Real.log N := by
      rw [Real.le_log_iff_exp_le hNpos]
      exact le_trans hN0e (by exact_mod_cast hN)
    obtain ⟨r, hr0, hrs, hrb⟩ := hcon _ hY
    have hfl : ∀ i, ⌊Real.log N / Real.log (p i)⌋₊ = Nat.log (p i) N := fun i =>
      Real.natFloor_logb_natCast (p i) N
    refine ⟨r, a * Real.exp (Real.log N / 2), hr0, ?_, by positivity, ?_, hrb⟩
    · simpa [Fin.sum_univ_three, hfl, Q] using hrs
    · have e : Real.exp (Real.log N / 2) ^ 2 = N := by
        rw [sq, ← Real.exp_add, add_halves, Real.exp_log hNpos]
      rw [mul_pow, e]
  choose! r B hr0 hrel hB0 hB2 hrb using key
  have Bmono : ∀ N, N0 ≤ N → B N ≤ B (N + 1) := by
    intro N hN
    have h1 := hB2 N hN
    have h2 := hB2 (N + 1) (by omega)
    have hle : B N ^ 2 ≤ B (N + 1) ^ 2 := by
      rw [h1, h2]; push_cast; nlinarith [sq_nonneg a]
    exact (pow_le_pow_iff_left₀ (hB0 N hN) (hB0 (N + 1) (by omega)) two_ne_zero).mp hle
  let w : ℕ → Fin 3 → ℤ := fun N i => r N i * Q p N i
  have wne : ∀ N, N0 ≤ N → w N ≠ 0 := by
    intro N hN
    obtain ⟨k, hk⟩ := Function.ne_iff.mp (hr0 N hN)
    exact Function.ne_iff.mpr ⟨k, mul_ne_zero hk (Q_pos hp N k).ne'⟩
  have step : ∀ N, N0 ≤ N → Par (w N) (w (N + 1)) := by
    intro N hN
    have hN' : N0 ≤ N + 1 := by omega
    have hNne : N ≠ 0 := by omega
    have hlog := fun i => log_step (hp i) hNne
    obtain ⟨μ, r', hμ1, hμP, hrel', hw', hb'⟩ : ∃ μ : ℕ, ∃ r' : Fin 3 → ℤ, 1 ≤ μ ∧ μ ≤ Pm ∧
        r' 0 * Q p (N + 1) 0 + r' 1 * Q p (N + 1) 1 + r' 2 * Q p (N + 1) 2 = 0 ∧
        (∀ i, r' i * Q p (N + 1) i = μ * w N i) ∧ ∀ i, |(r' i : ℝ)| ≤ μ * B N := by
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
        have hw : ∀ i, (if i = k then r N i else (p k : ℤ) * r N i) * Q p (N + 1) i
            = (p k : ℤ) * w N i := by
          intro i
          rw [hQ i]
          show _ = (p k : ℤ) * (r N i * Q p N i)
          split_ifs <;> ring
        refine ⟨p k, fun i => if i = k then r N i else (p k : ℤ) * r N i,
          by have := hp k; omega, hP k, ?_, hw, ?_⟩
        · show (if (0 : Fin 3) = k then r N 0 else (p k : ℤ) * r N 0) * Q p (N + 1) 0
              + (if (1 : Fin 3) = k then r N 1 else (p k : ℤ) * r N 1) * Q p (N + 1) 1
              + (if (2 : Fin 3) = k then r N 2 else (p k : ℤ) * r N 2) * Q p (N + 1) 2 = 0
          rw [hw 0, hw 1, hw 2]
          show (p k : ℤ) * (r N 0 * Q p N 0) + (p k : ℤ) * (r N 1 * Q p N 1)
              + (p k : ℤ) * (r N 2 * Q p N 2) = 0
          linear_combination (p k : ℤ) * hrel N hN
        · intro i
          have hpk : (1 : ℝ) ≤ (p k : ℝ) := by
            exact_mod_cast (show 1 ≤ p k by have := hp k; omega)
          show |(((if i = k then r N i else (p k : ℤ) * r N i) : ℤ) : ℝ)| ≤ (p k : ℝ) * B N
          split_ifs
          · exact le_trans (hrb N hN i) (le_mul_of_one_le_left (hB0 N hN) hpk)
          · push_cast
            rw [abs_mul, Nat.abs_cast]
            exact mul_le_mul_of_nonneg_left (hrb N hN i) (by positivity)
      · push Not at h
        have hQ : ∀ i, Q p (N + 1) i = Q p N i := fun i => by unfold Q; rw [h i]
        refine ⟨1, r N, le_rfl, by have := hP 0; have := hp 0; omega, ?_, ?_, ?_⟩
        · rw [hQ 0, hQ 1, hQ 2]; exact hrel N hN
        · intro i
          rw [hQ i, Nat.cast_one, one_mul]
        · intro i
          rw [Nat.cast_one, one_mul]; exact hrb N hN i
    have hpar : Par r' (r (N + 1)) := by
      refine par_of_small hp hco hrel' (hrel (N + 1) hN') hb' (hrb (N + 1) hN') ?_
      have hBn := hB0 N hN
      have hBs := hB0 (N + 1) hN'
      have hPmpos : (0 : ℝ) < Pm := by
        exact_mod_cast (show 0 < Pm by have := hP 0; have := hp 0; omega)
      have hμR : (μ : ℝ) ≤ Pm := by exact_mod_cast hμP
      have h1 : 2 * ((μ : ℝ) * B N) * B (N + 1) ≤ 2 * Pm * B (N + 1) ^ 2 := by
        have h2 : (μ : ℝ) * B N ≤ Pm * B (N + 1) :=
          mul_le_mul hμR (Bmono N hN) hBn hPmpos.le
        nlinarith [mul_le_mul_of_nonneg_right h2 hBs]
      have hNQ : ((N + 1 : ℕ) : ℝ) < (Q p (N + 1) 0 : ℝ) * Pm := by
        exact_mod_cast N_lt_Q hp hP (N + 1) 0
      have h3 : 2 * Pm * B (N + 1) ^ 2 * Pm < (Q p (N + 1) 0 : ℝ) * Pm := by
        rw [hB2 (N + 1) hN']
        have hpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
        nlinarith [mul_lt_mul_of_pos_right hsmall hpos]
      exact lt_of_le_of_lt h1 (lt_of_mul_lt_mul_right h3 hPmpos.le)
    intro i j
    have hμ0 : (μ : ℤ) ≠ 0 := by exact_mod_cast (show μ ≠ 0 by omega)
    have h : (μ : ℤ) * (w N i * w (N + 1) j - w N j * w (N + 1) i) = 0 := by
      have e := hpar i j
      have hi := hw' i
      have hj := hw' j
      show (μ : ℤ) * (w N i * (r (N + 1) j * Q p (N + 1) j)
          - w N j * (r (N + 1) i * Q p (N + 1) i)) = 0
      linear_combination Q p (N + 1) i * Q p (N + 1) j * e
        - (r (N + 1) j * Q p (N + 1) j) * hi + (r (N + 1) i * Q p (N + 1) i) * hj
    rcases mul_eq_zero.mp h with h | h
    · exact absurd h hμ0
    · linarith
  have inv : ∀ N, N0 ≤ N → Par (w N0) (w N) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => intro i j; ring
    | succ N hN ih => exact ih.trans (step N hN) (wne N hN)
  by_cases hz : ∃ l, w N0 l = 0
  · obtain ⟨l, hl⟩ := hz
    have hrl : r N0 l = 0 := (mul_eq_zero.mp hl).resolve_right (Q_pos hp N0 l).ne'
    have h := hrel N0 le_rfl
    have hne := hr0 N0 le_rfl
    have hb := hrb N0 le_rfl
    have hB := hB2 N0 le_rfl
    have two : ∀ j k : Fin 3, j ≠ k → r N0 j * Q p N0 j + r N0 k * Q p N0 k = 0 →
        (∀ i, i ≠ j → i ≠ k → r N0 i = 0) → False := by
      intro j k hjk hsum hrest
      refine two_term hp hco hP hsmall hN01 hjk hsum ?_ (hb j) hB
      by_contra hc
      push Not at hc
      apply hne
      funext i
      by_cases hij : i = j
      · rw [hij]; exact hc.1
      by_cases hik : i = k
      · rw [hik]; exact hc.2
      exact hrest i hij hik
    fin_cases l
    · simp at hrl
      refine two 1 2 (by decide) (by simpa [hrl] using h) ?_
      intro i h1 h2
      fin_cases i <;> simp_all
    · simp at hrl
      refine two 0 2 (by decide) (by simpa [hrl] using h) ?_
      intro i h1 h2
      fin_cases i <;> simp_all
    · simp at hrl
      refine two 0 1 (by decide) (by simpa [hrl] using h) ?_
      intro i h1 h2
      fin_cases i <;> simp_all
  · push Not at hz
    set C : ℤ := w N0 1 * w N0 2 with hC
    obtain ⟨M, hM⟩ := exists_nat_gt (a ^ 2 * (Pm : ℝ) ^ 4 * (C : ℝ) ^ 2 + 1)
    set N := max N0 M with hNdef
    have hN : N0 ≤ N := le_max_left _ _
    have hN1 : 1 ≤ N := le_trans hN01 hN
    have hbig : a ^ 2 * (Pm : ℝ) ^ 4 * (C : ℝ) ^ 2 < N := by
      have : (M : ℝ) ≤ N := by exact_mod_cast le_max_right N0 M
      linarith
    have h01 := inv N hN 0 1
    have h02 := inv N hN 0 2
    have hr00 : r N 0 ≠ 0 := by
      intro h0
      have w0 : w N 0 = 0 := by show r N 0 * Q p N 0 = 0; rw [h0, zero_mul]
      rw [w0, mul_zero] at h01 h02
      have w1 : w N 1 = 0 := (mul_eq_zero.mp h01).resolve_left (hz 0)
      have w2 : w N 2 = 0 := (mul_eq_zero.mp h02).resolve_left (hz 0)
      apply wne N hN
      funext i
      fin_cases i <;> assumption
    have d1 : Q p N 1 ∣ r N 0 * w N0 1 := by
      have h1 : Q p N 1 ∣ (r N 0 * w N0 1) * Q p N 0 := by
        have e : (r N 0 * w N0 1) * Q p N 0 = (w N0 0 * r N 1) * Q p N 1 := by
          have h' : w N0 0 * (r N 1 * Q p N 1) = w N0 1 * (r N 0 * Q p N 0) := h01
          linear_combination -h'
        rw [e]; exact dvd_mul_left _ _
      exact (Q_coprime hco N (show (1 : Fin 3) ≠ 0 by decide)).dvd_of_dvd_mul_right h1
    have d2 : Q p N 2 ∣ r N 0 * w N0 2 := by
      have h1 : Q p N 2 ∣ (r N 0 * w N0 2) * Q p N 0 := by
        have e : (r N 0 * w N0 2) * Q p N 0 = (w N0 0 * r N 2) * Q p N 2 := by
          have h' : w N0 0 * (r N 2 * Q p N 2) = w N0 2 * (r N 0 * Q p N 0) := h02
          linear_combination -h'
        rw [e]; exact dvd_mul_left _ _
      exact (Q_coprime hco N (show (2 : Fin 3) ≠ 0 by decide)).dvd_of_dvd_mul_right h1
    have d12 : Q p N 1 * Q p N 2 ∣ r N 0 * C := by
      refine (Q_coprime hco N (show (1 : Fin 3) ≠ 2 by decide)).mul_dvd ?_ ?_
      · have e : r N 0 * C = (r N 0 * w N0 1) * w N0 2 := by rw [hC]; ring
        rw [e]; exact dvd_mul_of_dvd_left d1 _
      · have e : r N 0 * C = (r N 0 * w N0 2) * w N0 1 := by rw [hC]; ring
        rw [e]; exact dvd_mul_of_dvd_left d2 _
    have hCne : C ≠ 0 := mul_ne_zero (hz 1) (hz 2)
    have hle : Q p N 1 * Q p N 2 ≤ |r N 0 * C| :=
      Int.le_of_dvd (abs_pos.mpr (mul_ne_zero hr00 hCne)) ((dvd_abs _ _).mpr d12)
    have hleR : (Q p N 1 : ℝ) * (Q p N 2 : ℝ) ≤ B N * |(C : ℝ)| := by
      have h1 : (Q p N 1 : ℝ) * (Q p N 2 : ℝ) ≤ |(r N 0 : ℝ) * (C : ℝ)| := by exact_mod_cast hle
      rw [abs_mul] at h1
      exact le_trans h1 (mul_le_mul_of_nonneg_right (hrb N hN 0) (abs_nonneg _))
    have n1 : (N : ℝ) < (Q p N 1 : ℝ) * Pm := by exact_mod_cast N_lt_Q hp hP N 1
    have n2 : (N : ℝ) < (Q p N 2 : ℝ) * Pm := by exact_mod_cast N_lt_Q hp hP N 2
    have hNR : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hPm : (0 : ℝ) ≤ Pm := by positivity
    have hsq : (N : ℝ) ^ 2 < B N * |(C : ℝ)| * (Pm : ℝ) ^ 2 := by
      have h1 : (N : ℝ) * N < ((Q p N 1 : ℝ) * Pm) * ((Q p N 2 : ℝ) * Pm) :=
        mul_lt_mul'' n1 n2 (by positivity) (by positivity)
      have h2 : ((Q p N 1 : ℝ) * Pm) * ((Q p N 2 : ℝ) * Pm)
          = ((Q p N 1 : ℝ) * (Q p N 2 : ℝ)) * (Pm : ℝ) ^ 2 := by ring
      have h3 := mul_le_mul_of_nonneg_right hleR (sq_nonneg (Pm : ℝ))
      rw [sq]
      linarith
    have h4 : ((N : ℝ) ^ 2) ^ 2 < (B N * |(C : ℝ)| * (Pm : ℝ) ^ 2) ^ 2 :=
      pow_lt_pow_left₀ hsq (by positivity) two_ne_zero
    have h5 : (B N * |(C : ℝ)| * (Pm : ℝ) ^ 2) ^ 2
        = (a ^ 2 * (Pm : ℝ) ^ 4 * (C : ℝ) ^ 2) * N := by
      rw [mul_pow, mul_pow, hB2 N hN, sq_abs]; ring
    have h6 : ((N : ℝ) ^ 2) ^ 2 < N * N := by
      rw [h5] at h4
      exact lt_trans h4 (mul_lt_mul_of_pos_right hbig (by linarith))
    have h7 : (N : ℝ) * N ≤ ((N : ℝ) ^ 2) ^ 2 := by
      have h8 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hNR
      calc (N : ℝ) * N = (N : ℝ) ^ 2 * 1 := by ring
        _ ≤ (N : ℝ) ^ 2 * (N : ℝ) ^ 2 := mul_le_mul_of_nonneg_left h8 (sq_nonneg _)
        _ = ((N : ℝ) ^ 2) ^ 2 := by ring
    linarith

end TwoPrimesInfOften
