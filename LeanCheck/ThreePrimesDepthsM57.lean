import LeanCheck.ThreePrimesSegmentsM56

/-!
# ThreePrimesDepthsM57: deeper filters

* `density_lower`: for `b ≥ 2` and `0 < r < 1/2` there is `κ > 0` with
  `|ball_b J| ≥ κ r^J b^(J^2)` for all `J`.
* `filters_depths`: let `b`, `c` be coprime to each other and to `p`.  There is `ε > 0` such that,
  if the depths `J N`, `H N` of the two further tests are at most `ε N^(2/3)`, the number of
  `t` in a whole period which pass all three tests, divided by the expected main term, tends
  to `1`.  The targets of the ball to the base `p` are arbitrary.
* `filters_little_o`: the same for `J N`, `H N` of order `o(N^(2/3))`.
No `sorry`, no new axiom.
-/

namespace ThreePrimesDepthsM57

open Finset Real Filter ThreePrimesAllBlocksM54 ThreePrimesAllModuliM55 ThreePrimesSegmentsM56
open scoped Classical Topology

lemma density_lower (r : ℝ) (b : ℕ) (hb : 2 ≤ b) (hr0 : 0 < r) (hr : r < 1 / 2) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ J : ℕ,
      κ * r ^ J * (b : ℝ) ^ (J ^ 2) ≤ (ball (fun _ => 0) r b J).card := by
  have hb0 : 0 < b := lt_of_lt_of_le two_pos hb
  have hbr : (0 : ℝ) < b := by exact_mod_cast hb0
  have hbr1 : (1 : ℝ) < b := by
    have : 1 < b := lt_of_lt_of_le one_lt_two hb
    exact_mod_cast this
  have P : Params r b (1 / 2) := ⟨hb, hr0, hr, by norm_num, by norm_num⟩
  have h1 : Tendsto (fun N : ℕ => (b : ℝ) ^ N) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt hbr1
  obtain ⟨j0, hj0⟩ := eventually_atTop.mp (h1.eventually_ge_atTop (2 / r))
  have hlong : ∀ j, j0 < j → 2 ≤ r * (T b j : ℝ) := by
    intro j hj
    have h2 := hj0 j hj.le
    have h3 : (b : ℝ) ^ j ≤ (T b j : ℝ) := by
      have : b ^ j ≤ T b j := Nat.pow_le_pow_right hb0 (by omega)
      exact_mod_cast this
    have h4 := le_trans h2 h3
    rw [div_le_iff₀ hr0] at h4
    linarith
  have hne : ∀ n, (ball (fun _ => 0) r b n).Nonempty := fun n => ⟨0, zero_mem_ball r b hb0 hr0 n⟩
  have hone : ∀ n, (1 : ℝ) ≤ (ball (fun _ => 0) r b n).card := fun n => by
    exact_mod_cast (hne n).card_pos
  have hr1 : r ≤ 1 := le_trans hr.le (by norm_num)
  have hκ : (0 : ℝ) < ((b : ℝ) ^ (j0 ^ 2))⁻¹ := inv_pos.mpr (pow_pos hbr _)
  refine ⟨_, hκ, fun J => ?_⟩
  have hsmall : ∀ J, J ≤ j0 →
      ((b : ℝ) ^ (j0 ^ 2))⁻¹ * r ^ J * (b : ℝ) ^ (J ^ 2) ≤ (ball (fun _ => 0) r b J).card := by
    intro J hJ
    refine le_trans ?_ (hone J)
    have h2 : (b : ℝ) ^ (J ^ 2) ≤ (b : ℝ) ^ (j0 ^ 2) :=
      pow_le_pow_right₀ hbr1.le (Nat.pow_le_pow_left hJ 2)
    have h3 : r ^ J ≤ 1 := pow_le_one₀ hr0.le hr1
    rw [mul_assoc, inv_mul_le_iff₀ (pow_pos hbr _), mul_one]
    calc r ^ J * (b : ℝ) ^ (J ^ 2) ≤ 1 * (b : ℝ) ^ (j0 ^ 2) :=
          mul_le_mul h3 h2 (pow_nonneg hbr.le _) zero_le_one
      _ = _ := one_mul _
  rcases le_or_gt J j0 with h | h
  · exact hsmall J h
  induction J, h.le using Nat.le_induction with
  | base => exact hsmall j0 le_rfl
  | succ n hn ih =>
    have hih : ((b : ℝ) ^ (j0 ^ 2))⁻¹ * r ^ n * (b : ℝ) ^ (n ^ 2)
        ≤ (ball (fun _ => 0) r b n).card := by
      rcases eq_or_lt_of_le hn with h2 | h2
      · exact h2 ▸ hsmall j0 le_rfl
      · exact ih h2
    have hT := hlong (n + 1) (by omega)
    have hstep := card_ball_succ_ge (fun _ => 0) r b n hb0 hr (by linarith)
    have hTr : (T b (n + 1) : ℝ) = (b : ℝ) ^ (2 * n + 1) := by
      rw [T]
      push_cast
      congr 1
    have h2 : ((ball (fun _ => 0) r b n).card : ℝ) * (r * (T b (n + 1) : ℝ))
        ≤ (ball (fun _ => 0) r b (n + 1)).card :=
      le_trans (mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)) hstep
    refine le_trans (le_of_eq ?_) (le_trans (mul_le_mul_of_nonneg_right hih
      (mul_nonneg hr0.le (Nat.cast_nonneg _))) h2)
    rw [hTr, show (n + 1) ^ 2 = n ^ 2 + (2 * n + 1) by ring, pow_add, pow_succ]
    ring

/-- the exponent which has to be beaten, with `x = N`, `t = N^(1/3)` and `M = log_p d` -/
lemma depths_exponent {a Λ B ε x M t : ℝ} (hB : 0 < B) (hε : 0 < ε)
    (hsmall : 20 * Λ * B * ε ^ 3 ≤ a) (_ha : 0 < a) (ht0 : 0 < t) (hM : 0 < M)
    (hMle : M ≤ Λ * ε ^ 2 * (x * t)) (htx : t ^ 3 = x) :
    -(a * (x ^ 2 / (5 * M))) + B * (M / x) / 2 + 2 * ε * B * t ^ 2
      ≤ -(2 * ε * B * t ^ 2) + B * Λ * ε ^ 2 / 2 * t := by
  have hx : 0 < x := htx ▸ pow_pos ht0 3
  have h1 : 4 * ε * B * t ^ 2 ≤ a * (x ^ 2 / (5 * M)) := by
    rw [mul_div_assoc', le_div_iff₀ (by positivity)]
    have h2 : 4 * ε * B * t ^ 2 * (5 * M) ≤ 4 * ε * B * t ^ 2 * (5 * (Λ * ε ^ 2 * (x * t))) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    have e1 : 4 * ε * B * t ^ 2 * (5 * (Λ * ε ^ 2 * (x * t)))
        = (20 * Λ * B * ε ^ 3) * (x * t ^ 3) := by ring
    have h3 : (20 * Λ * B * ε ^ 3) * (x * t ^ 3) ≤ a * (x * t ^ 3) :=
      mul_le_mul_of_nonneg_right hsmall (mul_nonneg hx.le (pow_nonneg ht0.le _))
    have e2 : a * (x * t ^ 3) = a * x ^ 2 := by
      rw [htx]
      ring
    linarith
  have h2 : B * (M / x) / 2 ≤ B * Λ * ε ^ 2 / 2 * t := by
    have h3 : M / x ≤ Λ * ε ^ 2 * t := by
      rw [div_le_iff₀ hx]
      exact le_trans hMle (le_of_eq (by ring))
    have := mul_le_mul_of_nonneg_left h3 hB.le
    have e : B * (Λ * ε ^ 2 * t) = 2 * (B * Λ * ε ^ 2 / 2 * t) := by ring
    linarith
  have e : 4 * ε * B * t ^ 2 = 2 * (2 * ε * B * t ^ 2) := by ring
  linarith

lemma tendsto_exp_of_le_neg {g : ℕ → ℝ} {t : ℕ → ℝ} (ht : Tendsto t atTop atTop)
    (h : ∀ᶠ N in atTop, g N ≤ -t N) : Tendsto (fun N => exp (g N)) atTop (𝓝 0) := by
  have h1 : Tendsto (fun N => exp (-t N)) atTop (𝓝 0) :=
    tendsto_exp_neg_atTop_nhds_zero.comp ht
  exact squeeze_zero' (Eventually.of_forall (fun N => (exp_pos _).le))
    (h.mono (fun N hN => exp_le_exp.mpr hN)) h1

lemma cubic_beats {α β t : ℝ} (hα : 0 < α) (h1 : 1 ≤ t) (h2 : (|β| + 1) / α ≤ t) :
    -α * t ^ 3 + β * t ^ 2 ≤ -t := by
  rw [div_le_iff₀ hα] at h2
  have h3 : (|β| + 1) * t ^ 2 ≤ α * t ^ 3 := by
    have := mul_le_mul_of_nonneg_right h2 (sq_nonneg t)
    have e : t * α * t ^ 2 = α * t ^ 3 := by ring
    linarith
  have h4 : t ≤ t ^ 2 := by nlinarith
  have h5 : β * t ^ 2 ≤ |β| * t ^ 2 := mul_le_mul_of_nonneg_right (le_abs_self β) (sq_nonneg t)
  have e1 : (|β| + 1) * t ^ 2 = |β| * t ^ 2 + t ^ 2 := by ring
  have e2 : -α * t ^ 3 = -(α * t ^ 3) := by ring
  linarith

lemma square_beats {α β t : ℝ} (hα : 0 < α) (h1 : 0 ≤ t) (h2 : (β + 1) / α ≤ t) :
    -(α * t ^ 2) + β * t ≤ -t := by
  rw [div_le_iff₀ hα] at h2
  have := mul_le_mul_of_nonneg_right h2 h1
  have e : t * α * t = α * t ^ 2 := by ring
  have e1 : (β + 1) * t = β * t + t := by ring
  linarith

variable {r ρ : ℝ} {p : ℕ}

/-- **Deeper filters.**  Depths up to `ε N^(2/3)` for the other two bases. -/
theorem filters_depths (P : Params r p ρ) (b c : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hpb : Nat.Coprime p b) (hpc : Nat.Coprime p c) (hbc : Nat.Coprime b c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (θ : ℕ → ℝ), Block θ r p ρ → ∀ (δ1 δ2 : ℤ) (J H : ℕ → ℕ),
      (∀ᶠ N : ℕ in atTop, (J N : ℝ) ≤ ε * (N : ℝ) ^ (2 / 3 : ℝ)) →
      (∀ᶠ N : ℕ in atTop, (H N : ℝ) ≤ ε * (N : ℝ) ^ (2 / 3 : ℝ)) →
      Tendsto (fun N => ((passing θ r p b c N (J N) (H N) δ1 δ2 0 (p ^ (N ^ 2))).card : ℝ)
          / ((ball θ r p N).card * (ball (fun _ => 0) r b (J N)).card
              * (ball (fun _ => 0) r c (H N)).card
              / ((b ^ ((J N) ^ 2) * c ^ ((H N) ^ 2) : ℕ) : ℝ))) atTop (𝓝 1) := by
  have hr1 : r < 1 := lt_trans P.lt_half (by norm_num)
  have hp0 : (0 : ℝ) < p := lt_trans one_pos P.one_lt_p
  have hp1 : (1 : ℝ) ≤ p := P.one_lt_p.le
  have hlogp : 0 < log p := log_pos P.one_lt_p
  have hb0 : 0 < b := lt_of_lt_of_le two_pos hb
  have hc0 : 0 < c := lt_of_lt_of_le two_pos hc
  set a := -log ρ with ha
  have ha0 : 0 < a := neg_pos.mpr (log_neg P.rho_pos P.rho_lt)
  set B := -log r with hB
  have hB0 : 0 < B := neg_pos.mpr (log_neg P.pos hr1)
  set Λ := logb p b + logb p c with hΛ
  have hlb : 0 < logb p b := logb_pos P.one_lt_p (by
    have : 1 < b := lt_of_lt_of_le one_lt_two hb
    exact_mod_cast this)
  have hlc : 0 < logb p c := logb_pos P.one_lt_p (by
    have : 1 < c := lt_of_lt_of_le one_lt_two hc
    exact_mod_cast this)
  have hΛ0 : 0 < Λ := add_pos hlb hlc
  set ε := min 1 (a / (20 * Λ * B)) with hε
  have hε0 : 0 < ε := lt_min one_pos (div_pos ha0 (by positivity))
  have hsmall : 20 * Λ * B * ε ^ 3 ≤ a := by
    have h1 : ε ^ 3 ≤ ε := by
      have h2 : ε ≤ 1 := min_le_left _ _
      have := pow_le_pow_of_le_one hε0.le h2 (show 1 ≤ 3 by norm_num)
      rwa [pow_one] at this
    have h3 : ε ≤ a / (20 * Λ * B) := min_le_right _ _
    rw [le_div_iff₀ (by positivity)] at h3
    have h4 := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 20 * Λ * B by positivity)
    have e : ε * (20 * Λ * B) = 20 * Λ * B * ε := by ring
    linarith
  obtain ⟨κb, hκb, hdb⟩ := density_lower r b hb P.pos P.lt_half
  obtain ⟨κc, hκc, hdc⟩ := density_lower r c hc P.pos P.lt_half
  obtain ⟨C1, c1, hC1, hc1, hexp⟩ := P.exp_decay 1 one_pos
  refine ⟨ε, hε0, fun θ Bl δ1 δ2 J H hJ hH => ?_⟩
  set d : ℕ → ℕ := fun N => b ^ ((J N) ^ 2) * c ^ ((H N) ^ 2) with hd
  have hd0 : ∀ N, 0 < d N := fun N => Nat.mul_pos (pow_pos hb0 _) (pow_pos hc0 _)
  have : ∀ N, NeZero (d N) := fun N => ⟨(hd0 N).ne'⟩
  have hcop : ∀ N, Nat.Coprime p (d N) := fun N =>
    Nat.Coprime.mul_right (Nat.Coprime.pow_right _ hpb) (Nat.Coprime.pow_right _ hpc)
  set t : ℕ → ℝ := fun N => (N : ℝ) ^ (1 / 3 : ℝ) with ht
  have htlim : Tendsto t atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 3)).comp tendsto_natCast_atTop_atTop
  have ht3 : ∀ N : ℕ, t N ^ 3 = N := fun N => by
    simp only [ht]
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _)]
    norm_num
  have ht2 : ∀ N : ℕ, t N ^ 2 = (N : ℝ) ^ (2 / 3 : ℝ) := fun N => by
    simp only [ht]
    rw [← rpow_natCast, ← rpow_mul (Nat.cast_nonneg _)]
    norm_num
  set K2 := exp (B / 2) * Real.sqrt 2 with hK2
  set F : ℕ → ℝ := fun N => C1 * exp (-c1 * t N ^ 3 + 2 * ε * B * t N ^ 2)
    + 8 / r * exp (-log p * t N ^ 3 + 2 * ε * B * t N ^ 2)
    + K2 * exp (-(2 * ε * B * t N ^ 2) + B * Λ * ε ^ 2 / 2 * t N) with hF
  have hFlim : Tendsto F atTop (𝓝 0) := by
    have h1 : ∀ α : ℝ, 0 < α → Tendsto (fun N => exp (-α * t N ^ 3 + 2 * ε * B * t N ^ 2))
        atTop (𝓝 0) := by
      intro α hα
      refine tendsto_exp_of_le_neg htlim ?_
      filter_upwards [htlim.eventually_ge_atTop 1,
        htlim.eventually_ge_atTop ((|2 * ε * B| + 1) / α)] with N h2 h3
      exact cubic_beats hα h2 h3
    have h4 : Tendsto (fun N => exp (-(2 * ε * B * t N ^ 2) + B * Λ * ε ^ 2 / 2 * t N))
        atTop (𝓝 0) := by
      refine tendsto_exp_of_le_neg htlim ?_
      filter_upwards [htlim.eventually_ge_atTop 0,
        htlim.eventually_ge_atTop ((B * Λ * ε ^ 2 / 2 + 1) / (2 * ε * B))] with N h2 h3
      exact square_beats (by positivity) h2 h3
    have := (((h1 c1 hc1).const_mul C1).add ((h1 (log p) hlogp).const_mul (8 / r))).add
      (h4.const_mul K2)
    simpa [hF] using this
  have hbound : ∀ᶠ N in atTop, E (ball θ r p N) (d N) * exp (B * ((J N : ℝ) + H N)) ≤ F N := by
    have hbig : ∀ᶠ N : ℕ in atTop, 1 ≤ t N ∧ 40 * (Λ * ε ^ 2) + 5 ≤ t N ^ 2 := by
      filter_upwards [htlim.eventually_ge_atTop (40 * (Λ * ε ^ 2) + 5),
        htlim.eventually_ge_atTop 1] with N h1 h2
      refine ⟨h2, le_trans h1 ?_⟩
      nlinarith
    filter_upwards [hJ, hH, hbig, P.large_bound, eventually_ge_atTop 1] with N hJN hHN h1t hlg hN1
    obtain ⟨ht1, htbig⟩ := h1t
    rw [← ht2] at hJN hHN
    have ht0 : 0 < t N := lt_of_lt_of_le one_pos ht1
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN1
    set M := logb p (d N) with hM
    have hMeq : M = ((J N : ℝ)) ^ 2 * logb p b + ((H N : ℝ)) ^ 2 * logb p c := by
      rw [hM]
      simp only [hd]
      push_cast
      rw [logb_mul (pow_ne_zero _ (Nat.cast_ne_zero.mpr hb0.ne'))
        (pow_ne_zero _ (Nat.cast_ne_zero.mpr hc0.ne')), logb_pow, logb_pow]
      push_cast
      ring
    have hMle : M ≤ Λ * ε ^ 2 * ((N : ℝ) * t N) := by
      have h2 : ∀ x : ℝ, 0 ≤ x → x ≤ ε * t N ^ 2 → x ^ 2 ≤ ε ^ 2 * ((N : ℝ) * t N) := by
        intro x hx0 hx
        have h3 := pow_le_pow_left₀ hx0 hx 2
        have e : (ε * t N ^ 2) ^ 2 = ε ^ 2 * (t N ^ 3 * t N) := by ring
        rw [ht3] at e
        linarith
      have h4 := mul_le_mul_of_nonneg_right (h2 _ (Nat.cast_nonneg _) hJN) hlb.le
      have h5 := mul_le_mul_of_nonneg_right (h2 _ (Nat.cast_nonneg _) hHN) hlc.le
      have e : Λ * ε ^ 2 * ((N : ℝ) * t N) = ε ^ 2 * ((N : ℝ) * t N) * logb p b
          + ε ^ 2 * ((N : ℝ) * t N) * logb p c := by
        rw [hΛ]
        ring
      rw [hMeq]
      linarith
    have hweight : exp (B * ((J N : ℝ) + H N)) ≤ exp (2 * ε * B * t N ^ 2) := by
      refine exp_le_exp.mpr ?_
      have := mul_le_mul_of_nonneg_left (add_le_add hJN hHN) hB0.le
      have e : B * (ε * t N ^ 2 + ε * t N ^ 2) = 2 * ε * B * t N ^ 2 := by ring
      linarith
    have hE0 := E_nonneg (ball θ r p N) (d N)
    have hdpos : (0 : ℝ) < (d N : ℝ) := by exact_mod_cast hd0 N
    have hpM : (p : ℝ) ^ M = (d N : ℝ) := rpow_logb hp0 P.one_lt_p.ne' hdpos
    have h8 : (0 : ℝ) ≤ 8 / r := div_nonneg (by norm_num) P.pos.le
    have hK20 : 0 ≤ K2 := mul_nonneg (exp_pos _).le (Real.sqrt_nonneg _)
    have hterm1 : 0 ≤ C1 * exp (-c1 * t N ^ 3 + 2 * ε * B * t N ^ 2) :=
      mul_nonneg hC1.le (exp_pos _).le
    have hterm2 : 0 ≤ 8 / r * exp (-log p * t N ^ 3 + 2 * ε * B * t N ^ 2) :=
      mul_nonneg h8 (exp_pos _).le
    have hterm3 : 0 ≤ K2 * exp (-(2 * ε * B * t N ^ 2) + B * Λ * ε ^ 2 / 2 * t N) :=
      mul_nonneg hK20 (exp_pos _).le
    have hFN : F N = C1 * exp (-c1 * t N ^ 3 + 2 * ε * B * t N ^ 2)
        + 8 / r * exp (-log p * t N ^ 3 + 2 * ε * B * t N ^ 2)
        + K2 * exp (-(2 * ε * B * t N ^ 2) + B * Λ * ε ^ 2 / 2 * t N) := rfl
    rcases le_or_gt M N with hMN | hMN
    · have h2 := hexp θ Bl N (d N) (hcop N) (by
        rw [one_mul, ← hpM]
        exact rpow_le_rpow_of_exponent_le hp1 hMN)
      have h3 := mul_le_mul h2 hweight (exp_pos _).le (mul_nonneg hC1.le (exp_pos _).le)
      have e : C1 * exp (-c1 * N) * exp (2 * ε * B * t N ^ 2)
          = C1 * exp (-c1 * t N ^ 3 + 2 * ε * B * t N ^ 2) := by
        rw [ht3, mul_assoc, ← exp_add]
      rw [hFN]
      linarith
    · have hM0 : 0 < M := lt_trans hNr hMN
      have h40 : 40 * M ≤ (N : ℝ) * N - 5 * N := by
        have h2 : (40 * (Λ * ε ^ 2) + 5) * ((N : ℝ) * t N) ≤ t N ^ 2 * ((N : ℝ) * t N) :=
          mul_le_mul_of_nonneg_right htbig (mul_nonneg hNr.le ht0.le)
        have e1 : t N ^ 2 * ((N : ℝ) * t N) = (N : ℝ) * N := by
          have : t N ^ 2 * ((N : ℝ) * t N) = t N ^ 3 * N := by ring
          rw [this, ht3]
        have h3 : (N : ℝ) ≤ (N : ℝ) * t N := le_mul_of_one_le_right hNr.le ht1
        have e2 : (40 * (Λ * ε ^ 2) + 5) * ((N : ℝ) * t N)
            = 40 * (Λ * ε ^ 2 * ((N : ℝ) * t N)) + 5 * ((N : ℝ) * t N) := by ring
        linarith
      have h2 := hlg θ Bl (d N) (hcop N) hMN h40
      rw [← hM, ← ha, ← hB] at h2
      have h3 := mul_le_mul_of_nonneg_right h2 (exp_pos (B * ((J N : ℝ) + H N))).le
      have h4 : 8 / r * ((p : ℝ)⁻¹) ^ N * exp (B * ((J N : ℝ) + H N))
          ≤ 8 / r * exp (-log p * t N ^ 3 + 2 * ε * B * t N ^ 2) := by
        have e : ((p : ℝ)⁻¹) ^ N = exp (-log p * t N ^ 3) := by
          rw [ht3, mul_comm, exp_nat_mul, exp_neg, exp_log hp0]
        rw [e, mul_assoc, exp_add]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hweight (exp_pos _).le) h8
      have h5 : K2 * exp (-(a * ((N : ℝ) ^ 2 / (5 * M))) + B * (M / N) / 2)
            * exp (B * ((J N : ℝ) + H N))
          ≤ K2 * exp (-(2 * ε * B * t N ^ 2) + B * Λ * ε ^ 2 / 2 * t N) := by
        rw [mul_assoc]
        refine mul_le_mul_of_nonneg_left ?_ hK20
        refine le_trans (mul_le_mul_of_nonneg_left hweight (exp_pos _).le) ?_
        rw [← exp_add]
        exact exp_le_exp.mpr
          (depths_exponent hB0 hε0 hsmall ha0 ht0 hM0 hMle (ht3 N))
      have e : exp (-log r / 2) * Real.sqrt 2 = K2 := by rw [hK2, hB]
      rw [e, add_mul] at h3
      rw [hFN]
      linarith
  have hsmall0 : Tendsto (fun N => E (ball θ r p N) (d N) * exp (B * ((J N : ℝ) + H N))
      / (2 * κb * κc)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun N => E (ball θ r p N) (d N) * exp (B * ((J N : ℝ) + H N)))
        atTop (𝓝 0) :=
      squeeze_zero' (Eventually.of_forall (fun N =>
        mul_nonneg (E_nonneg _ _) (exp_pos _).le)) hbound hFlim
    simpa using h1.div_const (2 * κb * κc)
  have herr : ∀ N, |((passing θ r p b c N (J N) (H N) δ1 δ2 0 (p ^ (N ^ 2))).card : ℝ)
        / ((ball θ r p N).card * (ball (fun _ => 0) r b (J N)).card
            * (ball (fun _ => 0) r c (H N)).card / (d N : ℝ)) - 1|
      ≤ E (ball θ r p N) (d N) * exp (B * ((J N : ℝ) + H N)) / (2 * κb * κc) := by
    intro N
    have : NeZero (b ^ ((J N) ^ 2) * c ^ ((H N) ^ 2)) := this N
    have h1 := filters_period θ r p b c N (J N) (H N) δ1 δ2 P.p_pos hb0 hc0 hbc (Bl.nonempty N)
    change |((passing θ r p b c N (J N) (H N) δ1 δ2 0 (p ^ (N ^ 2))).card : ℝ)
        - (ball θ r p N).card * (ball (fun _ => 0) r b (J N)).card
          * (ball (fun _ => 0) r c (H N)).card / (d N : ℝ)|
      ≤ (ball θ r p N).card * E (ball θ r p N) (d N) / 2 at h1
    set U := ((passing θ r p b c N (J N) (H N) δ1 δ2 0 (p ^ (N ^ 2))).card : ℝ) with hU
    set K := ((ball θ r p N).card : ℝ) with hK
    set Ab := ((ball (fun _ => 0) r b (J N)).card : ℝ) with hAb
    set Ac := ((ball (fun _ => 0) r c (H N)).card : ℝ) with hAc
    set D := (d N : ℝ) with hD
    set Ed := E (ball θ r p N) (d N) with hEd
    have hD0 : 0 < D := by
      rw [hD]
      exact_mod_cast hd0 N
    have hK0 : 0 < K := by
      rw [hK]
      exact_mod_cast (Bl.nonempty N).card_pos
    have hEd0 : 0 ≤ Ed := E_nonneg _ _
    have h2 := hdb (J N)
    have h3 := hdc (H N)
    rw [← hAb] at h2
    rw [← hAc] at h3
    have h4 : 0 < κb * r ^ (J N) * (b : ℝ) ^ ((J N) ^ 2) :=
      mul_pos (mul_pos hκb (pow_pos P.pos _)) (pow_pos (by exact_mod_cast hb0) _)
    have h5 : 0 < κc * r ^ (H N) * (c : ℝ) ^ ((H N) ^ 2) :=
      mul_pos (mul_pos hκc (pow_pos P.pos _)) (pow_pos (by exact_mod_cast hc0) _)
    have hAb0 : 0 < Ab := lt_of_lt_of_le h4 h2
    have hAc0 : 0 < Ac := lt_of_lt_of_le h5 h3
    have hmain : 0 < K * Ab * Ac / D := div_pos (mul_pos (mul_pos hK0 hAb0) hAc0) hD0
    have h6 : |U / (K * Ab * Ac / D) - 1| ≤ Ed * D / (2 * (Ab * Ac)) := by
      rw [div_sub_one hmain.ne', abs_div, abs_of_pos hmain, div_le_iff₀ hmain]
      have e : Ed * D / (2 * (Ab * Ac)) * (K * Ab * Ac / D) = K * Ed / 2 := by
        field_simp
      rw [e]
      exact h1
    refine le_trans h6 ?_
    have hDeq : D = (b : ℝ) ^ ((J N) ^ 2) * (c : ℝ) ^ ((H N) ^ 2) := by
      rw [hD]
      simp only [hd]
      push_cast
      rfl
    have hexpr : exp (B * ((J N : ℝ) + H N)) = (r ^ (J N + H N))⁻¹ := by
      have e : B * ((J N : ℝ) + H N) = -(((J N + H N : ℕ) : ℝ) * log r) := by
        rw [hB]
        push_cast
        ring
      rw [e, exp_neg, exp_nat_mul, exp_log P.pos]
    have h7 : κb * κc * r ^ (J N + H N) * D ≤ Ab * Ac := by
      have := mul_le_mul h2 h3 h5.le hAb0.le
      refine le_trans (le_of_eq ?_) this
      rw [hDeq, pow_add]
      ring
    rw [hexpr, div_le_div_iff₀ (mul_pos two_pos (mul_pos hAb0 hAc0))
      (mul_pos (mul_pos two_pos hκb) hκc)]
    have hrJ : 0 < r ^ (J N + H N) := pow_pos P.pos _
    have h8 : Ed * D * (2 * κb * κc) = 2 * (Ed * (r ^ (J N + H N))⁻¹)
        * (κb * κc * r ^ (J N + H N) * D) := by
      field_simp
    have h9 : Ed * (r ^ (J N + H N))⁻¹ * (2 * (Ab * Ac))
        = 2 * (Ed * (r ^ (J N + H N))⁻¹) * (Ab * Ac) := by ring
    rw [h8, h9]
    exact mul_le_mul_of_nonneg_left h7
      (mul_nonneg zero_le_two (mul_nonneg hEd0 (inv_nonneg.mpr hrJ.le)))
  have h10 : Tendsto (fun N => ((passing θ r p b c N (J N) (H N) δ1 δ2 0 (p ^ (N ^ 2))).card : ℝ)
      / ((ball θ r p N).card * (ball (fun _ => 0) r b (J N)).card
          * (ball (fun _ => 0) r c (H N)).card / (d N : ℝ)) - 1) atTop (𝓝 0) :=
    squeeze_zero_norm (fun N => by rw [Real.norm_eq_abs]; exact herr N) hsmall0
  have h11 := h10.add_const 1
  simp only [sub_add_cancel, zero_add] at h11
  exact h11

/-- depths of order `o(N^(2/3))` -/
theorem filters_little_o (P : Params r p ρ) (b c : ℕ) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hpb : Nat.Coprime p b) (hpc : Nat.Coprime p c) (hbc : Nat.Coprime b c)
    (θ : ℕ → ℝ) (Bl : Block θ r p ρ) (δ1 δ2 : ℤ) (J H : ℕ → ℕ)
    (hJ : Tendsto (fun N : ℕ => (J N : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 0))
    (hH : Tendsto (fun N : ℕ => (H N : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun N => ((passing θ r p b c N (J N) (H N) δ1 δ2 0 (p ^ (N ^ 2))).card : ℝ)
        / ((ball θ r p N).card * (ball (fun _ => 0) r b (J N)).card
            * (ball (fun _ => 0) r c (H N)).card
            / ((b ^ ((J N) ^ 2) * c ^ ((H N) ^ 2) : ℕ) : ℝ))) atTop (𝓝 1) := by
  obtain ⟨ε, hε, h⟩ := filters_depths P b c hb hc hpb hpc hbc
  have key : ∀ J : ℕ → ℕ, Tendsto (fun N : ℕ => (J N : ℝ) / (N : ℝ) ^ (2 / 3 : ℝ)) atTop (𝓝 0) →
      ∀ᶠ N : ℕ in atTop, (J N : ℝ) ≤ ε * (N : ℝ) ^ (2 / 3 : ℝ) := by
    intro J hJ
    filter_upwards [hJ.eventually_le_const hε, eventually_ge_atTop 1] with N h1 h2
    have hN : (0 : ℝ) < N := by exact_mod_cast h2
    rwa [div_le_iff₀ (rpow_pos_of_pos hN _)] at h1
  exact h θ Bl δ1 δ2 J H (key J hJ) (key H hH)

end ThreePrimesDepthsM57
