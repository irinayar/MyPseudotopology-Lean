import LeanCheck.ThreePrimesRaysM17

/-!
# Counting small triples, first part (diagonal density for three bases, Section 6.4)

The two consequences of Matveev's theorem that the counts use are hypotheses:
they are fields of the structure `Logs`.

* `twoLog`: a lower bound for `|a log p - b log q|`;
* `sep`: the two-term separation lemma (Lemma 6.2 of the article), for bounded coefficients.

In the text `l i = log (p i)` for three pairwise coprime bases `p 0 < p 1 < p 2`.

Contents: Lemma 6.10 (`tight`), Lemma 6.11 (`levels`), Lemma 6.12 (`ray_bound`).
-/

namespace ThreePrimesCountsM18

open Real Filter Topology

/-- The three logarithms of the bases, with the two lower bounds used from Matveev's theorem. -/
structure Logs where
  l : Fin 3 → ℝ
  hl2 : ∀ i, log 2 ≤ l i
  h01 : l 0 < l 1
  h12 : l 1 < l 2
  twoLog : ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ, ∀ i j : Fin 3, i ≠ j → ∀ a b : ℤ, (a ≠ 0 ∨ b ≠ 0) →
    ∀ M : ℝ, |(a : ℝ)| ≤ M → |(b : ℝ)| ≤ M → c / M ^ K ≤ |a * l i - b * l j|
  sep : ∀ B : ℕ, ∃ c : ℝ, 0 < c ∧ ∃ K T : ℕ, ∀ i j : Fin 3, i ≠ j → ∀ m m' : ℕ, T ≤ m → T ≤ m' →
    (m : ℝ) ^ 2 * l i < (m' : ℝ) ^ 2 * l j → ∀ a d : ℤ, (a ≠ 0 ∨ d ≠ 0) → |a| ≤ B → |d| ≤ B →
    c / ((m' : ℝ) ^ 2 * l j) ^ K ≤ |(a : ℝ) * exp ((m' : ℝ) ^ 2 * l j - (m : ℝ) ^ 2 * l i) + d|

variable (P : Logs)

/-- `log` of the period of level `z i` at the base `i`. -/
noncomputable def Lam (z : Fin 3 → ℕ) (i : Fin 3) : ℝ := (z i : ℝ) ^ 2 * P.l i

/-- `X = log (Q₂ / Q₁)`. -/
noncomputable def XX (z : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) : ℝ := Lam P z (σ 1) - Lam P z (σ 0)

/-- `Y = log (Q₃ / Q₁)`. -/
noncomputable def YY (z : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) : ℝ := Lam P z (σ 2) - Lam P z (σ 0)

/-- `t = sqrt (log Q₁)`. -/
noncomputable def tt (z : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) : ℝ := sqrt (Lam P z (σ 0))

/-- `(a, b, c)` is a near-resonant vector with entries at most `B` for the triple with levels `z`,
whose periods are in the order `σ`. -/
structure Res (B : ℕ) (z : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) (a b c : ℤ) : Prop where
  o1 : Lam P z (σ 0) < Lam P z (σ 1)
  o2 : Lam P z (σ 1) < Lam P z (σ 2)
  ha : a ≠ 0
  hA : |a| ≤ B
  hB : |b| ≤ B
  hC : |c| ≤ B
  near : |(a : ℝ) + b * exp (-(XX P z σ)) + c * exp (-(YY P z σ))| < exp (-(tt P z σ) / 2)

/-- A `B`-small triple with one period in each chain. -/
def Small (B : ℕ) (z : Fin 3 → ℕ) : Prop := ∃ σ a b c, Res P B z σ a b c

/-- All three levels are at least `T`. -/
def Late (T : ℕ) (z : Fin 3 → ℕ) : Prop := ∀ i, T ≤ z i

/-! ### Elementary facts -/

lemma l_pos (i : Fin 3) : 0 < P.l i := lt_of_lt_of_le (log_pos (by norm_num)) (P.hl2 i)

lemma l_ge (i : Fin 3) : (0.69 : ℝ) ≤ P.l i := by
  have h := log_two_gt_d9
  have := P.hl2 i
  linarith

lemma sqrt_l_ge (i : Fin 3) : (0.8 : ℝ) ≤ sqrt (P.l i) := by
  have h : (0.8 : ℝ) = sqrt (0.64) := by
    rw [show (0.64 : ℝ) = 0.8 ^ 2 by norm_num, sqrt_sq (by norm_num)]
  rw [h]
  exact sqrt_le_sqrt (le_trans (by norm_num) (l_ge P i))

lemma l0_le (i : Fin 3) : P.l 0 ≤ P.l i := by
  have h1 := P.h01
  have h2 := P.h12
  fin_cases i
  · exact le_rfl
  · exact h1.le
  · exact (lt_trans h1 h2).le

lemma sqrt_Lam (z : Fin 3 → ℕ) (i : Fin 3) : sqrt (Lam P z i) = (z i : ℝ) * sqrt (P.l i) := by
  unfold Lam
  rw [sqrt_mul (sq_nonneg _), sqrt_sq (Nat.cast_nonneg _)]

lemma tt_ge (z : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) (T : ℕ) (h : Late T z) :
    (0.8 : ℝ) * T ≤ tt P z σ := by
  unfold tt
  rw [sqrt_Lam]
  have h1 : (T : ℝ) ≤ (z (σ 0) : ℝ) := by exact_mod_cast h (σ 0)
  have h2 := sqrt_l_ge P (σ 0)
  have h3 : (0 : ℝ) ≤ (T : ℝ) := Nat.cast_nonneg _
  nlinarith

lemma Lam_nonneg (z : Fin 3 → ℕ) (i : Fin 3) : 0 ≤ Lam P z i :=
  mul_nonneg (sq_nonneg _) (l_pos P i).le

lemma tt_sq (z : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) : tt P z σ ^ 2 = Lam P z (σ 0) :=
  sq_sqrt (Lam_nonneg P z _)

lemma pow_exp_small (n : ℕ) {b ε : ℝ} (hb : 0 < b) (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, t ^ n * exp (-b * t) < ε := by
  have h := tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (n : ℝ) b hb
  have h' := h.eventually (gt_mem_nhds hε)
  filter_upwards [h'] with t ht
  simpa [rpow_natCast] using ht

/-! ### Lemma 6.10: late small triples are tight -/

set_option maxHeartbeats 1000000 in
theorem tight (B : ℕ) : ∃ T K : ℕ, ∀ (z : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) (a b c : ℤ),
    Late T z → Res P B z σ a b c →
      XX P z σ ≤ log (4 * B) ∧ b ≠ 0 ∧ c ≠ 0 ∧ YY P z σ ≤ K * log (tt P z σ) := by
  rcases Nat.eq_zero_or_pos B with hB0 | hBpos
  · refine ⟨0, 0, fun z σ a b c _ h => ?_⟩
    exfalso
    have h1 := h.hA
    rw [hB0] at h1
    exact h.ha (abs_nonpos_iff.mp (by simpa using h1))
  have hBr : (1 : ℝ) ≤ (B : ℝ) := by exact_mod_cast hBpos
  obtain ⟨cs, hcs, K, Ts, hsep⟩ := P.sep B
  set c1 : ℝ := cs / (4 * B * 2 ^ K) with hc1
  have hc1pos : 0 < c1 := by rw [hc1]; positivity
  set c2 : ℝ := c1 * cs / (2 * B * 2 ^ K) with hc2
  have hc2pos : 0 < c2 := by rw [hc2]; positivity
  have hev : ∀ᶠ t : ℝ in atTop,
      exp (-t / 2) < 1 / 2 ∧ t ^ (2 * K) * exp (-t / 2) < c1 / 2 ∧ t ^ (4 * K) * exp (-t / 2) < c2 ∧
      1 ≤ t ∧ log (4 * B) ≤ t ∧ ((2 * K + 1 : ℕ) : ℝ) ≤ t ∧ log (2 * B / c1) ≤ log t := by
    have h1 : ∀ᶠ t : ℝ in atTop, exp (-t / 2) < 1 / 2 := by
      filter_upwards [pow_exp_small 0 (b := 1/2) (ε := 1/2) (by norm_num) (by norm_num)] with t ht
      have e : -(1/2 : ℝ) * t = -t / 2 := by ring
      rw [e] at ht
      simpa using ht
    have h2 : ∀ᶠ t : ℝ in atTop, t ^ (2 * K) * exp (-t / 2) < c1 / 2 := by
      filter_upwards [pow_exp_small (2*K) (b := 1/2) (ε := c1/2) (by norm_num) (by positivity)] with t ht
      have e : -(1/2 : ℝ) * t = -t / 2 := by ring
      rwa [e] at ht
    have h3 : ∀ᶠ t : ℝ in atTop, t ^ (4 * K) * exp (-t / 2) < c2 := by
      filter_upwards [pow_exp_small (4*K) (b := 1/2) (ε := c2) (by norm_num) hc2pos] with t ht
      have e : -(1/2 : ℝ) * t = -t / 2 := by ring
      rwa [e] at ht
    have h7 : ∀ᶠ t : ℝ in atTop, log (2 * B / c1) ≤ log t :=
      tendsto_log_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [h1, h2, h3, eventually_ge_atTop (1:ℝ), eventually_ge_atTop (log (4 * B)),
      eventually_ge_atTop (((2 * K + 1 : ℕ) : ℝ)), h7] with t a1 a2 a3 a4 a5 a6 a7
    exact ⟨a1, a2, a3, a4, a5, a6, a7⟩
  obtain ⟨t0, ht0⟩ := eventually_atTop.mp hev
  set T : ℕ := max Ts (⌈2 * t0⌉₊ + 1) with hT
  refine ⟨T, 2 * K + 1, fun z σ a b c hlate h => ?_⟩
  set t : ℝ := tt P z σ with ht
  set X : ℝ := XX P z σ with hX
  set Y : ℝ := YY P z σ with hY
  have htT : (0.8 : ℝ) * T ≤ t := tt_ge P z σ T hlate
  have htt0 : t0 ≤ t := by
    have h1 : 2 * t0 ≤ (⌈2 * t0⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : (⌈2 * t0⌉₊ : ℝ) + 1 ≤ (T : ℝ) := by
      rw [hT]; exact_mod_cast le_max_right _ _
    have h3 : (1 : ℝ) ≤ (T : ℝ) := le_trans (by
      have : (0:ℝ) ≤ (⌈2 * t0⌉₊ : ℝ) := Nat.cast_nonneg _
      linarith) h2
    linarith
  obtain ⟨e1, e2, e3, e4, e5, e6, e7⟩ := ht0 t htt0
  have htpos : 0 < t := lt_of_lt_of_le one_pos e4
  have hX0 : 0 < X := by rw [hX]; unfold XX; linarith [h.o1]
  have hXY : X < Y := by rw [hX, hY]; unfold XX YY; linarith [h.o2]
  have hY0 : 0 < Y := lt_trans hX0 hXY
  have hnear : |(a : ℝ) + b * exp (-X) + c * exp (-Y)| < exp (-t / 2) := h.near
  have hbB : |(b : ℝ)| ≤ B := by exact_mod_cast h.hB
  have hcB : |(c : ℝ)| ≤ B := by exact_mod_cast h.hC
  have haB : |a| ≤ (B : ℤ) := h.hA
  have ha1 : (1 : ℝ) ≤ |(a : ℝ)| := by exact_mod_cast Int.one_le_abs h.ha
  -- (i)
  have hexpXY : exp (-Y) ≤ exp (-X) := exp_le_exp.mpr (by linarith)
  have hi : (1 : ℝ) / 2 < 2 * B * exp (-X) := by
    have key : |(a : ℝ)| ≤ |(a : ℝ) + b * exp (-X) + c * exp (-Y)|
        + |(b : ℝ)| * exp (-X) + |(c : ℝ)| * exp (-Y) := by
      have h1 : (a : ℝ) = ((a : ℝ) + b * exp (-X) + c * exp (-Y))
          + -(b * exp (-X)) + -(c * exp (-Y)) := by ring
      calc |(a : ℝ)| = |((a : ℝ) + b * exp (-X) + c * exp (-Y))
              + -(b * exp (-X)) + -(c * exp (-Y))| := by rw [← h1]
        _ ≤ |(a : ℝ) + b * exp (-X) + c * exp (-Y)| + |-(b * exp (-X))| + |-(c * exp (-Y))| :=
          abs_add_three _ _ _
        _ = _ := by
          rw [abs_neg, abs_neg, abs_mul, abs_mul, abs_of_pos (exp_pos (-X)),
            abs_of_pos (exp_pos (-Y))]
    have hb' : |(b : ℝ)| * exp (-X) ≤ B * exp (-X) := mul_le_mul_of_nonneg_right hbB (exp_pos _).le
    have hc' : |(c : ℝ)| * exp (-Y) ≤ B * exp (-X) :=
      mul_le_mul hcB hexpXY (exp_pos _).le (by positivity)
    linarith
  have hexpX : (1 : ℝ) / (4 * B) < exp (-X) := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have hXlog : X ≤ log (4 * B) := by
    have h1 := log_lt_log (by positivity) hexpX
    rw [log_exp, one_div, log_inv] at h1
    linarith
  -- (ii) the third coefficient
  have hLam1 : Lam P z (σ 1) = t ^ 2 + X := by
    rw [ht, tt_sq, hX]; unfold XX; ring
  have hLam2 : Lam P z (σ 2) = t ^ 2 + Y := by
    rw [ht, tt_sq, hY]; unfold YY; ring
  have ht2 : t ≤ t ^ 2 := by nlinarith
  have hσ01 : σ 0 ≠ σ 1 := fun hc => absurd (σ.injective hc) (by decide)
  have hσ02 : σ 0 ≠ σ 2 := fun hc => absurd (σ.injective hc) (by decide)
  have hTs : ∀ i, Ts ≤ z i := fun i => le_trans (le_max_left _ _) (hlate i)
  have hab : c1 / t ^ (2 * K) ≤ |(a : ℝ) + b * exp (-X)| := by
    have hs := hsep (σ 0) (σ 1) hσ01 (z (σ 0)) (z (σ 1)) (hTs _) (hTs _) h.o1 a b (Or.inl h.ha)
      haB h.hB
    have e : (z (σ 1) : ℝ) ^ 2 * P.l (σ 1) - (z (σ 0) : ℝ) ^ 2 * P.l (σ 0) = X := rfl
    have e' : (z (σ 1) : ℝ) ^ 2 * P.l (σ 1) = t ^ 2 + X := hLam1
    rw [e, e'] at hs
    have hfac : (a : ℝ) + b * exp (-X) = exp (-X) * ((a : ℝ) * exp X + b) := by
      rw [exp_neg]
      field_simp
    rw [hfac, abs_mul, abs_of_pos (exp_pos _)]
    have hden : (t ^ 2 + X) ^ K ≤ 2 ^ K * t ^ (2 * K) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) K
    have h1 : cs / (2 ^ K * t ^ (2 * K)) ≤ |(a : ℝ) * exp X + b| :=
      le_trans (div_le_div_of_nonneg_left hcs.le (by positivity) hden) hs
    have h2 : 1 / (4 * (B : ℝ)) * (cs / (2 ^ K * t ^ (2 * K))) ≤ exp (-X) * |(a : ℝ) * exp X + b| :=
      mul_le_mul hexpX.le h1 (by positivity) (exp_pos _).le
    have h3 : c1 / t ^ (2 * K) = 1 / (4 * (B : ℝ)) * (cs / (2 ^ K * t ^ (2 * K))) := by
      rw [hc1]
      field_simp
    rw [h3]; exact h2
  have hsmall : exp (-t / 2) ≤ c1 / t ^ (2 * K) / 2 := by
    have h1 : exp (-t / 2) ≤ (c1 / 2) / t ^ (2 * K) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h2 : (c1 / 2) / t ^ (2 * K) = c1 / t ^ (2 * K) / 2 := by ring
    linarith
  have hcY : c1 / t ^ (2 * K) / 2 ≤ |(c : ℝ)| * exp (-Y) := by
    have h1 : |(a : ℝ) + b * exp (-X)| ≤ |(a : ℝ) + b * exp (-X) + c * exp (-Y)|
        + |(c : ℝ)| * exp (-Y) := by
      have e : (a : ℝ) + b * exp (-X) = ((a : ℝ) + b * exp (-X) + c * exp (-Y))
          - c * exp (-Y) := by ring
      calc |(a : ℝ) + b * exp (-X)| = |((a : ℝ) + b * exp (-X) + c * exp (-Y))
              - c * exp (-Y)| := by rw [← e]
        _ ≤ |(a : ℝ) + b * exp (-X) + c * exp (-Y)| + |(c : ℝ) * exp (-Y)| := abs_sub _ _
        _ = _ := by rw [abs_mul (c : ℝ), abs_of_pos (exp_pos (-Y))]
    linarith
  have hpos : (0 : ℝ) < c1 / t ^ (2 * K) / 2 := by positivity
  have hc0 : c ≠ 0 := by
    intro hc
    rw [hc] at hcY
    simp only [Int.cast_zero, abs_zero, zero_mul] at hcY
    linarith
  have hexpY : c1 / (2 * B * t ^ (2 * K)) ≤ exp (-Y) := by
    have h1 : c1 / t ^ (2 * K) / 2 ≤ B * exp (-Y) :=
      le_trans hcY (mul_le_mul_of_nonneg_right hcB (exp_pos _).le)
    have h2 : c1 / (2 * B * t ^ (2 * K)) = (c1 / t ^ (2 * K) / 2) / B := by
      field_simp
    rw [h2, div_le_iff₀ (by positivity)]
    linarith
  have hYlog : Y ≤ ((2 * K + 1 : ℕ) : ℝ) * log t := by
    have h1 := log_le_log (by positivity) hexpY
    rw [log_exp] at h1
    have h2 : log (c1 / (2 * B * t ^ (2 * K)))
        = -(log (2 * B / c1)) - ((2 * K : ℕ) : ℝ) * log t := by
      have e : c1 / (2 * B * t ^ (2 * K)) = (2 * B / c1)⁻¹ * (t ^ (2 * K))⁻¹ := by
        field_simp
      rw [e, log_mul (by positivity) (by positivity), log_inv, log_inv, log_pow]
      ring
    rw [h2] at h1
    push_cast at h1 ⊢
    linarith
  -- (iii) the second coefficient
  have hb0 : b ≠ 0 := by
    intro hb
    have hs := hsep (σ 0) (σ 2) hσ02 (z (σ 0)) (z (σ 2)) (hTs _) (hTs _) (lt_trans h.o1 h.o2) a c
      (Or.inl h.ha) haB h.hC
    have e : (z (σ 2) : ℝ) ^ 2 * P.l (σ 2) - (z (σ 0) : ℝ) ^ 2 * P.l (σ 0) = Y := rfl
    have e' : (z (σ 2) : ℝ) ^ 2 * P.l (σ 2) = t ^ 2 + Y := hLam2
    rw [e, e'] at hs
    rw [hb] at hnear
    simp only [Int.cast_zero, zero_mul, add_zero] at hnear
    have hfac : (a : ℝ) + c * exp (-Y) = exp (-Y) * ((a : ℝ) * exp Y + c) := by
      rw [exp_neg]
      field_simp
    rw [hfac, abs_mul, abs_of_pos (exp_pos _)] at hnear
    have hlogt : log t ≤ t := log_le_self htpos.le
    have hY2 : Y ≤ t ^ 2 := by
      have h1 : ((2 * K + 1 : ℕ) : ℝ) * log t ≤ t * t :=
        mul_le_mul e6 hlogt (log_nonneg e4) htpos.le
      nlinarith
    have hden : (t ^ 2 + Y) ^ K ≤ 2 ^ K * t ^ (2 * K) := by
      rw [pow_mul, ← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith) K
    have h1 : cs / (2 ^ K * t ^ (2 * K)) ≤ |(a : ℝ) * exp Y + c| :=
      le_trans (div_le_div_of_nonneg_left hcs.le (by positivity) hden) hs
    have h2 : c1 / (2 * B * t ^ (2 * K)) * (cs / (2 ^ K * t ^ (2 * K)))
        ≤ exp (-Y) * |(a : ℝ) * exp Y + c| := mul_le_mul hexpY h1 (by positivity) (exp_pos _).le
    have h3 : c1 / (2 * B * t ^ (2 * K)) * (cs / (2 ^ K * t ^ (2 * K))) = c2 / t ^ (4 * K) := by
      rw [hc2, show 4 * K = 2 * K + 2 * K by ring, pow_add]
      field_simp
    have h4 : exp (-t / 2) < c2 / t ^ (4 * K) := by
      rw [lt_div_iff₀ (by positivity)]
      linarith
    linarith
  exact ⟨hXlog, hb0, hc0, hYlog⟩

/-! ### Lemma 6.11: the levels follow one direction -/

/-- `α i = sqrt (l 0 / l i)`. -/
noncomputable def alpha (i : Fin 3) : ℝ := sqrt (P.l 0) / sqrt (P.l i)

lemma alpha_pos (i : Fin 3) : 0 < alpha P i :=
  div_pos (sqrt_pos.mpr (l_pos P 0)) (sqrt_pos.mpr (l_pos P i))

lemma alpha_le_one (i : Fin 3) : alpha P i ≤ 1 := by
  unfold alpha
  rw [div_le_one (sqrt_pos.mpr (l_pos P i))]
  exact sqrt_le_sqrt (l0_le P i)

set_option maxHeartbeats 1000000 in
theorem levels (B : ℕ) : ∃ T : ℕ, ∃ C : ℝ, 0 ≤ C ∧
    ∀ (z : Fin 3 → ℕ) (σ : Equiv.Perm (Fin 3)) (a b c : ℤ), Late T z → Res P B z σ a b c →
      (∀ i, |(z i : ℝ) - alpha P i * z 0| ≤ C * log (z 0) / z 0) ∧
      (0.8 : ℝ) * z 0 ≤ tt P z σ ∧ tt P z σ ≤ (z 0 : ℝ) * sqrt (P.l 0) ∧
      (∀ i, z i ≤ z 0 + 1) := by
  obtain ⟨T1, K, htight⟩ := tight P B
  set s0 : ℝ := sqrt (P.l 0) with hs0
  have hs0pos : 0 < s0 := sqrt_pos.mpr (l_pos P 0)
  have hev : ∀ᶠ x : ℝ in atTop,
      1 ≤ x ∧ log s0 ≤ log x ∧ 40 * (K : ℝ) ≤ x ∧ (4 * (2 * K)) * log x ≤ x := by
    have h2 : ∀ᶠ x : ℝ in atTop, log s0 ≤ log x :=
      tendsto_log_atTop.eventually (eventually_ge_atTop _)
    have h4 : ∀ᶠ x : ℝ in atTop, (4 * (2 * (K : ℝ))) * log x ≤ x := by
      have h := isLittleO_log_id_atTop.def (c := 1 / (4 * (2 * (K : ℝ)) + 1)) (by positivity)
      filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
      rw [norm_of_nonneg (log_nonneg hx1), id, norm_of_nonneg (by linarith : (0:ℝ) ≤ x)] at hx
      have hk : (0 : ℝ) < 4 * (2 * (K : ℝ)) + 1 := by positivity
      have h1 : (4 * (2 * (K : ℝ)) + 1) * log x ≤ x := by
        have h2 := mul_le_mul_of_nonneg_left hx hk.le
        have e : (4 * (2 * (K : ℝ)) + 1) * (1 / (4 * (2 * (K : ℝ)) + 1) * x) = x := by
          field_simp
        linarith
      have := log_nonneg hx1
      nlinarith
    filter_upwards [eventually_ge_atTop (1:ℝ), h2, eventually_ge_atTop (40 * (K : ℝ)), h4]
      with x a1 a2 a3 a4
    exact ⟨a1, a2, a3, a4⟩
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  set T : ℕ := max T1 (max (⌈2 * x0⌉₊) (⌈x0⌉₊ + 1)) with hT
  refine ⟨T, 4 * K, by positivity, fun z σ a b c hlate h => ?_⟩
  have hlate1 : Late T1 z := fun i => le_trans (le_max_left _ _) (hlate i)
  obtain ⟨-, -, -, hYlog⟩ := htight z σ a b c hlate1 h
  set n : ℝ := (z 0 : ℝ) with hn
  set t : ℝ := tt P z σ with ht
  have hnx : x0 ≤ n := by
    have h1 : x0 ≤ (⌈x0⌉₊ : ℝ) := Nat.le_ceil _
    have h2 : ⌈x0⌉₊ + 1 ≤ T := le_trans (le_max_right _ _) (le_max_right _ _)
    have h3 : ⌈x0⌉₊ + 1 ≤ z 0 := le_trans h2 (hlate 0)
    have h4 : (⌈x0⌉₊ : ℝ) + 1 ≤ n := by rw [hn]; exact_mod_cast h3
    linarith
  obtain ⟨f1, f2, f3, f4⟩ := hx0 n hnx
  have hnpos : 0 < n := lt_of_lt_of_le one_pos f1
  have hlogn : 0 ≤ log n := log_nonneg f1
  have htsq : t ^ 2 = Lam P z (σ 0) := by rw [ht]; exact tt_sq P z σ
  have htpos : 0 < t := by
    rw [ht]; unfold tt
    apply sqrt_pos.mpr
    have h1 : 0 < z (σ 0) := by
      have h2 : 1 ≤ T := le_trans (le_trans (Nat.le_add_left 1 _) (le_max_right _ _)) (le_max_right _ _)
      exact lt_of_lt_of_le Nat.one_pos (le_trans h2 (hlate _))
    exact mul_pos (pow_pos (by exact_mod_cast h1) 2) (l_pos P _)
  have hmin : ∀ i, Lam P z (σ 0) ≤ Lam P z i ∧ Lam P z i ≤ Lam P z (σ 0) + YY P z σ := by
    intro i
    obtain ⟨k, rfl⟩ := σ.surjective i
    have o1 := h.o1
    have o2 := h.o2
    unfold YY
    fin_cases k
    · exact ⟨le_rfl, by show Lam P z (σ 0) ≤ _; linarith⟩
    · exact ⟨o1.le, by show Lam P z (σ 1) ≤ _; linarith⟩
    · exact ⟨(lt_trans o1 o2).le, by show Lam P z (σ 2) ≤ _; linarith⟩
  have hL0 : Lam P z 0 = (n * s0) ^ 2 := by
    rw [mul_pow, hs0, sq_sqrt (l_pos P 0).le]; rfl
  have htns : t ≤ n * s0 := by
    have h1 : t ^ 2 ≤ (n * s0) ^ 2 := by
      rw [htsq, ← hL0]; exact (hmin 0).1
    exact (sq_le_sq₀ htpos.le (by positivity)).mp h1
  have hlogt : log t ≤ 2 * log n := by
    have h1 := log_le_log htpos htns
    rw [log_mul hnpos.ne' hs0pos.ne'] at h1
    linarith
  have hY : YY P z σ ≤ 2 * K * log n := by
    have h1 : (K : ℝ) * log t ≤ K * (2 * log n) := mul_le_mul_of_nonneg_left hlogt (Nat.cast_nonneg _)
    have := hYlog
    nlinarith
  have hdiff : ∀ i, |Lam P z i - Lam P z 0| ≤ 2 * K * log n := by
    intro i
    have h1 := hmin i
    have h2 := hmin 0
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hs0ge : (0.8 : ℝ) ≤ s0 := sqrt_l_ge P 0
  have hdev : ∀ i, |(z i : ℝ) - alpha P i * n| ≤ 4 * K * log n / n := by
    intro i
    set si : ℝ := sqrt (P.l i) with hsi
    have hsige : (0.8 : ℝ) ≤ si := sqrt_l_ge P i
    have hsipos : 0 < si := lt_of_lt_of_le (by norm_num) hsige
    have hLi : Lam P z i = ((z i : ℝ) * si) ^ 2 := by
      rw [mul_pow, hsi, sq_sqrt (l_pos P i).le]; rfl
    have h1 := hdiff i
    rw [hLi, hL0, sq_sub_sq, abs_mul] at h1
    have h2 : n * s0 ≤ |(z i : ℝ) * si + n * s0| := by
      have h3 : 0 ≤ (z i : ℝ) * si := by positivity
      rw [abs_of_nonneg (by positivity)]
      linarith
    have h4 : (n * 0.8) * |(z i : ℝ) * si - n * s0| ≤ 2 * K * log n := by
      have h5 : n * 0.8 ≤ |(z i : ℝ) * si + n * s0| :=
        le_trans (mul_le_mul_of_nonneg_left hs0ge hnpos.le) h2
      exact le_trans (mul_le_mul_of_nonneg_right h5 (abs_nonneg _)) h1
    have h6 : (z i : ℝ) * si - n * s0 = ((z i : ℝ) - alpha P i * n) * si := by
      unfold alpha
      rw [← hs0, ← hsi]
      field_simp
    rw [h6, abs_mul, abs_of_pos hsipos] at h4
    rw [le_div_iff₀ hnpos]
    have h7 : (n * 0.8) * (|(z i : ℝ) - alpha P i * n| * 0.8) ≤ 2 * K * log n :=
      le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hsige (abs_nonneg _)) (by positivity)) h4
    have h8 : 0 ≤ (K : ℝ) * log n := mul_nonneg (Nat.cast_nonneg _) hlogn
    nlinarith
  have htlow : (0.8 : ℝ) * n ≤ t := by
    have h1 : (0.8 * n) ^ 2 ≤ t ^ 2 := by
      have h2 := hmin 0
      have h3 : Lam P z 0 - 2 * K * log n ≤ t ^ 2 := by
        rw [htsq]; linarith [h2.2]
      have h4 : n ^ 2 * 0.69 ≤ Lam P z 0 := mul_le_mul_of_nonneg_left (l_ge P 0) (sq_nonneg _)
      have h5 : (K : ℝ) * log n ≤ K * n :=
        mul_le_mul_of_nonneg_left (log_le_self hnpos.le) (Nat.cast_nonneg _)
      have h6 : 40 * (K : ℝ) * n ≤ n * n := mul_le_mul_of_nonneg_right f3 hnpos.le
      nlinarith
    exact (sq_le_sq₀ (by positivity) htpos.le).mp h1
  refine ⟨hdev, htlow, htns, fun i => ?_⟩
  have h1 := hdev i
  have h2 : 4 * (K : ℝ) * log n / n ≤ 1 / 2 := by
    rw [div_le_iff₀ hnpos]
    linarith
  have h3 : alpha P i * n ≤ n := by
    have := mul_le_mul_of_nonneg_right (alpha_le_one P i) hnpos.le
    linarith
  have h4 : (z i : ℝ) < n + 1 := by
    have := (abs_le.mp (le_trans h1 h2)).2
    linarith
  have h5 : (z i : ℝ) < ((z 0 + 1 : ℕ) : ℝ) := by push_cast; rw [← hn]; exact h4
  exact (Nat.cast_lt.mp h5).le

/-! ### Lemma 6.12: a uniform bound on a ray -/

/-- Two orders that both sort the same numbers strictly are equal. -/
lemma perm_unique (f : Fin 3 → ℝ) (σ τ : Equiv.Perm (Fin 3))
    (s1 : f (σ 0) < f (σ 1)) (s2 : f (σ 1) < f (σ 2))
    (t1 : f (τ 0) < f (τ 1)) (t2 : f (τ 1) < f (τ 2)) : σ = τ := by
  have hs : StrictMono (f ∘ σ) := Fin.strictMono_iff_lt_succ.mpr (by
    intro i; fin_cases i
    · exact s1
    · exact s2)
  have ht : StrictMono (f ∘ τ) := Fin.strictMono_iff_lt_succ.mpr (by
    intro i; fin_cases i
    · exact t1
    · exact t2)
  have hg : StrictMono (fun k => σ.symm (τ k)) := by
    intro i j hij
    have h1 : (f ∘ σ) (σ.symm (τ i)) < (f ∘ σ) (σ.symm (τ j)) := by
      simpa using ht hij
    exact hs.lt_iff_lt.mp h1
  have hid : ∀ k : Fin 3, σ.symm (τ k) = k := by
    have h01 := hg (show (0 : Fin 3) < 1 by decide)
    have h12 := hg (show (1 : Fin 3) < 2 by decide)
    have key : ∀ a b c : Fin 3, a < b → b < c → a = 0 ∧ b = 1 ∧ c = 2 := by decide
    obtain ⟨e0, e1, e2⟩ := key _ _ _ h01 h12
    intro k; fin_cases k
    · exact e0
    · exact e1
    · exact e2
  ext k
  have h := congrArg σ (hid k)
  rw [Equiv.apply_symm_apply] at h
  rw [h]

/-- A finite set of naturals with three elements contains an increasing triple. -/
lemma exists_increasing_three (s : Finset ℕ) (h : 2 < s.card) :
    ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a < b ∧ b < c := by
  have h1 : s.Nonempty := Finset.card_pos.mp (by omega)
  set a := s.min' h1 with ha
  have has : a ∈ s := s.min'_mem h1
  have c2 : 1 < (s.erase a).card := by rw [Finset.card_erase_of_mem has]; omega
  have h2 : (s.erase a).Nonempty := Finset.card_pos.mp (by omega)
  set b := (s.erase a).min' h2 with hb
  have hbs : b ∈ s.erase a := (s.erase a).min'_mem h2
  have c3 : 0 < ((s.erase a).erase b).card := by rw [Finset.card_erase_of_mem hbs]; omega
  obtain ⟨c, hc⟩ := Finset.card_pos.mp c3
  have hcb := Finset.mem_erase.mp hc
  have hbs' := Finset.mem_erase.mp hbs
  refine ⟨a, has, b, hbs'.2, c, (Finset.mem_erase.mp hcb.2).2, ?_, ?_⟩
  · exact lt_of_le_of_ne (s.min'_le b hbs'.2) (Ne.symm hbs'.1)
  · exact lt_of_le_of_ne ((s.erase a).min'_le c hcb.2) (Ne.symm hcb.1)

set_option maxHeartbeats 2000000 in
theorem ray_bound (B : ℕ) : ∃ T : ℕ, ∀ z0 : Fin 3 → ℕ, ∀ D : Finset ℕ,
    (∀ d ∈ D, Late T (fun i => d * z0 i) ∧ Small P B (fun i => d * z0 i)) →
      D.card ≤ 4 * B * (2 * B + 1) ^ 2 := by
  obtain ⟨T1, K, htight⟩ := tight P B
  obtain ⟨T2, C, hC, hlev⟩ := levels P B
  obtain ⟨c0, hc0, K2, htwo⟩ := P.twoLog
  set c4 : ℝ := c0 / 4 ^ K2 with hc4
  have hc4pos : 0 < c4 := by rw [hc4]; positivity
  set E : ℝ := (2 * (2 * K) + 1) / c4 with hE
  have hEpos : 0 < E := by rw [hE]; positivity
  set κ : ℕ := 2 * K * (2 * K2 + 3) with hκ
  have hev : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ log E ≤ log x ∧
      x ^ (6 * K2 + 2 * κ) * exp (-(0.4) * x) < c4 ^ 3 / 12 := by
    have h2 : ∀ᶠ x : ℝ in atTop, log E ≤ log x :=
      tendsto_log_atTop.eventually (eventually_ge_atTop _)
    filter_upwards [eventually_ge_atTop (1:ℝ), h2,
      pow_exp_small (6 * K2 + 2 * κ) (b := 0.4) (ε := c4 ^ 3 / 12) (by norm_num) (by positivity)]
      with x a1 a2 a3
    exact ⟨a1, a2, a3⟩
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  set Tb : ℕ := ⌈E * (max x0 1) ^ (2 * K2 + 2)⌉₊ + ⌈sqrt (P.l 0)⌉₊ + 1 with hTb
  have hCev : ∀ᶠ x : ℝ in atTop, C * log x ≤ x ∧ 1 ≤ x := by
    have h := isLittleO_log_id_atTop.def (c := 1 / (C + 1)) (by positivity)
    filter_upwards [h, eventually_ge_atTop (1 : ℝ)] with x hx hx1
    rw [norm_of_nonneg (log_nonneg hx1), id, norm_of_nonneg (by linarith : (0:ℝ) ≤ x)] at hx
    have hk : (0 : ℝ) < C + 1 := by positivity
    have h2 := mul_le_mul_of_nonneg_left hx hk.le
    have e : (C + 1) * (1 / (C + 1) * x) = x := by field_simp
    have := log_nonneg hx1
    exact ⟨by nlinarith, hx1⟩
  obtain ⟨x1, hx1⟩ := eventually_atTop.mp hCev
  set T : ℕ := max T1 (max T2 (max Tb (⌈x1⌉₊ + 1))) with hT
  refine ⟨T, fun z0 D hD => ?_⟩
  have hsub : ∀ d ∈ D, ∃ v : ℤ × ℤ × ℤ, ∃ σ, Res P B (fun i => d * z0 i) σ v.1 v.2.1 v.2.2 := by
    intro d hd
    obtain ⟨σ, a, b, c, h⟩ := (hD d hd).2
    exact ⟨(a, b, c), σ, h⟩
  choose! v hv using hsub
  set V : Finset (ℤ × ℤ × ℤ) :=
    ((Finset.Icc (-(B:ℤ)) B).erase 0) ×ˢ (Finset.Icc (-(B:ℤ)) B ×ˢ Finset.Icc (-(B:ℤ)) B) with hV
  have hVcard : V.card = 2 * B * (2 * B + 1) ^ 2 := by
    have h0 : (0 : ℤ) ∈ Finset.Icc (-(B:ℤ)) B := by simp
    have h1 : (Finset.Icc (-(B:ℤ)) B).card = 2 * B + 1 := by
      rw [Int.card_Icc]; omega
    rw [hV, Finset.card_product, Finset.card_product, Finset.card_erase_of_mem h0, h1]
    rw [Nat.add_sub_cancel]; ring
  have hmaps : ∀ d ∈ D, v d ∈ V := by
    intro d hd
    obtain ⟨σ, h⟩ := hv d hd
    simp only [hV, Finset.mem_product, Finset.mem_erase, Finset.mem_Icc]
    exact ⟨⟨h.ha, abs_le.mp h.hA⟩, abs_le.mp h.hB, abs_le.mp h.hC⟩
  have hfib : ∀ w ∈ V, (D.filter (fun d => v d = w)).card ≤ 2 := by
    intro w _
    by_contra hcon
    obtain ⟨d1, m1, d2, m2, d3, m3, h12, h23⟩ :=
      exists_increasing_three _ (not_le.mp hcon)
    rw [Finset.mem_filter] at m1 m2 m3
    obtain ⟨σ1, r1⟩ := hv d1 m1.1
    obtain ⟨σ2, r2⟩ := hv d2 m2.1
    obtain ⟨σ3, r3⟩ := hv d3 m3.1
    rw [m1.2] at r1
    rw [m2.2] at r2
    rw [m3.2] at r3
    -- positivity of the levels
    have hTpos : 1 ≤ T := le_trans (le_trans (le_trans (Nat.le_add_left 1 _) (le_max_right _ _))
      (le_max_right _ _)) (le_max_right _ _)
    have hdpos : ∀ d ∈ D, 0 < d := by
      intro d hd
      have h1 := (hD d hd).1 0
      have h2 : 0 < d * z0 0 := lt_of_lt_of_le Nat.one_pos (le_trans hTpos h1)
      exact Nat.pos_of_ne_zero (by rintro rfl; simp at h2)
    have hd1 := hdpos d1 m1.1
    have hd2 := hdpos d2 m2.1
    have hd3 := hdpos d3 m3.1
    -- the periods of z0
    have hLam : ∀ (d : ℕ) (i : Fin 3), Lam P (fun i => d * z0 i) i = (d:ℝ) ^ 2 * Lam P z0 i := by
      intro d i; unfold Lam; push_cast; ring
    have hord : ∀ (d : ℕ) (σ : Equiv.Perm (Fin 3)) (a b c : ℤ), 0 < d →
        Res P B (fun i => d * z0 i) σ a b c →
        Lam P z0 (σ 0) < Lam P z0 (σ 1) ∧ Lam P z0 (σ 1) < Lam P z0 (σ 2) := by
      intro d σ a b c hd r
      have hd2' : (0:ℝ) < (d:ℝ) ^ 2 := pow_pos (by exact_mod_cast hd) 2
      have o1 := r.o1
      have o2 := r.o2
      rw [hLam, hLam] at o1 o2
      exact ⟨lt_of_mul_lt_mul_left o1 hd2'.le, lt_of_mul_lt_mul_left o2 hd2'.le⟩
    obtain ⟨u1, u2⟩ := hord d1 σ1 _ _ _ hd1 r1
    have e2 : σ2 = σ1 := by
      obtain ⟨s1, s2⟩ := hord d2 σ2 _ _ _ hd2 r2
      exact perm_unique _ _ _ s1 s2 u1 u2
    have e3 : σ3 = σ1 := by
      obtain ⟨s1, s2⟩ := hord d3 σ3 _ _ _ hd3 r3
      exact perm_unique _ _ _ s1 s2 u1 u2
    rw [e2] at r2
    rw [e3] at r3
    set σ := σ1 with hσ
    set U : ℝ := Lam P z0 (σ 1) - Lam P z0 (σ 0) with hU
    set W : ℝ := Lam P z0 (σ 2) - Lam P z0 (σ 0) with hW
    have hUpos : 0 < U := by rw [hU]; linarith
    have hUW : U < W := by rw [hU, hW]; linarith
    have hWpos : 0 < W := lt_trans hUpos hUW
    have hX : ∀ d : ℕ, XX P (fun i => d * z0 i) σ = U * (d:ℝ) ^ 2 := by
      intro d; unfold XX; rw [hLam, hLam, hU]; ring
    have hY : ∀ d : ℕ, YY P (fun i => d * z0 i) σ = W * (d:ℝ) ^ 2 := by
      intro d; unfold YY; rw [hLam, hLam, hW]; ring
    have hlate : ∀ d ∈ D, Late T1 (fun i => d * z0 i) ∧ Late T2 (fun i => d * z0 i) := by
      intro d hd
      have h := (hD d hd).1
      exact ⟨fun i => le_trans (le_max_left _ _) (h i),
        fun i => le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (h i)⟩
    -- facts about each member
    have hmem : ∀ d ∈ D, ∀ a b c : ℤ, Res P B (fun i => d * z0 i) σ a b c →
        (0.8 : ℝ) * ((d:ℝ) * z0 0) ≤ tt P (fun i => d * z0 i) σ ∧
        tt P (fun i => d * z0 i) σ ≤ ((d:ℝ) * z0 0) * sqrt (P.l 0) ∧
        (∀ i, z0 i ≤ 2 * z0 0) ∧
        W * (d:ℝ) ^ 2 ≤ K * log (tt P (fun i => d * z0 i) σ) ∧ 1 ≤ z0 0 := by
      intro d hd a b c r
      obtain ⟨-, -, -, hYl⟩ := htight _ σ a b c (hlate d hd).1 r
      obtain ⟨hdev, hlow, hup, -⟩ := hlev _ σ a b c (hlate d hd).2 r
      have hdp := hdpos d hd
      have hz00 : 1 ≤ z0 0 := by
        have h1 := (hD d hd).1 0
        have h2 : 0 < d * z0 0 := lt_of_lt_of_le Nat.one_pos (le_trans hTpos h1)
        exact Nat.pos_of_ne_zero (by intro h0; rw [h0] at h2; simp at h2)
      have hcast : (((d * z0 0 : ℕ)) : ℝ) = (d:ℝ) * z0 0 := by push_cast; ring
      rw [hcast] at hlow hup
      refine ⟨hlow, hup, ?_, ?_, hz00⟩
      · intro i
        have hbig : x1 ≤ (d:ℝ) * z0 0 := by
          have h1 : x1 ≤ (⌈x1⌉₊ : ℝ) := Nat.le_ceil _
          have h2 : ⌈x1⌉₊ + 1 ≤ T := le_trans (le_trans (le_trans (le_max_right _ _)
            (le_max_right _ _)) (le_max_right _ _)) le_rfl
          have h3 : ⌈x1⌉₊ + 1 ≤ d * z0 0 := le_trans h2 ((hD d hd).1 0)
          have h4 : (⌈x1⌉₊ : ℝ) + 1 ≤ (d:ℝ) * z0 0 := by exact_mod_cast h3
          linarith
        obtain ⟨g1, g2⟩ := hx1 _ hbig
        have hi := hdev i
        rw [hcast] at hi
        have hpos : (0:ℝ) < (d:ℝ) * z0 0 := lt_of_lt_of_le one_pos g2
        have h5 : C * log ((d:ℝ) * z0 0) / ((d:ℝ) * z0 0) ≤ 1 := by
          rw [div_le_one hpos]; exact g1
        have h6 := (abs_le.mp (le_trans hi h5)).2
        have h7 : alpha P i * ((d:ℝ) * z0 0) ≤ (d:ℝ) * z0 0 := by
          have := mul_le_mul_of_nonneg_right (alpha_le_one P i) hpos.le
          linarith
        have h8 : (((d * z0 i : ℕ)) : ℝ) ≤ (d:ℝ) * z0 0 + 1 := by linarith
        have h9 : d * z0 i ≤ d * z0 0 + 1 := by exact_mod_cast h8
        have h10 : d * z0 i ≤ d * (2 * z0 0) := by
          have h11 : 1 ≤ d * z0 0 := Nat.mul_le_mul hdp hz00
          have e : d * (2 * z0 0) = d * z0 0 + d * z0 0 := by ring
          omega
        exact Nat.le_of_mul_le_mul_left h10 hdp
      · rw [← hY d]; exact hYl
    obtain ⟨low1, up1, hz, y1, hz00⟩ := hmem d1 m1.1 _ _ _ r1
    obtain ⟨low2, up2, -, y2, -⟩ := hmem d2 m2.1 _ _ _ r2
    obtain ⟨low3, up3, -, y3, -⟩ := hmem d3 m3.1 _ _ _ r3
    set n0 : ℝ := (z0 0 : ℝ) with hn0
    have hn01 : (1:ℝ) ≤ n0 := by rw [hn0]; exact_mod_cast hz00
    have hn0pos : 0 < n0 := lt_of_lt_of_le one_pos hn01
    have hlog0 : 0 ≤ log n0 := log_nonneg hn01
    -- lower bounds from the linear forms in two logarithms
    have hsq : ∀ i, |((((z0 i : ℤ)) ^ 2 : ℤ) : ℝ)| ≤ 4 * n0 ^ 2 := by
      intro i
      have h1 : (z0 i : ℝ) ≤ 2 * n0 := by rw [hn0]; exact_mod_cast hz i
      have h2 : (z0 i : ℝ) ^ 2 ≤ (2 * n0) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
      push_cast
      rw [abs_of_nonneg (sq_nonneg _)]
      nlinarith
    have hz0pos : ∀ i, 0 < z0 i := by
      intro i
      have h1 := (hD d1 m1.1).1 i
      have h2 : 0 < d1 * z0 i := lt_of_lt_of_le Nat.one_pos (le_trans hTpos h1)
      exact Nat.pos_of_ne_zero (by intro h0; rw [h0] at h2; simp at h2)
    have hpair : ∀ i j : Fin 3, i ≠ j → c4 / n0 ^ (2 * K2) ≤ |Lam P z0 i - Lam P z0 j| := by
      intro i j hij
      have hne : (((z0 i : ℤ)) ^ 2) ≠ 0 :=
        pow_ne_zero 2 (by exact_mod_cast (hz0pos i).ne')
      have h := htwo i j hij _ _ (Or.inl hne) (4 * n0 ^ 2) (hsq i) (hsq j)
      have e : c4 / n0 ^ (2 * K2) = c0 / (4 * n0 ^ 2) ^ K2 := by
        rw [hc4, mul_pow, ← pow_mul, div_div]
      rw [e]
      unfold Lam
      push_cast at h
      exact h
    have hσne : ∀ i j : Fin 3, i ≠ j → σ i ≠ σ j := fun i j h hc => h (σ.injective hc)
    have hUlow : c4 / n0 ^ (2 * K2) ≤ U := by
      have h := hpair (σ 1) (σ 0) (hσne 1 0 (by decide))
      rwa [← hU, abs_of_pos hUpos] at h
    have hWUlow : c4 / n0 ^ (2 * K2) ≤ W - U := by
      have h := hpair (σ 2) (σ 1) (hσne 2 1 (by decide))
      have e : Lam P z0 (σ 2) - Lam P z0 (σ 1) = W - U := by rw [hU, hW]; ring
      rw [e, abs_of_pos (by linarith)] at h
      exact h
    have hWlow : c4 / n0 ^ (2 * K2) ≤ W := le_trans hUlow hUW.le
    -- bound for the multipliers
    have ht3pos : 0 < tt P (fun i => d3 * z0 i) σ := by
      have h1 : (0:ℝ) < (d3:ℝ) * n0 := mul_pos (by exact_mod_cast hd3) hn0pos
      exact lt_of_lt_of_le (mul_pos (by norm_num) h1) low3
    set s0 : ℝ := sqrt (P.l 0) with hs0
    have hs0pos : 0 < s0 := sqrt_pos.mpr (l_pos P 0)
    have hd3r : (1:ℝ) ≤ (d3:ℝ) := by exact_mod_cast hd3
    have hd3n : (1:ℝ) ≤ (d3:ℝ) * n0 := by nlinarith
    have ht3s : tt P (fun i => d3 * z0 i) σ ≤ ((d3:ℝ) * n0) * s0 := up3
    have hs0n : s0 ≤ (d3:ℝ) * n0 := by
      have h1 : s0 ≤ (⌈s0⌉₊ : ℝ) := Nat.le_ceil _
      have h2 : ⌈s0⌉₊ ≤ Tb := by rw [hTb]; omega
      have h3 : Tb ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
      have h4 : ⌈s0⌉₊ ≤ d3 * z0 0 := le_trans (le_trans h2 h3) ((hD d3 m3.1).1 0)
      have h5 : (⌈s0⌉₊ : ℝ) ≤ (d3:ℝ) * n0 := by rw [hn0]; exact_mod_cast h4
      linarith
    have hd3npos : (0:ℝ) < (d3:ℝ) * n0 := lt_of_lt_of_le one_pos hd3n
    have hlogt3 : log (tt P (fun i => d3 * z0 i) σ) ≤ 2 * log ((d3:ℝ) * n0) := by
      have h1 := log_le_log ht3pos ht3s
      rw [log_mul hd3npos.ne' hs0pos.ne'] at h1
      have h2 := log_le_log hs0pos hs0n
      linarith
    have hK0 : (0:ℝ) ≤ (K:ℝ) := Nat.cast_nonneg _
    have hWd : W * (d3:ℝ) ^ 2 ≤ K * (2 * log ((d3:ℝ) * n0)) :=
      le_trans y3 (mul_le_mul_of_nonneg_left hlogt3 hK0)
    have hd3E : (d3:ℝ) ≤ E * n0 ^ (2 * K2 + 1) := by
      have h1 : W * (d3:ℝ) ^ 2 ≤ K * (2 * ((d3:ℝ) * n0)) :=
        le_trans hWd (mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (log_le_self hd3npos.le) (by norm_num)) hK0)
      have h2 : c4 / n0 ^ (2 * K2) * (d3:ℝ) ^ 2 ≤ K * (2 * ((d3:ℝ) * n0)) :=
        le_trans (mul_le_mul_of_nonneg_right hWlow (sq_nonneg _)) h1
      have hpk : (0:ℝ) < n0 ^ (2 * K2) := pow_pos hn0pos _
      have h3 : c4 * (d3:ℝ) ^ 2 ≤ (2 * K * ((d3:ℝ) * n0)) * n0 ^ (2 * K2) := by
        have h4 := mul_le_mul_of_nonneg_right h2 hpk.le
        have e : c4 / n0 ^ (2 * K2) * (d3:ℝ) ^ 2 * n0 ^ (2 * K2) = c4 * (d3:ℝ) ^ 2 := by
          field_simp
        rw [e] at h4
        linarith
      have h5 : c4 * (d3:ℝ) ≤ 2 * K * n0 ^ (2 * K2 + 1) := by
        have hd3p : (0:ℝ) < (d3:ℝ) := lt_of_lt_of_le one_pos hd3r
        have e1 : c4 * (d3:ℝ) ^ 2 = (c4 * d3) * d3 := by ring
        have e2 : (2 * K * ((d3:ℝ) * n0)) * n0 ^ (2 * K2) = (2 * K * n0 ^ (2 * K2 + 1)) * d3 := by
          rw [pow_succ]; ring
        rw [e1, e2] at h3
        exact le_of_mul_le_mul_right h3 hd3p
      have h6 : E * n0 ^ (2 * K2 + 1) = ((2 * (2 * K) + 1) * n0 ^ (2 * K2 + 1)) / c4 := by
        rw [hE]; ring
      rw [h6, le_div_iff₀ hc4pos, mul_comm]
      refine le_trans h5 (mul_le_mul_of_nonneg_right ?_ (pow_nonneg hn0pos.le _))
      linarith
    have hd3nE : (d3:ℝ) * n0 ≤ E * n0 ^ (2 * K2 + 2) := by
      have h1 := mul_le_mul_of_nonneg_right hd3E hn0pos.le
      have e : E * n0 ^ (2 * K2 + 1) * n0 = E * n0 ^ (2 * K2 + 2) := by
        rw [show 2 * K2 + 2 = (2 * K2 + 1) + 1 by ring, pow_succ n0 (2 * K2 + 1)]; ring
      rwa [e] at h1
    have hn0x : x0 ≤ n0 := by
      have h1 : E * (max x0 1) ^ (2 * K2 + 2) ≤ (⌈E * (max x0 1) ^ (2 * K2 + 2)⌉₊ : ℝ) :=
        Nat.le_ceil _
      have h2 : ⌈E * (max x0 1) ^ (2 * K2 + 2)⌉₊ + 1 ≤ Tb := by rw [hTb]; omega
      have h3 : Tb ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
      have h4 : ⌈E * (max x0 1) ^ (2 * K2 + 2)⌉₊ + 1 ≤ d3 * z0 0 :=
        le_trans (le_trans h2 h3) ((hD d3 m3.1).1 0)
      have h5 : (⌈E * (max x0 1) ^ (2 * K2 + 2)⌉₊ : ℝ) + 1 ≤ (d3:ℝ) * n0 := by
        rw [hn0]; exact_mod_cast h4
      have h6 : E * (max x0 1) ^ (2 * K2 + 2) < E * n0 ^ (2 * K2 + 2) := by linarith
      have h7 := lt_of_mul_lt_mul_left h6 hEpos.le
      have h8 : max x0 1 < n0 := lt_of_pow_lt_pow_left₀ _ hn0pos.le h7
      exact le_trans (le_max_left _ _) h8.le
    obtain ⟨-, g2, g3⟩ := hx0 n0 hn0x
    have hWκ : W * (d3:ℝ) ^ 2 ≤ κ * log n0 := by
      have h1 : log ((d3:ℝ) * n0) ≤ (2 * K2 + 3) * log n0 := by
        have h2 := log_le_log hd3npos hd3nE
        rw [log_mul hEpos.ne' (pow_ne_zero _ hn0pos.ne'), log_pow] at h2
        push_cast at h2
        linarith
      have h3 : (K:ℝ) * (2 * log ((d3:ℝ) * n0)) ≤ K * (2 * ((2 * K2 + 3) * log n0)) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h1 (by norm_num)) hK0
      have e : (κ:ℝ) * log n0 = K * (2 * ((2 * K2 + 3) * log n0)) := by
        rw [hκ]; push_cast; ring
      rw [e]
      exact le_trans hWd h3
    -- the near-resonance at the three members
    have hF : ∀ d ∈ D, 0 < d → ∀ a b c : ℤ, Res P B (fun i => d * z0 i) σ a b c →
        (0.8 : ℝ) * ((d:ℝ) * n0) ≤ tt P (fun i => d * z0 i) σ →
        |(a:ℝ) + b * exp (-(U * (d:ℝ) ^ 2)) + c * exp (-(W * (d:ℝ) ^ 2))| ≤ exp (-(0.4) * n0) := by
      intro d _ hdp a b c r hlow
      have h := r.near
      rw [hX, hY] at h
      refine le_trans h.le (exp_le_exp.mpr ?_)
      have h1 : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hdp
      have h2 : n0 ≤ (d:ℝ) * n0 := le_mul_of_one_le_left hn0pos.le h1
      linarith
    have F1 := hF d1 m1.1 hd1 _ _ _ r1 low1
    have F2 := hF d2 m2.1 hd2 _ _ _ r2 low2
    have F3 := hF d3 m3.1 hd3 _ _ _ r3 low3
    have ha1 : (1:ℝ) ≤ |((w.1 : ℤ) : ℝ)| := by exact_mod_cast Int.one_le_abs r1.ha
    have hsep : ∀ a b : ℕ, a < b → (a:ℝ) ^ 2 + 1 ≤ (b:ℝ) ^ 2 := by
      intro a b h
      have h1 : a ^ 2 + 1 ≤ b ^ 2 := Nat.succ_le_of_lt (Nat.pow_lt_pow_left h two_ne_zero)
      exact_mod_cast h1
    refine ThreePrimesRaysM17.no_three_small hUpos hUW ha1 (sq_nonneg (d1:ℝ))
      (hsep _ _ h12) (hsep _ _ h23) F1 F2 F3 ?_
    have hWd2 : W * (d2:ℝ) ^ 2 ≤ κ * log n0 := by
      refine le_trans (mul_le_mul_of_nonneg_left ?_ hWpos.le) hWκ
      exact le_trans (by linarith [hsep _ _ h23]) le_rfl
    have hUd3 : U * (d3:ℝ) ^ 2 ≤ κ * log n0 :=
      le_trans (mul_le_mul_of_nonneg_right hUW.le (sq_nonneg _)) hWκ
    have hexp : (n0 ^ (2 * κ))⁻¹ ≤ exp (-(W * (d2:ℝ) ^ 2 + U * (d3:ℝ) ^ 2)) := by
      have e : (n0 ^ (2 * κ))⁻¹ = exp (-(((2 * κ : ℕ) : ℝ) * log n0)) := by
        rw [exp_neg, exp_nat_mul, exp_log hn0pos]
      rw [e]
      refine exp_le_exp.mpr ?_
      push_cast
      linarith
    have hprod : (c4 / n0 ^ (2 * K2)) ^ 3 ≤ U * W * (W - U) := by
      have h0 : (0:ℝ) ≤ c4 / n0 ^ (2 * K2) := (div_pos hc4pos (pow_pos hn0pos _)).le
      have e : (c4 / n0 ^ (2 * K2)) ^ 3
          = c4 / n0 ^ (2 * K2) * (c4 / n0 ^ (2 * K2)) * (c4 / n0 ^ (2 * K2)) := by ring
      rw [e]
      exact mul_le_mul (mul_le_mul hUlow hWlow h0 hUpos.le) hWUlow h0 (mul_pos hUpos hWpos).le
    have hlow : (c4 / n0 ^ (2 * K2)) ^ 3 / 2 * (n0 ^ (2 * κ))⁻¹
        ≤ U * W * (W - U) / 2 * exp (-(W * (d2:ℝ) ^ 2 + U * (d3:ℝ) ^ 2)) :=
      mul_le_mul (by linarith) hexp (inv_nonneg.mpr (pow_nonneg hn0pos.le _))
        (by have := mul_pos (mul_pos hUpos hWpos) (sub_pos.mpr hUW); linarith)
    refine lt_of_lt_of_le ?_ hlow
    have hpow : (0:ℝ) < n0 ^ (6 * K2 + 2 * κ) := pow_pos hn0pos _
    have e : (c4 / n0 ^ (2 * K2)) ^ 3 / 2 * (n0 ^ (2 * κ))⁻¹
        = (c4 ^ 3 / 2) / n0 ^ (6 * K2 + 2 * κ) := by
      rw [pow_add, show 6 * K2 = 2 * K2 * 3 by ring, pow_mul n0 (2 * K2) 3, div_pow]
      field_simp
    rw [e, lt_div_iff₀ hpow]
    have h := g3
    linarith
  have h := Finset.card_le_mul_card_image_of_maps_to hmaps 2 hfib
  rw [hVcard] at h
  linarith

end ThreePrimesCountsM18
