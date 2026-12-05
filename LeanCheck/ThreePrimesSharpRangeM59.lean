import LeanCheck.ThreePrimesAllModuliM55

/-!
# ThreePrimesSharpRangeM59: a larger constant for moduli up to `p^(c₀ N^(3/2))`

`sqrt_decay_sharp`: if `c₀ > 0` and `c₀^2 < 2 log(1/ρ) / log(1/r)`, the residues of the ball are
within `C e^(-c √N)` of uniform for all `q` prime to `p` with `log_p q ≤ c₀ N^(3/2)`.  This
enlarges the range of `ThreePrimesAllModuliM55` (`c₀^2 < 2 log(1/ρ) / (5 log(1/r))`).  The
parameters of the proof do not depend on `q`; this form was proposed by ChatGPT on
4 December 2026.  No `sorry`, no new axiom.
-/

namespace ThreePrimesSharpRangeM59

open Finset Real Filter ThreePrimesAllBlocksM54 ThreePrimesAllModuliM55

lemma prod_T (p n k : ℕ) :
    (∏ j ∈ Ioc n (n + k), T p j) * p ^ (n ^ 2) = p ^ ((n + k) ^ 2) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have e1 : n + (k + 1) = (n + k) + 1 := by omega
    rw [e1, prod_Ioc_succ_top (by omega : n ≤ n + k), mul_right_comm, ih, ← Q_succ, Q_mul_T]

variable {r ρ : ℝ} {p : ℕ}

theorem sqrt_decay_sharp (P : Params r p ρ) (c0 : ℝ) (hc0 : 0 < c0)
    (hcond : c0 ^ 2 < 2 * log (1 / ρ) / log (1 / r)) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ (θ : ℕ → ℝ), Block θ r p ρ → ∀ (N q : ℕ) [NeZero q],
      Nat.Coprime p q → logb p q ≤ c0 * (N : ℝ) ^ (3 / 2 : ℝ) →
        E (ball θ r p N) q ≤ C * exp (-c * √N) := by
  have hp0 : (0 : ℝ) < p := lt_trans one_pos P.one_lt_p
  have hp1 : (1 : ℝ) ≤ p := P.one_lt_p.le
  have hlogp : 0 < log p := log_pos P.one_lt_p
  have hr1 : r < 1 := lt_trans P.lt_half (by norm_num)
  set a := -log ρ with ha
  have ha0 : 0 < a := neg_pos.mpr (log_neg P.rho_pos P.rho_lt)
  set b := -log r with hb
  have hb0 : 0 < b := neg_pos.mpr (log_neg P.pos hr1)
  have hcond' : c0 ^ 2 * b < 2 * a := by
    have h1 : log (1 / ρ) = a := by rw [ha, one_div, log_inv]
    have h2 : log (1 / r) = b := by rw [hb, one_div, log_inv]
    rw [h1, h2, lt_div_iff₀ hb0] at hcond
    exact hcond
  set c2 := a / (2 * c0) - b * c0 / 4 with hc2
  have hc20 : 0 < c2 := by
    have e1 : c2 = (2 * a - c0 ^ 2 * b) / (4 * c0) := by
      rw [hc2]
      field_simp
      ring
    rw [e1]
    exact div_pos (by linarith) (by positivity)
  set c := min c2 (log p) with hc
  have hc0' : 0 < c := lt_min hc20 hlogp
  set K0 : ℝ := (1 / (2 * c0) + c0 / 2) / c0 + c0 ^ 2 + 3 with hK0
  set C3 := 8 / r + exp (a * (K0 + 1) + b * (c0 ^ 2 + 2) / 2) * Real.sqrt 2 with hC3
  have hC30 : 0 < C3 := by
    have h8 : 0 < 8 / r := div_pos (by norm_num) P.pos
    have : 0 ≤ exp (a * (K0 + 1) + b * (c0 ^ 2 + 2) / 2) * Real.sqrt 2 :=
      mul_nonneg (exp_pos _).le (Real.sqrt_nonneg _)
    linarith
  set S0 : ℝ := 1 + (c0 + 2 * c0 ^ 2 + 6) + (c0 ^ 2 + 2) * (c0 + c0 ^ 2 + 2) with hS0
  have hsqrt : Tendsto (fun N : ℕ => √(N : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have hev : ∀ᶠ N : ℕ in atTop, (∀ j, (N + 1) / 2 < j → 2 ≤ r * (T p j : ℝ)) ∧
      S0 ≤ √(N : ℝ) := by
    filter_upwards [P.eventually_long, hsqrt.eventually_ge_atTop S0] with N h1 h2
    exact ⟨h1, h2⟩
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp hev
  refine ⟨max C3 (2 * exp (c * N0)), c, lt_max_of_lt_left hC30, hc0', fun θ B N q _ hcop hq => ?_⟩
  have hsqN : √(N : ℝ) ≤ N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · simp [h]
    · have h1 : (1 : ℝ) ≤ N := by exact_mod_cast h
      rw [Real.sqrt_le_left (by positivity)]
      nlinarith
  refine Block.all_N (f := fun N' => E (ball θ r p N) q) C3 c hC30 hc0' N0 N (E_le_two _ _)
    (√(N : ℝ)) (fun h => le_trans hsqN (by exact_mod_cast h.le)) (fun hN => ?_)
  obtain ⟨hlong, hs⟩ := hN0 N hN
  set s := √(N : ℝ) with hsdef
  have hss : s ^ 2 = N := Real.sq_sqrt (Nat.cast_nonneg _)
  have hc02 : 0 ≤ c0 ^ 2 := sq_nonneg _
  have hX : 0 ≤ (c0 ^ 2 + 2) * (c0 + c0 ^ 2 + 2) :=
    mul_nonneg (by linarith) (by linarith)
  have hs1 : 1 ≤ s := by
    rw [hS0] at hs
    linarith
  have hsA : c0 + 2 * c0 ^ 2 + 6 ≤ s := by
    rw [hS0] at hs
    linarith
  have hsB : (c0 ^ 2 + 2) * (c0 + c0 ^ 2 + 2) ≤ s := by
    rw [hS0] at hs
    linarith
  have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
  have hN0r : (0 : ℝ) < N := by
    rw [← hss]
    positivity
  set g := ⌈c0 * s⌉₊ with hg
  set k := ⌈c0 / 2 * s + c0 ^ 2 + 1⌉₊ with hk
  have hg1 : 1 ≤ g := Nat.one_le_iff_ne_zero.mpr (by
    rw [hg]
    exact (Nat.ceil_pos.mpr (mul_pos hc0 hs0)).ne')
  have hglow : c0 * s ≤ g := Nat.le_ceil _
  have hgup : (g : ℝ) < c0 * s + 1 := Nat.ceil_lt_add_one (mul_nonneg hc0.le hs0.le)
  have hklow : c0 / 2 * s + c0 ^ 2 + 1 ≤ k := Nat.le_ceil _
  have hkup : (k : ℝ) < c0 / 2 * s + c0 ^ 2 + 1 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hksmall : 2 * (k : ℝ) + 2 ≤ N := by
    have h1 : (c0 + 2 * c0 ^ 2 + 6) * s ≤ s * s := mul_le_mul_of_nonneg_right hsA hs0.le
    have h2 : 2 * c0 ^ 2 + 6 ≤ (2 * c0 ^ 2 + 6) * s := le_mul_of_one_le_right (by linarith) hs1
    have h3 : s * s = N := by rw [← hss]; ring
    have e : (c0 + 2 * c0 ^ 2 + 6) * s = c0 * s + (2 * c0 ^ 2 + 6) * s := by ring
    linarith
  have hksmalln : 2 * k + 2 ≤ N := by exact_mod_cast hksmall
  set m := (N + 1) / 2 with hm
  have hmk : m + k ≤ N := by omega
  have h2m : N ≤ 2 * m := by omega
  -- `log_p q ≤ c0 s N`
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hM32 : logb p q ≤ c0 * (s * N) := by
    have e1 : (N : ℝ) ^ (3 / 2 : ℝ) = s * N := by
      rw [show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, rpow_add hN0r, rpow_one, hsdef,
        Real.sqrt_eq_rpow]
    rwa [e1] at hq
  have hqpow : ∀ n : ℕ, c0 * (s * N) ≤ (n : ℝ) → q ≤ p ^ n := by
    intro n hn
    have h1 : (q : ℝ) ≤ (p : ℝ) ^ n := by
      rw [← rpow_logb hp0 P.one_lt_p.ne' hq0, ← rpow_natCast]
      exact rpow_le_rpow_of_exponent_le hp1 (le_trans hM32 hn)
    exact_mod_cast h1
  have hsize : q ≤ 2 * p ^ (g * (2 * m + g)) := by
    have h1 : q ≤ p ^ (g * (2 * m + g)) := by
      refine hqpow _ ?_
      have h2 : g * N ≤ g * (2 * m + g) := Nat.mul_le_mul_left _ (by omega)
      have h3 : (g : ℝ) * N ≤ ((g * (2 * m + g) : ℕ) : ℝ) := by exact_mod_cast h2
      have h4 := mul_le_mul_of_nonneg_right hglow hN0r.le
      have e : c0 * s * N = c0 * (s * N) := by ring
      linarith
    omega
  -- the top blocks
  have htop : ∀ j ∈ Ioc (N - k) N, 2 ≤ r * (T p j : ℝ) := fun j hj => hlong j (by
    rw [mem_Ioc] at hj
    omega)
  have hcard : (Ioc (N - k) N).card = k := by
    rw [Nat.card_Ioc]
    omega
  set Pr := ∏ j ∈ Ioc (N - k) N, (T p j : ℝ) with hPr
  have hP0 : 0 < Pr := prod_pos (fun j _ => by exact_mod_cast T_pos P.p_pos)
  have hrk : 0 < r ^ k := pow_pos P.pos _
  have hL : r ^ k * Pr ≤ ∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ) := by
    have := B.prod_J_ge (θ := θ) _ htop
    rwa [hcard] at this
  have hqP : (q : ℝ) ≤ Pr := by
    have hkN : k ≤ N := by omega
    set d := N - k with hd
    have hNd : N = d + k := by omega
    have h1 := prod_T p d k
    rw [← hNd] at h1
    have h2 : ∏ j ∈ Ioc d N, T p j = p ^ (k * (2 * d + k)) := by
      have h3 : p ^ (N ^ 2) = p ^ (k * (2 * d + k)) * p ^ (d ^ 2) := by
        rw [← pow_add]
        congr 1
        rw [hNd]
        ring
      exact Nat.eq_of_mul_eq_mul_right (pow_pos P.p_pos _) (by rw [h1, h3])
    have h4 : q ≤ p ^ (k * (2 * d + k)) := by
      refine hqpow _ ?_
      have hkr : ((k * (2 * d + k) : ℕ) : ℝ) = 2 * (N : ℝ) * k - (k : ℝ) ^ 2 := by
        have : (N : ℝ) = (d : ℝ) + k := by exact_mod_cast hNd
        rw [this]
        push_cast
        ring
      rw [hkr]
      have h5 : (k : ℝ) ^ 2 ≤ 2 * (c0 ^ 2 + 1) * N := by
        have h6 : (k : ℝ) ≤ c0 / 2 * s + (c0 ^ 2 + 2) := by linarith
        have h7 := pow_le_pow_left₀ (Nat.cast_nonneg k) h6 2
        have e1 : (c0 / 2 * s + (c0 ^ 2 + 2)) ^ 2
            = c0 ^ 2 / 4 * s ^ 2 + (c0 ^ 2 + 2) * (c0 * s + (c0 ^ 2 + 2)) := by ring
        have h8 : (c0 ^ 2 + 2) * (c0 * s + (c0 ^ 2 + 2)) ≤ s ^ 2 := by
          have h9 : (c0 ^ 2 + 2) * (c0 * s + (c0 ^ 2 + 2))
              ≤ (c0 ^ 2 + 2) * ((c0 + c0 ^ 2 + 2) * s) := by
            refine mul_le_mul_of_nonneg_left ?_ (by linarith)
            have := le_mul_of_one_le_right (show 0 ≤ c0 ^ 2 + 2 by linarith) hs1
            have e : (c0 + c0 ^ 2 + 2) * s = c0 * s + (c0 ^ 2 + 2) * s := by ring
            linarith
          have h10 := mul_le_mul_of_nonneg_right hsB hs0.le
          have e2 : (c0 ^ 2 + 2) * ((c0 + c0 ^ 2 + 2) * s)
              = (c0 ^ 2 + 2) * (c0 + c0 ^ 2 + 2) * s := by ring
          have e3 : s * s = s ^ 2 := by ring
          linarith
        rw [e1] at h7
        rw [← hss]
        have h11 : c0 ^ 2 / 4 * s ^ 2 + s ^ 2 ≤ 2 * (c0 ^ 2 + 1) * s ^ 2 := by
          have h12 : (c0 ^ 2 / 4 + 1) * s ^ 2 ≤ (2 * (c0 ^ 2 + 1)) * s ^ 2 :=
            mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
          have e4 : (c0 ^ 2 / 4 + 1) * s ^ 2 = c0 ^ 2 / 4 * s ^ 2 + s ^ 2 := by ring
          linarith
        linarith
      have h13 : 2 * (N : ℝ) * (c0 / 2 * s + c0 ^ 2 + 1) ≤ 2 * (N : ℝ) * k :=
        mul_le_mul_of_nonneg_left hklow (by positivity)
      have e5 : 2 * (N : ℝ) * (c0 / 2 * s + c0 ^ 2 + 1)
          = c0 * (s * N) + 2 * (c0 ^ 2 + 1) * N := by ring
      linarith
    have h14 : Pr = ((∏ j ∈ Ioc d N, T p j : ℕ) : ℝ) := by
      rw [hPr]
      push_cast
      rfl
    rw [h14, h2]
    exact_mod_cast h4
  have hV : (Pr + q) / (∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ)) ≤ (r ^ k)⁻¹ * 2 := by
    have h2 : (Pr + q) / (∏ j ∈ Ioc (N - k) N, ((J θ r p j).card : ℝ))
        ≤ (2 * Pr) / (r ^ k * Pr) := by
      refine div_le_div₀ (by positivity) ?_ (mul_pos hrk hP0) hL
      linarith
    refine le_trans h2 (le_of_eq ?_)
    rw [mul_div_mul_right _ _ hP0.ne', div_eq_inv_mul]
  have hmain := B.main_bound N q k g hcop hg1 hmk hlong hsize _ hV
  -- the number of runs
  set G := (N - k - m) / g with hG
  have hGlow : s / (2 * c0) - K0 - 1 ≤ (G : ℝ) := by
    have h1 : N - k - m < g * (G + 1) := Nat.lt_mul_div_succ _ hg1
    have h2 : N < 2 * (g * (G + 1)) + 2 * k + 1 := by omega
    have h3 : (N : ℝ) < 2 * ((g : ℝ) * ((G : ℝ) + 1)) + 2 * k + 1 := by exact_mod_cast h2
    have h4 : (g : ℝ) * ((G : ℝ) + 1) ≤ (c0 * s + 1) * ((G : ℝ) + 1) :=
      mul_le_mul_of_nonneg_right hgup.le (by positivity)
    have h5 : (s / (2 * c0) - K0) * (c0 * s + 1) < ((G : ℝ) + 1) * (c0 * s + 1) := by
      have e1 : (s / (2 * c0) - K0) * (c0 * s + 1)
          = s ^ 2 / 2 + s / (2 * c0) - K0 * c0 * s - K0 := by
        field_simp
        ring
      have e2 : K0 * c0 = 1 / (2 * c0) + c0 / 2 + (c0 ^ 2 + 3) * c0 := by
        rw [hK0]
        field_simp
        ring
      have e3 : K0 * c0 * s = s / (2 * c0) + c0 / 2 * s + (c0 ^ 2 + 3) * c0 * s := by
        rw [e2]
        ring
      have h6 : 0 ≤ (c0 ^ 2 + 3) * c0 * s :=
        mul_nonneg (mul_nonneg (by linarith) hc0.le) hs0.le
      have h7 : c0 ^ 2 + 3 ≤ K0 := by
        have : 0 ≤ (1 / (2 * c0) + c0 / 2) / c0 := by positivity
        rw [hK0]
        linarith
      have e4 : ((G : ℝ) + 1) * (c0 * s + 1) = (c0 * s + 1) * ((G : ℝ) + 1) := by ring
      rw [e1, e4, e3, hss]
      linarith
    have h8 := lt_of_mul_lt_mul_right h5 (by positivity : (0 : ℝ) ≤ c0 * s + 1)
    linarith
  have htail : ρ ^ G * Real.sqrt ((r ^ k)⁻¹ * 2)
      ≤ exp (a * (K0 + 1) + b * (c0 ^ 2 + 2) / 2) * Real.sqrt 2 * exp (-c * s) := by
    have h2 : ρ ^ G = exp (-a * G) := by
      rw [ha, neg_neg, mul_comm, exp_nat_mul, exp_log P.rho_pos]
    have h3 : Real.sqrt ((r ^ k)⁻¹ * 2) = exp (b * k / 2) * Real.sqrt 2 := by
      have h4 : (r ^ k)⁻¹ = exp (b * k / 2) ^ 2 := by
        rw [← exp_nat_mul]
        have : ((2 : ℕ) : ℝ) * (b * k / 2) = (k : ℝ) * b := by
          push_cast
          ring
        rw [this, exp_nat_mul, hb, exp_neg, exp_log P.pos, inv_pow]
      rw [h4, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (exp_pos _).le]
    have h5 : exp (-a * G) * exp (b * k / 2)
        ≤ exp (a * (K0 + 1) + b * (c0 ^ 2 + 2) / 2) * exp (-c * s) := by
      rw [← exp_add, ← exp_add]
      refine exp_le_exp.mpr ?_
      have h6 := mul_le_mul_of_nonneg_left hGlow ha0.le
      have h7 : b * k ≤ b * (c0 / 2 * s + c0 ^ 2 + 2) :=
        mul_le_mul_of_nonneg_left (by linarith) hb0.le
      have h8 : c * s ≤ c2 * s := mul_le_mul_of_nonneg_right (min_le_left _ _) hs0.le
      have e1 : c2 * s = a * (s / (2 * c0)) - b * (c0 / 2 * s) / 2 := by
        rw [hc2]
        field_simp
        ring
      have e2 : a * (s / (2 * c0) - K0 - 1) = a * (s / (2 * c0)) - a * (K0 + 1) := by ring
      have e3 : b * (c0 / 2 * s + c0 ^ 2 + 2) = b * (c0 / 2 * s) + b * (c0 ^ 2 + 2) := by ring
      have e4 : -a * (G : ℝ) = -(a * G) := by ring
      have e5 : -c * s = -(c * s) := by ring
      linarith
    rw [h2, h3]
    calc exp (-a * G) * (exp (b * k / 2) * Real.sqrt 2)
        = (exp (-a * G) * exp (b * k / 2)) * Real.sqrt 2 := by ring
      _ ≤ (exp (a * (K0 + 1) + b * (c0 ^ 2 + 2) / 2) * exp (-c * s)) * Real.sqrt 2 :=
          mul_le_mul_of_nonneg_right h5 (Real.sqrt_nonneg _)
      _ = _ := by ring
  have hbeta : ((p : ℝ)⁻¹) ^ N ≤ exp (-c * s) := by
    have h2 : ((p : ℝ)⁻¹) ^ N = exp (-log p * N) := by
      rw [mul_comm, exp_nat_mul, exp_neg, exp_log hp0]
    rw [h2]
    refine exp_le_exp.mpr ?_
    have h3 : c * s ≤ log p * N := mul_le_mul (min_le_right _ _) hsqN hs0.le hlogp.le
    have e1 : -log p * N = -(log p * N) := by ring
    have e2 : -c * s = -(c * s) := by ring
    linarith
  refine le_trans hmain ?_
  have h8 : (0 : ℝ) ≤ 8 / r := div_nonneg (by norm_num) P.pos.le
  calc 8 / r * ((p : ℝ)⁻¹) ^ N + ρ ^ G * Real.sqrt ((r ^ k)⁻¹ * 2)
      ≤ 8 / r * exp (-c * s)
          + exp (a * (K0 + 1) + b * (c0 ^ 2 + 2) / 2) * Real.sqrt 2 * exp (-c * s) :=
        add_le_add (mul_le_mul_of_nonneg_left hbeta h8) htail
    _ = C3 * exp (-c * s) := by
        rw [hC3]
        ring

end ThreePrimesSharpRangeM59
