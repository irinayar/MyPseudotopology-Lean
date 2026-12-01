import LeanCheck.ThreePrimesCountM43

/-!
# ThreePrimesGapsM45: gaps between witnesses

A witness at radius `r` for chains `p i` and targets `b i` is an integer `k` with
`Small (p i) r (k - b i)` for every `i`.

* `no_witness_M45`: with `q = p i ^ m ^ 2` no witness lies strictly between
  `b i + r * q` and `b i + (1 - r) * q`.
* `gap_M45`: for pairwise coprime bases, if witnesses exist at every radius and
  `t > A * log (1 / r) - B * log (1 / (2 r))`, then for all large `x` there is a witness in
  `(x, x * exp (t * sqrt (log x))]`.  Here `A = ∑ 1 / sqrt (log (p i))` and
  `B = sqrt (∑ 1 / log (p i))`.
* `gap_three_M45`: the same for three chains from the hypotheses of `diagonal_density`.
-/

namespace ThreePrimesGapsM45

open Finset Real Filter TwoPrimesEffective ThreePrimesCountM43

theorem no_witness_M45 (p m : ℕ) (b k : ℤ) (r : ℝ) (hp : 0 < p)
    (h1 : (b : ℝ) + r * (p : ℝ) ^ (m ^ 2) < k)
    (h2 : (k : ℝ) < b + (1 - r) * (p : ℝ) ^ (m ^ 2)) :
    ¬ Small p r (k - b) := by
  intro h
  have hm := h m
  have hq : (0 : ℝ) < (p : ℝ) ^ (m ^ 2) := by
    have : (0 : ℝ) < p := by exact_mod_cast hp
    positivity
  set y : ℝ := ((k - b : ℤ) : ℝ) / (p : ℝ) ^ (m ^ 2) with hy
  have hyk : y = ((k : ℝ) - b) / (p : ℝ) ^ (m ^ 2) := by
    rw [hy]; push_cast; ring
  have hlo : r < y := by
    rw [hyk, lt_div_iff₀ hq]; linarith
  have hhi : y < 1 - r := by
    rw [hyk, div_lt_iff₀ hq]; linarith
  rw [abs_lt] at hm
  obtain ⟨hm1, hm2⟩ := hm
  have hz0 : (0 : ℝ) < (round y : ℝ) := by linarith
  have hz1 : (round y : ℝ) < 1 := by linarith
  have a : (0 : ℤ) < round y := by exact_mod_cast hz0
  have c : round y < (1 : ℤ) := by exact_mod_cast hz1
  omega

theorem gap_M45 {s : ℕ} (hs : 0 < s) (p : Fin s → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (b : Fin s → ℤ)
    (r : ℝ) (hr : 0 < r) (hr2 : r < 1 / 2)
    (hD : ∀ η : ℝ, 0 < η → ∃ k0 : ℤ, ∀ i, Small (p i) η (k0 - b i))
    (t : ℝ) (ht0 : 0 < t)
    (ht : (∑ i, 1 / Real.sqrt (Real.log (p i))) * Real.log (1 / r)
      - Real.sqrt (∑ i, 1 / Real.log (p i)) * Real.log (1 / (2 * r)) < t) :
    ∀ᶠ x : ℝ in atTop, ∃ k : ℤ, x < (k : ℝ) ∧ (k : ℝ) ≤ x * Real.exp (t * Real.sqrt (Real.log x))
      ∧ ∀ i, Small (p i) r (k - b i) := by
  classical
  set A : ℝ := ∑ i, 1 / Real.sqrt (Real.log (p i)) with hA
  set B : ℝ := Real.sqrt (∑ i, 1 / Real.log (p i)) with hB
  have hB0 : 0 ≤ B := Real.sqrt_nonneg _
  set β : ℝ := B * Real.log (1 / (2 * r)) with hβ
  have h2r : (0 : ℝ) < 2 * r := by linarith
  have hlog2r : 0 ≤ Real.log (1 / (2 * r)) := by
    apply Real.log_nonneg
    rw [le_div_iff₀ h2r]; linarith
  have hβ0 : 0 ≤ β := mul_nonneg hB0 hlog2r
  obtain ⟨c, hc1, hc2⟩ : ∃ c : ℝ, A * Real.log (1 / r) < c ∧ c < t + β :=
    exists_between (by linarith)
  set C : ℝ := 2 * Real.exp (1 / (2 * r)) ^ s * (2 * r) ^ (-(s : ℝ)) with hC
  have hC0 : 0 < C := by
    have h1 : (0 : ℝ) < (2 * r) ^ (-(s : ℝ)) := Real.rpow_pos_of_pos h2r _
    rw [hC]; positivity
  -- the upper end
  set y : ℝ → ℝ := fun x => x * Real.exp (t * Real.sqrt (Real.log x)) with hydef
  have hsqrt : Tendsto (fun x : ℝ => Real.sqrt (Real.log x)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have hyx : ∀ x : ℝ, 0 ≤ x → x ≤ y x := by
    intro x hx
    have : (1 : ℝ) ≤ Real.exp (t * Real.sqrt (Real.log x)) :=
      Real.one_le_exp (mul_nonneg ht0.le (Real.sqrt_nonneg _))
    calc x = x * 1 := (mul_one x).symm
      _ ≤ y x := mul_le_mul_of_nonneg_left this hx
  have hytop : Tendsto y atTop atTop := by
    refine tendsto_atTop_mono' atTop ?_ tendsto_id
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx using hyx x hx
  have hYtop : Tendsto (fun x : ℝ => ⌊y x⌋₊) atTop atTop := tendsto_nat_floor_atTop.comp hytop
  have hlow := hYtop.eventually (count_lower_M43 p hp b r hr hr2 hD c hc1)
  -- the gain beats every constant
  set K : ℝ := 2 * C * Real.exp (β + c * t / 2) with hK
  have hK0 : 0 < K := by rw [hK]; positivity
  have hgain : ∀ᶠ x : ℝ in atTop, K < Real.exp ((t - c + β) * Real.sqrt (Real.log x)) := by
    have hpos : 0 < t - c + β := by linarith
    have : Tendsto (fun x : ℝ => Real.exp ((t - c + β) * Real.sqrt (Real.log x))) atTop atTop :=
      Real.tendsto_exp_atTop.comp (hsqrt.const_mul_atTop hpos)
    exact this.eventually_gt_atTop K
  filter_upwards [hlow, hgain, eventually_ge_atTop (2 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 + Real.log 2)] with x hx hg hx2 hlx
  obtain ⟨W, hW, hcard⟩ := hx
  have hx0 : 0 < x := by linarith
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set L : ℝ := Real.log x with hL
  have hL0 : 0 ≤ L := by linarith
  set h : ℝ := Real.sqrt L with hh
  have hh0 : 0 ≤ h := Real.sqrt_nonneg _
  have hh2 : h ^ 2 = L := Real.sq_sqrt hL0
  by_contra hno
  push Not at hno
  -- every witness found below `y x` is at most `x`
  have hsmall : ∀ k ∈ W, (1 : ℤ) ≤ k ∧ k < 1 + (⌊x⌋₊ : ℤ) ∧ ∀ i, Small (p i) r (k - b i) := by
    intro k hk
    obtain ⟨hk1, hkY, hkS⟩ := hW k hk
    refine ⟨hk1, ?_, hkS⟩
    have hkR : (k : ℝ) ≤ y x := by
      have h1 : (k : ℝ) ≤ (⌊y x⌋₊ : ℝ) := by exact_mod_cast hkY
      exact h1.trans (Nat.floor_le (hx0.le.trans (hyx x hx0.le)))
    have hkx : (k : ℝ) ≤ x := by
      by_contra hcon
      push Not at hcon
      obtain ⟨i, hi⟩ := hno k hcon hkR
      exact hi (hkS i)
    have hk0 : 0 ≤ k := by omega
    have h3 : k.toNat ≤ ⌊x⌋₊ := by
      apply Nat.le_floor
      have h4 : ((k.toNat : ℕ) : ℝ) = (k : ℝ) := by
        exact_mod_cast Int.toNat_of_nonneg hk0
      rw [h4]; exact hkx
    omega
  set H : ℕ := ⌊x⌋₊ with hH
  have hH1 : 1 ≤ H := Nat.le_floor (by norm_num; linarith)
  have hup := count_upper_M43 hs p hp hco b r hr hr2 H hH1 1 W hsmall
  -- compare the two sides
  have hHx : (H : ℝ) ≤ x := Nat.floor_le hx0.le
  have hHlow : x / 2 ≤ (H : ℝ) := by
    have := Nat.lt_floor_add_one x
    rw [← hH] at this
    linarith
  have hlogH : L - Real.log 2 ≤ Real.log H := by
    have h1 : Real.log (x / 2) ≤ Real.log H := Real.log_le_log (by linarith) hHlow
    rwa [Real.log_div hx0.ne' (by norm_num)] at h1
  have hsH : h - 1 ≤ Real.sqrt (Real.log H) := by
    by_cases h1 : h ≤ 1
    · exact le_trans (by linarith) (Real.sqrt_nonneg _)
    · push Not at h1
      apply Real.le_sqrt_of_sq_le
      have h2 : Real.log 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
        linarith
      nlinarith
  have hpow : (2 * r) ^ (B * Real.sqrt (Real.log H)) ≤ Real.exp (β - β * h) := by
    rw [Real.rpow_def_of_pos h2r]
    apply Real.exp_le_exp.2
    have h1 : Real.log (2 * r) = - Real.log (1 / (2 * r)) := by
      rw [one_div, Real.log_inv, neg_neg]
    rw [h1, hβ]
    have h2 := mul_le_mul_of_nonneg_left hsH (mul_nonneg hB0 hlog2r)
    nlinarith
  have hupper : (W.card : ℝ) ≤ C * x * Real.exp (β - β * h) := by
    refine hup.trans ?_
    have h0 : (0 : ℝ) ≤ (2 * r) ^ (B * Real.sqrt (Real.log H)) := Real.rpow_nonneg h2r.le _
    exact mul_le_mul (mul_le_mul_of_nonneg_left hHx hC0.le) hpow h0 (mul_nonneg hC0.le hx0.le)
  set Y : ℕ := ⌊y x⌋₊ with hY
  have hyx2 : 2 ≤ y x := hx2.trans (hyx x hx0.le)
  have hYlow : y x / 2 ≤ (Y : ℝ) := by
    have := Nat.lt_floor_add_one (y x)
    rw [← hY] at this
    linarith
  have hY1 : (1 : ℝ) ≤ Y := by linarith
  have hlogY : Real.log Y ≤ L + t * h := by
    have h1 : Real.log Y ≤ Real.log (y x) :=
      Real.log_le_log (by linarith) (Nat.floor_le (by linarith))
    have h2 : Real.log (y x) = L + t * h := by
      simp only [hydef]
      rw [Real.log_mul hx0.ne' (Real.exp_ne_zero _), Real.log_exp]
    linarith
  have hsY : Real.sqrt (Real.log Y) ≤ h + t / 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith
  have hc0 : 0 ≤ c := by
    have h1 : 0 ≤ A * Real.log (1 / r) := by
      apply mul_nonneg
      · rw [hA]; exact sum_nonneg (fun i _ => by positivity)
      · apply Real.log_nonneg
        rw [le_div_iff₀ hr]; linarith
    linarith
  have hlower : y x / 2 * Real.exp (-c * (h + t / 2)) ≤ (W.card : ℝ) := by
    refine le_trans ?_ hcard
    refine mul_le_mul hYlow (Real.exp_le_exp.2 ?_) (Real.exp_pos _).le (by positivity)
    have := mul_le_mul_of_nonneg_left hsY hc0
    linarith
  have hboth := hlower.trans hupper
  have hexp : y x / 2 * Real.exp (-c * (h + t / 2))
      = x * Real.exp (β - β * h) * (Real.exp ((t - c + β) * h) / (2 * Real.exp (β + c * t / 2))) := by
    have e1 : Real.exp (t * h) * Real.exp (-c * (h + t / 2))
        = Real.exp (β - β * h) * Real.exp ((t - c + β) * h) / Real.exp (β + c * t / 2) := by
      rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_sub]
      congr 1; ring
    have e2 : y x = x * Real.exp (t * h) := rfl
    rw [e2]
    calc x * Real.exp (t * h) / 2 * Real.exp (-c * (h + t / 2))
        = x / 2 * (Real.exp (t * h) * Real.exp (-c * (h + t / 2))) := by ring
      _ = _ := by rw [e1]; ring
  rw [hexp] at hboth
  have hfac : 0 < x * Real.exp (β - β * h) := mul_pos hx0 (Real.exp_pos _)
  have hlast : Real.exp ((t - c + β) * h) / (2 * Real.exp (β + c * t / 2)) ≤ C := by
    refine le_of_mul_le_mul_left (hboth.trans (le_of_eq ?_)) hfac
    ring
  rw [div_le_iff₀ (by positivity)] at hlast
  have : C * (2 * Real.exp (β + c * t / 2)) = K := by rw [hK]; ring
  rw [this] at hlast
  exact absurd hg (not_lt.2 hlast)

theorem gap_three_M45 (p : Fin 3 → ℕ) (hp : ∀ i, 2 ≤ p i) (h01 : p 0 < p 1)
    (h12 : p 1 < p 2) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (hM : ThreePrimesMainM28.TwoLogForms p) (hS : ThreePrimesMainM28.TwoTermSeparation p)
    (hGS : ThreePrimesRaysM17.NotQuadratic
      (Real.sqrt (Real.log (p 0)) / Real.sqrt (Real.log (p 1))))
    (b : Fin 3 → ℤ) (r : ℝ) (hr : 0 < r) (hr2 : r < 1 / 2)
    (t : ℝ) (ht0 : 0 < t)
    (ht : (∑ i, 1 / Real.sqrt (Real.log (p i))) * Real.log (1 / r)
      - Real.sqrt (∑ i, 1 / Real.log (p i)) * Real.log (1 / (2 * r)) < t) :
    ∀ᶠ x : ℝ in atTop, ∃ k : ℤ, x < (k : ℝ) ∧ (k : ℝ) ≤ x * Real.exp (t * Real.sqrt (Real.log x))
      ∧ ∀ i, Small (p i) r (k - b i) := by
  refine gap_M45 (by norm_num) p hp hco b r hr hr2 (fun η hη => ?_) t ht0 ht
  obtain ⟨k, hk⟩ := ThreePrimesMainM28.diagonal_density p hp h01 h12 hco hM hS hGS b η hη
  exact ⟨k, fun i n => hk i n⟩

end ThreePrimesGapsM45
