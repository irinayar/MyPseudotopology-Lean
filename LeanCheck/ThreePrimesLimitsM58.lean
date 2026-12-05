import LeanCheck.ThreePrimesSegmentsM56

/-!
# ThreePrimesLimitsM58: moduli at which the ball stays biased

`X` is uniform on the ball of one base with targets `0`, `h ≥ 1` is an integer, and
`sinc m r = sin(2 π m r) / (2 π m r)`.

* `limit_one`: with `q = p^(K^2) - 1`, `K → ∞`, `N ≥ K` and `2 K^2 - N^2 → ∞`,
  the mean of `e(h X / q)` tends to `sinc h r`.
* `limit_two`: if moreover `L^2 = 2 K^2 + 1`, `N ≥ L` and `3 K^2 - N^2 → ∞`, it tends to
  `sinc h r * sinc (h p) r`.
* `distance_ge`: consequently the distance from uniform of `X` modulo `q` is eventually at least
  `sinc 1 r - ε`.
No `sorry`, no new axiom.
-/

namespace ThreePrimesLimitsM58

open Finset Real Filter ThreePrimesAllBlocksM54 ThreePrimesAllModuliM55 ThreePrimesSegmentsM56
open scoped Classical Topology

noncomputable def sinc (m : ℕ) (r : ℝ) : ℝ := sin (2 * π * m * r) / (2 * π * m * r)

/-- the mean of a function over a finite set of integers -/
noncomputable def avg (F : Finset ℕ) (f : ℕ → ℂ) : ℂ := (∑ x ∈ F, f x) / F.card

lemma mean_eq_avg (F : Finset ℕ) (y : ℝ) : mean F y = avg F (fun x => e (x * y)) := rfl

lemma norm_avg_le (F : Finset ℕ) (f : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B) (h : ∀ x ∈ F, ‖f x‖ ≤ B) :
    ‖avg F f‖ ≤ B := by
  unfold avg
  rw [norm_div, Complex.norm_natCast]
  rcases Nat.eq_zero_or_pos F.card with h0 | h0
  · rw [h0, Nat.cast_zero, div_zero]
    exact hB
  · have hc : (0 : ℝ) < F.card := by exact_mod_cast h0
    rw [div_le_iff₀ hc]
    refine le_trans (norm_sum_le _ _) (le_trans (sum_le_sum h) (le_of_eq ?_))
    rw [sum_const, nsmul_eq_mul, mul_comm]

lemma avg_sub (F : Finset ℕ) (f g : ℕ → ℂ) : avg F f - avg F g = avg F (fun x => f x - g x) := by
  unfold avg
  rw [sum_sub_distrib, sub_div]

lemma norm_e_sub_e (u v : ℝ) : ‖e (u + v) - e u‖ ≤ 2 * π * |v| := by
  rw [e_add, show e u * e v - e u = e u * (e v - 1) by ring, norm_mul, norm_e, one_mul,
    norm_e_sub_one]
  have h := abs_sin_le_abs (x := π * v)
  rw [abs_mul, abs_of_pos pi_pos] at h
  have e1 : 2 * π * |v| = 2 * (π * |v|) := by ring
  linarith

/-- the means of a bounded function over two sets differ by at most the distance of the sets -/
lemma norm_avg_sub_avg_le (F G : Finset ℕ) (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖avg F f - avg G f‖ ≤ ThreePrimesAllBlocksM54.dist F G := by
  have hrep : ∀ K : Finset ℕ, K ⊆ F ∪ G → avg K f = ∑ x ∈ F ∪ G, (prob K x : ℂ) * f x := by
    intro K hK
    have h1 : ∑ x ∈ F ∪ G, (prob K x : ℂ) * f x = ∑ x ∈ K, (1 / (K.card : ℂ)) * f x := by
      have h2 : ∀ x ∈ F ∪ G, (prob K x : ℂ) * f x
          = if x ∈ K then (1 / (K.card : ℂ)) * f x else 0 := by
        intro x _
        unfold prob
        split_ifs <;> simp
      rw [sum_congr rfl h2, sum_ite_mem, inter_eq_right.mpr hK]
    rw [h1, ← mul_sum]
    unfold avg
    ring
  unfold ThreePrimesAllBlocksM54.dist
  rw [hrep F subset_union_left, hrep G subset_union_right, ← sum_sub_distrib]
  refine le_trans (norm_sum_le _ _) (sum_le_sum (fun x _ => ?_))
  rw [← sub_mul, norm_mul, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (hf x)

/-- the error of the product approximation above level `K` -/
noncomputable def delta (r : ℝ) (p K : ℕ) : ℝ := 8 / r * ((p : ℝ)⁻¹) ^ (2 * K + 1)

lemma tendsto_delta (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (K : ℕ → ℕ) (hK : Tendsto K atTop atTop) :
    Tendsto (fun i => delta r p (K i)) atTop (𝓝 0) := by
  have hpr : (1 : ℝ) < p := by
    have : 1 < p := lt_of_lt_of_le one_lt_two hp
    exact_mod_cast this
  have h1 : Tendsto (fun n : ℕ => ((p : ℝ)⁻¹) ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr (le_of_lt (lt_trans one_pos hpr)))
      (inv_lt_one_of_one_lt₀ hpr)
  have h2 : Tendsto (fun i => 2 * K i + 1) atTop atTop :=
    tendsto_atTop_mono (fun i => by omega) hK
  have h3 := (h1.comp h2).const_mul (8 / r)
  rw [mul_zero] at h3
  exact h3

/-- the residue modulo `p^(K^2)` of a deeper ball is nearly uniform on the ball of depth `K` -/
lemma lower (r : ℝ) (p K M : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (hKM : K ≤ M)
    (hlong : ∀ j, K < j → 2 ≤ r * (T p j : ℝ)) (f : ℕ → ℂ) (hf : ∀ x, ‖f x‖ ≤ 1) :
    ‖avg (ball (fun _ => 0) r p M) (fun x => f (x % p ^ (K ^ 2)))
        - avg (ball (fun _ => 0) r p K) f‖ ≤ delta r p K := by
  have hp0 : 0 < p := lt_of_lt_of_le two_pos hp
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have hne : (ball (fun _ => 0) r p K).Nonempty := ⟨0, zero_mem_ball r p hp0 hr0 K⟩
  have hKm : K + (M - K) = M := by omega
  obtain ⟨hd, _, hJ⟩ := dist_ball_ext (fun _ => 0) r p K hp0 hr hne (M - K) (fun j hj => by
    have := hlong j (mem_Ioc.mp hj).1
    linarith)
  rw [hKm] at hd hJ
  set Y := ball (fun _ => 0) r p K with hY
  set S := ThreePrimesAllBlocksM54.ext (fun _ => 0) r p {0} K (M - K) with hS
  set X' := ThreePrimesAllBlocksM54.ext (fun _ => 0) r p Y K (M - K) with hX'
  have hSne : S.Nonempty := ext_nonempty (singleton_nonempty 0) _ (by rwa [hKm])
  have hYlt : ∀ y ∈ Y, y < Q p (K + 1) := ball_lt hp0 K
  have hSdvd : ∀ s ∈ S, Q p (K + 1) ∣ s := ext_zero_multiple _ r p K hp0 (M - K)
  have hmodel : avg X' (fun x => f (x % p ^ (K ^ 2))) = avg Y f := by
    have hX'eq : X' = (Y ×ˢ S).image (fun ys => ys.1 + ys.2) := ext_eq_sums _ r p K Y (M - K)
    have hinj : Set.InjOn (fun ys : ℕ × ℕ => ys.1 + ys.2) (Y ×ˢ S : Finset (ℕ × ℕ)) := by
      rintro ⟨y, s⟩ h ⟨y', s'⟩ h' heq
      rw [mem_coe, mem_product] at h h'
      simp only at heq
      obtain ⟨w, hw⟩ := hSdvd s h.2
      obtain ⟨w', hw'⟩ := hSdvd s' h'.2
      have h1 : y = y' := by
        have := congrArg (fun n => n % Q p (K + 1)) heq
        simp only [hw, hw', Nat.add_mul_mod_self_left] at this
        rwa [Nat.mod_eq_of_lt (hYlt y h.1), Nat.mod_eq_of_lt (hYlt y' h'.1)] at this
      have h2 : s = s' := by omega
      rw [h1, h2]
    have hsum : ∑ x ∈ X', f (x % p ^ (K ^ 2)) = (S.card : ℂ) * ∑ y ∈ Y, f y := by
      rw [hX'eq, sum_image hinj, sum_product, mul_sum]
      refine sum_congr rfl (fun y hy => ?_)
      have : ∀ s ∈ S, f ((y + s) % p ^ (K ^ 2)) = f y := by
        intro s hs
        obtain ⟨w, hw⟩ := hSdvd s hs
        rw [hw, ← Q_succ, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hYlt y hy)]
      rw [sum_congr rfl this, sum_const, nsmul_eq_mul]
    have hcard : X'.card = Y.card * S.card := by
      rw [hX'eq, card_image_of_injOn hinj, card_product]
    unfold avg
    rw [hsum, hcard]
    push_cast
    have h1 : (S.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hSne.card_pos.ne'
    rw [mul_comm (Y.card : ℂ), mul_div_mul_left _ _ h1]
  rw [← hmodel]
  refine le_trans (norm_avg_sub_avg_le _ _ _ (fun x => hf _)) (le_trans hd ?_)
  set w : ℝ := (p : ℝ)⁻¹ with hw
  have hw0 : 0 < w := inv_pos.mpr hpr
  have hwhalf : w ≤ 1 / 2 := by
    rw [hw, one_div]
    exact inv_anti₀ two_pos (by exact_mod_cast hp)
  have hterm : ∀ j ∈ Ioc K M, 4 / (2 * r * (T p j : ℝ) - 2) ≤ 4 / r * w ^ (2 * j - 1) := by
    intro j hj
    rw [mem_Ioc] at hj
    have h2 := hlong j hj.1
    have hTr : (0 : ℝ) < (T p j : ℝ) := by exact_mod_cast T_pos hp0
    have h3 : r * (T p j : ℝ) ≤ 2 * r * (T p j : ℝ) - 2 := by linarith
    refine le_trans (div_le_div_of_nonneg_left (by norm_num) (mul_pos hr0 hTr) h3) (le_of_eq ?_)
    have hTw : (T p j : ℝ) = (p : ℝ) ^ (2 * j - 1) := by
      rw [T]
      push_cast
      rfl
    rw [hTw, hw, inv_pow]
    field_simp
  have hgeom : ∀ n, K ≤ n → ∑ j ∈ Ioc K n, w ^ (2 * j - 1)
      ≤ 2 * w ^ (2 * K + 1) - 2 * w ^ (2 * n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp
    | succ n hn ih =>
      rw [sum_Ioc_succ_top hn]
      have e1 : 2 * (n + 1) - 1 = 2 * n + 1 := by omega
      have e2 : w ^ (2 * (n + 1) + 1) = w ^ (2 * n + 1) * (w * w) := by
        rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 1 + 1 by ring, pow_succ, pow_succ]
        ring
      have h1 : w * w ≤ 1 / 4 := by nlinarith
      have h2 : w ^ (2 * n + 1) * (w * w) ≤ w ^ (2 * n + 1) * (1 / 4) :=
        mul_le_mul_of_nonneg_left h1 (pow_nonneg hw0.le _)
      rw [e1, e2]
      have h3 : 0 ≤ w ^ (2 * n + 1) := pow_nonneg hw0.le _
      linarith
  have hsum : ∑ j ∈ Ioc K M, w ^ (2 * j - 1) ≤ 2 * w ^ (2 * K + 1) := by
    have h1 := hgeom M hKM
    have h3 : 0 ≤ w ^ (2 * M + 1) := pow_nonneg hw0.le _
    linarith
  refine le_trans (sum_le_sum hterm) ?_
  rw [← mul_sum]
  refine le_trans (mul_le_mul_of_nonneg_left hsum (div_nonneg (by norm_num) hr0.le))
    (le_of_eq ?_)
  unfold delta
  rw [← hw]
  ring

/-- the mean over a window of the digit tends to `sinc`, uniformly in the lower part -/
lemma grid (r : ℝ) (p m : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (hm : 1 ≤ m) (ε : ℝ)
    (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ s : ℝ, 0 ≤ s → s < 1 →
      (Win (T p (n + 1)) r 0 s).Nonempty ∧
      ‖avg (Win (T p (n + 1)) r 0 s) (fun t => e (m * ((t + s) / T p (n + 1)))) - sinc m r‖ ≤ ε := by
  have hp0 : 0 < p := lt_of_lt_of_le two_pos hp
  have hpr : (1 : ℝ) < p := by
    have : 1 < p := lt_of_lt_of_le one_lt_two hp
    exact_mod_cast this
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  set Tn : ℕ → ℝ := fun n => (T p (n + 1) : ℝ) with hTn
  have hTlim : Tendsto Tn atTop atTop := by
    refine tendsto_atTop_mono (fun n => ?_) (tendsto_pow_atTop_atTop_of_one_lt hpr)
    simp only [hTn]
    have : p ^ n ≤ T p (n + 1) := Nat.pow_le_pow_right hp0 (by omega)
    exact_mod_cast this
  set n0 : ℕ → ℕ := fun n => ⌊2 * r * Tn n⌋₊ with hn0
  set G : ℕ → ℕ → ℂ := fun n k => ∑ i ∈ range k, e (m * (i / Tn n)) with hG
  set A0 : ℕ → ℂ := fun n => e (-(m * r)) * (G n (n0 n) / n0 n) with hA0
  have hTpos : ∀ n, 0 < Tn n := fun n => by
    simp only [hTn]
    exact_mod_cast T_pos hp0
  have hinv : Tendsto (fun n => (Tn n)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hTlim
  have hn0lim : Tendsto (fun n => (n0 n : ℝ) / Tn n) atTop (𝓝 (2 * r)) := by
    have h1 := (tendsto_nat_floor_mul_div_atTop (R := ℝ) (a := 2 * r) (by positivity)).comp hTlim
    exact h1
  have hA0lim : Tendsto A0 atTop (𝓝 ((sinc m r : ℝ) : ℂ)) := by
    set c : ℂ := 2 * π * Complex.I * m with hc
    have hc0 : c ≠ 0 := by
      rw [hc]
      exact mul_ne_zero Complex.two_pi_I_ne_zero (Nat.cast_ne_zero.mpr (by omega))
    set z : ℕ → ℂ := fun n => c * (((Tn n)⁻¹ : ℝ) : ℂ) with hz
    have hz0 : Tendsto z atTop (𝓝 0) := by
      have h1 := (Complex.continuous_ofReal.tendsto 0).comp hinv
      have h2 := h1.const_mul c
      simpa [hz, Function.comp] using h2
    have hzne : ∀ n, z n ≠ 0 := fun n => by
      refine mul_ne_zero hc0 ?_
      exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (hTpos n).ne')
    have hzw : Tendsto z atTop (𝓝[≠] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨hz0, Eventually.of_forall (fun n => by simpa using hzne n)⟩
    have hslope : Tendsto (fun n => (z n)⁻¹ * (Complex.exp (z n) - 1)) atTop (𝓝 1) := by
      have h1 := (Complex.hasDerivAt_exp 0).tendsto_slope_zero
      rw [Complex.exp_zero] at h1
      have h2 := h1.comp hzw
      refine h2.congr (fun n => ?_)
      simp [Function.comp, smul_eq_mul]
    have hden : Tendsto (fun n => (n0 n : ℂ) * (Complex.exp (z n) - 1)) atTop
        (𝓝 (((2 * r : ℝ) : ℂ) * c)) := by
      have h1 := (Complex.continuous_ofReal.tendsto _).comp hn0lim
      have h2 := h1.mul (hslope.mul_const c)
      rw [one_mul] at h2
      refine h2.congr (fun n => ?_)
      have hT0 : ((Tn n : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (hTpos n).ne'
      simp only [Function.comp, hz]
      push_cast
      field_simp
    have hnum : Tendsto (fun n => e (m * ((n0 n : ℝ) / Tn n)) - 1) atTop
        (𝓝 (e (m * (2 * r)) - 1)) := by
      have hcont : Continuous (fun x : ℝ => e (m * x)) := by
        unfold e
        fun_prop
      exact ((hcont.tendsto _).comp hn0lim).sub_const 1
    have hlim := (hnum.div hden (mul_ne_zero
      (Complex.ofReal_ne_zero.mpr (by positivity)) hc0)).const_mul (e (-(m * r)))
    have hval : e (-(m * r)) * ((e (m * (2 * r)) - 1) / (((2 * r : ℝ) : ℂ) * c))
        = ((sinc m r : ℝ) : ℂ) := by
      have h1 : e (-(m * r)) * (e (m * (2 * r)) - 1) = e (m * r) - e (-(m * r)) := by
        rw [mul_sub, mul_one, ← e_add]
        congr 2
        ring
      have h2 : e (m * r) - e (-(m * r))
          = 2 * Complex.I * ((sin (2 * π * m * r) : ℝ) : ℂ) := by
        rw [e_as_I, e_as_I, mul_comm Complex.I, mul_comm Complex.I, Complex.exp_mul_I,
          Complex.exp_mul_I]
        have e3 : ((2 * π * -(↑m * r) : ℝ) : ℂ) = -((2 * π * (↑m * r) : ℝ) : ℂ) := by
          push_cast
          ring
        have e4 : (2 * π * (m : ℝ) * r) = 2 * π * ((m : ℝ) * r) := by ring
        rw [e3, Complex.cos_neg, Complex.sin_neg, e4, Complex.ofReal_sin]
        ring
      rw [← mul_div_assoc, h1, h2]
      have hpi : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr pi_ne_zero
      have hrc : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr0.ne'
      have hmc : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hI : Complex.I ≠ 0 := Complex.I_ne_zero
      unfold sinc
      rw [hc, Complex.ofReal_div]
      push_cast
      field_simp
    rw [hval] at hlim
    refine hlim.congr' ?_
    have hbig : ∀ᶠ n in atTop, (m : ℝ) < Tn n := hTlim.eventually_gt_atTop _
    filter_upwards [hbig] with n hn
    have hne : e (m / Tn n) ≠ 1 := by
      intro h
      have h1 := norm_e_sub_one (m / Tn n)
      rw [h, sub_self, norm_zero] at h1
      have h2 : 0 < sin (π * (m / Tn n)) := by
        refine sin_pos_of_pos_of_lt_pi (mul_pos pi_pos (div_pos hmr (hTpos n))) ?_
        have : (m : ℝ) / Tn n < 1 := (div_lt_one (hTpos n)).mpr hn
        have := mul_lt_mul_of_pos_left this pi_pos
        linarith
      rw [abs_of_pos h2] at h1
      linarith
    have hgeo : G n (n0 n) = (e (m * ((n0 n : ℝ) / Tn n)) - 1) / (e (m / Tn n) - 1) := by
      have h1 : G n (n0 n) = ∑ i ∈ range (n0 n), e (m / Tn n) ^ i := by
        refine sum_congr rfl (fun i _ => ?_)
        rw [← e_nat_mul]
        congr 1
        ring
      have h2 : e (m / Tn n) ^ (n0 n) = e (m * ((n0 n : ℝ) / Tn n)) := by
        rw [← e_nat_mul]
        congr 1
        ring
      rw [h1, geom_sum_eq hne, h2]
    have hexpz : Complex.exp (z n) = e (m / Tn n) := by
      unfold e
      congr 1
      simp only [hz, hc]
      push_cast
      ring
    simp only [hA0, Pi.div_apply]
    rw [hgeo, hexpz, div_div, mul_comm (e (m / Tn n) - 1)]
  have herr : Tendsto (fun n => 2 * π * m / Tn n + 4 / (2 * r * Tn n - 1)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n => 2 * π * m / Tn n) atTop (𝓝 0) := by
      have := hinv.const_mul (2 * π * m)
      rw [mul_zero] at this
      simpa [div_eq_mul_inv] using this
    have h2 : Tendsto (fun n => 2 * r * Tn n - 1) atTop atTop := by
      have h3 := hTlim.const_mul_atTop (show (0 : ℝ) < 2 * r by positivity)
      simpa [sub_eq_add_neg] using tendsto_atTop_add_const_right atTop (-1 : ℝ) h3
    have h4 : Tendsto (fun n => 4 / (2 * r * Tn n - 1)) atTop (𝓝 0) := by
      have := (tendsto_inv_atTop_zero.comp h2).const_mul (4 : ℝ)
      rw [mul_zero] at this
      simpa [div_eq_mul_inv, Function.comp] using this
    simpa using h1.add h4
  have hA0close : ∀ᶠ n in atTop, ‖A0 n - sinc m r‖ ≤ ε / 2 := by
    have := Metric.tendsto_nhds.mp hA0lim (ε / 2) (by linarith)
    filter_upwards [this] with n hn
    rw [← dist_eq_norm]
    exact le_of_lt hn
  filter_upwards [hA0close, herr.eventually_le_const (show 0 < ε / 2 by linarith),
    hTlim.eventually_gt_atTop (2 / r)] with n h1 h2 h3 s hs0 hs1
  have hT0 := hTpos n
  have hTN : 0 < T p (n + 1) := T_pos hp0
  have hrT : 2 < r * Tn n := by
    rw [div_lt_iff₀ hr0] at h3
    linarith
  have hTc : ((T p (n + 1) : ℕ) : ℝ) = Tn n := rfl
  set k0 : ℤ := ⌊(T p (n + 1) : ℝ) * (0 - r) - s⌋ + 1 with hk0
  set b : ℤ := ⌈(T p (n + 1) : ℝ) * (0 + r) - s⌉ with hb
  have hIco : Ints (T p (n + 1)) r 0 s = Ico k0 b := by
    ext k
    rw [Ints, mem_Ioo, mem_Ico, hk0, ← hb]
    omega
  set n' := (Ints (T p (n + 1)) r 0 s).card with hn'
  have hbounds := card_Ints_bounds (T p (n + 1)) r 0 s (by rw [hTc]; linarith)
  rw [← hn', hTc] at hbounds
  have hn'pos : (0 : ℝ) < n' := by linarith [hbounds.1]
  have hcardW : (Win (T p (n + 1)) r 0 s).card = n' := card_Win hTN hr
  have hWne : (Win (T p (n + 1)) r 0 s).Nonempty := by
    rw [← card_pos, hcardW]
    exact_mod_cast hn'pos
  refine ⟨hWne, ?_⟩
  have hn'b : (n' : ℤ) = b - k0 := by
    have h4 : n' = (b - k0).toNat := by rw [hn', hIco, Int.card_Ico]
    have h5 : 0 < n' := by exact_mod_cast hn'pos
    omega
  have hsum : ∑ t ∈ Win (T p (n + 1)) r 0 s, e (m * ((t + s) / Tn n))
      = e (m * ((k0 + s) / Tn n)) * G n n' := by
    rw [Win_eq_image hTN, sum_image (emod_injOn_Ints hTN hr)]
    have hterm : ∀ k : ℤ, e (m * ((((k % (T p (n + 1) : ℤ)).toNat : ℕ) : ℝ) + s) / Tn n)
        = e (m * ((k + s) / Tn n)) := by
      intro k
      have hNz : (0 : ℤ) < T p (n + 1) := by exact_mod_cast hTN
      have h0 : 0 ≤ k % (T p (n + 1) : ℤ) := Int.emod_nonneg _ hNz.ne'
      have h4 : (((k % (T p (n + 1) : ℤ)).toNat : ℕ) : ℝ) = (k : ℝ) - Tn n * ((k / (T p (n + 1) : ℤ) : ℤ) : ℝ) := by
        have h5 : (((k % (T p (n + 1) : ℤ)).toNat : ℕ) : ℤ)
            = k - (T p (n + 1) : ℤ) * (k / (T p (n + 1) : ℤ)) := by
          rw [Int.toNat_of_nonneg h0, Int.emod_def]
        have h7 := congrArg (fun z : ℤ => (z : ℝ)) h5
        simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast] at h7
        exact h7
      have h6 : m * ((k : ℝ) - Tn n * ((k / (T p (n + 1) : ℤ) : ℤ) : ℝ) + s) / Tn n
          = m * ((k + s) / Tn n) + ((-(m * (k / (T p (n + 1) : ℤ))) : ℤ) : ℝ) := by
        rw [Int.cast_neg, Int.cast_mul, Int.cast_natCast]
        field_simp
        ring
      rw [h4, h6, e_add, e_int, mul_one]
    have hterm' : ∀ k ∈ Ints (T p (n + 1)) r 0 s,
        e (m * ((((k % (T p (n + 1) : ℤ)).toNat : ℕ) + s) / Tn n)) = e (m * ((k + s) / Tn n)) := by
      intro k _
      rw [← mul_div_assoc]
      exact hterm k
    rw [sum_congr rfl hterm', hIco]
    have hmap : ∑ k ∈ Ico k0 b, e (m * ((k + s) / Tn n))
        = ∑ i ∈ range n', e (m * (((k0 + (i : ℤ) : ℤ) + s) / Tn n)) := by
      symm
      refine sum_bij (fun i _ => k0 + (i : ℤ)) (fun i hi => ?_) (fun i _ j _ h => by omega)
        (fun k hk => ?_) (fun i _ => rfl)
      · rw [mem_range] at hi
        rw [mem_Ico]
        omega
      · rw [mem_Ico] at hk
        exact ⟨(k - k0).toNat, mem_range.mpr (by omega), by omega⟩
    rw [hmap]
    simp only [hG]
    rw [mul_sum]
    refine sum_congr rfl (fun i _ => ?_)
    rw [← e_add]
    congr 1
    push_cast
    ring
  have havg : avg (Win (T p (n + 1)) r 0 s) (fun t => e (m * ((t + s) / T p (n + 1))))
      = e (m * ((k0 + s) / Tn n)) * (G n n' / n') := by
    unfold avg
    rw [hTc, hsum, hcardW, mul_div_assoc]
  have hGnorm : ∀ k, ‖G n k‖ ≤ k := by
    intro k
    refine le_trans (norm_sum_le _ _) ?_
    simp [norm_e]
  have hGdiff : ∀ j k : ℕ, j ≤ k → ‖G n k - G n j‖ ≤ ((k - j : ℕ) : ℝ) := by
    intro j k hjk
    simp only [hG]
    rw [← sum_Ico_eq_sub _ hjk]
    refine le_trans (norm_sum_le _ _) ?_
    simp [norm_e]
  have hn0n' : (n0 n : ℝ) ≤ (n' : ℝ) + 2 ∧ (n' : ℝ) ≤ (n0 n : ℝ) + 2 := by
    have h4 : (n0 n : ℝ) ≤ 2 * r * Tn n := Nat.floor_le (by positivity)
    have h5 : 2 * r * Tn n < (n0 n : ℝ) + 1 := Nat.lt_floor_add_one _
    constructor <;> linarith [hbounds.1, hbounds.2]
  have hn0pos : (0 : ℝ) < n0 n := by
    have h5 : 2 * r * Tn n < (n0 n : ℝ) + 1 := Nat.lt_floor_add_one _
    linarith
  have hGG : ‖G n n' - G n (n0 n)‖ ≤ 2 := by
    rcases le_total (n0 n) n' with h4 | h4
    · refine le_trans (hGdiff _ _ h4) ?_
      have : n' - n0 n ≤ 2 := by
        have : n' ≤ n0 n + 2 := by exact_mod_cast hn0n'.2
        omega
      exact_mod_cast this
    · rw [norm_sub_rev]
      refine le_trans (hGdiff _ _ h4) ?_
      have : n0 n - n' ≤ 2 := by
        have : n0 n ≤ n' + 2 := by exact_mod_cast hn0n'.1
        omega
      exact_mod_cast this
  have hratio : ‖G n n' / n' - G n (n0 n) / n0 n‖ ≤ 4 / n' := by
    have h4 : G n n' / (n' : ℂ) - G n (n0 n) / (n0 n : ℂ)
        = (G n n' - G n (n0 n)) / (n' : ℂ)
          + (G n (n0 n) / (n0 n : ℂ)) * ((((n0 n : ℝ) - n') / n' : ℝ) : ℂ) := by
      have a1 : (n' : ℂ) ≠ 0 := by
        have : n' ≠ 0 := by
          have : 0 < n' := by exact_mod_cast hn'pos
          omega
        exact Nat.cast_ne_zero.mpr this
      have a2 : (n0 n : ℂ) ≠ 0 := by
        have : n0 n ≠ 0 := by
          have : 0 < n0 n := by exact_mod_cast hn0pos
          omega
        exact Nat.cast_ne_zero.mpr this
      push_cast
      field_simp
      ring
    rw [h4]
    refine le_trans (norm_add_le _ _) ?_
    have h5 : ‖(G n n' - G n (n0 n)) / (n' : ℂ)‖ ≤ 2 / n' := by
      rw [norm_div, Complex.norm_natCast]
      exact div_le_div_of_nonneg_right hGG hn'pos.le
    have h6 : ‖(G n (n0 n) / (n0 n : ℂ)) * ((((n0 n : ℝ) - n') / n' : ℝ) : ℂ)‖ ≤ 2 / n' := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
      have h7 : ‖G n (n0 n) / (n0 n : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_natCast, div_le_one hn0pos]
        exact hGnorm _
      have h8 : |((n0 n : ℝ) - n') / n'| ≤ 2 / n' := by
        rw [abs_div, abs_of_pos hn'pos]
        refine div_le_div_of_nonneg_right ?_ hn'pos.le
        rw [abs_le]
        constructor <;> linarith [hn0n'.1, hn0n'.2]
      have := mul_le_mul h7 h8 (abs_nonneg _) zero_le_one
      rwa [one_mul] at this
    have e4 : (4 : ℝ) / n' = 2 / n' + 2 / n' := by ring
    rw [e4]
    exact add_le_add h5 h6
  have hw : ‖e (m * ((k0 + s) / Tn n)) - e (-(m * r))‖ ≤ 2 * π * m / Tn n := by
    have h4 : (m : ℝ) * ((k0 + s) / Tn n) = -(m * r) + m * ((k0 + s + r * Tn n) / Tn n) := by
      field_simp
      ring
    rw [h4]
    refine le_trans (norm_e_sub_e _ _) ?_
    have h5 : 0 ≤ (k0 : ℝ) + s + r * Tn n ∧ (k0 : ℝ) + s + r * Tn n ≤ 1 := by
      have h6 := Int.lt_floor_add_one ((T p (n + 1) : ℝ) * (0 - r) - s)
      have h7 := Int.floor_le ((T p (n + 1) : ℝ) * (0 - r) - s)
      have h8 : (k0 : ℝ) = (⌊(T p (n + 1) : ℝ) * (0 - r) - s⌋ : ℝ) + 1 := by
        rw [hk0]
        push_cast
        ring
      have e5 : (T p (n + 1) : ℝ) * (0 - r) = -(r * Tn n) := by
        rw [hTc]
        ring
      rw [e5] at h6 h7 h8
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hmr, abs_div, abs_of_pos hT0, abs_of_nonneg h5.1]
    have h9 : (m : ℝ) * ((k0 + s + r * Tn n) / Tn n) ≤ m * (1 / Tn n) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h5.2 hT0.le) hmr.le
    have := mul_le_mul_of_nonneg_left h9 (show 0 ≤ 2 * π by positivity)
    refine le_trans this (le_of_eq ?_)
    ring
  have hclose : ‖e (m * ((k0 + s) / Tn n)) * (G n n' / n') - A0 n‖
      ≤ 2 * π * m / Tn n + 4 / (2 * r * Tn n - 1) := by
    set W := e (m * ((k0 + s) / Tn n)) with hW
    set W0 := e (-(m * r)) with hW0
    have h4 : W * (G n n' / n') - A0 n
        = (W - W0) * (G n n' / n') + W0 * (G n n' / n' - G n (n0 n) / n0 n) := by
      simp only [hA0]
      ring
    rw [h4]
    refine le_trans (norm_add_le _ _) (add_le_add ?_ ?_)
    · rw [norm_mul]
      have h5 : ‖G n n' / (n' : ℂ)‖ ≤ 1 := by
        rw [norm_div, Complex.norm_natCast, div_le_one hn'pos]
        exact hGnorm _
      have := mul_le_mul hw h5 (norm_nonneg _) (div_nonneg (by positivity) hT0.le)
      rwa [mul_one] at this
    · rw [norm_mul, hW0, norm_e, one_mul]
      refine le_trans hratio ?_
      exact div_le_div_of_nonneg_left (by norm_num) (by linarith) hbounds.1
  rw [havg]
  have h4 := norm_sub_le_norm_sub_add_norm_sub (e (m * ((k0 + s) / Tn n)) * (G n n' / n'))
    (A0 n) ((sinc m r : ℝ) : ℂ)
  linarith

/-- passing from the fibre means to the mean over the ball -/
lemma fibre (r : ℝ) (p n : ℕ) (hp : 0 < p) (hr0 : 0 < r) (g w : ℕ → ℂ) (S : ℂ) (ε : ℝ)
    (_hε : 0 ≤ ε) (hw : ∀ y, ‖w y‖ ≤ 1)
    (h : ∀ y ∈ ball (fun _ => 0) r p n,
      ‖∑ t ∈ H (fun _ => 0) r p (n + 1) y, g (y + Q p (n + 1) * t)
          - (H (fun _ => 0) r p (n + 1) y).card * S‖
        ≤ ε * (H (fun _ => 0) r p (n + 1) y).card) :
    ‖avg (ball (fun _ => 0) r p (n + 1)) (fun x => w (x % Q p (n + 1)) * g x)
        - S * avg (ball (fun _ => 0) r p (n + 1)) (fun x => w (x % Q p (n + 1)))‖ ≤ ε := by
  set A := ball (fun _ => 0) r p n with hA
  set X := ball (fun _ => 0) r p (n + 1) with hX
  set Qn := Q p (n + 1) with hQn
  have hAlt : ∀ y ∈ A, y < Qn := ball_lt hp n
  set Sg := (A ×ˢ range (T p (n + 1))).filter
    (fun yt => yt.2 ∈ H (fun _ => 0) r p (n + 1) yt.1) with hSg
  have hXeq : X = Sg.image (fun yt => yt.1 + Qn * yt.2) := rfl
  have hinj : Set.InjOn (fun yt : ℕ × ℕ => yt.1 + Qn * yt.2) (Sg : Set (ℕ × ℕ)) :=
    (injOn_digit (Q_pos hp) A (range (T p (n + 1))) hAlt).mono (coe_subset.mpr (filter_subset _ _))
  have hsum : ∀ F : ℕ → ℂ, ∑ x ∈ X, F x
      = ∑ y ∈ A, ∑ t ∈ H (fun _ => 0) r p (n + 1) y, F (y + Qn * t) := by
    intro F
    rw [hXeq, sum_image hinj, hSg, sum_filter, sum_product]
    refine sum_congr rfl (fun y _ => ?_)
    rw [← sum_filter]
    refine sum_congr ?_ (fun _ _ => rfl)
    ext t
    rw [mem_filter, mem_range]
    exact ⟨fun h => h.2, fun h => ⟨mem_H_lt h, h⟩⟩
  have hmod : ∀ y ∈ A, ∀ t, (y + Qn * t) % Qn = y := fun y hy t => by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (hAlt y hy)]
  have hcard : (X.card : ℝ) = ∑ y ∈ A, ((H (fun _ => 0) r p (n + 1) y).card : ℝ) := by
    have h1 := hsum (fun _ => 1)
    simp only [sum_const, nsmul_eq_mul, mul_one] at h1
    exact_mod_cast h1
  have hXne : X.Nonempty := ⟨0, zero_mem_ball r p hp hr0 (n + 1)⟩
  have hXc : (0 : ℝ) < X.card := by exact_mod_cast hXne.card_pos
  have hdiff : ∑ x ∈ X, w (x % Qn) * g x - S * ∑ x ∈ X, w (x % Qn)
      = ∑ y ∈ A, w y * (∑ t ∈ H (fun _ => 0) r p (n + 1) y, g (y + Qn * t)
          - (H (fun _ => 0) r p (n + 1) y).card * S) := by
    rw [hsum, hsum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl (fun y hy => ?_)
    have h1 : ∑ t ∈ H (fun _ => 0) r p (n + 1) y, w ((y + Qn * t) % Qn) * g (y + Qn * t)
        = w y * ∑ t ∈ H (fun _ => 0) r p (n + 1) y, g (y + Qn * t) := by
      rw [mul_sum]
      exact sum_congr rfl (fun t _ => by rw [hmod y hy])
    have h2 : ∑ t ∈ H (fun _ => 0) r p (n + 1) y, w ((y + Qn * t) % Qn)
        = (H (fun _ => 0) r p (n + 1) y).card * w y := by
      rw [sum_congr rfl (fun t _ => by rw [hmod y hy]), sum_const, nsmul_eq_mul]
    rw [h1, h2]
    ring
  have hnorm : ‖∑ x ∈ X, w (x % Qn) * g x - S * ∑ x ∈ X, w (x % Qn)‖ ≤ ε * X.card := by
    rw [hdiff, hcard, mul_sum]
    refine le_trans (norm_sum_le _ _) (sum_le_sum (fun y hy => ?_))
    rw [norm_mul]
    have := mul_le_mul (hw y) (h y hy) (norm_nonneg _) zero_le_one
    rwa [one_mul] at this
  have h1 : avg X (fun x => w (x % Qn) * g x) - S * avg X (fun x => w (x % Qn))
      = (∑ x ∈ X, w (x % Qn) * g x - S * ∑ x ∈ X, w (x % Qn)) / X.card := by
    unfold avg
    ring
  rw [h1, norm_div, Complex.norm_natCast, div_le_iff₀ hXc]
  exact hnorm

/-- the data of the grid lemma, in the form which `fibre` uses -/
lemma grid_fibre (r : ℝ) (p m : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (hm : 1 ≤ m)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ y ∈ ball (fun _ => 0) r p n,
      ‖∑ t ∈ H (fun _ => 0) r p (n + 1) y,
            e (m * (((y + Q p (n + 1) * t : ℕ) : ℝ) / (p : ℝ) ^ ((n + 1) ^ 2)))
          - (H (fun _ => 0) r p (n + 1) y).card * (sinc m r : ℂ)‖
        ≤ ε * (H (fun _ => 0) r p (n + 1) y).card := by
  have hp0 : 0 < p := lt_of_lt_of_le two_pos hp
  filter_upwards [grid r p m hp hr0 hr hm ε hε] with n hn y hy
  have hQ0 : (0 : ℝ) < Q p (n + 1) := by exact_mod_cast Q_pos hp0
  have hT0 : (0 : ℝ) < T p (n + 1) := by exact_mod_cast T_pos hp0
  have hs0 : 0 ≤ (y : ℝ) / Q p (n + 1) := by positivity
  have hs1 : (y : ℝ) / Q p (n + 1) < 1 := by
    rw [div_lt_one hQ0]
    exact_mod_cast ball_lt hp0 n y hy
  obtain ⟨hne, hclose⟩ := hn _ hs0 hs1
  have hHW : H (fun _ => (0 : ℝ)) r p (n + 1) y = Win (T p (n + 1)) r 0 ((y : ℝ) / Q p (n + 1)) :=
    rfl
  have hterm : ∀ t : ℕ, e (m * (((y + Q p (n + 1) * t : ℕ) : ℝ) / (p : ℝ) ^ ((n + 1) ^ 2)))
      = e (m * ((t + (y : ℝ) / Q p (n + 1)) / T p (n + 1))) := by
    intro t
    have hQT : (p : ℝ) ^ ((n + 1) ^ 2) = (Q p (n + 1) : ℝ) * (T p (n + 1)) := by
      exact_mod_cast (Q_mul_T p n).symm
    congr 2
    rw [hQT]
    push_cast
    field_simp
    ring
  rw [hHW, sum_congr rfl (fun t _ => hterm t)]
  set W := Win (T p (n + 1)) r 0 ((y : ℝ) / Q p (n + 1)) with hW
  have hc : (0 : ℝ) < W.card := by exact_mod_cast hne.card_pos
  have hcc : (W.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hne.card_pos.ne'
  have h1 : ∑ t ∈ W, e (m * ((t + (y : ℝ) / Q p (n + 1)) / T p (n + 1))) - W.card * (sinc m r : ℂ)
      = (W.card : ℂ) * (avg W (fun t => e (m * ((t + (y : ℝ) / Q p (n + 1)) / T p (n + 1))))
          - sinc m r) := by
    unfold avg
    rw [mul_sub, mul_div_cancel₀ _ hcc]
  rw [h1, norm_mul, Complex.norm_natCast, mul_comm ε]
  exact mul_le_mul_of_nonneg_left hclose hc.le

/-- the mean of `e(h x / p^(K^2))` over the ball of depth `K` tends to `sinc h r` -/
lemma top_level (r : ℝ) (p h : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (hh : 1 ≤ h) :
    Tendsto (fun K : ℕ => avg (ball (fun _ => 0) r p K)
      (fun x => e (h * ((x : ℝ) / (p : ℝ) ^ (K ^ 2))))) atTop (𝓝 (sinc h r : ℂ)) := by
  have hp0 : 0 < p := lt_of_lt_of_le two_pos hp
  rw [← tendsto_add_atTop_iff_nat 1, Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [grid_fibre r p h hp hr0 hr hh (ε / 2) (by linarith)] with n hn
  have h1 := fibre r p n hp0 hr0 (fun x => e (h * ((x : ℝ) / (p : ℝ) ^ ((n + 1) ^ 2))))
    (fun _ => 1) (sinc h r) (ε / 2) (by linarith) (fun _ => by simp) hn
  have hne : (ball (fun _ => 0) r p (n + 1)).Nonempty := ⟨0, zero_mem_ball r p hp0 hr0 _⟩
  have h2 : avg (ball (fun _ => 0) r p (n + 1)) (fun _ => (1 : ℂ)) = 1 := by
    unfold avg
    rw [sum_const, nsmul_eq_mul, mul_one, div_self (Nat.cast_ne_zero.mpr hne.card_pos.ne')]
  simp only [one_mul] at h1
  rw [h2, mul_one] at h1
  rw [dist_eq_norm]
  linarith

lemma long_above (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) :
    ∀ᶠ K : ℕ in atTop, ∀ j, K < j → 2 ≤ r * (T p j : ℝ) := by
  have P : Params r p (1 / 2) := ⟨hp, hr0, hr, by norm_num, by norm_num⟩
  have hp0 : 0 < p := P.p_pos
  have h1 : Tendsto (fun N : ℕ => (p : ℝ) ^ N) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt P.one_lt_p
  filter_upwards [h1.eventually_ge_atTop (2 / r)] with K hK j hj
  have h2 : (p : ℝ) ^ K ≤ (T p j : ℝ) := by
    have : p ^ K ≤ T p j := Nat.pow_le_pow_right hp0 (by omega)
    exact_mod_cast this
  have h3 := le_trans hK h2
  rw [div_le_iff₀ hr0] at h3
  linarith

lemma tendsto_pow_neg (p : ℕ) (hp : 2 ≤ p) (g : ℕ → ℝ) (hg : Tendsto g atTop atTop) :
    Tendsto (fun i => (p : ℝ) ^ (-g i)) atTop (𝓝 0) := by
  have hpr : (1 : ℝ) < p := by
    have : 1 < p := lt_of_lt_of_le one_lt_two hp
    exact_mod_cast this
  have hp0 : (0 : ℝ) < p := lt_trans one_pos hpr
  have h1 : Tendsto (fun i => log p * g i) atTop atTop := hg.const_mul_atTop (log_pos hpr)
  refine (tendsto_exp_neg_atTop_nhds_zero.comp h1).congr (fun i => ?_)
  rw [Function.comp, rpow_def_of_pos hp0, mul_neg]

/-- **One block of `K^2` digits.** -/
theorem limit_one (r : ℝ) (p h : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (hh : 1 ≤ h)
    (K N : ℕ → ℕ) (hK : Tendsto K atTop atTop) (hKN : ∀ᶠ i in atTop, K i ≤ N i)
    (hgap : Tendsto (fun i => 2 * (K i : ℝ) ^ 2 - (N i : ℝ) ^ 2) atTop atTop) :
    Tendsto (fun i => mean (ball (fun _ => 0) r p (N i))
      ((h : ℝ) / ((p ^ ((K i) ^ 2) - 1 : ℕ) : ℝ))) atTop (𝓝 (sinc h r : ℂ)) := by
  have hp0 : 0 < p := lt_of_lt_of_le two_pos hp
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  set f : ℕ → ℕ → ℂ := fun i x => e (h * ((x : ℝ) / (p : ℝ) ^ ((K i) ^ 2))) with hf
  have hfn : ∀ i x, ‖f i x‖ ≤ 1 := fun i x => (norm_e _).le
  have hA : Tendsto (fun i => avg (ball (fun _ => 0) r p (K i)) (f i)) atTop (𝓝 (sinc h r : ℂ)) :=
    (top_level r p h hp hr0 hr hh).comp hK
  have hB : Tendsto (fun i => avg (ball (fun _ => 0) r p (N i))
        (fun x => f i (x % p ^ ((K i) ^ 2))) - avg (ball (fun _ => 0) r p (K i)) (f i))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_delta r p hp K hK)
    filter_upwards [hKN, hK.eventually (long_above r p hp hr0 hr)] with i h1 h2
    exact lower r p (K i) (N i) hp hr0 hr h1 h2 (f i) (hfn i)
  have hC : Tendsto (fun i => mean (ball (fun _ => 0) r p (N i))
        ((h : ℝ) / ((p ^ ((K i) ^ 2) - 1 : ℕ) : ℝ))
      - avg (ball (fun _ => 0) r p (N i)) (fun x => f i (x % p ^ ((K i) ^ 2)))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun i => 2 * π * (2 * h * (p : ℝ) ^ (-((K i : ℝ) ^ 2))
        + 2 * h * (p : ℝ) ^ (-(2 * (K i : ℝ) ^ 2 - (N i : ℝ) ^ 2)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun i => (K i : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp hK)
      have := (((tendsto_pow_neg p hp _ h1).const_mul (2 * (h : ℝ))).add
        ((tendsto_pow_neg p hp _ hgap).const_mul (2 * (h : ℝ)))).const_mul (2 * π)
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hK.eventually_ge_atTop 1] with i hKi
    set Qk := p ^ ((K i) ^ 2) with hQk
    have hQ2 : 2 ≤ Qk := by
      rw [hQk]
      exact le_trans hp (Nat.le_self_pow (pow_ne_zero 2 (by omega)) p)
    set q := Qk - 1 with hq
    have hq1 : 1 ≤ q := by omega
    have hQq : Qk = q + 1 := by omega
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq1
    have hQr : (0 : ℝ) < Qk := by
      have : 0 < Qk := by omega
      exact_mod_cast this
    have hhalf : (Qk : ℝ) ≤ 2 * q := by
      have : Qk ≤ 2 * q := by omega
      exact_mod_cast this
    have hQp : (p : ℝ) ^ ((K i) ^ 2) = (Qk : ℝ) := by
      rw [hQk]
      push_cast
      rfl
    have hinvQ : (p : ℝ) ^ (-((K i : ℝ) ^ 2)) = 1 / (Qk : ℝ) := by
      have h1 : (K i : ℝ) ^ 2 = (((K i) ^ 2 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [rpow_neg hpr.le, h1, rpow_natCast, hQp, one_div]
    have hinvgap : (p : ℝ) ^ (-(2 * (K i : ℝ) ^ 2 - (N i : ℝ) ^ 2))
        = (p : ℝ) ^ ((N i) ^ 2) / (Qk : ℝ) ^ 2 := by
      have e1 : -(2 * (K i : ℝ) ^ 2 - (N i : ℝ) ^ 2)
          = (((N i) ^ 2 : ℕ) : ℝ) - ((((K i) ^ 2) * 2 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [e1, rpow_sub hpr, rpow_natCast, rpow_natCast, pow_mul, hQp]
    rw [mean_eq_avg, avg_sub]
    refine norm_avg_le _ _ _ (by positivity) (fun x hx => ?_)
    have hxlt : x < p ^ ((N i) ^ 2) := ball_lt_pow hp0 hx
    set a := x % Qk with ha
    set b := x / Qk with hb
    have hxab : x = a + Qk * b := (Nat.mod_add_div x Qk).symm
    have haQ : a < Qk := Nat.mod_lt _ (by omega)
    set v : ℝ := h * (a : ℝ) / ((Qk : ℝ) * q) + h * (b : ℝ) / q with hv
    have hsplit : (x : ℝ) * ((h : ℝ) / q)
        = (h * ((a : ℝ) / (p : ℝ) ^ ((K i) ^ 2)) + v) + (((h * b : ℕ) : ℤ) : ℝ) := by
      have h1 : (x : ℝ) = (a : ℝ) + (Qk : ℝ) * b := by exact_mod_cast hxab
      have h2 : (Qk : ℝ) = (q : ℝ) + 1 := by exact_mod_cast hQq
      rw [hQp, h1, hv, h2]
      have h3 : (q : ℝ) + 1 ≠ 0 := by linarith
      push_cast
      field_simp
      ring
    have h1 : e ((x : ℝ) * ((h : ℝ) / q)) = e (h * ((a : ℝ) / (p : ℝ) ^ ((K i) ^ 2)) + v) := by
      rw [hsplit, e_add, e_int, mul_one]
    simp only [hf]
    rw [h1]
    refine le_trans (norm_e_sub_e _ _) ?_
    have hv0 : 0 ≤ v := by
      rw [hv]
      positivity
    rw [abs_of_nonneg hv0]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [hv, hinvQ, hinvgap]
    refine add_le_add ?_ ?_
    · rw [mul_one_div, div_le_div_iff₀ (mul_pos hQr hqr) hQr]
      have h2 : (a : ℝ) ≤ Qk := by exact_mod_cast haQ.le
      have h3 : (h : ℝ) * a * Qk ≤ h * Qk * (2 * q) := by
        have h4 := mul_le_mul h2 hhalf hQr.le hQr.le
        have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg h)
        have e1 : (h : ℝ) * ((a : ℝ) * Qk) = h * a * Qk := by ring
        have e2 : (h : ℝ) * ((Qk : ℝ) * (2 * q)) = h * Qk * (2 * q) := by ring
        linarith
      have e3 : 2 * (h : ℝ) * ((Qk : ℝ) * q) = h * Qk * (2 * q) := by ring
      linarith
    · have h2 : (Qk : ℝ) * b ≤ (p : ℝ) ^ ((N i) ^ 2) := by
        have : Qk * b ≤ p ^ ((N i) ^ 2) := by omega
        exact_mod_cast this
      rw [mul_div_assoc', div_le_div_iff₀ hqr (pow_pos hQr 2)]
      have h3 : (b : ℝ) * (Qk : ℝ) ^ 2 ≤ (p : ℝ) ^ ((N i) ^ 2) * (2 * q) := by
        have := mul_le_mul h2 hhalf hQr.le (pow_nonneg hpr.le _)
        have e1 : (Qk : ℝ) * b * Qk = (b : ℝ) * (Qk : ℝ) ^ 2 := by ring
        linarith
      have := mul_le_mul_of_nonneg_left h3 (Nat.cast_nonneg h)
      have e4 : (h : ℝ) * ((b : ℝ) * (Qk : ℝ) ^ 2) = h * b * (Qk : ℝ) ^ 2 := by ring
      have e5 : (h : ℝ) * ((p : ℝ) ^ ((N i) ^ 2) * (2 * q))
          = 2 * h * (p : ℝ) ^ ((N i) ^ 2) * q := by ring
      linarith
  have htot := (hC.add hB).add hA
  rw [add_zero, zero_add] at htot
  refine htot.congr (fun i => ?_)
  ring

/-- **Two blocks**, for `L^2 = 2 K^2 + 1`. -/
theorem limit_two (r : ℝ) (p h : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (hh : 1 ≤ h)
    (K L N : ℕ → ℕ) (hL : ∀ i, (L i) ^ 2 = 2 * (K i) ^ 2 + 1) (hK : Tendsto K atTop atTop)
    (hLN : ∀ᶠ i in atTop, L i ≤ N i)
    (hgap : Tendsto (fun i => 3 * (K i : ℝ) ^ 2 - (N i : ℝ) ^ 2) atTop atTop) :
    Tendsto (fun i => mean (ball (fun _ => 0) r p (N i))
      ((h : ℝ) / ((p ^ ((K i) ^ 2) - 1 : ℕ) : ℝ))) atTop
        (𝓝 ((sinc h r : ℂ) * (sinc (h * p) r : ℂ))) := by
  have hp0 : 0 < p := lt_of_lt_of_le two_pos hp
  have hpr : (0 : ℝ) < p := by exact_mod_cast hp0
  have hKL : ∀ i, K i ≤ L i := fun i => by
    have h1 := hL i
    have h2 : (K i) ^ 2 ≤ (L i) ^ 2 := by omega
    exact (Nat.pow_le_pow_iff_left two_ne_zero).mp h2
  have hKL1 : ∀ i, 2 ≤ K i → K i + 1 ≤ L i := fun i hi => by
    have h1 := hL i
    have h2 : (K i) ^ 2 < (L i) ^ 2 := by omega
    have := (Nat.pow_lt_pow_iff_left two_ne_zero).mp h2
    omega
  have hLlim : Tendsto L atTop atTop := tendsto_atTop_mono hKL hK
  set f : ℕ → ℕ → ℂ := fun i x => e (h * ((x : ℝ) / (p : ℝ) ^ ((K i) ^ 2))) with hf
  set g : ℕ → ℕ → ℂ := fun i x =>
    e (((h * p : ℕ) : ℝ) * ((x : ℝ) / (p : ℝ) ^ ((L i) ^ 2))) with hg
  set Φ : ℕ → ℕ → ℂ := fun i x => f i (x % p ^ ((K i) ^ 2)) * g i x with hΦ
  have hfn : ∀ i x, ‖f i x‖ ≤ 1 := fun i x => (norm_e _).le
  have hΦn : ∀ i x, ‖Φ i x‖ ≤ 1 := fun i x => by
    simp only [hΦ, hf, hg]
    rw [norm_mul, norm_e, norm_e, mul_one]
  -- the mean over the ball of depth `K`
  have hA : Tendsto (fun i => avg (ball (fun _ => 0) r p (K i)) (f i)) atTop (𝓝 (sinc h r : ℂ)) :=
    (top_level r p h hp hr0 hr hh).comp hK
  -- from depth `L` to depth `K`
  have hB : Tendsto (fun i => avg (ball (fun _ => 0) r p (L i))
      (fun x => f i (x % p ^ ((K i) ^ 2)))) atTop (𝓝 (sinc h r : ℂ)) := by
    have h1 : Tendsto (fun i => avg (ball (fun _ => 0) r p (L i))
        (fun x => f i (x % p ^ ((K i) ^ 2))) - avg (ball (fun _ => 0) r p (K i)) (f i))
        atTop (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (tendsto_delta r p hp K hK)
      filter_upwards [hK.eventually (long_above r p hp hr0 hr)] with i h2
      exact lower r p (K i) (L i) hp hr0 hr (hKL i) h2 (f i) (hfn i)
    have := h1.add hA
    rw [zero_add] at this
    exact this.congr (fun i => by ring)
  -- the second block, at depth `L`
  have hC : Tendsto (fun i => avg (ball (fun _ => 0) r p (L i)) (Φ i)
      - (sinc (h * p) r : ℂ) * avg (ball (fun _ => 0) r p (L i))
          (fun x => f i (x % p ^ ((K i) ^ 2)))) atTop (𝓝 0) := by
    rw [Metric.tendsto_nhds]
    intro ε hε
    have hhp : 1 ≤ h * p := Nat.mul_pos hh hp0
    obtain ⟨n1, hn1⟩ := eventually_atTop.mp
      (grid_fibre r p (h * p) hp hr0 hr hhp (ε / 2) (by linarith))
    filter_upwards [hLlim.eventually_ge_atTop (n1 + 1), hK.eventually_ge_atTop 2] with i hLi hKi
    obtain ⟨n, hn⟩ : ∃ n, L i = n + 1 := ⟨L i - 1, by omega⟩
    have hKn : K i ≤ n := by
      have := hKL1 i hKi
      omega
    have h1 := fibre r p n hp0 hr0 (g i) (f i ∘ fun y => y % p ^ ((K i) ^ 2))
      (sinc (h * p) r) (ε / 2) (by linarith) (fun y => hfn i _) (by
        have h2 := hn1 n (by omega)
        intro y hy
        have h3 := h2 y hy
        simp only [hg, hn]
        exact h3)
    have hmod : ∀ x, (x % Q p (n + 1)) % p ^ ((K i) ^ 2) = x % p ^ ((K i) ^ 2) := fun x => by
      rw [Q_succ]
      exact Nat.mod_mod_of_dvd x (pow_dvd_pow p (Nat.pow_le_pow_left hKn 2))
    simp only [Function.comp, hmod] at h1
    rw [← hn] at h1
    rw [dist_eq_norm, sub_zero]
    exact lt_of_le_of_lt h1 (by linarith)
  -- from depth `N` to depth `L`
  have hD : Tendsto (fun i => avg (ball (fun _ => 0) r p (N i))
        (fun x => Φ i (x % p ^ ((L i) ^ 2))) - avg (ball (fun _ => 0) r p (L i)) (Φ i))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (tendsto_delta r p hp L hLlim)
    filter_upwards [hLN, hLlim.eventually (long_above r p hp hr0 hr)] with i h1 h2
    exact lower r p (L i) (N i) hp hr0 hr h1 h2 (Φ i) (hΦn i)
  -- the character modulo `p^(K^2) - 1`
  have hF : Tendsto (fun i => mean (ball (fun _ => 0) r p (N i))
        ((h : ℝ) / ((p ^ ((K i) ^ 2) - 1 : ℕ) : ℝ))
      - avg (ball (fun _ => 0) r p (N i)) (fun x => Φ i (x % p ^ ((L i) ^ 2)))) atTop (𝓝 0) := by
    have hlim : Tendsto (fun i => 2 * π * (5 * h * (p : ℝ) ^ (-((K i : ℝ) ^ 2))
        + 2 * h * (p : ℝ) ^ (-(3 * (K i : ℝ) ^ 2 - (N i : ℝ) ^ 2)))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun i => (K i : ℝ) ^ 2) atTop atTop :=
        (tendsto_pow_atTop two_ne_zero).comp (tendsto_natCast_atTop_atTop.comp hK)
      have := (((tendsto_pow_neg p hp _ h1).const_mul (5 * (h : ℝ))).add
        ((tendsto_pow_neg p hp _ hgap).const_mul (2 * (h : ℝ)))).const_mul (2 * π)
      simpa using this
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hK.eventually_ge_atTop 1] with i hKi
    set Qk := p ^ ((K i) ^ 2) with hQk
    have hQ2 : 2 ≤ Qk := by
      rw [hQk]
      exact le_trans hp (Nat.le_self_pow (pow_ne_zero 2 (by omega)) p)
    set q := Qk - 1 with hq
    have hq1 : 1 ≤ q := by omega
    have hQq : Qk = q + 1 := by omega
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq1
    have hQr : (0 : ℝ) < Qk := by
      have : 0 < Qk := by omega
      exact_mod_cast this
    have hhalf : (Qk : ℝ) ≤ 2 * q := by
      have : Qk ≤ 2 * q := by omega
      exact_mod_cast this
    have hQp : (p : ℝ) ^ ((K i) ^ 2) = (Qk : ℝ) := by
      rw [hQk]
      push_cast
      rfl
    have hLp : p ^ ((L i) ^ 2) = Qk ^ 2 * p := by
      rw [hL i, hQk, ← pow_mul, ← pow_succ]
      congr 1
      ring
    have hinvQ : (p : ℝ) ^ (-((K i : ℝ) ^ 2)) = 1 / (Qk : ℝ) := by
      have h1 : (K i : ℝ) ^ 2 = (((K i) ^ 2 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [rpow_neg hpr.le, h1, rpow_natCast, hQp, one_div]
    have hinvgap : (p : ℝ) ^ (-(3 * (K i : ℝ) ^ 2 - (N i : ℝ) ^ 2))
        = (p : ℝ) ^ ((N i) ^ 2) / (Qk : ℝ) ^ 3 := by
      have e1 : -(3 * (K i : ℝ) ^ 2 - (N i : ℝ) ^ 2)
          = (((N i) ^ 2 : ℕ) : ℝ) - ((((K i) ^ 2) * 3 : ℕ) : ℝ) := by
        push_cast
        ring
      rw [e1, rpow_sub hpr, rpow_natCast, rpow_natCast, pow_mul, hQp]
    rw [mean_eq_avg, avg_sub]
    refine norm_avg_le _ _ _ (by positivity) (fun X hX => ?_)
    have hXlt : X < p ^ ((N i) ^ 2) := ball_lt_pow hp0 hX
    set a := X % Qk with ha
    set d := (X / Qk) % Qk with hd
    set c := X / Qk ^ 2 with hc
    have hXadc : X = a + Qk * d + Qk ^ 2 * c := by
      have h1 := Nat.mod_add_div X Qk
      have h2 := Nat.mod_add_div (X / Qk) Qk
      have h3 : X / Qk / Qk = c := by rw [hc, Nat.div_div_eq_div_mul, sq]
      rw [h3] at h2
      rw [← ha] at h1
      rw [← hd] at h2
      calc X = a + Qk * (X / Qk) := h1.symm
        _ = a + Qk * (d + Qk * c) := by rw [h2]
        _ = a + Qk * d + Qk ^ 2 * c := by ring
    have haQ : a < Qk := Nat.mod_lt _ (by omega)
    have hdQ : d < Qk := Nat.mod_lt _ (by omega)
    set x := X % p ^ ((L i) ^ 2) with hx
    have hxa : x % Qk = a := by
      rw [hx, ha]
      refine Nat.mod_mod_of_dvd X ?_
      rw [hLp, sq, mul_assoc]
      exact dvd_mul_right _ _
    obtain ⟨w, hw⟩ : ∃ w, x = (a + Qk * d) + Qk ^ 2 * w := by
      have h1 : x % Qk ^ 2 = a + Qk * d := by
        have h2 : x % Qk ^ 2 = X % Qk ^ 2 := by
          rw [hx]
          exact Nat.mod_mod_of_dvd X (by rw [hLp]; exact dvd_mul_right _ _)
        have h3 : a + Qk * d < Qk ^ 2 := by
          have := digit_lt haQ hdQ
          rwa [← sq] at this
        rw [h2]
        conv_lhs => rw [hXadc]
        rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h3]
      exact ⟨x / Qk ^ 2, by rw [← h1]; exact (Nat.mod_add_div x _).symm⟩
    set v : ℝ := -(h * (a : ℝ) / (Qk : ℝ) ^ 2) + h * ((a : ℝ) + d) / ((Qk : ℝ) * q)
      + h * (c : ℝ) / q with hv
    have hmain : (X : ℝ) * ((h : ℝ) / q)
        = (h * ((a : ℝ) / (p : ℝ) ^ ((K i) ^ 2))
            + ((h * p : ℕ) : ℝ) * ((x : ℝ) / (p : ℝ) ^ ((L i) ^ 2)) + v)
          + ((((h : ℤ) * ((d : ℤ) + (Qk + 1) * c - w)) : ℤ) : ℝ) := by
      have h1 : (X : ℝ) = (a : ℝ) + (Qk : ℝ) * d + (Qk : ℝ) ^ 2 * c := by exact_mod_cast hXadc
      have h2 : (Qk : ℝ) = (q : ℝ) + 1 := by exact_mod_cast hQq
      have h3 : (x : ℝ) = (a : ℝ) + (Qk : ℝ) * d + (Qk : ℝ) ^ 2 * w := by exact_mod_cast hw
      have h4 : (p : ℝ) ^ ((L i) ^ 2) = (Qk : ℝ) ^ 2 * p := by exact_mod_cast hLp
      rw [hQp, h4, h1, h3, hv, h2]
      have h5 : (q : ℝ) + 1 ≠ 0 := by linarith
      have h6 : (p : ℝ) ≠ 0 := hpr.ne'
      push_cast
      rw [h2]
      field_simp
      ring
    have h1 : e ((X : ℝ) * ((h : ℝ) / q))
        = e (h * ((a : ℝ) / (p : ℝ) ^ ((K i) ^ 2))
            + ((h * p : ℕ) : ℝ) * ((x : ℝ) / (p : ℝ) ^ ((L i) ^ 2)) + v) := by
      rw [hmain, e_add _ ((_ : ℤ) : ℝ), e_int, mul_one]
    have h2 : Φ i x = e (h * ((a : ℝ) / (p : ℝ) ^ ((K i) ^ 2))
        + ((h * p : ℕ) : ℝ) * ((x : ℝ) / (p : ℝ) ^ ((L i) ^ 2))) := by
      simp only [hΦ, hf, hg]
      rw [hxa, ← e_add]
    rw [h1, h2]
    refine le_trans (norm_e_sub_e _ _) (mul_le_mul_of_nonneg_left ?_ (by positivity))
    have har : (a : ℝ) ≤ Qk := by exact_mod_cast haQ.le
    have hdr : (d : ℝ) ≤ Qk := by exact_mod_cast hdQ.le
    have b1 : h * (a : ℝ) / (Qk : ℝ) ^ 2 ≤ h * (1 / (Qk : ℝ)) := by
      rw [mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg h)
      rw [div_le_div_iff₀ (pow_pos hQr 2) hQr, one_mul, sq]
      exact mul_le_mul_of_nonneg_right har hQr.le
    have b2 : h * ((a : ℝ) + d) / ((Qk : ℝ) * q) ≤ 4 * h * (1 / (Qk : ℝ)) := by
      rw [mul_one_div, div_le_div_iff₀ (mul_pos hQr hqr) hQr]
      have h3 : (a : ℝ) + d ≤ 4 * q := by linarith
      have h4 := mul_le_mul_of_nonneg_left h3 (show 0 ≤ (h : ℝ) * Qk by positivity)
      have e3 : (h : ℝ) * ((a : ℝ) + d) * Qk = h * Qk * ((a : ℝ) + d) := by ring
      have e4 : 4 * (h : ℝ) * ((Qk : ℝ) * q) = h * Qk * (4 * q) := by ring
      linarith
    have b3 : h * (c : ℝ) / q ≤ 2 * h * ((p : ℝ) ^ ((N i) ^ 2) / (Qk : ℝ) ^ 3) := by
      have h3 : (Qk : ℝ) ^ 2 * c ≤ (p : ℝ) ^ ((N i) ^ 2) := by
        have : Qk ^ 2 * c ≤ p ^ ((N i) ^ 2) := by omega
        exact_mod_cast this
      rw [mul_div_assoc', div_le_div_iff₀ hqr (pow_pos hQr 3)]
      have h4 : (c : ℝ) * (Qk : ℝ) ^ 3 ≤ (p : ℝ) ^ ((N i) ^ 2) * (2 * q) := by
        have := mul_le_mul h3 hhalf hQr.le (pow_nonneg hpr.le _)
        have e1 : (Qk : ℝ) ^ 2 * c * Qk = (c : ℝ) * (Qk : ℝ) ^ 3 := by ring
        linarith
      have := mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg h)
      have e4 : (h : ℝ) * ((c : ℝ) * (Qk : ℝ) ^ 3) = h * c * (Qk : ℝ) ^ 3 := by ring
      have e5 : (h : ℝ) * ((p : ℝ) ^ ((N i) ^ 2) * (2 * q))
          = 2 * h * (p : ℝ) ^ ((N i) ^ 2) * q := by ring
      linarith
    have habs : |v| ≤ h * (a : ℝ) / (Qk : ℝ) ^ 2 + h * ((a : ℝ) + d) / ((Qk : ℝ) * q)
        + h * (c : ℝ) / q := by
      have t1 : 0 ≤ h * (a : ℝ) / (Qk : ℝ) ^ 2 := by positivity
      have t2 : 0 ≤ h * ((a : ℝ) + d) / ((Qk : ℝ) * q) := by positivity
      have t3 : 0 ≤ h * (c : ℝ) / q := by positivity
      rw [hv, abs_le]
      constructor <;> linarith
    rw [hinvQ, hinvgap]
    have e6 : 5 * (h : ℝ) * (1 / (Qk : ℝ)) = h * (1 / (Qk : ℝ)) + 4 * h * (1 / (Qk : ℝ)) := by ring
    linarith
  have htot := ((hF.add hD).add hC).add (hB.const_mul (sinc (h * p) r : ℂ))
  simp only [add_zero, zero_add] at htot
  rw [mul_comm (sinc h r : ℂ)]
  refine htot.congr (fun i => ?_)
  ring

/-- **The distance from uniform stays away from `0`** at the moduli of `limit_one`. -/
theorem distance_ge (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2)
    (K N : ℕ → ℕ) (hK : Tendsto K atTop atTop) (hKN : ∀ᶠ i in atTop, K i ≤ N i)
    (hgap : Tendsto (fun i => 2 * (K i : ℝ) ^ 2 - (N i : ℝ) ^ 2) atTop atTop)
    (q : ℕ → ℕ) [∀ i, NeZero (q i)] (hq : ∀ i, q i = p ^ ((K i) ^ 2) - 1) (ε : ℝ) (hε : 0 < ε) :
    0 < sinc 1 r ∧ ∀ᶠ i in atTop, sinc 1 r - ε ≤ E (ball (fun _ => 0) r p (N i)) (q i) := by
  have hp0 : 0 < p := lt_of_lt_of_le two_pos hp
  have hpos : 0 < sinc 1 r := by
    unfold sinc
    push_cast
    rw [mul_one]
    have h1 : 0 < 2 * π * r := by positivity
    refine div_pos (sin_pos_of_pos_of_lt_pi h1 ?_) h1
    have := mul_lt_mul_of_pos_left hr (show 0 < 2 * π by positivity)
    linarith
  refine ⟨hpos, ?_⟩
  have h1 := limit_one r p 1 hp hr0 hr le_rfl K N hK hKN hgap
  have h2 := (Metric.tendsto_nhds.mp h1) ε hε
  filter_upwards [h2, hK.eventually_ge_atTop 2] with i hi hKi
  set F := ball (fun _ => 0) r p (N i) with hF
  have hq2 : 2 ≤ q i := by
    have h3 : 2 ^ 4 ≤ p ^ ((K i) ^ 2) := by
      refine le_trans (Nat.pow_le_pow_left hp 4) (Nat.pow_le_pow_right hp0 ?_)
      have := Nat.pow_le_pow_left hKi 2
      omega
    rw [hq i]
    have : (3 : ℕ) ≤ p ^ ((K i) ^ 2) := le_trans (by norm_num) h3
    omega
  have hqr : (0 : ℝ) < q i := by
    have : 0 < q i := by omega
    exact_mod_cast this
  have hmeanE : ‖mean F ((1 : ℝ) / q i)‖ ≤ E F (q i) := by
    have h3 : mean F ((1 : ℝ) / q i)
        = ∑ a : ZMod (q i), (prR F (q i) a : ℂ) * e (((1 : ℕ) : ℝ) * ((a.val : ℝ) / q i)) := by
      rw [sum_prR_e F (q i) 1]
      unfold hat
      rw [Nat.cast_one]
    have h4 : ∑ a : ZMod (q i), e (((1 : ℕ) : ℝ) * ((a.val : ℝ) / q i)) = 0 := by
      have hbij : ∑ a : ZMod (q i), e (((1 : ℕ) : ℝ) * ((a.val : ℝ) / q i))
          = ∑ t ∈ range (q i), e ((t : ℝ) * (((1 : ℤ) : ℝ) / q i)) := by
        refine sum_bij (fun a _ => a.val) (fun a _ => mem_range.mpr (ZMod.val_lt a))
          (fun a _ b _ hab => ZMod.val_injective (q i) hab) (fun t ht => ?_) (fun a _ => ?_)
        · exact ⟨(t : ZMod (q i)), mem_univ _, ZMod.val_cast_of_lt (mem_range.mp ht)⟩
        · congr 1
          push_cast
          ring
      have hlt : |(1 : ℤ)| < (q i : ℤ) := by
        rw [abs_one]
        have : 1 < q i := by omega
        exact_mod_cast this
      rw [hbij, sum_e_div (q i) (by omega) 1 hlt, ite_eq_right one_ne_zero]
    have h5 : mean F ((1 : ℝ) / q i)
        = ∑ a : ZMod (q i), ((prR F (q i) a - 1 / q i : ℝ) : ℂ)
            * e (((1 : ℕ) : ℝ) * ((a.val : ℝ) / q i)) := by
      have h6 : ∀ a : ZMod (q i), ((prR F (q i) a - 1 / q i : ℝ) : ℂ)
            * e (((1 : ℕ) : ℝ) * ((a.val : ℝ) / q i))
          = (prR F (q i) a : ℂ) * e (((1 : ℕ) : ℝ) * ((a.val : ℝ) / q i))
            - (1 / (q i : ℂ)) * e (((1 : ℕ) : ℝ) * ((a.val : ℝ) / q i)) := by
        intro a
        push_cast
        ring
      rw [sum_congr rfl (fun a _ => h6 a), sum_sub_distrib, ← mul_sum, h4, mul_zero, sub_zero]
      exact h3
    rw [h5]
    unfold E
    refine le_trans (norm_sum_le _ _) (sum_le_sum (fun a _ => ?_))
    rw [norm_mul, norm_e, mul_one, Complex.norm_real, Real.norm_eq_abs]
  have hqeq : ((p ^ ((K i) ^ 2) - 1 : ℕ) : ℝ) = (q i : ℝ) := by rw [hq i]
  rw [hqeq, Nat.cast_one, dist_eq_norm] at hi
  have h7 := norm_sub_norm_le (sinc 1 r : ℂ) (mean F ((1 : ℝ) / q i))
  rw [norm_sub_rev, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos] at h7
  linarith

end ThreePrimesLimitsM58
