import Mathlib

/-!
# ThreePrimesRaysM17: the one-ray bound and the three-ray obstruction

Two steps of the density proof for three square-power chains.

* `det_lower` and `no_three_small`: a three-term exponential `a + b e^(-Ux) + c e^(-Vx)` with
  `|a| ≥ 1` cannot be very small at three separated points (the ray bound).
* `no_three_rays_simple`, `no_three_rays_double`, `same_ray_zero`: the three cases of the
  three-ray obstruction.  A point on a ray is a pair of integers `(n, m)`, and `u = m - α n`.
  The hypotheses are the expansions of `n u`; two points lie on different rays when
  `n m' - m n' ≠ 0`.  In the simple case `α` is assumed not to satisfy a nonzero integer
  polynomial of degree at most two (for `α = √(log p / log q)` this follows from the
  Gelfond-Schneider theorem, which is not proved here).
-/

namespace ThreePrimesRaysM17

open Real Filter Topology

/-! ## The determinant of three exponentials -/

lemma gapA {U V h : ℝ} (hU : 0 < U) (hUV : U < V) (hh : 0 ≤ h) :
    (V - U) * h ^ 2 / 2 ≤ (exp (V * h) - 1) / V - (exp (U * h) - 1) / U := by
  have hV : 0 < V := lt_trans hU hUV
  set H : ℝ → ℝ := fun x => (exp (V * x) - 1) / V - (exp (U * x) - 1) / U - (V - U) * x ^ 2 / 2
    with hH
  have hd : ∀ x, HasDerivAt H (exp (V * x) - exp (U * x) - (V - U) * x) x := by
    intro x
    have e1 : HasDerivAt (fun x => (exp (V * x) - 1) / V) (exp (V * x)) x := by
      have := (((hasDerivAt_id x).const_mul V).exp.sub_const 1).div_const V
      simp only [id_eq, mul_one] at this
      convert this using 1
      field_simp
    have e2 : HasDerivAt (fun x => (exp (U * x) - 1) / U) (exp (U * x)) x := by
      have := (((hasDerivAt_id x).const_mul U).exp.sub_const 1).div_const U
      simp only [id_eq, mul_one] at this
      convert this using 1
      field_simp
    have e3 : HasDerivAt (fun x : ℝ => (V - U) * x ^ 2 / 2) ((V - U) * x) x := by
      have := ((hasDerivAt_pow 2 x).const_mul (V - U)).div_const 2
      convert this using 1
      push_cast
      ring
    exact (e1.sub e2).sub e3
  have hmono : MonotoneOn H (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    rw [interior_Ici] at hx
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [(hd x).deriv]
    have h1 : exp (V * x) = exp (U * x) * exp ((V - U) * x) := by
      rw [← exp_add]; congr 1; ring
    have h2 : (1 : ℝ) ≤ exp (U * x) := one_le_exp (mul_nonneg hU.le hx0)
    have h3 := add_one_le_exp ((V - U) * x)
    have h4 : 0 ≤ (V - U) * x := mul_nonneg (by linarith) hx0
    have h5 : (V - U) * x ≤ exp ((V - U) * x) - 1 := by linarith
    have h6 : 1 * ((V - U) * x) ≤ exp (U * x) * (exp ((V - U) * x) - 1) :=
      mul_le_mul h2 h5 h4 (exp_pos _).le
    rw [h1]
    nlinarith
  have h0 : H 0 = 0 := by simp [hH]
  have := hmono (Set.self_mem_Ici) (Set.mem_Ici.mpr hh) hh
  rw [h0] at this
  simp only [hH] at this
  linarith

lemma gapB {U V k : ℝ} (hU : 0 < U) (hUV : U < V) (hk : 0 ≤ k) :
    U * (1 - exp (-(V * k))) ≤ V * (1 - exp (-(U * k))) := by
  have hV : 0 < V := lt_trans hU hUV
  set G : ℝ → ℝ := fun x => V * (1 - exp (-(U * x))) - U * (1 - exp (-(V * x))) with hG
  have hd : ∀ x, HasDerivAt G (V * U * exp (-(U * x)) - U * V * exp (-(V * x))) x := by
    intro x
    have aux : ∀ W : ℝ, HasDerivAt (fun x => 1 - exp (-(W * x))) (W * exp (-(W * x))) x := by
      intro W
      have := (((hasDerivAt_id x).const_mul W).neg.exp).const_sub 1
      simp only [id_eq, mul_one, Pi.neg_apply] at this
      convert this using 1
      ring
    have := ((aux U).const_mul V).sub ((aux V).const_mul U)
    convert this using 1
    ring
  have hmono : MonotoneOn G (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun x _ => (hd x).continuousAt.continuousWithinAt)
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt) (fun x hx => ?_)
    rw [interior_Ici] at hx
    have hx0 : 0 ≤ x := le_of_lt hx
    rw [(hd x).deriv]
    have h1 : exp (-(V * x)) ≤ exp (-(U * x)) :=
      exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right hUV.le hx0))
    have h2 := mul_le_mul_of_nonneg_left h1 (mul_nonneg hU.le hV.le)
    nlinarith
  have h0 : G 0 = 0 := by simp [hG]
  have := hmono (Set.self_mem_Ici) (Set.mem_Ici.mpr hk) hk
  rw [h0] at this
  simp only [hG] at this
  linarith

lemma gapC (t : ℝ) : t * exp (-t) ≤ 1 - exp (-t) := by
  have h := mul_le_mul_of_nonneg_right (add_one_le_exp t) (exp_pos (-t)).le
  rw [← exp_add, add_neg_cancel, exp_zero] at h
  nlinarith

/-- A lower bound for the determinant of `(1, e^(-U x_i), e^(-V x_i))`. -/
theorem det_lower {U V x1 x2 x3 : ℝ} (hU : 0 < U) (hUV : U < V) (h12 : x1 ≤ x2) (h23 : x2 ≤ x3) :
    U * V * (V - U) / 2 * ((x2 - x1) ^ 2 * (x3 - x2)) * exp (-(V * x2 + U * x3))
      ≤ (exp (-(V * x2)) - exp (-(V * x1))) * (exp (-(U * x3)) - exp (-(U * x2)))
        - (exp (-(U * x2)) - exp (-(U * x1))) * (exp (-(V * x3)) - exp (-(V * x2))) := by
  have hV : 0 < V := lt_trans hU hUV
  obtain ⟨h1, hh1⟩ : ∃ h1, h1 = x2 - x1 := ⟨_, rfl⟩
  obtain ⟨h2, hh2⟩ : ∃ h2, h2 = x3 - x2 := ⟨_, rfl⟩
  have h10 : 0 ≤ h1 := by rw [hh1]; linarith
  have h20 : 0 ≤ h2 := by rw [hh2]; linarith
  set AU : ℝ := (exp (U * h1) - 1) / U with hAU
  set AV : ℝ := (exp (V * h1) - 1) / V with hAV
  set BU : ℝ := (1 - exp (-(U * h2))) / U with hBU
  set BV : ℝ := (1 - exp (-(V * h2))) / V with hBV
  have e1 : exp (-(U * x1)) = exp (-(U * x2)) * exp (U * h1) := by
    rw [← exp_add, hh1]; congr 1; ring
  have e2 : exp (-(V * x1)) = exp (-(V * x2)) * exp (V * h1) := by
    rw [← exp_add, hh1]; congr 1; ring
  have e3 : exp (-(U * x3)) = exp (-(U * x2)) * exp (-(U * h2)) := by
    rw [← exp_add, hh2]; congr 1; ring
  have e4 : exp (-(V * x3)) = exp (-(V * x2)) * exp (-(V * h2)) := by
    rw [← exp_add, hh2]; congr 1; ring
  have hdet : (exp (-(V * x2)) - exp (-(V * x1))) * (exp (-(U * x3)) - exp (-(U * x2)))
        - (exp (-(U * x2)) - exp (-(U * x1))) * (exp (-(V * x3)) - exp (-(V * x2)))
      = exp (-(U * x2)) * exp (-(V * x2)) * (U * V) * (AV * BU - AU * BV) := by
    rw [e1, e2, e3, e4, hAU, hAV, hBU, hBV]
    have := hU.ne'
    have := hV.ne'
    field_simp
    ring
  have hAU0 : 0 ≤ AU :=
    div_nonneg (sub_nonneg.mpr (one_le_exp (mul_nonneg hU.le h10))) hU.le
  have hA : (V - U) * h1 ^ 2 / 2 ≤ AV - AU := gapA hU hUV h10
  have hB : BV ≤ BU := by
    rw [hBV, hBU, div_le_div_iff₀ hV hU]
    have := gapB hU hUV h20
    linarith
  have hBlow : h2 * exp (-(U * h2)) ≤ BU := by
    rw [hBU, le_div_iff₀ hU]
    have := gapC (U * h2)
    linarith
  have hBU0 : 0 ≤ BU := le_trans (mul_nonneg h20 (exp_pos _).le) hBlow
  have hmain : (V - U) * h1 ^ 2 / 2 * (h2 * exp (-(U * h2))) ≤ AV * BU - AU * BV := by
    have s1 : (V - U) * h1 ^ 2 / 2 * (h2 * exp (-(U * h2))) ≤ (AV - AU) * BU := by
      refine mul_le_mul hA hBlow (mul_nonneg h20 (exp_pos _).le) ?_
      exact le_trans (by
        have : 0 ≤ (V - U) * h1 ^ 2 := mul_nonneg (by linarith) (sq_nonneg _)
        linarith) hA
    have s2 : AU * BV ≤ AU * BU := mul_le_mul_of_nonneg_left hB hAU0
    nlinarith
  rw [hdet]
  have hpos : 0 ≤ exp (-(U * x2)) * exp (-(V * x2)) * (U * V) :=
    mul_nonneg (mul_nonneg (exp_pos _).le (exp_pos _).le) (mul_nonneg hU.le hV.le)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hmain hpos)
  have e5 : exp (-(V * x2 + U * x3))
      = exp (-(U * x2)) * exp (-(V * x2)) * exp (-(U * h2)) := by
    rw [← exp_add, ← exp_add, hh2]; congr 1; ring
  rw [e5, hh1, hh2]
  ring

/-- **The ray bound.** A three-term exponential with `|a| ≥ 1` is not small at three separated
points. -/
theorem no_three_small {U V a b c x1 x2 x3 ε : ℝ} (hU : 0 < U) (hUV : U < V) (ha : 1 ≤ |a|)
    (h0 : 0 ≤ x1) (h12 : x1 + 1 ≤ x2) (h23 : x2 + 1 ≤ x3)
    (hF1 : |a + b * exp (-(U * x1)) + c * exp (-(V * x1))| ≤ ε)
    (hF2 : |a + b * exp (-(U * x2)) + c * exp (-(V * x2))| ≤ ε)
    (hF3 : |a + b * exp (-(U * x3)) + c * exp (-(V * x3))| ≤ ε)
    (hε : 6 * ε < U * V * (V - U) / 2 * exp (-(V * x2 + U * x3))) : False := by
  have hV : 0 < V := lt_trans hU hUV
  set f1 := exp (-(U * x1)) with hf1
  set f2 := exp (-(U * x2)) with hf2
  set f3 := exp (-(U * x3)) with hf3
  set g1 := exp (-(V * x1)) with hg1
  set g2 := exp (-(V * x2)) with hg2
  set g3 := exp (-(V * x3)) with hg3
  set Δ : ℝ := (g2 - g1) * (f3 - f2) - (f2 - f1) * (g3 - g2) with hΔ
  have hlow := det_lower (x1 := x1) (x2 := x2) (x3 := x3) hU hUV (by linarith) (by linarith)
  rw [← hf1, ← hf2, ← hf3, ← hg1, ← hg2, ← hg3, ← hΔ] at hlow
  have hbig : U * V * (V - U) / 2 * exp (-(V * x2 + U * x3)) ≤ Δ := by
    refine le_trans ?_ hlow
    have h1 : (1 : ℝ) ≤ (x2 - x1) ^ 2 * (x3 - x2) := by
      have a1 : (1 : ℝ) ≤ (x2 - x1) ^ 2 := one_le_pow₀ (by linarith)
      have a2 : (1 : ℝ) ≤ x3 - x2 := by linarith
      exact one_le_mul_of_one_le_of_one_le a1 a2
    have h2 : 0 ≤ U * V * (V - U) / 2 :=
      div_nonneg (mul_nonneg (mul_nonneg hU.le hV.le) (by linarith)) (by norm_num)
    exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_right h2 h1) (exp_pos _).le
  have hle : ∀ W x : ℝ, 0 < W → 0 ≤ x → 0 < exp (-(W * x)) ∧ exp (-(W * x)) ≤ 1 := by
    intro W x hW hx
    exact ⟨exp_pos _, exp_le_one_iff.mpr (by have := mul_nonneg hW.le hx; linarith)⟩
  have x20 : 0 ≤ x2 := by linarith
  have x30 : 0 ≤ x3 := by linarith
  have p1 := hle U x1 hU h0
  have p2 := hle U x2 hU x20
  have p3 := hle U x3 hU x30
  have q1 := hle V x1 hV h0
  have q2 := hle V x2 hV x20
  have q3 := hle V x3 hV x30
  rw [← hf1] at p1; rw [← hf2] at p2; rw [← hf3] at p3
  rw [← hg1] at q1; rw [← hg2] at q2; rw [← hg3] at q3
  -- the cofactors of the first column
  set C1 : ℝ := f2 * g3 - g2 * f3 with hC1
  set C2 : ℝ := g1 * f3 - f1 * g3 with hC2
  set C3 : ℝ := f1 * g2 - g1 * f2 with hC3
  have hsum : C1 + C2 + C3 = -Δ := by rw [hC1, hC2, hC3, hΔ]; ring
  have hcr : a * -Δ = (a + b * f1 + c * g1) * C1 + (a + b * f2 + c * g2) * C2
      + (a + b * f3 + c * g3) * C3 := by
    rw [← hsum, hC1, hC2, hC3]; ring
  have hC : ∀ s t s' t' : ℝ, (0 < s ∧ s ≤ 1) → (0 < t ∧ t ≤ 1) → (0 < s' ∧ s' ≤ 1) →
      (0 < t' ∧ t' ≤ 1) → |s * t - s' * t'| ≤ 2 := by
    intro s t s' t' hs ht hs' ht'
    have m1 : s * t ≤ 1 := le_trans (mul_le_mul hs.2 ht.2 ht.1.le zero_le_one) (one_mul _).le
    have m2 : s' * t' ≤ 1 := le_trans (mul_le_mul hs'.2 ht'.2 ht'.1.le zero_le_one) (one_mul _).le
    have m3 : 0 ≤ s * t := mul_nonneg hs.1.le ht.1.le
    have m4 : 0 ≤ s' * t' := mul_nonneg hs'.1.le ht'.1.le
    rw [abs_le]; constructor <;> linarith
  have c1 : |C1| ≤ 2 := hC _ _ _ _ p2 q3 q2 p3
  have c2 : |C2| ≤ 2 := hC _ _ _ _ q1 p3 p1 q3
  have c3 : |C3| ≤ 2 := hC _ _ _ _ p1 q2 q1 p2
  have hε0 : 0 ≤ ε := le_trans (abs_nonneg _) hF1
  have hterm : ∀ F C : ℝ, |F| ≤ ε → |C| ≤ 2 → |F * C| ≤ ε * 2 := by
    intro F C hF hC'
    rw [abs_mul]; exact mul_le_mul hF hC' (abs_nonneg _) hε0
  have t1 := hterm _ _ hF1 c1
  have t2 := hterm _ _ hF2 c2
  have t3 := hterm _ _ hF3 c3
  have hup : |a * Δ| ≤ 6 * ε := by
    have hneg : |a * Δ| = |a * -Δ| := by rw [mul_neg, abs_neg]
    rw [hneg, hcr]
    refine le_trans (abs_add_le _ _) ?_
    have := abs_add_le ((a + b * f1 + c * g1) * C1) ((a + b * f2 + c * g2) * C2)
    linarith
  have hΔ0 : 0 ≤ Δ := le_trans (mul_nonneg (div_nonneg (mul_nonneg (mul_nonneg hU.le hV.le)
    (by linarith)) (by norm_num)) (exp_pos _).le) hbig
  have : Δ ≤ |a * Δ| := by
    rw [abs_mul, abs_of_nonneg hΔ0]
    exact le_mul_of_one_le_left hΔ0 ha
  linarith

/-! ## Three rays -/

lemma frequently_eq_of_finset {β : Type*} {D : ℕ → β} {s : Finset β}
    (h : ∀ᶠ t in atTop, D t ∈ s) : ∃ v ∈ s, ∃ᶠ t in atTop, D t = v := by
  by_contra hcon
  have h1 : ∀ v ∈ s, ∀ᶠ t in atTop, D t ≠ v := by
    intro v hv
    have := fun hf => hcon ⟨v, hv, hf⟩
    exact not_frequently.mp this
  have h2 : ∀ᶠ t in atTop, ∀ v ∈ s, D t ≠ v := (eventually_all_finset s).mpr h1
  obtain ⟨t, ht1, ht2⟩ := (h.and h2).exists
  exact ht2 _ ht1 rfl

/-- The part common to the simple and the double case: after passing to a subsequence the three
determinants are constant and the ratios converge to `1 < R < S`. -/
lemma limit_data {α κ Λ : ℝ} (hκ : κ ≠ 0) (n m : Fin 3 → ℕ → ℤ)
    (hpos : ∀ t, 0 < n 0 t) (h01 : ∀ t, n 0 t < n 1 t) (h12 : ∀ t, n 1 t < n 2 t)
    (hΛ : ∀ t, (n 2 t : ℝ) ≤ Λ * n 0 t)
    (hdet : ∀ i j : Fin 3, i < j → ∀ t, n i t * m j t - m i t * n j t ≠ 0)
    (htend : ∀ j, Tendsto (fun t => (n j t : ℝ) * ((m j t : ℝ) - α * n j t)) atTop (𝓝 κ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ d01 d02 d12 : ℤ, d01 ≠ 0 ∧ d02 ≠ 0 ∧
      (∀ t, n 0 (φ t) * m 1 (φ t) - m 0 (φ t) * n 1 (φ t) = d01) ∧
      (∀ t, n 0 (φ t) * m 2 (φ t) - m 0 (φ t) * n 2 (φ t) = d02) ∧
      (∀ t, n 1 (φ t) * m 2 (φ t) - m 1 (φ t) * n 2 (φ t) = d12) ∧
      ∃ R S : ℝ, 1 < R ∧ R < S ∧
        Tendsto (fun t => (n 1 (φ t) : ℝ) / n 0 (φ t)) atTop (𝓝 R) ∧
        Tendsto (fun t => (n 2 (φ t) : ℝ) / n 0 (φ t)) atTop (𝓝 S) ∧
        (d01 : ℝ) = κ * (1 / R - R) ∧ (d02 : ℝ) = κ * (1 / S - S) := by
  classical
  have hn0 : ∀ t, (0 : ℝ) < n 0 t := fun t => by exact_mod_cast hpos t
  have hn1 : ∀ t, (n 0 t : ℝ) < n 1 t := fun t => by exact_mod_cast h01 t
  have hn2 : ∀ t, (n 1 t : ℝ) < n 2 t := fun t => by exact_mod_cast h12 t
  have hnj : ∀ j t, (0 : ℝ) < n j t ∧ (n 0 t : ℝ) ≤ n j t ∧ (n j t : ℝ) ≤ Λ * n 0 t := by
    intro j t
    have a := hn0 t
    have b := hn1 t
    have c := hn2 t
    have d := hΛ t
    fin_cases j
    · exact ⟨a, le_rfl, le_trans (le_of_lt (lt_trans b c)) d⟩
    · exact ⟨lt_trans a b, b.le, le_trans c.le d⟩
    · exact ⟨lt_trans a (lt_trans b c), (lt_trans b c).le, d⟩
  have hΛ1 : 1 ≤ Λ := by
    have h := (hnj 0 0).2.2
    have := hn0 0
    nlinarith
  set w : Fin 3 → ℕ → ℝ := fun j t => (n j t : ℝ) * ((m j t : ℝ) - α * n j t) with hw
  -- the determinants as reals
  have hdw : ∀ i j : Fin 3, ∀ t, ((n i t * m j t - m i t * n j t : ℤ) : ℝ)
      = (n i t : ℝ) / n j t * w j t - (n j t : ℝ) / n i t * w i t := by
    intro i j t
    have a := (hnj i t).1.ne'
    have b := (hnj j t).1.ne'
    simp only [hw]
    push_cast
    field_simp
    ring
  have hwb : ∀ᶠ t in atTop, ∀ j, |w j t| ≤ |κ| + 1 := by
    rw [eventually_all]
    intro j
    have h1 : Tendsto (fun t => |w j t|) atTop (𝓝 |κ|) := (htend j).abs
    exact h1.eventually_le_const (by linarith)
  set K : ℤ := ⌈Λ * (|κ| + 1) + Λ * (|κ| + 1)⌉ with hK
  have hbound : ∀ᶠ t in atTop, ∀ i j : Fin 3,
      n i t * m j t - m i t * n j t ∈ Finset.Icc (-K) K := by
    filter_upwards [hwb] with t ht i j
    have hratio : ∀ a b : Fin 3, |(n a t : ℝ) / n b t| ≤ Λ := by
      intro a b
      have pa := hnj a t
      have pb := hnj b t
      rw [abs_of_pos (div_pos pa.1 pb.1), div_le_iff₀ pb.1]
      exact le_trans pa.2.2 (mul_le_mul_of_nonneg_left pb.2.1 (by linarith))
    have h1 : |((n i t * m j t - m i t * n j t : ℤ) : ℝ)|
        ≤ Λ * (|κ| + 1) + Λ * (|κ| + 1) := by
      rw [hdw]
      refine le_trans (abs_sub _ _) (add_le_add ?_ ?_)
      · rw [abs_mul]; exact mul_le_mul (hratio i j) (ht j) (abs_nonneg _) (by linarith)
      · rw [abs_mul]; exact mul_le_mul (hratio j i) (ht i) (abs_nonneg _) (by linarith)
    have h2 : |((n i t * m j t - m i t * n j t : ℤ) : ℝ)| ≤ (K : ℝ) :=
      le_trans h1 (Int.le_ceil _)
    have h3 : |n i t * m j t - m i t * n j t| ≤ K := by exact_mod_cast h2
    rw [abs_le] at h3
    exact Finset.mem_Icc.mpr h3
  set D : ℕ → ℤ × ℤ × ℤ := fun t => (n 0 t * m 1 t - m 0 t * n 1 t,
    n 0 t * m 2 t - m 0 t * n 2 t, n 1 t * m 2 t - m 1 t * n 2 t) with hD
  have hDmem : ∀ᶠ t in atTop, D t ∈ Finset.Icc (-K) K ×ˢ (Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K) := by
    filter_upwards [hbound] with t ht
    exact Finset.mem_product.mpr ⟨ht 0 1, Finset.mem_product.mpr ⟨ht 0 2, ht 1 2⟩⟩
  obtain ⟨v, _, hv⟩ := frequently_eq_of_finset hDmem
  obtain ⟨φ1, hφ1, hφ1v⟩ := extraction_of_frequently_atTop hv
  set r : ℕ → ℝ × ℝ := fun t => ((n 1 (φ1 t) : ℝ) / n 0 (φ1 t), (n 2 (φ1 t) : ℝ) / n 0 (φ1 t))
    with hr
  have hrmem : ∀ t, r t ∈ Set.Icc (1 : ℝ) Λ ×ˢ Set.Icc (1 : ℝ) Λ := by
    intro t
    have a := hn0 (φ1 t)
    have key : ∀ j : Fin 3, (n j (φ1 t) : ℝ) / n 0 (φ1 t) ∈ Set.Icc (1 : ℝ) Λ := by
      intro j
      have p := hnj j (φ1 t)
      refine ⟨?_, ?_⟩
      · rw [le_div_iff₀ a, one_mul]; exact p.2.1
      · rw [div_le_iff₀ a]; exact p.2.2
    exact ⟨key 1, key 2⟩
  obtain ⟨⟨R, S⟩, hRS, φ2, hφ2, hlim⟩ := (isCompact_Icc.prod isCompact_Icc).tendsto_subseq hrmem
  set φ : ℕ → ℕ := fun t => φ1 (φ2 t) with hφ
  have hφm : StrictMono φ := hφ1.comp hφ2
  have hφt : Tendsto φ atTop atTop := hφm.tendsto_atTop
  have hR : Tendsto (fun t => (n 1 (φ t) : ℝ) / n 0 (φ t)) atTop (𝓝 R) :=
    (continuous_fst.tendsto (R, S)).comp hlim
  have hS : Tendsto (fun t => (n 2 (φ t) : ℝ) / n 0 (φ t)) atTop (𝓝 S) :=
    (continuous_snd.tendsto (R, S)).comp hlim
  have hc : ∀ t, D (φ t) = v := fun t => hφ1v (φ2 t)
  have h01c : ∀ t, n 0 (φ t) * m 1 (φ t) - m 0 (φ t) * n 1 (φ t) = v.1 :=
    fun t => congrArg Prod.fst (hc t)
  have h02c : ∀ t, n 0 (φ t) * m 2 (φ t) - m 0 (φ t) * n 2 (φ t) = v.2.1 :=
    fun t => congrArg (fun z => z.2.1) (hc t)
  have h12c : ∀ t, n 1 (φ t) * m 2 (φ t) - m 1 (φ t) * n 2 (φ t) = v.2.2 :=
    fun t => congrArg (fun z => z.2.2) (hc t)
  have hd01 : v.1 ≠ 0 := by rw [← h01c 0]; exact hdet 0 1 (by decide) _
  have hd02 : v.2.1 ≠ 0 := by rw [← h02c 0]; exact hdet 0 2 (by decide) _
  have hd12 : v.2.2 ≠ 0 := by rw [← h12c 0]; exact hdet 1 2 (by decide) _
  have hR1 : 1 ≤ R := hRS.1.1
  have hS1 : 1 ≤ S := hRS.2.1
  have hRpos : (0 : ℝ) < R := by linarith
  have hSpos : (0 : ℝ) < S := by linarith
  have hwφ : ∀ j, Tendsto (fun t => w j (φ t)) atTop (𝓝 κ) := fun j => (htend j).comp hφt
  -- limits of the determinants
  have lim : ∀ (i j : Fin 3) (d : ℤ) (q : ℝ), q ≠ 0 →
      (∀ t, n i (φ t) * m j (φ t) - m i (φ t) * n j (φ t) = d) →
      Tendsto (fun t => (n j (φ t) : ℝ) / n i (φ t)) atTop (𝓝 q) →
      (d : ℝ) = κ * (1 / q - q) := by
    intro i j d q hq hdc hq'
    have h1 : Tendsto (fun t => ((n j (φ t) : ℝ) / n i (φ t))⁻¹ * w j (φ t)
        - (n j (φ t) : ℝ) / n i (φ t) * w i (φ t)) atTop (𝓝 (q⁻¹ * κ - q * κ)) :=
      ((hq'.inv₀ hq).mul (hwφ j)).sub (hq'.mul (hwφ i))
    have h2 : (fun t => ((n j (φ t) : ℝ) / n i (φ t))⁻¹ * w j (φ t)
        - (n j (φ t) : ℝ) / n i (φ t) * w i (φ t)) = fun _ => (d : ℝ) := by
      funext t
      rw [inv_div, ← hdw, hdc]
    rw [h2] at h1
    have := tendsto_nhds_unique h1 tendsto_const_nhds
    rw [← this]; field_simp
  have e01 : (v.1 : ℝ) = κ * (1 / R - R) := lim 0 1 v.1 R hRpos.ne' h01c hR
  have e02 : (v.2.1 : ℝ) = κ * (1 / S - S) := lim 0 2 v.2.1 S hSpos.ne' h02c hS
  have h21 : Tendsto (fun t => (n 2 (φ t) : ℝ) / n 1 (φ t)) atTop (𝓝 (S / R)) := by
    have := hS.div hR hRpos.ne'
    refine this.congr (fun t => ?_)
    have a := (hn0 (φ t)).ne'
    simp only [Pi.div_apply]
    field_simp
  have e12 : (v.2.2 : ℝ) = κ * (1 / (S / R) - S / R) :=
    lim 1 2 v.2.2 (S / R) (div_pos hSpos hRpos).ne' h12c h21
  have hRne : R ≠ 1 := by
    intro h
    apply hd01
    have : (v.1 : ℝ) = 0 := by rw [e01, h]; norm_num
    exact_mod_cast this
  have hRS' : R ≤ S := by
    refine le_of_tendsto_of_tendsto' hR hS (fun t => ?_)
    exact div_le_div_of_nonneg_right (hn2 (φ t)).le (hn0 (φ t)).le
  have hSne : S ≠ R := by
    intro h
    apply hd12
    have : (v.2.2 : ℝ) = 0 := by rw [e12, h, div_self hRpos.ne']; norm_num
    exact_mod_cast this
  exact ⟨φ, hφm, v.1, v.2.1, v.2.2, hd01, hd02, h01c, h02c, h12c, R, S,
    lt_of_le_of_ne hR1 (Ne.symm hRne), lt_of_le_of_ne hRS' (Ne.symm hSne), hR, hS, e01, e02⟩

/-- The exact relation between the two ratios. -/
lemma ratio_relation {n0 n1 n2 m0 m1 m2 d01 d02 d12 : ℤ} (h0 : n0 ≠ 0) (hd : d01 ≠ 0)
    (h01 : n0 * m1 - m0 * n1 = d01) (h02 : n0 * m2 - m0 * n2 = d02)
    (h12 : n1 * m2 - m1 * n2 = d12) :
    (n2 : ℝ) / n0 = ((d02 : ℝ) * ((n1 : ℝ) / n0) - d12) / d01 := by
  have key : n0 * d12 - n1 * d02 + n2 * d01 = 0 := by
    rw [← h01, ← h02, ← h12]; ring
  have keyR : (n0 : ℝ) * d12 - n1 * d02 + n2 * d01 = 0 := by exact_mod_cast key
  have a : (n0 : ℝ) ≠ 0 := by exact_mod_cast h0
  have b : (d01 : ℝ) ≠ 0 := by exact_mod_cast hd
  field_simp
  linear_combination keyR

/-- `α` satisfies no nonzero integer polynomial of degree at most two. -/
def NotQuadratic (α : ℝ) : Prop :=
  ∀ a b c : ℤ, (a : ℝ) * α ^ 2 + b * α + c = 0 → a = 0 ∧ b = 0 ∧ c = 0

/-- **Three rays, simple root.** -/
theorem no_three_rays_simple {α κ Λ C : ℝ} (hκ : κ ≠ 0) (hα : NotQuadratic α)
    (n m : Fin 3 → ℕ → ℤ)
    (hpos : ∀ t, 0 < n 0 t) (h01 : ∀ t, n 0 t < n 1 t) (h12 : ∀ t, n 1 t < n 2 t)
    (hΛ : ∀ t, (n 2 t : ℝ) ≤ Λ * n 0 t)
    (htop : Tendsto (fun t => (n 0 t : ℝ)) atTop atTop)
    (hdet : ∀ i j : Fin 3, i < j → ∀ t, n i t * m j t - m i t * n j t ≠ 0)
    (hexp : ∀ j t, |(n j t : ℝ) * ((m j t : ℝ) - α * n j t) - κ| ≤ C / (n j t : ℝ) ^ 2) :
    False := by
  classical
  have hn0 : ∀ t, (0 : ℝ) < n 0 t := fun t => by exact_mod_cast hpos t
  have hn0one : ∀ t, (1 : ℝ) ≤ n 0 t := fun t => by
    have : (1 : ℤ) ≤ n 0 t := hpos t
    exact_mod_cast this
  have hnj : ∀ j t, (n 0 t : ℝ) ≤ n j t ∧ (n j t : ℝ) ≤ Λ * n 0 t := by
    intro j t
    have b : (n 0 t : ℝ) < n 1 t := by exact_mod_cast h01 t
    have c : (n 1 t : ℝ) < n 2 t := by exact_mod_cast h12 t
    have d := hΛ t
    fin_cases j
    · exact ⟨le_rfl, le_trans (le_of_lt (lt_trans b c)) d⟩
    · exact ⟨b.le, le_trans c.le d⟩
    · exact ⟨(lt_trans b c).le, d⟩
  have hC0 : 0 ≤ C := by
    have h := le_trans (abs_nonneg _) (hexp 0 0)
    have h2 : (0 : ℝ) < (n 0 0 : ℝ) ^ 2 := pow_pos (hn0 0) 2
    have := (div_nonneg_iff.mp h)
    rcases this with ⟨a, _⟩ | ⟨_, b⟩
    · exact a
    · linarith
  have hwC : ∀ j t, |(n j t : ℝ) * ((m j t : ℝ) - α * n j t) - κ| ≤ C / (n 0 t : ℝ) ^ 2 := by
    intro j t
    refine le_trans (hexp j t) (div_le_div_of_nonneg_left hC0 (pow_pos (hn0 t) 2) ?_)
    exact pow_le_pow_left₀ (hn0 t).le (hnj j t).1 2
  have hsqtop : Tendsto (fun t => C / (n 0 t : ℝ) ^ 2) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds ((tendsto_pow_atTop two_ne_zero).comp htop)
  have htend : ∀ j, Tendsto (fun t => (n j t : ℝ) * ((m j t : ℝ) - α * n j t)) atTop (𝓝 κ) := by
    intro j
    rw [tendsto_iff_norm_sub_tendsto_zero]
    refine squeeze_zero (fun _ => norm_nonneg _) (fun t => ?_) hsqtop
    rw [Real.norm_eq_abs]; exact hwC j t
  obtain ⟨φ, hφ, d01, d02, d12, hd01, hd02, c01, c02, c12, R, S, hR1, hRS, hR, hS, e01, e02⟩ :=
    limit_data hκ n m hpos h01 h12 hΛ hdet htend
  have hRpos : (0 : ℝ) < R := by linarith
  have hSpos : (0 : ℝ) < S := by linarith
  have hd01R : (d01 : ℝ) ≠ 0 := by exact_mod_cast hd01
  have hd02R : (d02 : ℝ) ≠ 0 := by exact_mod_cast hd02
  have hSrel : S = ((d02 : ℝ) * R - d12) / d01 := by
    have h1 : Tendsto (fun t => ((d02 : ℝ) * ((n 1 (φ t) : ℝ) / n 0 (φ t)) - d12) / d01) atTop
        (𝓝 (((d02 : ℝ) * R - d12) / d01)) := ((hR.const_mul _).sub_const _).div_const _
    refine tendsto_nhds_unique hS (h1.congr (fun t => ?_))
    exact (ratio_relation (hpos (φ t)).ne' hd01 (c01 t) (c02 t) (c12 t)).symm
  have hd12 : d12 ≠ 0 := by
    rw [← c12 0]; exact hdet 1 2 (by decide) _
  set A : ℤ := -(d02 * d12) with hA
  set B : ℤ := d02 ^ 2 + d12 ^ 2 - d01 ^ 2 with hB
  have hA0 : A ≠ 0 := neg_ne_zero.mpr (mul_ne_zero hd02 hd12)
  have hquad : (A : ℝ) * R ^ 2 + B * R + A = 0 := by
    have k1 : (d01 : ℝ) * (1 / S - S) = d02 * (1 / R - R) := by rw [e01, e02]; ring
    have k2 : (d01 : ℝ) * S = d02 * R - d12 := by rw [hSrel]; field_simp
    have k3 : (d01 : ℝ) * (1 / S) * R = d02 - d12 * R := by
      have h1 : (d01 : ℝ) * (1 / S) = d02 / R - d12 := by
        have : (d01 : ℝ) * (1 / S) = d02 * (1 / R - R) + d01 * S := by
          rw [← k1]; ring
        rw [this, k2]; ring
      rw [h1]; field_simp
    have k4 : (d01 : ℝ) ^ 2 * R = (d02 - d12 * R) * (d02 * R - d12) := by
      rw [← k3, ← k2]; field_simp
    simp only [hA, hB]
    push_cast
    linear_combination -k4
  set q : ℤ → ℤ → ℤ := fun v1 v2 => A * v1 ^ 2 + B * v1 * v2 + A * v2 ^ 2 with hq
  have hfac : ∀ v1 v2 : ℝ, (A : ℝ) * v1 ^ 2 + B * v1 * v2 + A * v2 ^ 2
      = A * (v2 - R * v1) * (v2 - v1 / R) := by
    intro v1 v2
    have hBv : (B : ℝ) = -(A * (R + 1 / R)) := by
      have : (B : ℝ) * R = -(A * (R ^ 2 + 1)) := by linear_combination hquad
      field_simp
      linear_combination this
    rw [hBv]; field_simp; ring
  -- the rate of convergence of the first ratio
  obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun t => (n 1 (φ t) : ℝ) / n 0 (φ t) := ⟨_, rfl⟩
  have hρ1 : ∀ t, 1 ≤ ρ t ∧ ρ t ≤ Λ := by
    intro t
    rw [hρ]
    have p := hnj 1 (φ t)
    refine ⟨?_, ?_⟩
    · rw [le_div_iff₀ (hn0 _), one_mul]; exact p.1
    · rw [div_le_iff₀ (hn0 _)]; exact p.2
  have hΛ1 : 1 ≤ Λ := le_trans (hρ1 0).1 (hρ1 0).2
  set C2 : ℝ := (1 + Λ) * C / |κ| with hC2
  have hκa : 0 < |κ| := abs_pos.mpr hκ
  have hrate : ∀ t, |ρ t - R| ≤ C2 / (n 0 (φ t) : ℝ) ^ 2 := by
    intro t
    have a := (hn0 (φ t)).ne'
    have b : (n 1 (φ t) : ℝ) ≠ 0 := (lt_of_lt_of_le (hn0 _) (hnj 1 (φ t)).1).ne'
    have hr := hρ1 t
    have hrpos : 0 < ρ t := by linarith [hr.1]
    have hdr : (d01 : ℝ) - κ * (1 / ρ t - ρ t)
        = (1 / ρ t) * ((n 1 (φ t) : ℝ) * ((m 1 (φ t) : ℝ) - α * n 1 (φ t)) - κ)
          - ρ t * ((n 0 (φ t) : ℝ) * ((m 0 (φ t) : ℝ) - α * n 0 (φ t)) - κ) := by
      rw [← c01 t, hρ]
      push_cast
      field_simp
      ring
    have h1 : |(d01 : ℝ) - κ * (1 / ρ t - ρ t)| ≤ (1 + Λ) * (C / (n 0 (φ t) : ℝ) ^ 2) := by
      rw [hdr]
      refine le_trans (abs_sub _ _) ?_
      have s1 : |1 / ρ t| ≤ 1 := by
        rw [abs_of_pos (div_pos one_pos hrpos), div_le_one hrpos]; exact hr.1
      have s2 : |ρ t| ≤ Λ := by rw [abs_of_pos hrpos]; exact hr.2
      rw [abs_mul, abs_mul]
      have t1 := mul_le_mul s1 (hwC 1 (φ t)) (abs_nonneg _) zero_le_one
      have t2 := mul_le_mul s2 (hwC 0 (φ t)) (abs_nonneg _) (by linarith)
      linarith
    have h2 : (d01 : ℝ) - κ * (1 / ρ t - ρ t) = κ * ((ρ t - R) * (1 + 1 / (ρ t * R))) := by
      rw [e01]; have := hrpos.ne'; have := hRpos.ne'; field_simp; ring
    rw [h2, abs_mul, abs_mul] at h1
    have h3 : (1 : ℝ) ≤ |1 + 1 / (ρ t * R)| := by
      have : 0 ≤ 1 / (ρ t * R) := (div_pos one_pos (mul_pos hrpos hRpos)).le
      rw [abs_of_nonneg (by linarith)]; linarith
    have h4 : |κ| * |ρ t - R| ≤ (1 + Λ) * (C / (n 0 (φ t) : ℝ) ^ 2) :=
      le_trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right (abs_nonneg _) h3) hκa.le) h1
    have e : C2 / (n 0 (φ t) : ℝ) ^ 2 = (1 + Λ) * (C / (n 0 (φ t) : ℝ) ^ 2) / |κ| := by
      rw [hC2]; ring
    rw [e, le_div_iff₀ hκa, mul_comm]; exact h4
  -- the two integer rows
  set uu : Fin 3 → ℕ → ℝ := fun j t => (m j (φ t) : ℝ) - α * n j (φ t) with huu
  set M : ℝ := |κ| + C with hM
  have hM0 : 0 ≤ M := by positivity
  have hwM : ∀ j t, |(n j (φ t) : ℝ) * uu j t| ≤ M := by
    intro j t
    have h1 := hwC j (φ t)
    have h2 : C / (n 0 (φ t) : ℝ) ^ 2 ≤ C :=
      div_le_self hC0 (one_le_pow₀ (hn0one _))
    have h3 := abs_sub_abs_le_abs_sub ((n j (φ t) : ℝ) * uu j t) κ
    simp only [huu] at h3 ⊢
    rw [hM]; linarith
  have huM : ∀ j t, |uu j t| ≤ M / (n 0 (φ t) : ℝ) := by
    intro j t
    have h1 := hwM j t
    have h2 := (hnj j (φ t)).1
    have h3 : (n 0 (φ t) : ℝ) * |uu j t| ≤ M := by
      refine le_trans ?_ h1
      rw [abs_mul, abs_of_pos (lt_of_lt_of_le (hn0 _) h2)]
      exact mul_le_mul_of_nonneg_right h2 (abs_nonneg _)
    rw [le_div_iff₀ (hn0 _), mul_comm]; exact h3
  set E : ℝ := Λ * C2 + 2 * (1 + |α|) * (Λ + 1) * (M + 1) with hE
  have hC20 : 0 ≤ C2 := by rw [hC2]; exact div_nonneg (mul_nonneg (by linarith) hC0) hκa.le
  -- smallness of the first factor
  have hX : ∀ t, |(n 1 (φ t) : ℝ) - R * n 0 (φ t)| ≤ C2 / (n 0 (φ t) : ℝ) := by
    intro t
    have a := hn0 (φ t)
    have e : (n 1 (φ t) : ℝ) - R * n 0 (φ t) = (n 0 (φ t) : ℝ) * (ρ t - R) := by
      rw [hρ]; have := a.ne'; field_simp
    rw [e, abs_mul, abs_of_pos a]
    refine le_trans (mul_le_mul_of_nonneg_left (hrate t) a.le) (le_of_eq ?_)
    have := a.ne'; field_simp
  have hY : ∀ t, |(m 1 (φ t) : ℝ) - R * m 0 (φ t)|
      ≤ (|α| * C2 + M + R * M) / (n 0 (φ t) : ℝ) := by
    intro t
    have a := hn0 (φ t)
    have e : (m 1 (φ t) : ℝ) - R * m 0 (φ t)
        = α * ((n 1 (φ t) : ℝ) - R * n 0 (φ t)) + (uu 1 t - R * uu 0 t) := by
      simp only [huu]; ring
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    have t1 : |α * ((n 1 (φ t) : ℝ) - R * n 0 (φ t))| ≤ |α| * (C2 / (n 0 (φ t) : ℝ)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hX t) (abs_nonneg _)
    have t2 : |uu 1 t - R * uu 0 t| ≤ M / (n 0 (φ t) : ℝ) + R * (M / (n 0 (φ t) : ℝ)) := by
      refine le_trans (abs_sub _ _) (add_le_add (huM 1 t) ?_)
      rw [abs_mul, abs_of_pos hRpos]
      exact mul_le_mul_of_nonneg_left (huM 0 t) hRpos.le
    have e2 : (|α| * C2 + M + R * M) / (n 0 (φ t) : ℝ)
        = |α| * (C2 / (n 0 (φ t) : ℝ)) + (M / (n 0 (φ t) : ℝ) + R * (M / (n 0 (φ t) : ℝ))) := by
      ring
    rw [e2]; exact add_le_add t1 t2
  -- size of the second factor
  have hRΛ : R ≤ Λ := le_of_tendsto' hR (fun t => by
    have := (hρ1 t).2; rw [hρ] at this; exact this)
  have hnbig : ∀ j t, |(n j (φ t) : ℝ)| ≤ Λ * n 0 (φ t) := by
    intro j t
    rw [abs_of_pos (lt_of_lt_of_le (hn0 _) (hnj j (φ t)).1)]
    exact (hnj j (φ t)).2
  have hmbig : ∀ j t, |(m j (φ t) : ℝ)| ≤ (|α| * Λ + M) * n 0 (φ t) := by
    intro j t
    have e : (m j (φ t) : ℝ) = α * n j (φ t) + uu j t := by simp only [huu]; ring
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    have t1 : |α * (n j (φ t) : ℝ)| ≤ |α| * (Λ * n 0 (φ t)) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hnbig j t) (abs_nonneg _)
    have t2 : |uu j t| ≤ M * n 0 (φ t) := by
      refine le_trans (huM j t) ?_
      rw [div_le_iff₀ (hn0 _)]
      have h1 := one_le_mul_of_one_le_of_one_le (hn0one (φ t)) (hn0one (φ t))
      nlinarith [mul_le_mul_of_nonneg_left h1 hM0]
    have e2 : (|α| * Λ + M) * (n 0 (φ t) : ℝ)
        = |α| * (Λ * n 0 (φ t)) + M * n 0 (φ t) := by ring
    rw [e2]; exact add_le_add t1 t2
  -- the three values of the form are bounded integers
  have hqb : ∀ (v1 v2 : ℕ → ℝ) (c1 c2 : ℝ), 0 ≤ c1 → 0 ≤ c2 →
      (∀ t, |v2 t - R * v1 t| ≤ c1 / (n 0 (φ t) : ℝ)) →
      (∀ t, |v2 t - v1 t / R| ≤ c2 * (n 0 (φ t) : ℝ)) →
      ∀ t, |(A : ℝ) * v1 t ^ 2 + B * v1 t * v2 t + A * v2 t ^ 2| ≤ |(A : ℝ)| * c1 * c2 := by
    intro v1 v2 c1 c2 hc1 _ h1 h2 t
    have a := hn0 (φ t)
    rw [hfac, abs_mul, abs_mul]
    refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left (h1 t) (abs_nonneg _)) (h2 t)
      (abs_nonneg _) (mul_nonneg (abs_nonneg _) (div_nonneg hc1 a.le))) (le_of_eq ?_)
    have := a.ne'; field_simp
  have second : ∀ (v1 v2 : ℝ) (c1 c2 N : ℝ), |v1| ≤ c1 * N → |v2| ≤ c2 * N →
      |v2 - v1 / R| ≤ (c2 + c1) * N := by
    intro v1 v2 c1 c2 N h1 h2
    refine le_trans (abs_sub _ _) ?_
    have : |v1 / R| ≤ |v1| := by
      rw [abs_div, abs_of_pos hRpos]
      exact div_le_self (abs_nonneg _) hR1.le
    nlinarith
  set cX : ℝ := Λ + Λ with hcX
  set cY : ℝ := (|α| * Λ + M) + (|α| * Λ + M) with hcY
  set c1Y : ℝ := |α| * C2 + M + R * M with hc1Y
  have hc1Y0 : 0 ≤ c1Y := by positivity
  have hcX0 : 0 ≤ cX := by rw [hcX]; linarith
  have hcY0 : 0 ≤ cY := by
    have : 0 ≤ |α| * Λ + M := add_nonneg (mul_nonneg (abs_nonneg _) (by linarith)) hM0
    rw [hcY]; linarith
  have b1 := hqb (fun t => (n 0 (φ t) : ℝ)) (fun t => (n 1 (φ t) : ℝ)) C2 cX hC20 hcX0 hX
    (fun t => by
      have := second _ _ Λ Λ _ (hnbig 0 t) (hnbig 1 t)
      rw [hcX]; exact this)
  have b2 := hqb (fun t => (m 0 (φ t) : ℝ)) (fun t => (m 1 (φ t) : ℝ)) c1Y cY hc1Y0 hcY0 hY
    (fun t => by
      have := second _ _ _ _ _ (hmbig 0 t) (hmbig 1 t)
      rw [hcY]; exact this)
  have b3 := hqb (fun t => (n 0 (φ t) : ℝ) + m 0 (φ t)) (fun t => (n 1 (φ t) : ℝ) + m 1 (φ t))
    (C2 + c1Y) (cX + cY) (add_nonneg hC20 hc1Y0) (add_nonneg hcX0 hcY0)
    (fun t => by
      have e : (n 1 (φ t) : ℝ) + m 1 (φ t) - R * ((n 0 (φ t) : ℝ) + m 0 (φ t))
          = ((n 1 (φ t) : ℝ) - R * n 0 (φ t)) + ((m 1 (φ t) : ℝ) - R * m 0 (φ t)) := by ring
      rw [e, add_div]
      exact le_trans (abs_add_le _ _) (add_le_add (hX t) (hY t)))
    (fun t => by
      have e : (n 1 (φ t) : ℝ) + m 1 (φ t) - ((n 0 (φ t) : ℝ) + m 0 (φ t)) / R
          = ((n 1 (φ t) : ℝ) - (n 0 (φ t) : ℝ) / R)
            + ((m 1 (φ t) : ℝ) - (m 0 (φ t) : ℝ) / R) := by ring
      rw [e, add_mul]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · have := second _ _ Λ Λ _ (hnbig 0 t) (hnbig 1 t)
        rw [hcX]; exact this
      · have := second _ _ _ _ _ (hmbig 0 t) (hmbig 1 t)
        rw [hcY]; exact this)
  set Q1 : ℕ → ℤ := fun t => q (n 0 (φ t)) (n 1 (φ t)) with hQ1
  set Q2 : ℕ → ℤ := fun t => q (m 0 (φ t)) (m 1 (φ t)) with hQ2
  set Q3 : ℕ → ℤ := fun t => q (n 0 (φ t) + m 0 (φ t)) (n 1 (φ t) + m 1 (φ t)) with hQ3
  set Kb : ℝ := |(A : ℝ)| * C2 * cX + |(A : ℝ)| * c1Y * cY
    + |(A : ℝ)| * (C2 + c1Y) * (cX + cY) with hKb
  set K : ℤ := ⌈Kb⌉ with hK
  have mem : ∀ (z : ℤ) (c : ℝ), |(z : ℝ)| ≤ c → c ≤ Kb → z ∈ Finset.Icc (-K) K := by
    intro z c h1 h2
    have h3 : |(z : ℝ)| ≤ (K : ℝ) := le_trans (le_trans h1 h2) (Int.le_ceil _)
    have h4 : |z| ≤ K := by exact_mod_cast h3
    rw [abs_le] at h4
    exact Finset.mem_Icc.mpr h4
  have n1 : 0 ≤ |(A : ℝ)| * C2 * cX := mul_nonneg (mul_nonneg (abs_nonneg _) hC20) hcX0
  have n2 : 0 ≤ |(A : ℝ)| * c1Y * cY := mul_nonneg (mul_nonneg (abs_nonneg _) hc1Y0) hcY0
  have n3 : 0 ≤ |(A : ℝ)| * (C2 + c1Y) * (cX + cY) :=
    mul_nonneg (mul_nonneg (abs_nonneg _) (add_nonneg hC20 hc1Y0)) (add_nonneg hcX0 hcY0)
  have hmemQ : ∀ᶠ t in atTop, (Q1 t, Q2 t, Q3 t)
      ∈ Finset.Icc (-K) K ×ˢ (Finset.Icc (-K) K ×ˢ Finset.Icc (-K) K) := by
    refine Eventually.of_forall (fun t => ?_)
    refine Finset.mem_product.mpr ⟨?_, Finset.mem_product.mpr ⟨?_, ?_⟩⟩
    · refine mem _ (|(A : ℝ)| * C2 * cX) ?_ (by rw [hKb]; linarith)
      have := b1 t
      simp only [hQ1, hq]; push_cast; exact this
    · refine mem _ (|(A : ℝ)| * c1Y * cY) ?_ (by rw [hKb]; linarith)
      have := b2 t
      simp only [hQ2, hq]; push_cast; exact this
    · refine mem _ (|(A : ℝ)| * (C2 + c1Y) * (cX + cY)) ?_ (by rw [hKb]; linarith)
      have := b3 t
      simp only [hQ3, hq]; push_cast; exact this
  obtain ⟨v, _, hv⟩ := frequently_eq_of_finset hmemQ
  obtain ⟨ψ, hψ, hψv⟩ := extraction_of_frequently_atTop hv
  set P : ℤ := v.1 with hP
  set Sg : ℤ := v.2.1 with hSg
  set Up : ℤ := v.2.2 - v.1 - v.2.1 with hUp
  have c1' : ∀ t, Q1 (ψ t) = P := fun t => congrArg Prod.fst (hψv t)
  have c2' : ∀ t, Q2 (ψ t) = Sg := fun t => congrArg (fun z => z.2.1) (hψv t)
  have c3' : ∀ t, Q3 (ψ t) = v.2.2 := fun t => congrArg (fun z => z.2.2) (hψv t)
  -- `Y - α X` tends to zero
  have hu0 : ∀ j, Tendsto (fun t => uu j (ψ t)) atTop (𝓝 0) := by
    intro j
    have h1 : Tendsto (fun t => M / (n 0 (φ (ψ t)) : ℝ)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds
        (htop.comp ((hφ.comp hψ).tendsto_atTop))
    refine squeeze_zero_norm (fun t => ?_) h1
    rw [Real.norm_eq_abs]; exact huM j (ψ t)
  have hlim0 : Tendsto (fun t => (A : ℝ) * uu 0 (ψ t) ^ 2 + B * uu 0 (ψ t) * uu 1 (ψ t)
      + A * uu 1 (ψ t) ^ 2) atTop (𝓝 0) := by
    have h := ((((hu0 0).pow 2).const_mul (A : ℝ)).add
      (((hu0 0).const_mul (B : ℝ)).mul (hu0 1))).add (((hu0 1).pow 2).const_mul (A : ℝ))
    simpa using h
  have hpolar : ∀ t, (A : ℝ) * uu 0 (ψ t) ^ 2 + B * uu 0 (ψ t) * uu 1 (ψ t)
      + A * uu 1 (ψ t) ^ 2 = (P : ℝ) * α ^ 2 + (-Up : ℤ) * α + Sg := by
    intro t
    have a1 : (P : ℝ) = (Q1 (ψ t) : ℝ) := by rw [c1']
    have a2 : (Sg : ℝ) = (Q2 (ψ t) : ℝ) := by rw [c2']
    have a3 : (Up : ℝ) = (Q3 (ψ t) : ℝ) - (Q1 (ψ t) : ℝ) - (Q2 (ψ t) : ℝ) := by
      rw [c1', c2', c3', hUp]; push_cast; rfl
    push_cast
    rw [a1, a2, a3]
    simp only [hQ1, hQ2, hQ3, hq, huu]
    push_cast
    ring
  have hzero : (P : ℝ) * α ^ 2 + (-Up : ℤ) * α + Sg = 0 := by
    have h1 := hlim0.congr hpolar
    exact tendsto_nhds_unique tendsto_const_nhds h1
  obtain ⟨hP0, hU0, hS0⟩ := hα P (-Up) Sg hzero
  have hUp0 : Up = 0 := neg_eq_zero.mp hU0
  -- then the form vanishes on both rows, hence identically
  set t0 := ψ 0 with ht0
  have z1 : q (n 0 (φ t0)) (n 1 (φ t0)) = 0 := by
    have := c1' 0; rw [hP0] at this; exact this
  have z2 : q (m 0 (φ t0)) (m 1 (φ t0)) = 0 := by
    have := c2' 0; rw [hS0] at this; exact this
  have z3 : q (n 0 (φ t0) + m 0 (φ t0)) (n 1 (φ t0) + m 1 (φ t0)) = 0 := by
    have h := c3' 0
    have h' : v.2.2 = 0 := by
      have := hUp0
      rw [hUp, ← hP, ← hSg, hP0, hS0] at this
      omega
    rw [h'] at h; exact h
  have hcomb : q (m 1 (φ t0) * n 0 (φ t0) - n 1 (φ t0) * m 0 (φ t0))
        (m 1 (φ t0) * n 1 (φ t0) - n 1 (φ t0) * m 1 (φ t0))
      = (m 1 (φ t0)) ^ 2 * q (n 0 (φ t0)) (n 1 (φ t0))
        - m 1 (φ t0) * n 1 (φ t0)
          * (q (n 0 (φ t0) + m 0 (φ t0)) (n 1 (φ t0) + m 1 (φ t0))
              - q (n 0 (φ t0)) (n 1 (φ t0)) - q (m 0 (φ t0)) (m 1 (φ t0)))
        + (n 1 (φ t0)) ^ 2 * q (m 0 (φ t0)) (m 1 (φ t0)) := by
    simp only [hq]; ring
  rw [z1, z2, z3] at hcomb
  have e1 : m 1 (φ t0) * n 0 (φ t0) - n 1 (φ t0) * m 0 (φ t0) = d01 := by
    rw [← c01 t0]; ring
  have e2 : m 1 (φ t0) * n 1 (φ t0) - n 1 (φ t0) * m 1 (φ t0) = 0 := by ring
  rw [e1, e2] at hcomb
  have hfin : A * d01 ^ 2 = 0 := by
    have : q d01 0 = A * d01 ^ 2 := by simp only [hq]; ring
    rw [this] at hcomb
    rw [hcomb]; ring
  exact (mul_ne_zero hA0 (pow_ne_zero 2 hd01)) hfin

/-- The ratio of the two limit functions is strictly increasing. -/
lemma ratio_strictMono {R S : ℝ} (hR : 1 < R) (hRS : R < S) :
    (1 - R ^ 3) / (1 + R ^ 2) / (1 / R - R) < (1 - S ^ 3) / (1 + S ^ 2) / (1 / S - S) := by
  have key : ∀ v : ℝ, 1 < v → (1 - v ^ 3) / (1 + v ^ 2) / (1 / v - v)
      = 1 - 1 / (v ^ 3 + v ^ 2 + v + 1) := by
    intro v hv
    have v0 : 0 < v := by linarith
    have h1 : (1 : ℝ) / v - v ≠ 0 := by
      have : 1 / v < 1 := by rw [div_lt_one v0]; exact hv
      intro h; linarith
    have h2 : (1 : ℝ) + v ^ 2 ≠ 0 := by positivity
    have h3 : v ^ 3 + v ^ 2 + v + 1 ≠ 0 := by positivity
    have h4 : (1 : ℝ) - v ^ 2 ≠ 0 := by
      have : 1 < v ^ 2 := one_lt_pow₀ hv two_ne_zero
      intro h; linarith
    have e1 : (1 : ℝ) / v - v = (1 - v ^ 2) / v := by field_simp
    rw [e1]
    field_simp
    ring
  rw [key R hR, key S (lt_trans hR hRS)]
  have hS : 1 < S := lt_trans hR hRS
  have h1 : (0 : ℝ) < R ^ 3 + R ^ 2 + R + 1 := by
    have : 0 < R := by linarith
    positivity
  have h2 : R ^ 3 + R ^ 2 + R + 1 < S ^ 3 + S ^ 2 + S + 1 := by
    have a := pow_lt_pow_left₀ hRS (by linarith : (0 : ℝ) ≤ R) (three_ne_zero)
    have b := pow_lt_pow_left₀ hRS (by linarith : (0 : ℝ) ≤ R) (two_ne_zero)
    linarith
  have := one_div_lt_one_div_of_lt h1 h2
  linarith

/-- **Three rays, double root.** -/
theorem no_three_rays_double {α κ L Λ C : ℝ} (hκ : κ ≠ 0) (hL : L ≠ 0)
    (n m : Fin 3 → ℕ → ℤ)
    (hpos : ∀ t, 0 < n 0 t) (h01 : ∀ t, n 0 t < n 1 t) (h12 : ∀ t, n 1 t < n 2 t)
    (hΛ : ∀ t, (n 2 t : ℝ) ≤ Λ * n 0 t)
    (htop : Tendsto (fun t => (n 0 t : ℝ)) atTop atTop)
    (hdet : ∀ i j : Fin 3, i < j → ∀ t, n i t * m j t - m i t * n j t ≠ 0)
    (hexp : ∀ j t, |(n j t : ℝ) * ((m j t : ℝ) - α * n j t) - κ - L / n j t|
      ≤ C / (n j t : ℝ) ^ 2) :
    False := by
  classical
  have hn0 : ∀ t, (0 : ℝ) < n 0 t := fun t => by exact_mod_cast hpos t
  have hnj : ∀ j t, (n 0 t : ℝ) ≤ n j t := by
    intro j t
    have b : (n 0 t : ℝ) < n 1 t := by exact_mod_cast h01 t
    have c : (n 1 t : ℝ) < n 2 t := by exact_mod_cast h12 t
    fin_cases j
    · exact le_rfl
    · exact b.le
    · exact (lt_trans b c).le
  have hC0 : 0 ≤ C := by
    have h := le_trans (abs_nonneg _) (hexp 0 0)
    have h2 : (0 : ℝ) < (n 0 0 : ℝ) ^ 2 := pow_pos (hn0 0) 2
    rcases div_nonneg_iff.mp h with ⟨a, _⟩ | ⟨_, b⟩
    · exact a
    · linarith
  set err : Fin 3 → ℕ → ℝ := fun j t =>
    (n j t : ℝ) * ((m j t : ℝ) - α * n j t) - κ - L / n j t with herr
  have hne : ∀ j t, |(n 0 t : ℝ) * err j t| ≤ C / (n 0 t : ℝ) := by
    intro j t
    have a := hn0 t
    have h1 : |err j t| ≤ C / (n 0 t : ℝ) ^ 2 :=
      le_trans (hexp j t) (div_le_div_of_nonneg_left hC0 (pow_pos a 2)
        (pow_le_pow_left₀ a.le (hnj j t) 2))
    rw [abs_mul, abs_of_pos a]
    refine le_trans (mul_le_mul_of_nonneg_left h1 a.le) (le_of_eq ?_)
    have := a.ne'; field_simp
  have hdiv : ∀ c : ℝ, Tendsto (fun t => c / (n 0 t : ℝ)) atTop (𝓝 0) :=
    fun c => Tendsto.div_atTop tendsto_const_nhds htop
  have hne0 : ∀ j, Tendsto (fun t => (n 0 t : ℝ) * err j t) atTop (𝓝 0) := by
    intro j
    refine squeeze_zero_norm (fun t => ?_) (hdiv C)
    rw [Real.norm_eq_abs]; exact hne j t
  have htend : ∀ j, Tendsto (fun t => (n j t : ℝ) * ((m j t : ℝ) - α * n j t)) atTop (𝓝 κ) := by
    intro j
    have hjtop : Tendsto (fun t => (n j t : ℝ)) atTop atTop :=
      tendsto_atTop_mono (hnj j) htop
    have h1 : Tendsto (fun t => L / (n j t : ℝ)) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds hjtop
    have h2 : Tendsto (fun t => err j t) atTop (𝓝 0) := by
      have h3 : Tendsto (fun t => C / (n j t : ℝ) ^ 2) atTop (𝓝 0) :=
        Tendsto.div_atTop tendsto_const_nhds ((tendsto_pow_atTop two_ne_zero).comp hjtop)
      refine squeeze_zero_norm (fun t => ?_) h3
      rw [Real.norm_eq_abs]; exact hexp j t
    have h4 := (h2.add h1).add_const κ
    rw [add_zero, zero_add] at h4
    refine h4.congr (fun t => ?_)
    simp only [herr]; ring
  obtain ⟨φ, hφ, d01, d02, d12, hd01, hd02, c01, c02, c12, R, S, hR1, hRS, hR, hS, e01, e02⟩ :=
    limit_data hκ n m hpos h01 h12 hΛ hdet htend
  have hφt : Tendsto φ atTop atTop := hφ.tendsto_atTop
  have hRpos : (0 : ℝ) < R := by linarith
  have hSpos : (0 : ℝ) < S := by linarith
  have hS1 : 1 < S := lt_trans hR1 hRS
  have hd01R : (d01 : ℝ) ≠ 0 := by exact_mod_cast hd01
  have hSrel : S = ((d02 : ℝ) * R - d12) / d01 := by
    have h1 : Tendsto (fun t => ((d02 : ℝ) * ((n 1 (φ t) : ℝ) / n 0 (φ t)) - d12) / d01) atTop
        (𝓝 (((d02 : ℝ) * R - d12) / d01)) := ((hR.const_mul _).sub_const _).div_const _
    refine tendsto_nhds_unique hS (h1.congr (fun t => ?_))
    exact (ratio_relation (hpos (φ t)).ne' hd01 (c01 t) (c02 t) (c12 t)).symm
  -- first-order term of each ratio
  have first : ∀ (j : Fin 3) (d : ℤ) (Q : ℝ), 1 < Q →
      (∀ t, n 0 (φ t) * m j (φ t) - m 0 (φ t) * n j (φ t) = d) →
      Tendsto (fun t => (n j (φ t) : ℝ) / n 0 (φ t)) atTop (𝓝 Q) →
      (d : ℝ) = κ * (1 / Q - Q) →
      Tendsto (fun t => (n 0 (φ t) : ℝ) * ((n j (φ t) : ℝ) / n 0 (φ t) - Q)) atTop
        (𝓝 (L * (1 / Q ^ 2 - Q) / (κ * (1 + 1 / Q ^ 2)))) := by
    intro j d Q hQ hdc hlim he
    have hQpos : (0 : ℝ) < Q := by linarith
    obtain ⟨ρ, hρ⟩ : ∃ ρ : ℕ → ℝ, ρ = fun t => (n j (φ t) : ℝ) / n 0 (φ t) := ⟨_, rfl⟩
    have hρlim : Tendsto ρ atTop (𝓝 Q) := by rw [hρ]; exact hlim
    have hρpos : ∀ t, 0 < ρ t := by
      intro t
      rw [hρ]
      exact div_pos (lt_of_lt_of_le (hn0 _) (hnj j _)) (hn0 _)
    have hid : ∀ t, (n 0 (φ t) : ℝ) * (ρ t - Q)
        = (L * (1 / ρ t ^ 2 - ρ t) + ((1 / ρ t) * ((n 0 (φ t) : ℝ) * err j (φ t))
              - ρ t * ((n 0 (φ t) : ℝ) * err 0 (φ t))))
          / (κ * (1 + 1 / (ρ t * Q))) := by
      intro t
      have a := (hn0 (φ t)).ne'
      have b : (n j (φ t) : ℝ) ≠ 0 := (lt_of_lt_of_le (hn0 _) (hnj j (φ t))).ne'
      have hr := hρpos t
      have hden : κ * (1 + 1 / (ρ t * Q)) ≠ 0 := by
        refine mul_ne_zero hκ (ne_of_gt ?_)
        have : 0 < 1 / (ρ t * Q) := div_pos one_pos (mul_pos hr hQpos)
        linarith
      rw [eq_div_iff hden]
      have hnj' : (n j (φ t) : ℝ) = ρ t * n 0 (φ t) := by rw [hρ]; field_simp
      have hdv : (d : ℝ) = (1 / ρ t) * ((n j (φ t) : ℝ) * ((m j (φ t) : ℝ) - α * n j (φ t)))
          - ρ t * ((n 0 (φ t) : ℝ) * ((m 0 (φ t) : ℝ) - α * n 0 (φ t))) := by
        rw [← hdc t, hρ]; push_cast; field_simp; ring
      have hw1 : (n j (φ t) : ℝ) * ((m j (φ t) : ℝ) - α * n j (φ t))
          = κ + L / n j (φ t) + err j (φ t) := by simp only [herr]; ring
      have hw0 : (n 0 (φ t) : ℝ) * ((m 0 (φ t) : ℝ) - α * n 0 (φ t))
          = κ + L / n 0 (φ t) + err 0 (φ t) := by simp only [herr]; ring
      rw [hw1, hw0, he, hnj'] at hdv
      have key : (n 0 (φ t) : ℝ) * (κ * (1 / Q - Q) - κ * (1 / ρ t - ρ t))
          = L * (1 / ρ t ^ 2 - ρ t)
            + ((1 / ρ t) * ((n 0 (φ t) : ℝ) * err j (φ t))
              - ρ t * ((n 0 (φ t) : ℝ) * err 0 (φ t))) := by
        rw [hdv]
        have := hr.ne'
        field_simp
        ring
      rw [← key]
      have := hr.ne'
      have := hQpos.ne'
      field_simp
      ring
    have hφ1 : Tendsto (fun t => (n 0 (φ t) : ℝ) * err j (φ t)) atTop (𝓝 0) := (hne0 j).comp hφt
    have hφ0 : Tendsto (fun t => (n 0 (φ t) : ℝ) * err 0 (φ t)) atTop (𝓝 0) := (hne0 0).comp hφt
    have hinv : Tendsto (fun t => 1 / ρ t) atTop (𝓝 (1 / Q)) :=
      (tendsto_const_nhds.div hρlim hQpos.ne')
    have hinv2 : Tendsto (fun t => 1 / ρ t ^ 2) atTop (𝓝 (1 / Q ^ 2)) :=
      (tendsto_const_nhds.div (hρlim.pow 2) (pow_ne_zero 2 hQpos.ne'))
    have hinvQ : Tendsto (fun t => 1 / (ρ t * Q)) atTop (𝓝 (1 / (Q * Q))) :=
      (tendsto_const_nhds.div (hρlim.mul_const Q) (mul_ne_zero hQpos.ne' hQpos.ne'))
    have hnum : Tendsto (fun t => L * (1 / ρ t ^ 2 - ρ t)
        + ((1 / ρ t) * ((n 0 (φ t) : ℝ) * err j (φ t))
          - ρ t * ((n 0 (φ t) : ℝ) * err 0 (φ t)))) atTop
        (𝓝 (L * (1 / Q ^ 2 - Q) + ((1 / Q) * 0 - Q * 0))) :=
      ((hinv2.sub hρlim).const_mul L).add ((hinv.mul hφ1).sub (hρlim.mul hφ0))
    have hden : Tendsto (fun t => κ * (1 + 1 / (ρ t * Q))) atTop (𝓝 (κ * (1 + 1 / (Q * Q)))) :=
      (hinvQ.const_add 1).const_mul κ
    have hden0 : κ * (1 + 1 / (Q * Q)) ≠ 0 := by
      refine mul_ne_zero hκ (ne_of_gt ?_)
      have : 0 < 1 / (Q * Q) := div_pos one_pos (mul_pos hQpos hQpos)
      linarith
    have hres := hnum.div hden hden0
    have e : (L * (1 / Q ^ 2 - Q) + ((1 / Q) * 0 - Q * 0)) / (κ * (1 + 1 / (Q * Q)))
        = L * (1 / Q ^ 2 - Q) / (κ * (1 + 1 / Q ^ 2)) := by rw [sq]; ring
    rw [e] at hres
    refine hres.congr (fun t => ?_)
    rw [Pi.div_apply, ← hid t, hρ]
  have f1 := first 1 d01 R hR1 c01 hR e01
  have f2 := first 2 d02 S hS1 c02 hS e02
  -- the exact relation
  have hrel : ∀ t, (n 0 (φ t) : ℝ) * ((n 2 (φ t) : ℝ) / n 0 (φ t) - S)
      = ((d02 : ℝ) / d01) * ((n 0 (φ t) : ℝ) * ((n 1 (φ t) : ℝ) / n 0 (φ t) - R)) := by
    intro t
    rw [ratio_relation (hpos (φ t)).ne' hd01 (c01 t) (c02 t) (c12 t), hSrel]
    ring
  have hlimeq : L * (1 / S ^ 2 - S) / (κ * (1 + 1 / S ^ 2))
      = ((d02 : ℝ) / d01) * (L * (1 / R ^ 2 - R) / (κ * (1 + 1 / R ^ 2))) := by
    refine tendsto_nhds_unique f2 ((f1.const_mul ((d02 : ℝ) / d01)).congr (fun t => ?_))
    exact (hrel t).symm
  have hf : ∀ v : ℝ, 0 < v → (1 / v ^ 2 - v) / (1 + 1 / v ^ 2) = (1 - v ^ 3) / (1 + v ^ 2) := by
    intro v hv
    have := hv.ne'
    have h2 : (1 : ℝ) + v ^ 2 ≠ 0 := by positivity
    have h3 : v ^ 2 + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hLκ : L / κ ≠ 0 := div_ne_zero hL hκ
  have hkey : (1 - S ^ 3) / (1 + S ^ 2) = ((d02 : ℝ) / d01) * ((1 - R ^ 3) / (1 + R ^ 2)) := by
    have e1 : ∀ v : ℝ, 0 < v → L * (1 / v ^ 2 - v) / (κ * (1 + 1 / v ^ 2))
        = (L / κ) * ((1 - v ^ 3) / (1 + v ^ 2)) := by
      intro v hv
      rw [← hf v hv, mul_div_mul_comm]
    rw [e1 S hSpos, e1 R hRpos] at hlimeq
    have := mul_left_cancel₀ hLκ (hlimeq.trans (by ring :
      (d02 : ℝ) / d01 * (L / κ * ((1 - R ^ 3) / (1 + R ^ 2)))
        = L / κ * ((d02 : ℝ) / d01 * ((1 - R ^ 3) / (1 + R ^ 2)))))
    exact this
  have hgR : (1 : ℝ) / R - R ≠ 0 := by
    intro h; apply hd01R; rw [e01, h, mul_zero]
  have hgS : (1 : ℝ) / S - S ≠ 0 := by
    intro h
    have : (d02 : ℝ) = 0 := by rw [e02, h, mul_zero]
    exact hd02 (by exact_mod_cast this)
  have hratio : (d02 : ℝ) / d01 = (1 / S - S) / (1 / R - R) := by
    rw [e01, e02, mul_div_mul_left _ _ hκ]
  rw [hratio] at hkey
  have hcontr : (1 - S ^ 3) / (1 + S ^ 2) / (1 / S - S)
      = (1 - R ^ 3) / (1 + R ^ 2) / (1 / R - R) := by
    rw [hkey, div_mul_eq_mul_div, div_div, mul_comm (1 / R - R), mul_div_mul_left _ _ hgS]
  exact absurd hcontr (ne_of_gt (ratio_strictMono hR1 hRS))

/-- **Zero root.** Two points in a window with `n u → 0` have vanishing determinant eventually. -/
theorem same_ray_zero {α Λ : ℝ} (n m : Fin 2 → ℕ → ℤ)
    (hpos : ∀ t, 0 < n 0 t) (h01 : ∀ t, n 0 t ≤ n 1 t) (hΛ : ∀ t, (n 1 t : ℝ) ≤ Λ * n 0 t)
    (hdet : ∀ t, n 0 t * m 1 t - m 0 t * n 1 t ≠ 0)
    (htend : ∀ j, Tendsto (fun t => (n j t : ℝ) * ((m j t : ℝ) - α * n j t)) atTop (𝓝 0)) :
    False := by
  have hn0 : ∀ t, (0 : ℝ) < n 0 t := fun t => by exact_mod_cast hpos t
  have hn1 : ∀ t, (n 0 t : ℝ) ≤ n 1 t := fun t => by exact_mod_cast h01 t
  have hn1p : ∀ t, (0 : ℝ) < n 1 t := fun t => lt_of_lt_of_le (hn0 t) (hn1 t)
  have hΛ1 : 1 ≤ Λ := by
    have h := le_trans (hn1 0) (hΛ 0)
    have := hn0 0
    nlinarith
  set w : Fin 2 → ℕ → ℝ := fun j t => (n j t : ℝ) * ((m j t : ℝ) - α * n j t) with hw
  have hsmall : ∀ᶠ t in atTop, |w 0 t| < 1 / (4 * Λ) ∧ |w 1 t| < 1 / (4 * Λ) := by
    have hpos' : (0 : ℝ) < 1 / (4 * Λ) := by positivity
    have h0 := (htend 0).abs
    have h1 := (htend 1).abs
    rw [abs_zero] at h0 h1
    exact (h0.eventually_lt_const hpos').and (h1.eventually_lt_const hpos')
  obtain ⟨t, ht0, ht1⟩ := hsmall.exists
  have a := (hn0 t).ne'
  have b := (hn1p t).ne'
  have hd : ((n 0 t * m 1 t - m 0 t * n 1 t : ℤ) : ℝ)
      = (n 0 t : ℝ) / n 1 t * w 1 t - (n 1 t : ℝ) / n 0 t * w 0 t := by
    simp only [hw]; push_cast; field_simp; ring
  have r1 : |(n 0 t : ℝ) / n 1 t| ≤ Λ := by
    rw [abs_of_pos (div_pos (hn0 t) (hn1p t))]
    exact le_trans (by rw [div_le_one (hn1p t)]; exact hn1 t) hΛ1
  have r2 : |(n 1 t : ℝ) / n 0 t| ≤ Λ := by
    rw [abs_of_pos (div_pos (hn1p t) (hn0 t)), div_le_iff₀ (hn0 t)]; exact hΛ t
  have hΛ0 : 0 < Λ := by linarith
  have hlt : |((n 0 t * m 1 t - m 0 t * n 1 t : ℤ) : ℝ)| < 1 := by
    rw [hd]
    have s1 := mul_le_mul r1 ht1.le (abs_nonneg _) hΛ0.le
    have s2 := mul_le_mul r2 ht0.le (abs_nonneg _) hΛ0.le
    have e : Λ * (1 / (4 * Λ)) = 1 / 4 := by field_simp
    have t1 : |(n 0 t : ℝ) / n 1 t * w 1 t| ≤ 1 / 4 := by rw [abs_mul]; exact le_trans s1 e.le
    have t2 : |(n 1 t : ℝ) / n 0 t * w 0 t| ≤ 1 / 4 := by rw [abs_mul]; exact le_trans s2 e.le
    refine lt_of_le_of_lt (abs_sub _ _) ?_
    linarith
  have : |n 0 t * m 1 t - m 0 t * n 1 t| < 1 := by exact_mod_cast hlt
  exact hdet t (Int.abs_lt_one_iff.mp this)


/-! ## From the exponential equation to the expansions

A point in the exact plane has `x = Θ n u + l₁ u²`, and the near-resonance reads
`a₀ + a₁ e^(-x) + a₂ e^(-χ x - χ(χ-1) l₁ u²)` small.  Here `x_s` is the limit of `x`. -/

section Expansion

variable {a0 a1 a2 χ l1 Θ xs C0 : ℝ} {n u : ℕ → ℝ}

lemma u_tendsto (htop : Tendsto n atTop atTop) (hu : ∀ t, |u t| ≤ C0 / n t) :
    Tendsto u atTop (𝓝 0) := by
  have h : Tendsto (fun t => C0 / n t) atTop (𝓝 0) := Tendsto.div_atTop tendsto_const_nhds htop
  refine squeeze_zero_norm (fun t => ?_) h
  rw [Real.norm_eq_abs]; exact hu t

/-- The limit of `x` is a zero of the three-term exponential. -/
lemma root_of_limit (htop : Tendsto n atTop atTop) (hu : ∀ t, |u t| ≤ C0 / n t)
    (hx : Tendsto (fun t => Θ * n t * u t + l1 * u t ^ 2) atTop (𝓝 xs))
    (heq : ∀ t, |a0 + a1 * exp (-(Θ * n t * u t + l1 * u t ^ 2))
      + a2 * exp (-(χ * (Θ * n t * u t + l1 * u t ^ 2)) - χ * (χ - 1) * l1 * u t ^ 2)|
        ≤ C0 / n t ^ 3) :
    a0 + a1 * exp (-xs) + a2 * exp (-(χ * xs)) = 0 := by
  have h3 : Tendsto (fun t => C0 / n t ^ 3) atTop (𝓝 0) :=
    Tendsto.div_atTop tendsto_const_nhds ((tendsto_pow_atTop three_ne_zero).comp htop)
  have hz : Tendsto (fun t => a0 + a1 * exp (-(Θ * n t * u t + l1 * u t ^ 2))
      + a2 * exp (-(χ * (Θ * n t * u t + l1 * u t ^ 2)) - χ * (χ - 1) * l1 * u t ^ 2))
      atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun t => ?_) h3
    rw [Real.norm_eq_abs]; exact heq t
  have hu0 := u_tendsto htop hu
  have h1 : Tendsto (fun t => a0 + a1 * exp (-(Θ * n t * u t + l1 * u t ^ 2))
      + a2 * exp (-(χ * (Θ * n t * u t + l1 * u t ^ 2)) - χ * (χ - 1) * l1 * u t ^ 2))
      atTop (𝓝 (a0 + a1 * exp (-xs) + a2 * exp (-(χ * xs) - χ * (χ - 1) * l1 * 0 ^ 2))) :=
    (tendsto_const_nhds.add (hx.neg.rexp.const_mul a1)).add
      (((hx.const_mul χ).neg.sub ((hu0.pow 2).const_mul (χ * (χ - 1) * l1))).rexp.const_mul a2)
  have e : -(χ * xs) - χ * (χ - 1) * l1 * 0 ^ 2 = -(χ * xs) := by ring
  rw [e] at h1
  exact tendsto_nhds_unique h1 hz

/-- **Simple root:** `n u = x_s/Θ + O(n⁻²)`. -/
lemma expand_simple (hΘ : Θ ≠ 0) (hD : -(a1 * exp (-xs)) - χ * (a2 * exp (-(χ * xs))) ≠ 0)
    (hn : ∀ t, 0 < n t) (htop : Tendsto n atTop atTop) (hu : ∀ t, |u t| ≤ C0 / n t)
    (hx : Tendsto (fun t => Θ * n t * u t + l1 * u t ^ 2) atTop (𝓝 xs))
    (heq : ∀ t, |a0 + a1 * exp (-(Θ * n t * u t + l1 * u t ^ 2))
      + a2 * exp (-(χ * (Θ * n t * u t + l1 * u t ^ 2)) - χ * (χ - 1) * l1 * u t ^ 2)|
        ≤ C0 / n t ^ 3) :
    ∃ C : ℝ, ∀ᶠ t in atTop, |n t * u t - xs / Θ| ≤ C / n t ^ 2 := by
  have hroot := root_of_limit htop hu hx heq
  obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℝ, x = fun t => Θ * n t * u t + l1 * u t ^ 2 := ⟨_, rfl⟩
  have hxlim : Tendsto x atTop (𝓝 xs) := by rw [hxdef]; exact hx
  obtain ⟨F, hF⟩ : ∃ F : ℝ → ℝ, F = fun y => a0 + a1 * exp (-y) + a2 * exp (-(χ * y)) :=
    ⟨_, rfl⟩
  set D : ℝ := -(a1 * exp (-xs)) - χ * (a2 * exp (-(χ * xs))) with hDdef
  have hderiv : HasDerivAt F D xs := by
    rw [hF]
    have d1 := ((hasDerivAt_id xs).neg.exp).const_mul a1
    have d2 := (((hasDerivAt_id xs).const_mul χ).neg.exp).const_mul a2
    simp only [id_eq, Pi.neg_apply, mul_one] at d1 d2
    refine ((d1.const_add a0).add d2).congr_deriv ?_
    rw [hDdef]; ring
  have hFxs : F xs = 0 := by rw [hF]; exact hroot
  set E : ℝ := χ * (χ - 1) * l1 with hE
  set K : ℝ := |a2| * (exp (-(χ * xs)) + 1) with hK
  have hK0 : 0 ≤ K := mul_nonneg (abs_nonneg _) (by positivity)
  have hC00 : 0 ≤ C0 := by
    have h := le_trans (abs_nonneg _) (hu 0)
    rcases div_nonneg_iff.mp h with ⟨a, _⟩ | ⟨_, b⟩
    · exact a
    · exact absurd b (not_le.mpr (hn 0))
  have hu0 := u_tendsto htop hu
  have hEu : Tendsto (fun t => E * u t ^ 2) atTop (𝓝 0) := by
    have := (hu0.pow 2).const_mul E
    simpa using this
  have h1 : ∀ᶠ t in atTop, |E * u t ^ 2| ≤ 1 := by
    have := hEu.abs
    rw [abs_zero] at this
    exact this.eventually_le_const zero_lt_one
  have h2 : ∀ᶠ t in atTop, |a2 * exp (-(χ * x t))| ≤ K := by
    have hl : Tendsto (fun t => exp (-(χ * x t))) atTop (𝓝 (exp (-(χ * xs)))) :=
      ((hxlim.const_mul χ).neg).rexp
    filter_upwards [hl.eventually_le_const (show exp (-(χ * xs)) < exp (-(χ * xs)) + 1 by
      linarith)] with t ht
    rw [abs_mul, abs_of_pos (exp_pos _), hK]
    exact mul_le_mul_of_nonneg_left ht (abs_nonneg _)
  have h3 : ∀ᶠ t in atTop, 1 ≤ n t := htop.eventually_ge_atTop 1
  have h4 : ∀ᶠ t in atTop, |D| / 2 * |x t - xs| ≤ |F (x t)| := by
    have ho := hasDerivAt_iff_isLittleO.mp hderiv
    have hD2 : 0 < |D| / 2 := by have := abs_pos.mpr hD; linarith
    have := hxlim.eventually (ho.def hD2)
    filter_upwards [this] with t ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, hFxs, sub_zero, smul_eq_mul] at ht
    have h5 := abs_sub_abs_le_abs_sub ((x t - xs) * D) (F (x t))
    rw [abs_sub_comm ((x t - xs) * D) (F (x t)), abs_mul] at h5
    nlinarith
  set C1 : ℝ := C0 + K * (2 * |E| * C0 ^ 2) with hC1
  refine ⟨(2 * C1 / |D| + |l1| * C0 ^ 2) / |Θ|, ?_⟩
  filter_upwards [h1, h2, h3, h4] with t t1 t2 t3 t4
  have npos := hn t
  have hu2 : u t ^ 2 ≤ C0 ^ 2 / n t ^ 2 := by
    rw [← sq_abs, ← div_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu t) 2
  have hsplit : F (x t) = (a0 + a1 * exp (-(x t))
        + a2 * exp (-(χ * x t) - E * u t ^ 2))
      + a2 * exp (-(χ * x t)) * (1 - exp (-(E * u t ^ 2))) := by
    have e : exp (-(χ * x t) - E * u t ^ 2)
        = exp (-(χ * x t)) * exp (-(E * u t ^ 2)) := by rw [← exp_add]; congr 1
    rw [e]; simp only [hF]; ring
  have hq : |1 - exp (-(E * u t ^ 2))| ≤ 2 * |E * u t ^ 2| := by
    rw [abs_sub_comm]
    have := Real.abs_exp_sub_one_le (x := -(E * u t ^ 2)) (by rwa [abs_neg])
    rwa [abs_neg] at this
  have hFb : |F (x t)| ≤ C1 / n t ^ 2 := by
    rw [hsplit]
    refine le_trans (abs_add_le _ _) ?_
    have s1 : |a0 + a1 * exp (-(x t)) + a2 * exp (-(χ * x t) - E * u t ^ 2)|
        ≤ C0 / n t ^ 2 := by
      have := heq t
      have hx' : x t = Θ * n t * u t + l1 * u t ^ 2 := by rw [hxdef]
      rw [hx']
      refine le_trans this ?_
      exact div_le_div_of_nonneg_left hC00 (pow_pos npos 2) (pow_le_pow_right₀ t3 (by norm_num))
    have s2 : |a2 * exp (-(χ * x t)) * (1 - exp (-(E * u t ^ 2)))|
        ≤ K * (2 * |E| * C0 ^ 2) / n t ^ 2 := by
      rw [abs_mul]
      have hq2 : 2 * |E * u t ^ 2| ≤ 2 * |E| * (C0 ^ 2 / n t ^ 2) := by
        rw [abs_mul, abs_of_nonneg (sq_nonneg (u t)), ← mul_assoc]
        exact mul_le_mul_of_nonneg_left hu2 (by positivity)
      have := mul_le_mul t2 (le_trans hq hq2) (abs_nonneg _) hK0
      refine le_trans this (le_of_eq ?_)
      ring
    have e : C1 / n t ^ 2 = C0 / n t ^ 2 + K * (2 * |E| * C0 ^ 2) / n t ^ 2 := by
      rw [hC1, add_div]
    rw [e]; exact add_le_add s1 s2
  have hDpos : 0 < |D| := abs_pos.mpr hD
  have hh : |x t - xs| ≤ 2 * C1 / |D| / n t ^ 2 := by
    have h := le_trans t4 hFb
    have e : 2 * C1 / |D| / n t ^ 2 = (C1 / n t ^ 2) / (|D| / 2) := by ring
    rw [e, le_div_iff₀ (by linarith), mul_comm]; exact h
  have hnu : n t * u t - xs / Θ = ((x t - xs) - l1 * u t ^ 2) / Θ := by
    rw [hxdef]; field_simp; ring
  rw [hnu, abs_div]
  have e : (2 * C1 / |D| + |l1| * C0 ^ 2) / |Θ| / n t ^ 2
      = (2 * C1 / |D| / n t ^ 2 + |l1| * (C0 ^ 2 / n t ^ 2)) / |Θ| := by ring
  rw [e]
  refine div_le_div_of_nonneg_right ?_ (abs_nonneg _)
  refine le_trans (abs_sub _ _) (add_le_add hh ?_)
  rw [abs_mul, abs_of_nonneg (sq_nonneg (u t))]
  exact mul_le_mul_of_nonneg_left hu2 (abs_nonneg _)

/-- **Double root:** `n u = κ + L/n + O(n⁻²)` with `κ = x_s/Θ` and `L = σ √(2l₁) κ / Θ`. -/
lemma expand_double {σ : ℝ} (hΘ : Θ ≠ 0) (hl1 : 0 < l1) (hχ0 : χ ≠ 0) (hχ1 : χ ≠ 1)
    (ha2 : a2 ≠ 0) (hxs : xs ≠ 0) (hσ : σ ^ 2 = 1)
    (hD : -(a1 * exp (-xs)) - χ * (a2 * exp (-(χ * xs))) = 0)
    (hn : ∀ t, 0 < n t) (htop : Tendsto n atTop atTop) (hu : ∀ t, |u t| ≤ C0 / n t)
    (hx : Tendsto (fun t => Θ * n t * u t + l1 * u t ^ 2) atTop (𝓝 xs))
    (heq : ∀ t, |a0 + a1 * exp (-(Θ * n t * u t + l1 * u t ^ 2))
      + a2 * exp (-(χ * (Θ * n t * u t + l1 * u t ^ 2)) - χ * (χ - 1) * l1 * u t ^ 2)|
        ≤ C0 / n t ^ 3)
    (hsign : ∀ t, 0 ≤ σ * (Θ * n t * u t + l1 * u t ^ 2 - xs) * u t) :
    ∃ C : ℝ, ∀ᶠ t in atTop,
      |n t * u t - xs / Θ - (σ * sqrt (2 * l1) * (xs / Θ) / Θ) / n t| ≤ C / n t ^ 2 := by
  have hroot := root_of_limit htop hu hx heq
  obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℝ, x = fun t => Θ * n t * u t + l1 * u t ^ 2 := ⟨_, rfl⟩
  have hxlim : Tendsto x atTop (𝓝 xs) := by rw [hxdef]; exact hx
  set E : ℝ := χ * (χ - 1) * l1 with hE
  set B : ℝ := a2 * exp (-(χ * xs)) with hB
  set A : ℝ := a1 * exp (-xs) with hA
  have hB0 : B ≠ 0 := mul_ne_zero ha2 (exp_pos _).ne'
  have hAB : A = -(χ * B) := by linear_combination -hD
  have hq0 : χ ^ 2 - χ ≠ 0 := by
    have : χ ^ 2 - χ = χ * (χ - 1) := by ring
    rw [this]; exact mul_ne_zero hχ0 (sub_ne_zero.mpr hχ1)
  set K0 : ℝ := |B * (χ ^ 2 - χ)| with hK0
  have hK0pos : 0 < K0 := abs_pos.mpr (mul_ne_zero hB0 hq0)
  set K3 : ℝ := |A| + |B| * |χ| ^ 3 with hK3
  have hK30 : 0 ≤ K3 := by positivity
  have hC00 : 0 ≤ C0 := by
    have h := le_trans (abs_nonneg _) (hu 0)
    rcases div_nonneg_iff.mp h with ⟨a, _⟩ | ⟨_, b⟩
    · exact a
    · exact absurd b (not_le.mpr (hn 0))
  have hu0 := u_tendsto htop hu
  obtain ⟨h, hhdef⟩ : ∃ h : ℕ → ℝ, h = fun t => x t - xs := ⟨_, rfl⟩
  have hh0 : Tendsto h atTop (𝓝 0) := by
    rw [hhdef]
    have := hxlim.sub_const xs
    simpa using this
  have small : ∀ c : ℝ, ∀ᶠ t in atTop, |c * h t| ≤ 1 := by
    intro c
    have := (hh0.const_mul c).abs
    rw [mul_zero, abs_zero] at this
    exact this.eventually_le_const zero_lt_one
  have e1 : ∀ᶠ t in atTop, |h t| ≤ 1 := by
    filter_upwards [small 1] with t ht
    rwa [one_mul] at ht
  have e2 : ∀ᶠ t in atTop, |χ * h t| ≤ 1 := small χ
  have e3 : ∀ᶠ t in atTop, |E * u t ^ 2| ≤ 1 := by
    have := ((hu0.pow 2).const_mul E).abs
    rw [zero_pow two_ne_zero, mul_zero, abs_zero] at this
    exact this.eventually_le_const zero_lt_one
  have e4 : ∀ᶠ t in atTop, 1 ≤ n t := htop.eventually_ge_atTop 1
  have e5 : ∀ᶠ t in atTop, K3 / K0 * |h t| ≤ 1 / 4 := by
    have := (hh0.abs).const_mul (K3 / K0)
    rw [abs_zero, mul_zero] at this
    exact this.eventually_le_const (by norm_num)
  -- the basic inequality
  set c1 : ℝ := 4 * |χ| * |E| with hc1
  have basic : ∀ᶠ t in atTop, |h t ^ 2 / 2 - l1 * u t ^ 2|
      ≤ (C0 / n t ^ 3 + |B| * (c1 * |h t| * u t ^ 2 + E ^ 2 * (u t ^ 2) ^ 2)
          + K3 * |h t| ^ 3) / K0 := by
    filter_upwards [e1, e2, e3] with t t1 t2 t3
    have hxt : x t = xs + h t := by rw [hhdef]; ring
    set Fv : ℝ := a0 + a1 * exp (-(x t)) + a2 * exp (-(χ * x t)) with hFv
    have ex1 : a1 * exp (-(x t)) = A * exp (-(h t)) := by
      rw [hxt, hA, mul_assoc, ← exp_add]; congr 2; ring
    have ex2 : a2 * exp (-(χ * x t)) = B * exp (-(χ * h t)) := by
      rw [hxt, hB, mul_assoc, ← exp_add]; congr 2; ring
    have hab : a0 + A + B = 0 := hroot
    -- Taylor expansion of the left side
    have taylor : ∀ y : ℝ, |y| ≤ 1 → |exp y - (1 + y + y ^ 2 / 2)| ≤ |y| ^ 3 := by
      intro y hy
      have hb := Real.exp_bound hy (n := 3) (by norm_num)
      have es : ∑ m ∈ Finset.range 3, y ^ m / (m.factorial : ℝ) = 1 + y + y ^ 2 / 2 := by
        simp [Finset.sum_range_succ, Nat.factorial]
      rw [es] at hb
      refine le_trans hb ?_
      refine mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) 3) ?_
      norm_num [Nat.factorial]
    have t1' : |-(h t)| ≤ 1 := by rwa [abs_neg]
    have t2' : |-(χ * h t)| ≤ 1 := by rwa [abs_neg]
    have r1 := taylor _ t1'
    have r2 := taylor _ t2'
    have lhs : |Fv - B * (χ ^ 2 - χ) * (h t ^ 2 / 2)| ≤ K3 * |h t| ^ 3 := by
      have id1 : Fv - B * (χ ^ 2 - χ) * (h t ^ 2 / 2)
          = A * (exp (-(h t)) - (1 + -(h t) + (-(h t)) ^ 2 / 2))
            + B * (exp (-(χ * h t)) - (1 + -(χ * h t) + (-(χ * h t)) ^ 2 / 2)) := by
        have : Fv = a0 + A * exp (-(h t)) + B * exp (-(χ * h t)) := by rw [hFv, ex1, ex2]
        rw [this]
        have ha0 : a0 = -A - B := by linear_combination hab
        rw [ha0, hAB]; ring
      rw [id1]
      refine le_trans (abs_add_le _ _) ?_
      have s1 : |A| * |exp (-(h t)) - (1 + -(h t) + (-(h t)) ^ 2 / 2)| ≤ |A| * |h t| ^ 3 := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rwa [abs_neg] at r1
      have s2 : |B| * |exp (-(χ * h t)) - (1 + -(χ * h t) + (-(χ * h t)) ^ 2 / 2)|
          ≤ |B| * (|χ| ^ 3 * |h t| ^ 3) := by
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        rw [abs_neg, abs_mul, mul_pow] at r2
        exact r2
      refine le_trans (add_le_add ((abs_mul _ _).le.trans s1) ((abs_mul _ _).le.trans s2)) (le_of_eq ?_)
      rw [hK3]; ring
    -- the right side
    have rhs : |Fv - B * E * u t ^ 2|
        ≤ C0 / n t ^ 3 + |B| * (c1 * |h t| * u t ^ 2 + E ^ 2 * (u t ^ 2) ^ 2) := by
      set z : ℝ := E * u t ^ 2 with hz
      have hsplit : Fv - B * E * u t ^ 2
          = (a0 + a1 * exp (-(x t)) + a2 * exp (-(χ * x t) - z))
            + B * ((exp (-(χ * h t)) - 1) * (1 - exp (-z)) + (1 - exp (-z) - z)) := by
        have e : a2 * exp (-(χ * x t) - z) = B * exp (-(χ * h t)) * exp (-z) := by
          rw [sub_eq_add_neg, exp_add, ← mul_assoc, ex2]
        rw [hFv, ex2, e]
        have hz' : B * E * u t ^ 2 = B * z := by rw [hz]; ring
        rw [hz']; ring
      rw [hsplit]
      refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
      · have := heq t
        have hx' : x t = Θ * n t * u t + l1 * u t ^ 2 := by rw [hxdef]
        rw [hx']
        exact this
      · rw [abs_mul]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
        · have a1' : |exp (-(χ * h t)) - 1| ≤ 2 * |χ * h t| := by
            have := Real.abs_exp_sub_one_le (x := -(χ * h t)) t2'
            rwa [abs_neg] at this
          have a2' : |1 - exp (-z)| ≤ 2 * |z| := by
            rw [abs_sub_comm]
            have := Real.abs_exp_sub_one_le (x := -z) (by rwa [abs_neg])
            rwa [abs_neg] at this
          rw [abs_mul]
          refine le_trans (mul_le_mul a1' a2' (abs_nonneg _) (by positivity)) (le_of_eq ?_)
          rw [hc1, hz, abs_mul χ, abs_mul E, abs_of_nonneg (sq_nonneg (u t))]; ring
        · have := Real.abs_exp_sub_one_sub_id_le (x := -z) (by rwa [abs_neg])
          have e : |1 - exp (-z) - z| = |exp (-z) - 1 - -z| := by
            rw [← abs_neg]; congr 1; ring
          rw [e]
          refine le_trans this (le_of_eq ?_)
          rw [hz]; ring
    have comb : |B * (χ ^ 2 - χ) * (h t ^ 2 / 2) - B * E * u t ^ 2|
        ≤ C0 / n t ^ 3 + |B| * (c1 * |h t| * u t ^ 2 + E ^ 2 * (u t ^ 2) ^ 2)
          + K3 * |h t| ^ 3 := by
      have := abs_sub_le (B * (χ ^ 2 - χ) * (h t ^ 2 / 2)) Fv (B * E * u t ^ 2)
      rw [abs_sub_comm (B * (χ ^ 2 - χ) * (h t ^ 2 / 2)) Fv] at this
      linarith
    have fac : B * (χ ^ 2 - χ) * (h t ^ 2 / 2) - B * E * u t ^ 2
        = B * (χ ^ 2 - χ) * (h t ^ 2 / 2 - l1 * u t ^ 2) := by rw [hE]; ring
    rw [fac, abs_mul, ← hK0] at comb
    rw [le_div_iff₀ hK0pos, mul_comm]
    exact comb
  -- first `h = O(1/n)`
  set c4 : ℝ := 4 * (l1 * C0 ^ 2 + (C0 + |B| * (c1 * C0 ^ 2 + E ^ 2 * C0 ^ 4)) / K0) with hc4
  have hc40 : 0 ≤ c4 := by
    have : 0 ≤ c1 := by positivity
    positivity
  have hu2 : ∀ t, u t ^ 2 ≤ C0 ^ 2 / n t ^ 2 := by
    intro t
    rw [← sq_abs, ← div_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (hu t) 2
  have hsize : ∀ᶠ t in atTop, |h t| ≤ sqrt c4 / n t := by
    filter_upwards [basic, e1, e4, e5] with t tb t1 t4 t5
    have npos := hn t
    have n2 : (0 : ℝ) < n t ^ 2 := pow_pos npos 2
    have h3 : C0 / n t ^ 3 ≤ C0 / n t ^ 2 :=
      div_le_div_of_nonneg_left hC00 n2 (pow_le_pow_right₀ t4 (by norm_num))
    have h4 : (u t ^ 2) ^ 2 ≤ C0 ^ 4 / n t ^ 2 := by
      have a := pow_le_pow_left₀ (sq_nonneg (u t)) (hu2 t) 2
      refine le_trans a ?_
      have e : (C0 ^ 2 / n t ^ 2) ^ 2 = C0 ^ 4 / n t ^ 4 := by ring
      rw [e]
      exact div_le_div_of_nonneg_left (by positivity) n2 (pow_le_pow_right₀ t4 (by norm_num))
    have h5 : c1 * |h t| * u t ^ 2 ≤ c1 * (C0 ^ 2 / n t ^ 2) := by
      have hc10 : 0 ≤ c1 := by positivity
      have : c1 * |h t| ≤ c1 := mul_le_of_le_one_right hc10 t1
      exact mul_le_mul this (hu2 t) (sq_nonneg _) hc10
    have h6 : K3 * |h t| ^ 3 / K0 ≤ h t ^ 2 / 4 := by
      have e : K3 * |h t| ^ 3 / K0 = (K3 / K0 * |h t|) * h t ^ 2 := by
        rw [← sq_abs (h t)]; ring
      rw [e]
      have := mul_le_mul_of_nonneg_right t5 (sq_nonneg (h t))
      linarith
    have h7 : (C0 / n t ^ 3 + |B| * (c1 * |h t| * u t ^ 2 + E ^ 2 * (u t ^ 2) ^ 2)) / K0
        ≤ (C0 + |B| * (c1 * C0 ^ 2 + E ^ 2 * C0 ^ 4)) / K0 / n t ^ 2 := by
      have e : (C0 + |B| * (c1 * C0 ^ 2 + E ^ 2 * C0 ^ 4)) / K0 / n t ^ 2
          = (C0 / n t ^ 2 + |B| * (c1 * (C0 ^ 2 / n t ^ 2) + E ^ 2 * (C0 ^ 4 / n t ^ 2)))
            / K0 := by ring
      rw [e]
      refine div_le_div_of_nonneg_right (add_le_add h3 ?_) hK0pos.le
      exact mul_le_mul_of_nonneg_left
        (add_le_add h5 (mul_le_mul_of_nonneg_left h4 (sq_nonneg _))) (abs_nonneg _)
    have h8 : h t ^ 2 ≤ c4 / n t ^ 2 := by
      have a := le_trans (le_abs_self _) tb
      have e : (C0 / n t ^ 3 + |B| * (c1 * |h t| * u t ^ 2 + E ^ 2 * (u t ^ 2) ^ 2)
            + K3 * |h t| ^ 3) / K0
          = (C0 / n t ^ 3 + |B| * (c1 * |h t| * u t ^ 2 + E ^ 2 * (u t ^ 2) ^ 2)) / K0
            + K3 * |h t| ^ 3 / K0 := by ring
      rw [e] at a
      have b : l1 * u t ^ 2 ≤ l1 * C0 ^ 2 / n t ^ 2 := by
        have := mul_le_mul_of_nonneg_left (hu2 t) hl1.le
        refine le_trans this (le_of_eq ?_)
        ring
      have f : c4 / n t ^ 2 = 4 * (l1 * C0 ^ 2 / n t ^ 2
          + (C0 + |B| * (c1 * C0 ^ 2 + E ^ 2 * C0 ^ 4)) / K0 / n t ^ 2) := by
        rw [hc4]; ring
      rw [f]; linarith
    have h9 : |h t| ^ 2 ≤ (sqrt c4 / n t) ^ 2 := by
      rw [sq_abs, div_pow, sq_sqrt hc40]; exact h8
    exact (pow_le_pow_iff_left₀ (abs_nonneg _) (div_nonneg (sqrt_nonneg _) npos.le)
      two_ne_zero).mp h9
  -- then the square relation with error `n⁻³`
  set d4 : ℝ := sqrt c4 with hd4
  set c5 : ℝ := (C0 + |B| * (c1 * d4 * C0 ^ 2 + E ^ 2 * C0 ^ 4) + K3 * d4 ^ 3) / K0 with hc5
  have hd40 : 0 ≤ d4 := sqrt_nonneg _
  have hc10 : 0 ≤ c1 := by positivity
  have hc50 : 0 ≤ c5 := by positivity
  have hsq : ∀ᶠ t in atTop, |h t ^ 2 / 2 - l1 * u t ^ 2| ≤ c5 / n t ^ 3 := by
    filter_upwards [basic, hsize, e4] with t tb ts t4
    have npos := hn t
    have n3 : (0 : ℝ) < n t ^ 3 := pow_pos npos 3
    refine le_trans tb ?_
    have e : c5 / n t ^ 3 = (C0 / n t ^ 3
        + |B| * (c1 * (d4 / n t) * (C0 ^ 2 / n t ^ 2) + E ^ 2 * (C0 ^ 4 / n t ^ 3))
        + K3 * (d4 / n t) ^ 3) / K0 := by
      rw [hc5]; have := npos.ne'; field_simp
    rw [e]
    refine div_le_div_of_nonneg_right (add_le_add (add_le_add le_rfl ?_) ?_) hK0pos.le
    · refine mul_le_mul_of_nonneg_left (add_le_add ?_ ?_) (abs_nonneg _)
      · exact mul_le_mul (mul_le_mul_of_nonneg_left ts hc10) (hu2 t) (sq_nonneg _)
          (mul_nonneg hc10 (div_nonneg hd40 npos.le))
      · refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
        have a := pow_le_pow_left₀ (sq_nonneg (u t)) (hu2 t) 2
        refine le_trans a ?_
        have e : (C0 ^ 2 / n t ^ 2) ^ 2 = C0 ^ 4 / n t ^ 4 := by ring
        rw [e]
        exact div_le_div_of_nonneg_left (by positivity) n3 (pow_le_pow_right₀ t4 (by norm_num))
    · exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ts 3) hK30
  -- the sign and the linear relation
  set κ : ℝ := xs / Θ with hκ
  have hκ0 : κ ≠ 0 := div_ne_zero hxs hΘ
  have hnu : ∀ t, n t * u t - κ = (h t - l1 * u t ^ 2) / Θ := by
    intro t
    rw [hκ, hhdef, hxdef]; field_simp; ring
  have hnulim : Tendsto (fun t => n t * u t) atTop (𝓝 κ) := by
    have h1 : Tendsto (fun t => (h t - l1 * u t ^ 2) / Θ + κ) atTop
        (𝓝 ((0 - l1 * 0 ^ 2) / Θ + κ)) :=
      ((hh0.sub ((hu0.pow 2).const_mul l1)).div_const Θ).add_const κ
    have e : ((0 : ℝ) - l1 * 0 ^ 2) / Θ + κ = κ := by simp
    rw [e] at h1
    refine h1.congr (fun t => ?_)
    rw [← hnu]; ring
  have hulow : ∀ᶠ t in atTop, |κ| / 2 ≤ |n t * u t| := by
    have := hnulim.abs
    exact this.eventually_const_le (by have := abs_pos.mpr hκ0; linarith)
  set s : ℝ := sqrt (2 * l1) with hs
  have hs0 : 0 < s := sqrt_pos.mpr (by linarith)
  have hs2 : s ^ 2 = 2 * l1 := sq_sqrt (by linarith)
  have hlin : ∀ᶠ t in atTop, |h t - σ * s * u t| ≤ 4 * c5 / (s * |κ|) / n t ^ 2 := by
    filter_upwards [hsq, hulow] with t tq tl
    have npos := hn t
    have hκa := abs_pos.mpr hκ0
    have hprod : (h t - σ * s * u t) * (h t + σ * s * u t)
        = 2 * (h t ^ 2 / 2 - l1 * u t ^ 2) := by
      have : (h t - σ * s * u t) * (h t + σ * s * u t)
          = h t ^ 2 - σ ^ 2 * s ^ 2 * u t ^ 2 := by ring
      rw [this, hσ, hs2]; ring
    have hsg : 0 ≤ σ * h t * u t := by
      have hx' : h t = Θ * n t * u t + l1 * u t ^ 2 - xs := by rw [hhdef, hxdef]
      rw [hx']; exact hsign t
    have hbig : s * |u t| ≤ |h t + σ * s * u t| := by
      have h1 : (s * |u t|) ^ 2 ≤ |h t + σ * s * u t| ^ 2 := by
        rw [sq_abs, mul_pow, sq_abs]
        have e : (h t + σ * s * u t) ^ 2
            = h t ^ 2 + σ ^ 2 * (s ^ 2 * u t ^ 2) + 2 * s * (σ * h t * u t) := by ring
        rw [e, hσ]
        have := mul_nonneg (mul_nonneg zero_le_two hs0.le) hsg
        nlinarith [sq_nonneg (h t)]
      exact (pow_le_pow_iff_left₀ (mul_nonneg hs0.le (abs_nonneg _)) (abs_nonneg _)
        two_ne_zero).mp h1
    have hu_low : |κ| / 2 / n t ≤ |u t| := by
      rw [abs_mul, abs_of_pos npos] at tl
      rw [div_le_iff₀ npos, mul_comm]; exact tl
    have hmul : |h t - σ * s * u t| * (s * (|κ| / 2 / n t)) ≤ 2 * (c5 / n t ^ 3) := by
      have a1' : s * (|κ| / 2 / n t) ≤ |h t + σ * s * u t| :=
        le_trans (mul_le_mul_of_nonneg_left hu_low hs0.le) hbig
      refine le_trans (mul_le_mul_of_nonneg_left a1' (abs_nonneg _)) ?_
      rw [← abs_mul, hprod, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_left tq zero_le_two
    have hpos : 0 < s * (|κ| / 2 / n t) :=
      mul_pos hs0 (div_pos (by linarith) npos)
    have := (le_div_iff₀ hpos).mpr hmul
    refine le_trans this (le_of_eq ?_)
    have := npos.ne'
    have := hs0.ne'
    have := hκa.ne'
    field_simp
    ring
  set c6 : ℝ := (d4 + l1 * C0 ^ 2) / |Θ| with hc6
  have hΘa : 0 < |Θ| := abs_pos.mpr hΘ
  have hnuO : ∀ᶠ t in atTop, |n t * u t - κ| ≤ c6 / n t := by
    filter_upwards [hsize, e4] with t ts t4
    have npos := hn t
    rw [hnu, abs_div]
    have e : c6 / n t = (d4 / n t + l1 * C0 ^ 2 / n t) / |Θ| := by rw [hc6]; ring
    rw [e]
    refine div_le_div_of_nonneg_right (le_trans (abs_sub _ _) (add_le_add ts ?_)) hΘa.le
    rw [abs_mul, abs_of_pos hl1, abs_of_nonneg (sq_nonneg (u t))]
    have a := mul_le_mul_of_nonneg_left (hu2 t) hl1.le
    refine le_trans a ?_
    have e2 : l1 * (C0 ^ 2 / n t ^ 2) = l1 * C0 ^ 2 / n t ^ 2 := by ring
    rw [e2]
    refine div_le_div_of_nonneg_left (by positivity) npos ?_
    calc n t = n t ^ 1 := (pow_one _).symm
      _ ≤ n t ^ 2 := pow_le_pow_right₀ t4 (by norm_num)
  refine ⟨(4 * c5 / (s * |κ|) + s * c6 + l1 * C0 ^ 2) / |Θ|, ?_⟩
  filter_upwards [hlin, hnuO] with t tl tn
  have npos := hn t
  have hσa : |σ| = 1 := by
    have : |σ| ^ 2 = 1 := by rw [sq_abs, hσ]
    exact (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp this
  have main : n t * u t - κ - σ * s * κ / Θ / n t
      = ((h t - σ * s * u t) + σ * s * ((n t * u t - κ) / n t) - l1 * u t ^ 2) / Θ := by
    rw [hnu]
    have a1' : u t = (κ + (h t - l1 * u t ^ 2) / Θ) / n t := by
      rw [← hnu]; have := npos.ne'; field_simp; ring
    have e : σ * s * ((h t - l1 * u t ^ 2) / Θ / n t) = σ * s * u t - σ * s * κ / n t := by
      conv_rhs => rw [a1']
      ring
    rw [e]; ring
  rw [main, abs_div]
  have e : (4 * c5 / (s * |κ|) + s * c6 + l1 * C0 ^ 2) / |Θ| / n t ^ 2
      = (4 * c5 / (s * |κ|) / n t ^ 2 + s * (c6 / n t / n t) + l1 * (C0 ^ 2 / n t ^ 2))
        / |Θ| := by ring
  rw [e]
  refine div_le_div_of_nonneg_right ?_ hΘa.le
  refine le_trans (abs_sub _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add tl ?_)) ?_)
  · rw [abs_mul, abs_mul, hσa, one_mul, abs_of_pos hs0, abs_div, abs_of_pos npos]
    exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right tn npos.le) hs0.le
  · rw [abs_mul, abs_of_pos hl1, abs_of_nonneg (sq_nonneg (u t))]
    exact mul_le_mul_of_nonneg_left (hu2 t) hl1.le

end Expansion

/-- **Proposition (three rays), nonzero root.** In a window there are not infinitely often three
points of one type on three different rays. -/
theorem no_three_rays_type {α Θ l1 χ a0 a1 a2 xs Λ C0 σ : ℝ} (hΘ : Θ ≠ 0) (hl1 : 0 < l1)
    (hχ0 : χ ≠ 0) (hχ1 : χ ≠ 1) (ha2 : a2 ≠ 0) (hxs : xs ≠ 0) (hσ : σ ^ 2 = 1)
    (hα : NotQuadratic α) (n m : Fin 3 → ℕ → ℤ)
    (hpos : ∀ t, 0 < n 0 t) (h01 : ∀ t, n 0 t < n 1 t) (h12 : ∀ t, n 1 t < n 2 t)
    (hΛ : ∀ t, (n 2 t : ℝ) ≤ Λ * n 0 t)
    (htop : Tendsto (fun t => (n 0 t : ℝ)) atTop atTop)
    (hdet : ∀ i j : Fin 3, i < j → ∀ t, n i t * m j t - m i t * n j t ≠ 0)
    (u x : Fin 3 → ℕ → ℝ) (hudef : ∀ j t, u j t = (m j t : ℝ) - α * n j t)
    (hxdef : ∀ j t, x j t = Θ * (n j t : ℝ) * u j t + l1 * u j t ^ 2)
    (hu : ∀ j t, |u j t| ≤ C0 / (n j t : ℝ))
    (hx : ∀ j, Tendsto (x j) atTop (𝓝 xs))
    (heq : ∀ j t, |a0 + a1 * exp (-(x j t))
      + a2 * exp (-(χ * x j t) - χ * (χ - 1) * l1 * u j t ^ 2)| ≤ C0 / (n j t : ℝ) ^ 3)
    (hsign : ∀ j t, 0 ≤ σ * (x j t - xs) * u j t) : False := by
  have hnpos : ∀ j t, (0 : ℝ) < n j t := by
    intro j t
    have a := hpos t
    have b := h01 t
    have c := h12 t
    have : 0 < n j t := by
      fin_cases j
      · exact a
      · exact lt_trans a b
      · exact lt_trans a (lt_trans b c)
    exact_mod_cast this
  have hjtop : ∀ j, Tendsto (fun t => (n j t : ℝ)) atTop atTop := by
    intro j
    refine tendsto_atTop_mono (fun t => ?_) htop
    have b := h01 t
    have c := h12 t
    have : n 0 t ≤ n j t := by
      fin_cases j
      · exact le_rfl
      · exact b.le
      · exact (lt_trans b c).le
    exact_mod_cast this
  have hx' : ∀ j, Tendsto (fun t => Θ * (n j t : ℝ) * u j t + l1 * u j t ^ 2) atTop (𝓝 xs) :=
    fun j => (hx j).congr (hxdef j)
  have heq' : ∀ j t, |a0 + a1 * exp (-(Θ * (n j t : ℝ) * u j t + l1 * u j t ^ 2))
      + a2 * exp (-(χ * (Θ * (n j t : ℝ) * u j t + l1 * u j t ^ 2))
        - χ * (χ - 1) * l1 * u j t ^ 2)| ≤ C0 / (n j t : ℝ) ^ 3 := by
    intro j t
    rw [← hxdef]; exact heq j t
  set κ : ℝ := xs / Θ with hκ
  have hκ0 : κ ≠ 0 := div_ne_zero hxs hΘ
  have shift : ∀ T : ℕ, (∀ t, 0 < n 0 (t + T)) ∧ (∀ t, n 0 (t + T) < n 1 (t + T))
      ∧ (∀ t, n 1 (t + T) < n 2 (t + T)) ∧ (∀ t, (n 2 (t + T) : ℝ) ≤ Λ * n 0 (t + T))
      ∧ Tendsto (fun t => (n 0 (t + T) : ℝ)) atTop atTop
      ∧ (∀ i j : Fin 3, i < j → ∀ t,
          n i (t + T) * m j (t + T) - m i (t + T) * n j (t + T) ≠ 0) :=
    fun T => ⟨fun t => hpos _, fun t => h01 _, fun t => h12 _, fun t => hΛ _,
      htop.comp (tendsto_add_atTop_nat T), fun i j hij t => hdet i j hij _⟩
  have common : ∀ (f : Fin 3 → ℕ → ℝ), (∀ j, ∃ C : ℝ, ∀ᶠ t in atTop,
      |f j t| ≤ C / (n j t : ℝ) ^ 2) →
      ∃ C : ℝ, ∃ T : ℕ, ∀ j t, |f j (t + T)| ≤ C / (n j (t + T) : ℝ) ^ 2 := by
    intro f hf
    choose C hC using hf
    have hall : ∀ᶠ t in atTop, ∀ j, |f j t| ≤ C j / (n j t : ℝ) ^ 2 := eventually_all.mpr hC
    obtain ⟨T, hT⟩ := eventually_atTop.mp hall
    refine ⟨|C 0| + |C 1| + |C 2|, T, fun j t => ?_⟩
    refine le_trans (hT (t + T) (Nat.le_add_left _ _) j) ?_
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have h0 := le_abs_self (C 0)
    have h1 := le_abs_self (C 1)
    have h2 := le_abs_self (C 2)
    have a0' := abs_nonneg (C 0)
    have a1' := abs_nonneg (C 1)
    have a2' := abs_nonneg (C 2)
    fin_cases j
    · show C 0 ≤ _
      linarith
    · show C 1 ≤ _
      linarith
    · show C 2 ≤ _
      linarith
  by_cases hD : -(a1 * exp (-xs)) - χ * (a2 * exp (-(χ * xs))) = 0
  · have each : ∀ j, ∃ C : ℝ, ∀ᶠ t in atTop,
        |(n j t : ℝ) * u j t - κ - (σ * sqrt (2 * l1) * κ / Θ) / n j t|
          ≤ C / (n j t : ℝ) ^ 2 :=
      fun j => expand_double hΘ hl1 hχ0 hχ1 ha2 hxs hσ hD (hnpos j) (hjtop j) (hu j) (hx' j)
        (heq' j) (fun t => by rw [← hxdef]; exact hsign j t)
    obtain ⟨C, T, hCT⟩ := common
      (fun j t => (n j t : ℝ) * u j t - κ - (σ * sqrt (2 * l1) * κ / Θ) / n j t) each
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := shift T
    have hL : σ * sqrt (2 * l1) * κ / Θ ≠ 0 := by
      have hσ0 : σ ≠ 0 := by
        intro h; rw [h] at hσ; norm_num at hσ
      have hs0 : sqrt (2 * l1) ≠ 0 := (sqrt_pos.mpr (by linarith)).ne'
      exact div_ne_zero (mul_ne_zero (mul_ne_zero hσ0 hs0) hκ0) hΘ
    refine no_three_rays_double (α := α) (Λ := Λ) (C := C) hκ0 hL
      (fun j t => n j (t + T)) (fun j t => m j (t + T)) s1 s2 s3 s4 s5 s6 (fun j t => ?_)
    have := hCT j t
    simp only [hudef] at this ⊢
    exact this
  · have each : ∀ j, ∃ C : ℝ, ∀ᶠ t in atTop,
        |(n j t : ℝ) * u j t - κ| ≤ C / (n j t : ℝ) ^ 2 :=
      fun j => expand_simple hΘ hD (hnpos j) (hjtop j) (hu j) (hx' j) (heq' j)
    obtain ⟨C, T, hCT⟩ := common (fun j t => (n j t : ℝ) * u j t - κ) each
    obtain ⟨s1, s2, s3, s4, s5, s6⟩ := shift T
    refine no_three_rays_simple (α := α) (Λ := Λ) (C := C) hκ0 hα
      (fun j t => n j (t + T)) (fun j t => m j (t + T)) s1 s2 s3 s4 s5 s6 (fun j t => ?_)
    have := hCT j t
    simp only [hudef] at this ⊢
    exact this

/-- **Proposition (three rays), zero root.** -/
theorem same_ray_of_root_zero {α Θ l1 Λ C0 : ℝ} (hΘ : Θ ≠ 0) (n m : Fin 2 → ℕ → ℤ)
    (hpos : ∀ t, 0 < n 0 t) (h01 : ∀ t, n 0 t ≤ n 1 t) (hΛ : ∀ t, (n 1 t : ℝ) ≤ Λ * n 0 t)
    (htop : Tendsto (fun t => (n 0 t : ℝ)) atTop atTop)
    (hdet : ∀ t, n 0 t * m 1 t - m 0 t * n 1 t ≠ 0)
    (u x : Fin 2 → ℕ → ℝ) (hudef : ∀ j t, u j t = (m j t : ℝ) - α * n j t)
    (hxdef : ∀ j t, x j t = Θ * (n j t : ℝ) * u j t + l1 * u j t ^ 2)
    (hu : ∀ j t, |u j t| ≤ C0 / (n j t : ℝ))
    (hx : ∀ j, Tendsto (x j) atTop (𝓝 0)) : False := by
  have hjtop : ∀ j, Tendsto (fun t => (n j t : ℝ)) atTop atTop := by
    intro j
    refine tendsto_atTop_mono (fun t => ?_) htop
    have : n 0 t ≤ n j t := by
      fin_cases j
      · exact le_rfl
      · exact h01 t
    exact_mod_cast this
  refine same_ray_zero (α := α) (Λ := Λ) n m hpos h01 hΛ hdet (fun j => ?_)
  have hu0 := u_tendsto (hjtop j) (hu j)
  have h1 : Tendsto (fun t => (x j t - l1 * u j t ^ 2) / Θ) atTop (𝓝 ((0 - l1 * 0 ^ 2) / Θ)) :=
    ((hx j).sub ((hu0.pow 2).const_mul l1)).div_const Θ
  have e : ((0 : ℝ) - l1 * 0 ^ 2) / Θ = 0 := by simp
  rw [e] at h1
  refine h1.congr (fun t => ?_)
  rw [hxdef, ← hudef]; field_simp; ring

end ThreePrimesRaysM17

