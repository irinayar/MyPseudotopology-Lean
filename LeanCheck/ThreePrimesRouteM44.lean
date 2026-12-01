import LeanCheck.TwoPrimesEffective

/-!
# ThreePrimesRouteM44: statements of the earlier binary-parent route

* `witness_2027505`: `max (P₂ (k - 1), P₃ k, P₅ k) < 1/5` for `k = 2027505`.
* `one_fails_M44`: `1` does not pass the ternary test at radius `1/5`.
* `exceptional_phase_M44`: a small phase increment occurs exactly when `B ∣ v`.
* `coarse_certificate_M44`: the coarse and full counts.
* `selector_M44`, `selector_integer_M44`: the weighted selector and the integrality obstruction.
* `sparse_fibres_M44`: a sparse fibre has large discrepancy.
* `second_minimum_M44`: two short vectors of the resonance lattice are proportional.
-/

namespace ThreePrimesRouteM44

open Finset Real TwoPrimesEffective

/-! ## The witness used in the corrected corollary -/

lemma high {p : ℕ} {n : ℕ} {k z : ℤ} {s : ℝ}
    (h : |(k : ℝ) / (p : ℝ) ^ (n ^ 2) - z| < s) :
    |(k : ℝ) / (p : ℝ) ^ (n ^ 2) - round ((k : ℝ) / (p : ℝ) ^ (n ^ 2))| < s :=
  lt_of_le_of_lt (round_le _ _) h

/-- Levels beyond the size of `k` are automatic. -/
lemma tail {p n N : ℕ} {k : ℤ} {s : ℝ} (hp : 1 ≤ p) (hn : N ≤ n)
    (hk : |(k : ℝ)| < s * (p : ℝ) ^ (N ^ 2)) (hs : 0 ≤ s) :
    |(k : ℝ) / (p : ℝ) ^ (n ^ 2) - round ((k : ℝ) / (p : ℝ) ^ (n ^ 2))| < s := by
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hP : (0 : ℝ) < (p : ℝ) ^ (n ^ 2) := pow_pos (lt_of_lt_of_le one_pos hp1) _
  refine high (z := 0) ?_
  rw [Int.cast_zero, sub_zero, abs_div, abs_of_pos hP, div_lt_iff₀ hP]
  refine lt_of_lt_of_le hk (mul_le_mul_of_nonneg_left ?_ hs)
  exact pow_le_pow_right₀ hp1 (Nat.pow_le_pow_left hn 2)

theorem witness_2027505 :
    Small 2 (1 / 5) (2027505 - 1) ∧ Small 3 (1 / 5) 2027505 ∧ Small 5 (1 / 5) 2027505 := by
  refine ⟨?_, ?_, ?_⟩
  · intro n
    rcases lt_or_ge n 5 with h | h
    · interval_cases n
      · exact high (z := 2027504) (by norm_num)
      · exact high (z := 1013752) (by norm_num)
      · exact high (z := 126719) (by norm_num)
      · exact high (z := 3960) (by rw [abs_lt]; norm_num)
      · exact high (z := 31) (by rw [abs_lt]; norm_num)
    · exact tail (N := 5) (by norm_num) h (by norm_num) (by norm_num)
  · intro n
    rcases lt_or_ge n 5 with h | h
    · interval_cases n
      · exact high (z := 2027505) (by norm_num)
      · exact high (z := 675835) (by norm_num)
      · exact high (z := 25031) (by rw [abs_lt]; norm_num)
      · exact high (z := 103) (by rw [abs_lt]; norm_num)
      · exact high (z := 0) (by rw [abs_lt]; norm_num)
    · exact tail (N := 5) (by norm_num) h (by norm_num) (by norm_num)
  · intro n
    rcases lt_or_ge n 4 with h | h
    · interval_cases n
      · exact high (z := 2027505) (by norm_num)
      · exact high (z := 405501) (by norm_num)
      · exact high (z := 3244) (by rw [abs_lt]; norm_num)
      · exact high (z := 1) (by rw [abs_lt]; norm_num)
    · exact tail (N := 4) (by norm_num) h (by norm_num) (by norm_num)

theorem one_fails_M44 : ¬ Small 3 (1 / 5) 1 := by
  intro h
  have h1 := h 1
  have e : round (((1 : ℤ) : ℝ) / ((3 : ℕ) : ℝ) ^ (1 ^ 2)) = 0 := by
    rw [round_eq_zero_iff]
    constructor <;> norm_num
  rw [e] at h1
  norm_num at h1

/-! ## Moving resonances -/

theorem exceptional_phase_M44 (m B Q l v : ℤ) (hm : 0 < m) (hB : 1 ≤ B) (hcop : IsCoprime B m)
    (η : ℝ) (hη2 : η < 1 / 2) (hv1 : 1 ≤ v) (hv2 : (v : ℝ) < η * m)
    (hcong : m ∣ B * (Q * l) - v) :
    |((Q * l : ℤ) : ℝ) / m - round (((Q * l : ℤ) : ℝ) / m)| < η / B ↔ B ∣ v := by
  obtain ⟨j, hj⟩ := hcong
  set q : ℤ := j / B with hq
  set j' : ℤ := j % B with hj'
  have hB0 : (0 : ℤ) < B := by omega
  have hjq : j' + B * q = j := Int.emod_add_mul_ediv j B
  have hj0 : 0 ≤ j' := Int.emod_nonneg _ hB0.ne'
  have hj1 : j' < B := Int.emod_lt_of_pos _ hB0
  have hiff : B ∣ v ↔ j' = 0 := by
    have hv : v = B * (Q * l) - m * j := by omega
    constructor
    · intro h
      have h1 : B ∣ m * j := by
        have : m * j = B * (Q * l) - v := by omega
        rw [this]
        exact dvd_sub (dvd_mul_right _ _) h
      have h2 : B ∣ j := hcop.dvd_of_dvd_mul_left h1
      exact Int.emod_eq_zero_of_dvd h2
    · intro h
      have h1 : B ∣ j := Int.dvd_of_emod_eq_zero h
      rw [hv]
      exact dvd_sub (dvd_mul_right _ _) (h1.mul_left _)
  have hmr : (0 : ℝ) < m := by exact_mod_cast hm
  have hBr : (0 : ℝ) < B := by exact_mod_cast hB0
  have hB1 : (1 : ℝ) ≤ B := by exact_mod_cast hB
  have hvm0 : (0 : ℝ) < (v : ℝ) / m := div_pos (by exact_mod_cast (show 0 < v by omega)) hmr
  have hvm : (v : ℝ) / m < η := (div_lt_iff₀ hmr).mpr hv2
  set x : ℝ := ((j' : ℝ) + (v : ℝ) / m) / B with hx
  have hθ : ((Q * l : ℤ) : ℝ) / m = x + (q : ℝ) := by
    have h1 : B * (Q * l) = v + m * (j' + B * q) := by rw [hjq]; omega
    have h2 : (B : ℝ) * ((Q * l : ℤ) : ℝ) = v + m * ((j' : ℝ) + B * q) := by exact_mod_cast h1
    rw [hx]
    field_simp
    linear_combination h2
  rw [hθ, round_add_intCast]
  have e : x + (q : ℝ) - ((round x + q : ℤ) : ℝ) = x - round x := by push_cast; ring
  rw [e, hiff]
  constructor
  · intro h
    by_contra hne
    have h1 : (1 : ℝ) ≤ j' := by exact_mod_cast (show 1 ≤ j' by omega)
    have h2 : (j' : ℝ) ≤ B - 1 := by
      have : j' ≤ B - 1 := by omega
      exact_mod_cast this
    have key : (1 - η) / B ≤ |x - round x| := by
      rcases le_or_gt (round x) 0 with hz | hz
      · have hz' : ((round x : ℤ) : ℝ) ≤ 0 := by exact_mod_cast hz
        refine le_trans ?_ (le_abs_self _)
        have : (1 - η) / B ≤ x := by
          rw [hx]
          refine div_le_div_of_nonneg_right ?_ hBr.le
          linarith
        linarith
      · have hz' : (1 : ℝ) ≤ ((round x : ℤ) : ℝ) := by exact_mod_cast (show 1 ≤ round x by omega)
        refine le_trans ?_ (neg_le_abs _)
        have : x ≤ 1 - (1 - η) / B := by
          have e1 : 1 - (1 - η) / (B : ℝ) = (B - (1 - η)) / B := by field_simp
          rw [e1, hx]
          refine div_le_div_of_nonneg_right ?_ hBr.le
          linarith
        linarith
    have : η / B ≤ (1 - η) / B := div_le_div_of_nonneg_right (by linarith) hBr.le
    linarith
  · intro h
    have hxv : x = (v : ℝ) / m / B := by rw [hx, h]; simp
    have hx0 : 0 ≤ x := by rw [hxv]; positivity
    have hxη : x < η / B := by rw [hxv]; exact div_lt_div_of_pos_right hvm hBr
    refine lt_of_le_of_lt (round_le x 0) ?_
    rw [Int.cast_zero, sub_zero, abs_of_nonneg hx0]
    exact hxη

/-! ## Finite criteria -/

lemma cs {ι : Type*} (X : Finset ι) (f g : ι → ℝ) :
    |∑ i ∈ X, f i * g i| ≤ Real.sqrt ((∑ i ∈ X, f i ^ 2) * ∑ i ∈ X, g i ^ 2) := by
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (sum_mul_sq_le_sq_mul_sq X f g)

theorem coarse_certificate_M44 {ι : Type*} (X : Finset ι) (F3 F5 φ3 φ5 : ι → ℝ) :
    (∑ k ∈ X, φ3 k * φ5 k)
      - Real.sqrt ((∑ k ∈ X, (F3 k - φ3 k) ^ 2) * ∑ k ∈ X, φ5 k ^ 2)
      - Real.sqrt ((∑ k ∈ X, (F5 k - φ5 k) ^ 2) * ∑ k ∈ X, φ3 k ^ 2)
      - Real.sqrt ((∑ k ∈ X, (F3 k - φ3 k) ^ 2) * ∑ k ∈ X, (F5 k - φ5 k) ^ 2)
      ≤ ∑ k ∈ X, F3 k * F5 k := by
  have e : ∑ k ∈ X, F3 k * F5 k = (∑ k ∈ X, φ3 k * φ5 k)
      + (∑ k ∈ X, (F3 k - φ3 k) * φ5 k) + (∑ k ∈ X, (F5 k - φ5 k) * φ3 k)
      + ∑ k ∈ X, (F3 k - φ3 k) * (F5 k - φ5 k) := by
    rw [← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl (fun k _ => by ring)
  have h1 := (abs_le.mp (cs X (fun k => F3 k - φ3 k) φ5)).1
  have h2 := (abs_le.mp (cs X (fun k => F5 k - φ5 k) φ3)).1
  have h3 := (abs_le.mp (cs X (fun k => F3 k - φ3 k) (fun k => F5 k - φ5 k))).1
  rw [e]
  linarith

theorem selector_M44 {ι : Type*} (Ω : Finset ι) (hΩ : Ω.Nonempty) (u μ : ι → ℝ)
    (hu : ∀ i ∈ Ω, u i = 0 ∨ u i = 1) :
    let D : ℝ := Ω.card
    let W : ℝ := ∑ i ∈ Ω, u i
    let a : ℝ := (∑ i ∈ Ω, μ i) / D
    let V : ℝ := ∑ i ∈ Ω, (μ i - a) ^ 2
    a * W - Real.sqrt (V * (W * (1 - W / D))) ≤ ∑ i ∈ Ω, u i * μ i := by
  intro D W a V
  have hD : (0 : ℝ) < D := by
    show (0 : ℝ) < (Ω.card : ℝ)
    exact Nat.cast_pos.mpr (card_pos.mpr hΩ)
  have hz : ∑ i ∈ Ω, (μ i - a) = 0 := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul]
    show _ - D * a = 0
    simp only [a]
    field_simp
    ring
  have hsq : ∑ i ∈ Ω, (u i - W / D) ^ 2 = W * (1 - W / D) := by
    have h1 : ∀ i ∈ Ω, (u i - W / D) ^ 2 = u i - 2 * (W / D) * u i + (W / D) ^ 2 := by
      intro i hi
      rcases hu i hi with h | h <;> rw [h] <;> ring
    rw [sum_congr rfl h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    show W - 2 * (W / D) * W + D * (W / D) ^ 2 = _
    field_simp
    ring
  have e : ∑ i ∈ Ω, u i * μ i = a * W + ∑ i ∈ Ω, (μ i - a) * (u i - W / D) := by
    have h1 : ∀ i ∈ Ω, (μ i - a) * (u i - W / D)
        = u i * μ i - a * u i - (W / D) * (μ i - a) := fun i _ => by ring
    rw [sum_congr rfl h1, sum_sub_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, hz]
    show _ = a * W + (_ - a * W - _)
    ring
  have h := (abs_le.mp (cs Ω (fun i => μ i - a) (fun i => u i - W / D))).1
  rw [hsq] at h
  rw [e]
  change -Real.sqrt (V * (W * (1 - W / D))) ≤ _ at h
  linarith

theorem selector_integer_M44 {ι : Type*} (Ω : Finset ι) (hΩ : Ω.Nonempty) (μ : ι → ℕ) :
    let D : ℝ := Ω.card
    let a : ℝ := (∑ i ∈ Ω, (μ i : ℝ)) / D
    D * (a - a ^ 2) ≤ (∑ i ∈ Ω, ((μ i : ℝ) - a) ^ 2) ∧
      D * (1 - a) ≤ ((Ω.filter (fun i => μ i = 0)).card : ℝ) := by
  intro D a
  have hD : (0 : ℝ) < D := by
    show (0 : ℝ) < (Ω.card : ℝ)
    exact Nat.cast_pos.mpr (card_pos.mpr hΩ)
  have hs : ∑ i ∈ Ω, (μ i : ℝ) = D * a := by
    simp only [a]; field_simp
  constructor
  · have h1 : ∑ i ∈ Ω, ((μ i : ℝ) - a) ^ 2
        = ∑ i ∈ Ω, (μ i : ℝ) ^ 2 - 2 * a * ∑ i ∈ Ω, (μ i : ℝ) + D * a ^ 2 := by
      have h2 : ∀ i ∈ Ω, ((μ i : ℝ) - a) ^ 2
          = (μ i : ℝ) ^ 2 - 2 * a * (μ i : ℝ) + a ^ 2 := fun i _ => by ring
      rw [sum_congr rfl h2, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have h3 : ∑ i ∈ Ω, (μ i : ℝ) ≤ ∑ i ∈ Ω, (μ i : ℝ) ^ 2 := by
      refine sum_le_sum (fun i _ => ?_)
      have : μ i ≤ μ i ^ 2 := Nat.le_self_pow two_ne_zero _
      exact_mod_cast this
    rw [h1]
    rw [hs] at h3 ⊢
    nlinarith
  · have h1 : (((Ω.filter (fun i => ¬ μ i = 0)).card : ℕ) : ℝ) ≤ ∑ i ∈ Ω, (μ i : ℝ) := by
      have h2 : (Ω.filter (fun i => ¬ μ i = 0)).card ≤ ∑ i ∈ Ω, μ i := by
        rw [card_filter]
        refine sum_le_sum (fun i _ => ?_)
        split <;> omega
      exact_mod_cast h2
    have h3 := card_filter_add_card_filter_not (s := Ω) (fun i => μ i = 0)
    have h4 : (((Ω.filter (fun i => μ i = 0)).card : ℕ) : ℝ)
        + (((Ω.filter (fun i => ¬ μ i = 0)).card : ℕ) : ℝ) = D := by
      simp only [D]
      exact_mod_cast h3
    rw [hs] at h1
    nlinarith

/-! ## Sparse fibres -/

/-- If there are no `M + 1` consecutive zeros, the zeros are at most `(s + 1) M`. -/
lemma zeros_le (Z : ℕ → Prop) [DecidablePred Z] (D M : ℕ)
    (hrun : ∀ a, a + (M + 1) ≤ D → ¬ ∀ u, a ≤ u → u < a + (M + 1) → Z u) :
    D ≤ ((range D).filter (fun u => ¬ Z u)).card * (M + 1) + M := by
  have key : ∀ v ≤ D, ∃ c ≤ M, c ≤ v ∧ (∀ u, v - c ≤ u → u < v → Z u) ∧
      v ≤ ((range v).filter (fun u => ¬ Z u)).card * (M + 1) + c := by
    intro v
    induction v with
    | zero => exact fun _ => ⟨0, by omega, le_rfl, by intro u _ h; omega, by omega⟩
    | succ v ih =>
      intro hv
      obtain ⟨c, hcM, hcv, hz, hbound⟩ := ih (by omega)
      by_cases h : Z v
      · have hc1 : c < M := by
          by_contra hc
          have hcm : c = M := by omega
          refine hrun (v - M) (by omega) (fun u h1 h2 => ?_)
          rcases lt_or_ge u v with h3 | h3
          · exact hz u (by omega) h3
          · have : u = v := by omega
            rw [this]; exact h
        refine ⟨c + 1, by omega, by omega, fun u h1 h2 => ?_, ?_⟩
        · rcases lt_or_ge u v with h3 | h3
          · exact hz u (by omega) h3
          · have : u = v := by omega
            rw [this]; exact h
        · have e : (range (v + 1)).filter (fun u => ¬ Z u)
              = (range v).filter (fun u => ¬ Z u) := by
            rw [range_add_one, filter_insert, if_neg (not_not.mpr h)]
          rw [e]
          omega
      · refine ⟨0, by omega, by omega, fun u h1 h2 => by omega, ?_⟩
        have e : ((range (v + 1)).filter (fun u => ¬ Z u)).card
            = ((range v).filter (fun u => ¬ Z u)).card + 1 := by
          rw [range_add_one, filter_insert, if_pos h, card_insert_of_notMem]
          simp
        rw [e, add_mul]
        omega
  obtain ⟨c, hcM, _, _, h⟩ := key D le_rfl
  omega

theorem sparse_fibres_M44 (H : ℕ → ℝ) (D k : ℕ) (hk : k < D)
    (hsupp : ((range D).filter (fun u => ¬ H u = 0)).card ≤ k)
    (hn : 0 ≤ ∑ u ∈ range D, H u) :
    ∃ v ≤ D, (∑ u ∈ range D, H u) * ((D : ℝ) - k) / (2 * D * (k + 1))
      ≤ |∑ u ∈ range v, (H u - (∑ u ∈ range D, H u) / D)| := by
  classical
  set n : ℝ := ∑ u ∈ range D, H u with hndef
  have hD0 : (0 : ℝ) < D := by exact_mod_cast (show 0 < D by omega)
  -- a long block of zeros
  have hex : ∃ a L : ℕ, a + L ≤ D ∧ D - k ≤ (k + 1) * L ∧
      ∀ u, a ≤ u → u < a + L → H u = 0 := by
    set M : ℕ := (D - k - 1) / (k + 1) with hM
    by_contra hcon
    have hbig : D - k ≤ (k + 1) * (M + 1) := by
      have h1 := Nat.lt_mul_div_succ (D - k - 1) (show 0 < k + 1 by omega)
      rw [← hM] at h1
      omega
    have hrun : ∀ a, a + (M + 1) ≤ D → ¬ ∀ u, a ≤ u → u < a + (M + 1) → H u = 0 :=
      fun a ha h => hcon ⟨a, M + 1, ha, hbig, h⟩
    have h2 := zeros_le (fun u => H u = 0) D M hrun
    have h3 : ((range D).filter (fun u => ¬ H u = 0)).card * (M + 1) ≤ k * (M + 1) :=
      Nat.mul_le_mul_right _ hsupp
    have h4 : (k + 1) * M ≤ D - k - 1 := Nat.mul_div_le _ _
    have h5 : k * (M + 1) = k * M + k := by ring
    have h6 : (k + 1) * M = k * M + M := by ring
    omega
  obtain ⟨a, L, haL, hL, hz⟩ := hex
  set S : ℕ → ℝ := fun v => ∑ u ∈ range v, (H u - n / D) with hS
  have hdrop : S (a + L) - S a = -((L : ℝ) * (n / D)) := by
    simp only [hS]
    rw [sum_range_add]
    have e : ∑ x ∈ range L, (H (a + x) - n / D) = ∑ _x ∈ range L, -(n / D) := by
      refine sum_congr rfl (fun x hx => ?_)
      rw [mem_range] at hx
      rw [hz (a + x) (by omega) (by omega), zero_sub]
    rw [e, sum_const, card_range, nsmul_eq_mul]
    ring
  have htwo : (L : ℝ) * (n / D) ≤ |S (a + L)| + |S a| := by
    have h1 := neg_le_abs (S (a + L))
    have h2 := le_abs_self (S a)
    linarith
  have hbound : n * ((D : ℝ) - k) / (2 * D * (k + 1)) ≤ (L : ℝ) * (n / D) / 2 := by
    have h1 : (D : ℝ) - k ≤ ((k : ℝ) + 1) * L := by
      have : ((D - k : ℕ) : ℝ) ≤ (((k + 1) * L : ℕ) : ℝ) := by exact_mod_cast hL
      rw [Nat.cast_sub hk.le] at this
      push_cast at this
      linarith
    have e : (L : ℝ) * (n / D) / 2 = n * (((k : ℝ) + 1) * L) / (2 * D * (k + 1)) := by
      have : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
    rw [e]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 hn) (by positivity)
  rcases le_total (|S a|) (|S (a + L)|) with h | h
  · exact ⟨a + L, haL, by
      change _ ≤ |S (a + L)|
      linarith⟩
  · exact ⟨a, by omega, by
      change _ ≤ |S a|
      linarith⟩

/-! ## The second minimum of the resonance lattice -/

lemma zero_of_small {x b : ℤ} (h : b ∣ x) {y : ℝ} (hy : |(x : ℝ)| ≤ y) (hb : y < b) : x = 0 := by
  refine Int.eq_zero_of_abs_lt_dvd h ?_
  have : |(x : ℝ)| < (b : ℝ) := lt_of_le_of_lt hy hb
  exact_mod_cast this

theorem second_minimum_M44 {ι : Type*} (b c : ι → ℤ) (T lam : ℝ) (H : ι → ℝ) (hT : 0 ≤ T)
    (hlam : 0 ≤ lam) (hbox : ∀ p, lam * H p < b p) (hprod : ∀ p, 2 * lam ^ 2 * T * H p < b p)
    (N N' : ℤ) (t t' : ι → ℤ) (hv : ∀ p, b p ∣ t p - N * c p) (hw : ∀ p, b p ∣ t' p - N' * c p)
    (hN : |(N : ℝ)| ≤ lam * T) (hN' : |(N' : ℝ)| ≤ lam * T)
    (ht : ∀ p, |(t p : ℝ)| ≤ lam * H p) (ht' : ∀ p, |(t' p : ℝ)| ≤ lam * H p) :
    ∃ α β : ℤ, (α ≠ 0 ∨ β ≠ 0) ∧ α * N = β * N' ∧ ∀ p, α * t p = β * t' p := by
  by_cases h0 : N = 0
  · refine ⟨1, 0, Or.inl one_ne_zero, by simp [h0], fun p => ?_⟩
    have h1 : b p ∣ t p := by simpa [h0] using hv p
    rw [zero_of_small h1 (ht p) (hbox p)]
    simp
  by_cases h0' : N' = 0
  · refine ⟨0, 1, Or.inr one_ne_zero, by simp [h0'], fun p => ?_⟩
    have h1 : b p ∣ t' p := by simpa [h0'] using hw p
    rw [zero_of_small h1 (ht' p) (hbox p)]
    simp
  refine ⟨N', N, Or.inl h0', by ring, fun p => ?_⟩
  have hdvd : b p ∣ N' * t p - N * t' p := by
    have e : N' * t p - N * t' p = N' * (t p - N * c p) - N * (t' p - N' * c p) := by ring
    rw [e]
    exact dvd_sub ((hv p).mul_left _) ((hw p).mul_left _)
  have hsize : |((N' * t p - N * t' p : ℤ) : ℝ)| ≤ 2 * lam ^ 2 * T * H p := by
    have hH : 0 ≤ lam * H p := le_trans (abs_nonneg _) (ht p)
    have h1 : |(N' : ℝ) * (t p : ℝ)| ≤ (lam * T) * (lam * H p) := by
      rw [abs_mul]
      exact mul_le_mul hN' (ht p) (abs_nonneg _) (mul_nonneg hlam hT)
    have h2 : |(N : ℝ) * (t' p : ℝ)| ≤ (lam * T) * (lam * H p) := by
      rw [abs_mul]
      exact mul_le_mul hN (ht' p) (abs_nonneg _) (mul_nonneg hlam hT)
    push_cast
    refine le_trans (abs_sub _ _) (le_trans (add_le_add h1 h2) (le_of_eq ?_))
    ring
  have := zero_of_small hdvd hsize (hprod p)
  omega

end ThreePrimesRouteM44
