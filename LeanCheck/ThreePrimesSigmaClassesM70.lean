import LeanCheck.ThreePrimesRefineM69

/-!
# ThreePrimesSigmaClassesM70: the constant `σ(r)` for single classes (targets `0`)

`ThreePrimesSigmaM64` bounds the factor of one block by `σ(r) + o(1)` at the radius `r`.  The
sandwich of the ball uses the radii `r ± ε` with `ε = 1 / p^(2m+1)`.  The sets of digits for these
radii are nested with the one for `r`, so their uniform laws differ by `O(ε / r)`, and the factor at
the nearby radii is at most `σ(r) + o(1)` too.  Hence for every `ρ > σ(r)` the endpoint statement
and the statement for short sets hold with `a = log (1 / ρ)`.

* `nested_mean`: for `A ⊆ B` the means differ by at most `2 (|B| - |A|) / |B|`.
* `factor_near`: the factor at a radius within `ε` of `r`.
* `endpoint_sigma`: the endpoint for every `a < log (1 / σ(r))`.
* `short_sigma`: the larger range on short sets, for every such `a`.
The endpoint `a = log (1 / σ(r))` itself is not proved here; it needs a rate in `block_sigma`.
No `sorry`, no new axiom.
-/

namespace ThreePrimesSigmaClassesM70

open Finset Real Filter Topology ThreePrimesAllBlocksM54 ThreePrimesAllModuliM55
  ThreePrimesSegmentsM56 ThreePrimesHolderM65 ThreePrimesPointwiseM66 ThreePrimesShortM68
  ThreePrimesSigmaM64 ThreePrimesRefineM69
open scoped Classical

lemma nested_mean (A B : Finset ℕ) (hAB : A ⊆ B) (hA : A.Nonempty) (x : ℝ) :
    ‖mean A x - mean B x‖ ≤ 2 * (((B.card : ℝ) - A.card) / B.card) := by
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have hAB' : (A.card : ℝ) ≤ B.card := by exact_mod_cast card_le_card hAB
  have hB0 : (0 : ℝ) < B.card := lt_of_lt_of_le hAc hAB'
  set D := B \ A with hD
  have hsum : ∑ t ∈ B, e ((t : ℝ) * x) = ∑ t ∈ A, e ((t : ℝ) * x) + ∑ t ∈ D, e ((t : ℝ) * x) := by
    rw [hD, ← sum_sdiff hAB]
    ring
  have hDc : (D.card : ℝ) = B.card - A.card := by
    rw [hD, card_sdiff_of_subset hAB, Nat.cast_sub (card_le_card hAB)]
  have hAc' : ((A.card : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hAc.ne'
  have hBc' : ((B.card : ℕ) : ℂ) ≠ 0 := by exact_mod_cast hB0.ne'
  set SA := ∑ t ∈ A, e ((t : ℝ) * x) with hSA
  set SD := ∑ t ∈ D, e ((t : ℝ) * x) with hSD
  have key : mean A x - mean B x
      = SA * (((1 / (A.card : ℝ) - 1 / (B.card : ℝ) : ℝ) : ℂ)) - SD / (B.card : ℂ) := by
    unfold mean
    rw [hsum]
    push_cast
    field_simp
    ring
  have hSA1 : ‖SA‖ ≤ A.card := by
    refine le_trans (norm_sum_le _ _) ?_
    simp [norm_e]
  have hSD1 : ‖SD‖ ≤ D.card := by
    refine le_trans (norm_sum_le _ _) ?_
    simp [norm_e]
  have hdiff : 0 ≤ 1 / (A.card : ℝ) - 1 / (B.card : ℝ) :=
    sub_nonneg.mpr (one_div_le_one_div_of_le hAc hAB')
  rw [key]
  refine le_trans (norm_sub_le _ _) ?_
  have h1 : ‖SA * (((1 / (A.card : ℝ) - 1 / (B.card : ℝ) : ℝ) : ℂ))‖
      ≤ (B.card - A.card : ℝ) / B.card := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hdiff]
    refine le_trans (mul_le_mul_of_nonneg_right hSA1 hdiff) (le_of_eq ?_)
    field_simp
  have h2 : ‖SD / (B.card : ℂ)‖ ≤ (B.card - A.card : ℝ) / B.card := by
    rw [norm_div, Complex.norm_natCast, ← hDc]
    exact div_le_div_of_nonneg_right hSD1 hB0.le
  linarith

lemma J_mono (θ : ℕ → ℝ) (p j : ℕ) {s s' : ℝ} (h : s ≤ s') :
    J θ s p j ⊆ J θ s' p j := by
  intro t ht
  rw [J, Win, mem_filter] at ht ⊢
  exact ⟨ht.1, lt_of_lt_of_le ht.2 h⟩

lemma card_J_bounds (θ : ℕ → ℝ) (p j : ℕ) (hp : 0 < p) {s : ℝ} (hs : s < 1 / 2)
    (h : 1 < s * (T p j : ℝ)) :
    2 * s * (T p j : ℝ) - 1 ≤ ((J θ s p j).card : ℝ) ∧ ((J θ s p j).card : ℝ) ≤ 2 * s * (T p j : ℝ) + 1 :=
  card_Win_bounds (N := T p j) (r := s) (θ := θ j) (s := 0) (T_pos hp) hs h

/-- the factor at a radius within `ε` of `r` -/
lemma factor_near (r ε : ℝ) (p j : ℕ) (hp : 0 < p) (hr0 : 0 < r) (hrε : r + ε < 1 / 2)
    (hε0 : 0 ≤ ε) (hεj : 1 / (T p j : ℝ) ≤ ε) (hbig : 2 ≤ (r - ε) * (T p j : ℝ)) (s : ℝ)
    (hs1 : r - ε ≤ s) (hs2 : s ≤ r + ε) (x : ℝ) :
    ‖mean (J (fun _ => 0) s p j) x‖ ≤ ‖mean (J (fun _ => 0) r p j) x‖ + 8 * ε / r := by
  have hTr : (0 : ℝ) < T p j := by exact_mod_cast T_pos hp
  have hεT : 1 ≤ ε * (T p j : ℝ) := by
    rw [div_le_iff₀ hTr] at hεj
    exact hεj
  have hrT : 2 ≤ r * (T p j : ℝ) := by
    have : 0 ≤ ε * (T p j : ℝ) := by positivity
    nlinarith
  have hsT : 1 < s * (T p j : ℝ) := by
    have h1 : (r - ε) * (T p j : ℝ) ≤ s * (T p j : ℝ) := mul_le_mul_of_nonneg_right hs1 hTr.le
    linarith
  have hs0 : 0 < s := by
    by_contra hc
    push Not at hc
    have : s * (T p j : ℝ) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hTr.le
    linarith
  have hs12 : s < 1 / 2 := by linarith
  have hr12 : r < 1 / 2 := by linarith
  have hr1 : 1 < r * (T p j : ℝ) := by linarith
  have hJs := card_J_bounds (fun _ => 0) p j hp hs12 hsT
  have hJr := card_J_bounds (fun _ => 0) p j hp hr12 hr1
  have hmain : ∀ A B : Finset ℕ, A ⊆ B → A.Nonempty → ((B.card : ℝ) - A.card) ≤ 2 * ε * (T p j : ℝ) + 2
      → (r : ℝ) * (T p j : ℝ) ≤ B.card → ‖mean A x - mean B x‖ ≤ 8 * ε / r := by
    intro A B hAB hA hdiff hB
    have h1 := nested_mean A B hAB hA x
    have hBpos : (0 : ℝ) < B.card := lt_of_lt_of_le (by positivity) hB
    refine le_trans h1 ?_
    have h2 : ((B.card : ℝ) - A.card) / B.card ≤ (2 * ε * (T p j : ℝ) + 2) / (r * (T p j : ℝ)) :=
      div_le_div₀ (by positivity) hdiff (by positivity) hB
    have h3 : (2 * ε * (T p j : ℝ) + 2) / (r * (T p j : ℝ)) ≤ 4 * ε / r := by
      rw [div_le_div_iff₀ (by positivity) hr0]
      have : 2 ≤ 2 * (ε * (T p j : ℝ)) := by linarith
      nlinarith
    have : 2 * (((B.card : ℝ) - A.card) / B.card) ≤ 8 * ε / r := by
      have e : 8 * ε / r = 2 * (4 * ε / r) := by ring
      rw [e]
      linarith
    exact this
  rcases le_total s r with h | h
  · have hsub := J_mono (fun _ => 0) p j h
    have hAn : (J (fun _ => 0) s p j).Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < (J (fun _ => 0) s p j).card := by nlinarith [hJs.1]
      exact_mod_cast this
    have h1 : ((J (fun _ => 0) r p j).card : ℝ) - (J (fun _ => 0) s p j).card
        ≤ 2 * ε * (T p j : ℝ) + 2 := by
      have e : 2 * r * (T p j : ℝ) + 1 - (2 * s * (T p j : ℝ) - 1) = 2 * (r - s) * (T p j : ℝ) + 2 := by
        ring
      have h2 : (r - s) * (T p j : ℝ) ≤ ε * (T p j : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hTr.le
      nlinarith [hJs.1, hJr.2]
    have h2 := hmain _ _ hsub hAn h1 (by linarith [hJr.1])
    linarith [norm_sub_norm_le (mean (J (fun _ => 0) s p j) x) (mean (J (fun _ => 0) r p j) x)]
  · have hsub := J_mono (fun _ => 0) p j h
    have hAn : (J (fun _ => 0) r p j).Nonempty := by
      rw [← card_pos]
      have : (0 : ℝ) < (J (fun _ => 0) r p j).card := by nlinarith [hJr.1]
      exact_mod_cast this
    have h1 : ((J (fun _ => 0) s p j).card : ℝ) - (J (fun _ => 0) r p j).card
        ≤ 2 * ε * (T p j : ℝ) + 2 := by
      have h2 : (s - r) * (T p j : ℝ) ≤ ε * (T p j : ℝ) := mul_le_mul_of_nonneg_right (by linarith) hTr.le
      nlinarith [hJs.2, hJr.1]
    have h2 := hmain _ _ hsub hAn h1 (by nlinarith [hJs.1, hrT, mul_le_mul_of_nonneg_right h hTr.le])
    rw [norm_sub_rev] at h2
    linarith [norm_sub_norm_le (mean (J (fun _ => 0) s p j) x) (mean (J (fun _ => 0) r p j) x)]

/-- **The endpoint for the targets `0` with every constant `a < log (1 / σ(r))`.** -/
theorem endpoint_sigma (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (ρ : ℝ)
    (hρ : sigma r < ρ) (hρ1 : ρ < 1) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) :
    Endpoint r p (log (1 / ρ)) α (fun θ => θ = fun _ => 0) := by
  have hp0 : 0 < p := by omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hσ0 := sigma_pos r hr0 hr
  have hρ0 : 0 < ρ := lt_trans hσ0 hρ
  set ρ2 := (sigma r + ρ) / 2 with hρ2
  have hρ2a : sigma r < ρ2 := by rw [hρ2]; linarith
  have hρ2b : ρ2 < ρ := by rw [hρ2]; linarith
  obtain ⟨j1, hj1⟩ := eventually_atTop.mp (block_sigma r p hp hr0 hr ρ2 hρ2a)
  set δ := min (r / 3) (min ((1 / 2 - r) / 2) ((ρ - ρ2) * r / 8)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith)
    (lt_min (by linarith) (by have := mul_pos (sub_pos.mpr hρ2b) hr0; linarith))
  have hd1 : δ ≤ r / 3 := min_le_left _ _
  have hd2 : δ ≤ (1 / 2 - r) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hd3 : δ ≤ (ρ - ρ2) * r / 8 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hmEv : ∀ᶠ m : ℕ in atTop, 1 / (T p (m + 1) : ℝ) ≤ δ ∧ (∀ j, m < j → 3 ≤ r * (T p j : ℝ))
      ∧ j1 ≤ m + 1 := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt hp1).eventually_ge_atTop (max (1 / δ) (3 / r))
    filter_upwards [h, eventually_ge_atTop j1] with m hm hmj
    have h3 : ∀ j, m < j → (p : ℝ) ^ m ≤ (T p j : ℝ) := by
      intro j hj
      have : p ^ m ≤ T p j := Nat.pow_le_pow_right hp0 (by omega)
      exact_mod_cast this
    refine ⟨?_, fun j hj => ?_, by omega⟩
    · have h5 : 1 / δ ≤ (T p (m + 1) : ℝ) :=
        le_trans (le_trans (le_max_left _ _) hm) (h3 _ (Nat.lt_succ_self m))
      have h6 := one_div_le_one_div_of_le (one_div_pos.mpr hδ0) h5
      rwa [one_div_one_div] at h6
    · have h7 : 3 / r ≤ (T p j : ℝ) := le_trans (le_trans (le_max_right _ _) hm) (h3 j hj)
      rw [div_le_iff₀ hr0] at h7
      linarith
  obtain ⟨m0, hm0⟩ := eventually_atTop.mp hmEv
  refine endpoint_of r ρ (40 / (r ^ 2 * ρ ^ 2)) p hp hr0 hρ0 hρ1
    (div_nonneg (by norm_num) (mul_nonneg (sq_nonneg _) (sq_nonneg _))) α hα0 hα1 _ ?_
  refine ⟨m0, fun θ hθ N m L P q _ hcop hm hL hqL hP _ hroom z => ?_⟩
  subst hθ
  obtain ⟨hε, h3, h5⟩ := hm0 m hm
  set ε : ℝ := 1 / (T p (m + 1) : ℝ) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hεr : 3 * ε ≤ r := by linarith
  have hhalf : r + ε < 1 / 2 := by linarith
  have hfac : ∀ j ∈ Ioc m N, ∀ s : ℝ, r - ε ≤ s → s ≤ r + ε → ∀ x : ℝ,
      1 / (2 * (T p j : ℝ)) ≤ nd x → ‖mean (J (fun _ => 0) s p j) x‖ ≤ ρ := by
    intro j hj s hs1 hs2 x hx
    have hjm := (mem_Ioc.mp hj).1
    have hTr : (0 : ℝ) < T p j := by exact_mod_cast T_pos hp0
    have hεj : 1 / (T p j : ℝ) ≤ ε := by
      have h1 : T p (m + 1) ≤ T p j := Nat.pow_le_pow_right hp0 (by omega)
      exact one_div_le_one_div_of_le (by exact_mod_cast T_pos hp0) (by exact_mod_cast h1)
    have hbig : 2 ≤ (r - ε) * (T p j : ℝ) := by
      have h1 := h3 j hjm
      have h2 : 0 ≤ (r - 3 * ε) * (T p j : ℝ) := mul_nonneg (by linarith) hTr.le
      nlinarith
    refine le_trans (factor_near r ε p j hp0 hr0 hhalf hε0 hεj hbig s hs1 hs2 x) ?_
    have h4 := hj1 j (by omega) x hx
    have h6 : 8 * ε / r ≤ ρ - ρ2 := by
      rw [div_le_iff₀ hr0]
      have : ε ≤ δ := hε
      have h7 : (ρ - ρ2) * r / 8 * 8 = (ρ - ρ2) * r := by ring
      nlinarith
    linarith
  have h := pointwise_count (fun _ => 0) r ρ p q m N L P hp hr0 hρ0.le hcop hL hqL hP hroom
    ⟨0, zero_mem_ball r p hp0 hr0 m⟩ (by linarith) hhalf
    (fun j hj => h3 j (mem_Ioc.mp hj).1) hfac z
  refine le_trans h (le_of_eq ?_)
  have e1 : 40 * ρ ^ (2 * P - 2) / r ^ 2 = 40 / (r ^ 2 * ρ ^ 2) * ρ ^ (2 * P) := by
    have e2 : 2 * P = (2 * P - 2) + 2 := by omega
    have a1 : r ≠ 0 := hr0.ne'
    have a2 : ρ ≠ 0 := hρ0.ne'
    conv_rhs => rw [e2, pow_add]
    field_simp
  rw [e1]

/-- **Short sets, targets `0`, every constant `a < log (1 / σ(r))`.** -/
theorem short_sigma (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) (ρ : ℝ)
    (hρ : sigma r < ρ) (hρ1 : ρ < 1) (α : ℝ) (hα0 : 0 ≤ α) (hα1 : α < 1) (κ : ℝ)
    (hκ0 : 0 < κ) (hκ1 : κ < 1) :
    ∃ C1 : ℝ, 0 < C1 ∧ ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ log (1 / ρ) * κ * (N : ℝ) ^ 2 / Dn α N → ∀ C : Set ℕ, C.OrdConnected →
        (p : ℝ) ^ (κ * (N : ℝ) ^ 2) ≤ (sec (fun _ => 0) r p N C).card → ∀ z : ZMod q,
          |(q : ℝ) * cls (sec (fun _ => 0) r p N C) q z / (sec (fun _ => 0) r p N C).card - 1|
            ≤ C1 * log N ^ (α - 1) := by
  have hp0 : 0 < p := by omega
  have hp1 : (1 : ℝ) < p := by exact_mod_cast (show 1 < p by omega)
  have hσ0 := sigma_pos r hr0 hr
  have hρ0 : 0 < ρ := lt_trans hσ0 hρ
  have ha : 0 < log (1 / ρ) := log_pos (by rw [lt_div_iff₀ hρ0]; linarith)
  have hhalf : ∀ᶠ m : ℕ in atTop, r + 1 / (T p (m + 1) : ℝ) < 1 / 2 := by
    have h := (tendsto_pow_atTop_atTop_of_one_lt hp1).eventually_ge_atTop (2 / (1 / 2 - r))
    filter_upwards [h] with m hm
    have h1 : (p : ℝ) ^ m ≤ (T p (m + 1) : ℝ) := by
      have : p ^ m ≤ T p (m + 1) := Nat.pow_le_pow_right hp0 (by omega)
      exact_mod_cast this
    have h2 : 2 / (1 / 2 - r) ≤ (T p (m + 1) : ℝ) := le_trans hm h1
    have h3 : 0 < 1 / 2 - r := by linarith
    have h4 := one_div_le_one_div_of_le (div_pos two_pos h3) h2
    have e : 1 / (2 / (1 / 2 - r)) = (1 / 2 - r) / 2 := by
      field_simp
    rw [e] at h4
    linarith
  obtain ⟨C1, hC1, h⟩ := short_of_endpoint r (log (1 / ρ)) p hp ha α hα0 hα1
    (fun θ => θ = fun _ => 0)
    (fun θ hθ n => by
      subst hθ
      exact ⟨0, zero_mem_ball r p hp0 hr0 n⟩)
    hhalf (endpoint_sigma r p hp hr0 hr ρ hρ hρ1 α hα0 hα1) κ hκ0 hκ1
  refine ⟨C1, hC1, ?_⟩
  filter_upwards [h] with N hN q _ hcop hq C hC hS z
  exact hN _ rfl q hcop hq C hC hS z

end ThreePrimesSigmaClassesM70
