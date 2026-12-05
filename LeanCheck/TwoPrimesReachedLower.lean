import LeanCheck.TwoPrimesReachedEngine

/-!
# TwoPrimes: solutions for arbitrary targets, from below

If for arbitrarily large heights some number solves the inequalities with half of the constant,
then the numbers which solve them with the constant itself for arbitrarily large heights form a
residual set of Hausdorff dimension at least `E / R`, where `E` is the largest of the numbers
`∑ λ(blocks) - (number of blocks - 1) R`.

* `cover_data` — when a value above `λ` of all the bases exists (it uses the **hypothesis**
  `SubspaceThm`);
* `grid_data` — from the common grid, when `λ` of all the bases is positive (no hypothesis).

Both give the balls which `engine_dim` and `engine_residual` need.
-/

namespace TwoPrimesFlag

open Finset Real Filter MeasureTheory TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio
open scoped ENNReal NNReal Topology

variable {s : ℕ}

lemma expAt_pow_le {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) {Y : ℝ} (hY : 0 ≤ Y) (i : Fin s) :
    (l i : ℝ) ^ expAt l Y i ≤ exp Y := by
  have hli : (0 : ℝ) < l i := by
    exact_mod_cast (show 0 < l i by have := hl i; omega)
  have hlog : 0 < log (l i) := log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have h1 : (expAt l Y i : ℝ) ≤ Y / log (l i) := Nat.floor_le (div_nonneg hY hlog.le)
  rw [le_div_iff₀ hlog] at h1
  calc (l i : ℝ) ^ expAt l Y i = exp ((expAt l Y i : ℝ) * log (l i)) := by
        rw [exp_nat_mul, exp_log hli]
    _ ≤ exp Y := exp_le_exp.2 h1

/-- Half of the constant for the solution, a quarter for a near zero, a quarter for the radius. -/
lemma sol_add {l : Fin s → ℕ} {θ : Fin s → ℕ → ℝ} {C R Y x d t : ℝ}
    (hx : Sol l θ (C / 2) R Y x)
    (hd : ∀ i, ∃ z : ℤ, |(l i : ℝ) ^ expAt l Y i * d - z| ≤ C / 4 * exp (-((R - 1) * Y)))
    (ht : ∀ i, |(l i : ℝ) ^ expAt l Y i * t| ≤ C / 4 * exp (-((R - 1) * Y))) :
    Sol l θ C R Y (x + d + t) := by
  intro i
  obtain ⟨z1, h1⟩ := hx i
  obtain ⟨z2, h2⟩ := hd i
  have h3 := ht i
  refine ⟨z1 + z2, ?_⟩
  set a := (l i : ℝ) ^ expAt l Y i with ha
  have e : a * (x + d + t) - θ i (expAt l Y i) - ((z1 + z2 : ℤ) : ℝ)
      = (a * x - θ i (expAt l Y i) - z1) + (a * d - z2) + a * t := by
    push_cast; ring
  rw [e]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) le_rfl).trans ?_)
  have e2 : C * exp (-((R - 1) * Y)) = C / 2 * exp (-((R - 1) * Y))
      + C / 4 * exp (-((R - 1) * Y)) + C / 4 * exp (-((R - 1) * Y)) := by ring
  rw [e2]
  exact add_le_add (add_le_add h1 h2) h3

/-- The radius used around the centres. -/
lemma radius_small {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) {C R Y P t : ℝ} (hC : 0 < C) (hY : 0 ≤ Y)
    (hP : 1 ≤ P) (ht : |t| < C * exp (-(R * Y)) / (4 * P)) (i : Fin s) :
    |(l i : ℝ) ^ expAt l Y i * t| ≤ C / 4 * exp (-((R - 1) * Y)) := by
  have h1 := expAt_pow_le hl hY i
  have h0 : (0 : ℝ) ≤ (l i : ℝ) ^ expAt l Y i := by positivity
  rw [abs_mul, abs_of_nonneg h0]
  have h2 : |t| ≤ C * exp (-(R * Y)) / 4 := by
    refine ht.le.trans (div_le_div_of_nonneg_left (by positivity) four_pos (by linarith))
  refine (mul_le_mul h1 h2 (abs_nonneg _) (exp_pos _).le).trans (le_of_eq ?_)
  have e : exp (-((R - 1) * Y)) = exp Y * exp (-(R * Y)) := by
    rw [← exp_add]; congr 1; ring
  rw [e]; ring

lemma tendsto_exp_heights {Y : ℕ → ℝ} (hY : ∀ k : ℕ, (k : ℝ) ≤ Y k) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun k => exp (-(a * Y k))) atTop (𝓝 0) := by
  have hYt : Tendsto Y atTop atTop :=
    tendsto_atTop_mono hY tendsto_natCast_atTop_atTop
  exact tendsto_exp_neg_atTop_nhds_zero.comp (hYt.const_mul_atTop ha)

/-- The balls of solutions given by the covering. -/
theorem cover_data (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (θ : Fin s → ℕ → ℝ) (C : ℝ) (hC : 0 < C) (R : ℝ) (hR : 1 < R)
    (hsolv : ∀ Y0 : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧ ∃ x, Sol l θ (C / 2) R Y x)
    (E0 : ℝ) (hE0 : E0 ∈ valuesE l R) (hgt : lamAll l < E0) (d : ℝ) (hd0 : 0 < d)
    (hd : d < E0 / R) :
    ∃ (Y : ℕ → ℝ) (c : ℕ → ℝ → ℝ) (w ρ : ℕ → ℝ), (∀ k : ℕ, (k : ℝ) ≤ Y k) ∧ (∀ k, 0 < w k) ∧
      Tendsto w atTop (𝓝 0) ∧ (∀ k, 0 < ρ k) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, ∀ z : ℝ, |z - c k z| ≤ w k) ∧
      (∀ᶠ k in atTop, ∀ z t : ℝ, |t - c k z| < ρ k → Sol l θ C R (Y k) t) ∧
      (∀ᶠ k in atTop, 2 * w k < ρ k ^ d) := by
  classical
  have hs0 : 0 < s := by omega
  have hR0 : 0 < R := by linarith
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  have hlc0 : 0 ≤ lamAll l := by
    rw [lamAll, dif_pos hne]; exact lam_nonneg l univ hne
  have hRd : R * d < E0 := by
    rw [lt_div_iff₀ hR0, mul_comm] at hd; exact hd
  obtain ⟨k0, hk0, f, hf, hfE⟩ := hE0
  have hk0R : (0 : ℝ) < k0 := by exact_mod_cast hk0
  set M := max (lamAll l) (R * d) with hM
  have hME : M < E0 := max_lt hgt hRd
  set δ := (E0 - M) / (2 * k0) with hδ
  have hδ0 : 0 < δ := div_pos (by linarith) (by positivity)
  set R' := R + δ with hR'
  have hR'1 : 1 < R' := by rw [hR']; linarith
  set E0' := E0 - ((k0 : ℝ) - 1) * δ with hE0'
  have hE0'mem : E0' ∈ valuesE l R' := by
    refine ⟨k0, hk0, f, hf, ?_⟩
    rw [hE0', hfE, hR']; ring
  have hE0'M : M < E0' := by
    have h1 : (k0 : ℝ) * δ = (E0 - M) / 2 := by
      rw [hδ]; field_simp
    have h2 : ((k0 : ℝ) - 1) * δ ≤ k0 * δ := mul_le_mul_of_nonneg_right (by linarith) hδ0.le
    rw [hE0']; linarith
  have hgt' : lamAll l < E0' := lt_of_le_of_lt (le_max_left _ _) hE0'M
  obtain ⟨m, hm, a, ha, E, μ, hEdef, hE0E, hE1, hμ, hmax, hless⟩ :=
    optimal l hl hs0 R' hR'1 E0' hE0'mem hgt'
  have hME' : M < E := lt_of_lt_of_le hE0'M hE0E
  have hlcE : lamAll l < E := lt_of_le_of_lt (le_max_left _ _) hME'
  have hRdE : R * d < E := lt_of_le_of_lt (le_max_right _ _) hME'
  set η : ℝ := min (min μ (E - lamAll l)) (E - R * d) / 2 with hη
  have hη0 : 0 < η := half_pos (lt_min (lt_min hμ (by linarith)) (by linarith))
  have hmin1 : min (min μ (E - lamAll l)) (E - R * d) ≤ μ :=
    le_trans (min_le_left _ _) (min_le_left _ _)
  have hmin2 : min (min μ (E - lamAll l)) (E - R * d) ≤ E - lamAll l :=
    le_trans (min_le_left _ _) (min_le_right _ _)
  have hmin3 : min (min μ (E - lamAll l)) (E - R * d) ≤ E - R * d := min_le_right _ _
  have hημ : η < μ := by rw [hη]; linarith
  have hEη : lamAll l < E - η := by rw [hη]; linarith
  have hdE : R * d < E - η := by rw [hη]; linarith
  have hEη0 : 0 < E - η := lt_of_le_of_lt hlc0 hEη
  set u0 : Fin m := ⟨0, by omega⟩ with hu0
  obtain ⟨Y1, hcover⟩ := block_cover l hl hs hST R' hR'1 hm a ha E μ η hEdef
    (fun k hk g hg => hmax k (by omega) g hg) (fun k hk hkm g hg => hless k (by omega) hkm g hg)
    hη0 hημ hEη hE1 u0
  set P : ℝ := ∑ i, (l i : ℝ) with hP
  have hP2 : 2 ≤ P := by
    have h1 : (l ⟨0, hs0⟩ : ℝ) ≤ P :=
      single_le_sum (f := fun i => (l i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ _)
    have h2 : (2 : ℝ) ≤ l ⟨0, hs0⟩ := by exact_mod_cast hl _
    linarith
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  obtain ⟨Y2, hY2⟩ : ∃ Y2 : ℝ, ∀ Y, Y2 ≤ Y → exp (-(δ * Y)) < C / 4 := by
    have h1 : Tendsto (fun Y : ℝ => exp (-(δ * Y))) atTop (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ0)
    exact eventually_atTop.1 (h1.eventually_lt_const (by positivity))
  have hchoose : ∀ k : ℕ, ∃ Y : ℝ, max (k : ℝ) (max Y1 (max Y2 0)) ≤ Y ∧
      ∃ x, Sol l θ (C / 2) R Y x := fun k => hsolv _
  choose Y hY x hx using hchoose
  have hYk : ∀ k : ℕ, (k : ℝ) ≤ Y k := fun k => le_trans (le_max_left _ _) (hY k)
  have hY1 : ∀ k, Y1 ≤ Y k := fun k =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hY k)
  have hY2' : ∀ k, Y2 ≤ Y k := fun k => le_trans
    (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)) (hY k)
  have hY0 : ∀ k, 0 ≤ Y k := fun k => le_trans (Nat.cast_nonneg k) (hYk k)
  choose γ hlat hnear hsp using fun (k : ℕ) (z : ℝ) => hcover (Y k) (hY1 k) (z - x k)
  set c : ℕ → ℝ → ℝ := fun k z => x k + (γ k z u0 : ℝ) with hc
  set w : ℕ → ℝ := fun k => exp (-((E - η) * Y k)) with hw
  set ρ : ℕ → ℝ := fun k => C * exp (-(R * Y k)) / (4 * P) with hρ
  refine ⟨Y, c, w, ρ, hYk, fun k => exp_pos _, tendsto_exp_heights hYk hEη0,
    fun k => by simp only [hρ]; positivity, ?_, ?_, ?_, ?_⟩
  · have h1 := ((tendsto_exp_heights hYk hR0).const_mul C).div_const (4 * P)
    simpa only [mul_zero, zero_div] using h1
  · refine Eventually.of_forall fun k z => ?_
    have h1 := hnear k z
    have e : z - c k z = (z - x k) - (γ k z u0 : ℝ) := by simp only [hc]; ring
    rw [e]
    refine h1.trans ?_
    simp only [hw]
    have := exp_pos (-((E - η) * Y k))
    linarith
  · refine Eventually.of_forall fun k z t ht => ?_
    have e : t = x k + (γ k z u0 : ℝ) + (t - c k z) := by simp only [hc]; ring
    rw [e]
    refine sol_add (hx k) (fun i => ?_) (radius_small hl hC (hY0 k) hP1 ht)
    obtain ⟨n, hn⟩ := hlat k z i
    have hnR : (γ k z (a i) : ℝ) * (l i : ℝ) ^ expAt l (Y k) i = (n : ℝ) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) hn
      simpa [expAt] using this
    refine ⟨n, ?_⟩
    have h2 := hsp k z (a i)
    have h3 := expAt_pow_le hl (hY0 k) i
    have h0 : (0 : ℝ) ≤ (l i : ℝ) ^ expAt l (Y k) i := by positivity
    have e2 : (l i : ℝ) ^ expAt l (Y k) i * (γ k z u0 : ℝ) - n
        = (l i : ℝ) ^ expAt l (Y k) i * ((γ k z u0 : ℝ) - γ k z (a i)) := by
      rw [← hnR]; ring
    rw [e2, abs_of_nonneg (mul_nonneg h0 h2.1)]
    have h4 : (γ k z u0 : ℝ) - γ k z (a i) ≤ exp (-(R' * Y k)) := by
      refine h2.2.trans (div_le_self (exp_pos _).le ?_)
      linarith
    refine (mul_le_mul h3 h4 h2.1 (exp_pos _).le).trans ?_
    have e3 : exp (Y k) * exp (-(R' * Y k))
        = exp (-(δ * Y k)) * exp (-((R - 1) * Y k)) := by
      rw [← exp_add, ← exp_add]; congr 1; rw [hR']; ring
    rw [e3]
    exact mul_le_mul_of_nonneg_right (hY2 _ (hY2' k)).le (exp_pos _).le
  · have h1 := tendsto_exp_heights hYk (show 0 < E - η - R * d by linarith)
    have hK : 0 < (C / (4 * P)) ^ d := rpow_pos_of_pos (by positivity) _
    filter_upwards [h1.eventually_lt_const (show (0 : ℝ) < (C / (4 * P)) ^ d / 2 by positivity)]
      with k hk
    have e1 : ρ k ^ d = (C / (4 * P)) ^ d * exp (-(R * d * Y k)) := by
      have e0 : ρ k = C / (4 * P) * exp (-(R * Y k)) := by simp only [hρ]; ring
      rw [e0, mul_rpow (by positivity) (exp_pos _).le, ← exp_mul]
      congr 2; ring
    have e2 : w k = exp (-((E - η - R * d) * Y k)) * exp (-(R * d * Y k)) := by
      simp only [hw]; rw [← exp_add]; congr 1; ring
    rw [e1, e2]
    have h2 := mul_lt_mul_of_pos_right hk (exp_pos (-(R * d * Y k)))
    linarith

/-- The balls of solutions given by the common grid. -/
theorem grid_data (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 0 < s)
    (θ : Fin s → ℕ → ℝ) (C : ℝ) (hC : 0 < C) (R : ℝ) (hR : 1 < R)
    (hsolv : ∀ Y0 : ℝ, ∃ Y : ℝ, Y0 ≤ Y ∧ ∃ x, Sol l θ (C / 2) R Y x)
    (hlc : 0 < lamAll l) (d : ℝ) (hd0 : 0 < d) (hd : d < lamAll l / R) :
    ∃ (Y : ℕ → ℝ) (c : ℕ → ℝ → ℝ) (w ρ : ℕ → ℝ), (∀ k : ℕ, (k : ℝ) ≤ Y k) ∧ (∀ k, 0 < w k) ∧
      Tendsto w atTop (𝓝 0) ∧ (∀ k, 0 < ρ k) ∧ Tendsto ρ atTop (𝓝 0) ∧
      (∀ᶠ k in atTop, ∀ z : ℝ, |z - c k z| ≤ w k) ∧
      (∀ᶠ k in atTop, ∀ z t : ℝ, |t - c k z| < ρ k → Sol l θ C R (Y k) t) ∧
      (∀ᶠ k in atTop, 2 * w k < ρ k ^ d) := by
  classical
  have hR0 : 0 < R := by linarith
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs⟩, mem_univ _⟩
  have hRd : R * d < lamAll l := by
    rw [lt_div_iff₀ hR0, mul_comm] at hd; exact hd
  set P : ℝ := ∑ i, (l i : ℝ) with hP
  have hP2 : 2 ≤ P := by
    have h1 : (l ⟨0, hs⟩ : ℝ) ≤ P :=
      single_le_sum (f := fun i => (l i : ℝ)) (fun _ _ => Nat.cast_nonneg _) (mem_univ _)
    have h2 : (2 : ℝ) ≤ l ⟨0, hs⟩ := by exact_mod_cast hl _
    linarith
  have hP0 : 0 < P := by linarith
  have hP1 : 1 ≤ P := by linarith
  obtain ⟨C0, hC0⟩ := log_gcdA hl (univ : Finset (Fin s)) hne
  have hlam : lamAll l = lam l univ hne := by rw [lamAll, dif_pos hne]
  have hchoose : ∀ k : ℕ, ∃ Y : ℝ, (k : ℝ) ≤ Y ∧ ∃ x, Sol l θ (C / 2) R Y x := fun k => hsolv _
  choose Y hYk x hx using hchoose
  have hY0 : ∀ k, 0 ≤ Y k := fun k => le_trans (Nat.cast_nonneg k) (hYk k)
  set g : ℕ → ℕ := fun k => gcdA l univ (Y k) with hg
  have hg0 : ∀ k, 0 < g k := fun k => gcdA_pos hl univ hne _
  have hgR : ∀ k, (0 : ℝ) < g k := fun k => by exact_mod_cast hg0 k
  set c : ℕ → ℝ → ℝ := fun k z => x k + (round ((z - x k) * g k) : ℝ) / g k with hc
  set w : ℕ → ℝ := fun k => exp C0 * exp (-(lamAll l * Y k)) with hw
  set ρ : ℕ → ℝ := fun k => C * exp (-(R * Y k)) / (4 * P) with hρ
  refine ⟨Y, c, w, ρ, hYk, fun k => mul_pos (exp_pos _) (exp_pos _), ?_,
    fun k => by simp only [hρ]; positivity, ?_, ?_, ?_, ?_⟩
  · have h1 := (tendsto_exp_heights hYk hlc).const_mul (exp C0)
    simpa only [mul_zero] using h1
  · have h1 := ((tendsto_exp_heights hYk hR0).const_mul C).div_const (4 * P)
    simpa only [mul_zero, zero_div] using h1
  · refine Eventually.of_forall fun k z => ?_
    have h1 : |(z - x k) * g k - (round ((z - x k) * g k) : ℝ)| ≤ 1 / 2 := abs_sub_round _
    have hgk := hgR k
    have e : z - c k z = ((z - x k) * g k - (round ((z - x k) * g k) : ℝ)) / g k := by
      simp only [hc]; field_simp; ring
    rw [e, abs_div, abs_of_pos hgk]
    have h2 := (hC0 (Y k) (hY0 k)).1
    rw [← hlam] at h2
    have h3 : exp (lamAll l * Y k - C0) ≤ g k := by
      have := exp_le_exp.2 h2
      rwa [exp_log (hgR k)] at this
    have h4 : (g k : ℝ)⁻¹ ≤ w k := by
      have h5 := inv_anti₀ (exp_pos _) h3
      refine h5.trans (le_of_eq ?_)
      simp only [hw]
      rw [← exp_neg, ← exp_add]; congr 1; ring
    refine le_trans ?_ h4
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (h1.trans (by norm_num)) hgk.le
  · refine Eventually.of_forall fun k z t ht => ?_
    have e : t = x k + (round ((z - x k) * g k) : ℝ) / g k + (t - c k z) := by
      simp only [hc]; ring
    rw [e]
    refine sol_add (hx k) (fun i => ?_) (radius_small hl hC (hY0 k) hP1 ht)
    have hdvd : g k ∣ l i ^ expAt l (Y k) i := gcdA_dvd l univ (Y k) (mem_univ i)
    obtain ⟨q, hq⟩ := hdvd
    have hqR : (l i : ℝ) ^ expAt l (Y k) i = (g k : ℝ) * q := by exact_mod_cast hq
    refine ⟨(q : ℤ) * round ((z - x k) * g k), ?_⟩
    have hgk := (hgR k).ne'
    have e2 : (l i : ℝ) ^ expAt l (Y k) i * ((round ((z - x k) * g k) : ℝ) / g k)
        - (((q : ℤ) * round ((z - x k) * g k) : ℤ) : ℝ) = 0 := by
      rw [hqR]; push_cast; field_simp; ring
    rw [e2, abs_zero]
    positivity
  · have h1 := tendsto_exp_heights hYk (show 0 < lamAll l - R * d by linarith)
    have hK : 0 < (C / (4 * P)) ^ d := rpow_pos_of_pos (by positivity) _
    filter_upwards [h1.eventually_lt_const (show (0 : ℝ) < (C / (4 * P)) ^ d / (2 * exp C0) by
      positivity)] with k hk
    have e1 : ρ k ^ d = (C / (4 * P)) ^ d * exp (-(R * d * Y k)) := by
      have e0 : ρ k = C / (4 * P) * exp (-(R * Y k)) := by simp only [hρ]; ring
      rw [e0, mul_rpow (by positivity) (exp_pos _).le, ← exp_mul]
      congr 2; ring
    have e2 : w k = exp C0 * exp (-((lamAll l - R * d) * Y k)) * exp (-(R * d * Y k)) := by
      have e3 : exp (-((lamAll l - R * d) * Y k)) * exp (-(R * d * Y k))
          = exp (-(lamAll l * Y k)) := by
        rw [← exp_add]; congr 1; ring
      simp only [hw]
      rw [mul_assoc, e3]
    rw [e1, e2]
    have h2 := mul_lt_mul_of_pos_right hk (exp_pos (-(R * d * Y k)))
    have h3 : (C / (4 * P)) ^ d / (2 * exp C0) * exp (-(R * d * Y k)) * (2 * exp C0)
        = (C / (4 * P)) ^ d * exp (-(R * d * Y k)) := by
      field_simp
    have h4 := mul_lt_mul_of_pos_right h2 (show 0 < 2 * exp C0 by positivity)
    rw [h3] at h4
    linarith

end TwoPrimesFlag
