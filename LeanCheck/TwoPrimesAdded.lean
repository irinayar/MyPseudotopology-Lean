import Mathlib
import LeanCheck.TwoPrimesAdaptive
import LeanCheck.TwoPrimesFormula
import LeanCheck.TwoPrimesBox
import LeanCheck.TwoPrimesShortBasis
import LeanCheck.TwoPrimesClaims

/-!
# Results added to the second article: a decaying density, short bases, the band, the kernel

* `witness_of_decaying_density`: a density which decays slowly with the height gives witnesses.
* `sampling`: a sampled large-sieve inequality for a probability on integers near zero.
* `band`, `band_weighted`, `band_conductor`: the band of high conductors.
* `resonance`, `kappaD_ge_resonant`: the frequencies carried over by the inverse of `g`
  (the statements with explicit constants; the asymptotic statements are not formalized).
* `claimA_of_short_bases`: the range claim from short bases.
* `dual_gap_of_short`: short matrices force a dual gap (the converse is not formalized).
* `modulus_le_prod_columns`: the determinant bound for short matrices.
* `top_bound`, `E_antitone`, `kappaTop_le`, `kappaTop_le_kappa`, `kappaD_mixture`:
  the kernel inside the certificate.
-/

namespace TwoPrimesAdded

open Finset Real TwoPrimesEffective TwoPrimesWindows TwoPrimesAdaptive TwoPrimesFormula

/-! ## A density which decays with the height -/

theorem witness_of_decaying_density {p q D : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (hpq : Nat.Coprime p q) (hD : 1 ≤ D) {c x0 s : ℝ}
    (hcp : sqrt (log p) ≤ c) (hcq : sqrt (log q) ≤ c) (hx : 50 * c ≤ x0)
    (hDp : log (2 * D) ^ 2 ≤ 4 * log p * x0 ^ 2) (hDq : log (2 * D) ^ 2 ≤ 4 * log q * x0 ^ 2)
    (t : ℤ) (ht : |(t : ℝ)| ≤ exp (2 * x0 ^ 2) / 32)
    (dens : ∀ ε : ℝ, 0 < ε → ∀ X0 : ℕ, ∃ X : ℕ, X0 ≤ X ∧ ∃ K : ℝ, 1 ≤ K ∧
      K ≤ ε * (log X) ^ ((12 * (D : ℝ) ^ 2 * log 2)⁻¹) ∧
      ∃ V : Finset ℤ, ∃ a b : ℤ → ℤ, (X : ℝ) ≤ K * V.card ∧ (∀ v ∈ V, v = a v - b v) ∧
        (∀ v ∈ V, |a v| ≤ (X : ℤ)) ∧ (∀ v ∈ V, |b v| ≤ (X : ℤ)) ∧
        (∀ v ∈ V, Small p s (a v)) ∧ (∀ v ∈ V, Small q s (b v))) :
    ∃ k : ℤ, Small p (4 * (s + 1 / D)) k ∧ Small q (4 * (s + 1 / D)) (k - t) := by
  have hDr : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog2 : (0 : ℝ) < log 2 := log_pos one_lt_two
  set e0 : ℝ := 12 * (D : ℝ) ^ 2 * log 2 with he0
  have he0pos : 0 < e0 := by rw [he0]; positivity
  have hc0 : 0 ≤ c := le_trans (sqrt_nonneg _) hcp
  have hx0 : 0 ≤ x0 := le_trans (by positivity) hx
  set CC : ℝ := x0 + 4 * c / (sqrt 2 - 1) with hCC
  set W : ℝ := 4 * (17 : ℝ) ^ e0 * (CC ^ 2 + 1) with hW
  have h17 : (0 : ℝ) < (17 : ℝ) ^ e0 := rpow_pos_of_pos (by norm_num) _
  have hWpos : 0 < W := by rw [hW]; positivity
  set ε : ℝ := (W⁻¹) ^ (e0⁻¹) with hε
  have hεpos : 0 < ε := rpow_pos_of_pos (inv_pos.2 hWpos) _
  obtain ⟨X, hX0, K, hK1, hKle, V, a, b, hV, hdiff, haX, hbX, ha, hb⟩ := dens ε hεpos 4096
  have hX4096 : (4096 : ℝ) ≤ X := by exact_mod_cast hX0
  have hXpos : (0 : ℝ) < X := by linarith
  have hlogX : 0 ≤ log X := log_nonneg (by linarith)
  have hK0 : 0 < K := by linarith
  -- the power of `K`
  have hKpow : K ^ e0 ≤ W⁻¹ * log X := by
    have h1 : K ^ e0 ≤ (ε * (log X) ^ (e0⁻¹)) ^ e0 :=
      rpow_le_rpow hK0.le hKle he0pos.le
    rw [mul_rpow hεpos.le (rpow_nonneg hlogX _), hε,
      rpow_inv_rpow (inv_nonneg.2 hWpos.le) he0pos.ne', rpow_inv_rpow hlogX he0pos.ne'] at h1
    exact h1
  set B : ℕ := ⌊12 * (D : ℝ) ^ 2 * log (17 * K)⌋₊ with hB
  have h17K : (0 : ℝ) < 17 * K := by positivity
  have hlog17 : 0 ≤ log (17 * K) := log_nonneg (by nlinarith)
  have h2B : (2 : ℝ) ^ B ≤ (17 * K) ^ e0 := by
    have h1 : (B : ℝ) ≤ 12 * (D : ℝ) ^ 2 * log (17 * K) :=
      Nat.floor_le (by positivity)
    rw [← rpow_natCast, rpow_def_of_pos (by norm_num : (0 : ℝ) < 2), rpow_def_of_pos h17K,
      exp_le_exp, he0]
    calc log 2 * (B : ℝ) ≤ log 2 * (12 * (D : ℝ) ^ 2 * log (17 * K)) :=
          mul_le_mul_of_nonneg_left h1 hlog2.le
      _ = _ := by ring
  have hxs : xs c x0 (B + 1) ^ 2 ≤ log X / 2 := by
    have h1 := xs_sq_le hc0 hx0 (B + 1)
    rw [← hCC] at h1
    have h2 : (2 : ℝ) ^ (B + 1) ≤ 2 * ((17 : ℝ) ^ e0 * (W⁻¹ * log X)) := by
      rw [pow_succ, mul_comm]
      refine mul_le_mul_of_nonneg_left (h2B.trans ?_) (by norm_num)
      rw [mul_rpow (by norm_num) hK0.le]
      exact mul_le_mul_of_nonneg_left hKpow h17.le
    have h3 : 2 * ((17 : ℝ) ^ e0 * (W⁻¹ * log X)) * CC ^ 2
        = log X / 2 * (CC ^ 2 / (CC ^ 2 + 1)) := by
      have hne : CC ^ 2 + 1 ≠ 0 := by positivity
      rw [hW]
      field_simp
      ring
    have h4 : CC ^ 2 / (CC ^ 2 + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; linarith
    calc xs c x0 (B + 1) ^ 2 ≤ 2 ^ (B + 1) * CC ^ 2 := h1
      _ ≤ 2 * ((17 : ℝ) ^ e0 * (W⁻¹ * log X)) * CC ^ 2 :=
          mul_le_mul_of_nonneg_right h2 (sq_nonneg _)
      _ = log X / 2 * (CC ^ 2 / (CC ^ 2 + 1)) := h3
      _ ≤ log X / 2 * 1 := mul_le_mul_of_nonneg_left h4 (by linarith)
      _ = log X / 2 := mul_one _
  have h64 : 64 * exp (xs c x0 (B + 1) ^ 2) ≤ X := by
    have h1 : exp (log X / 2) = sqrt X := by
      rw [sqrt_eq_rpow, rpow_def_of_pos hXpos]
      congr 1
      ring
    have h2 : (64 : ℝ) ≤ sqrt X := by
      rw [le_sqrt (by norm_num) hXpos.le]
      norm_num
      linarith
    calc 64 * exp (xs c x0 (B + 1) ^ 2) ≤ 64 * exp (log X / 2) := by
          exact mul_le_mul_of_nonneg_left (exp_le_exp.2 hxs) (by norm_num)
      _ = 64 * sqrt X := by rw [h1]
      _ ≤ sqrt X * sqrt X := mul_le_mul_of_nonneg_right h2 (sqrt_nonneg _)
      _ = X := mul_self_sqrt hXpos.le
  have h100 : 100 ≤ X := le_trans (by norm_num) hX0
  obtain ⟨k, _, hk1, hk2⟩ := witness_of_density_adaptive hp hq hpq hD hK1 hcp hcq hx hDp hDq hB
    h64 h100 V hV a b hdiff haX hbX ha hb t ht
  exact ⟨k, hk1, hk2⟩

/-! ## The sampled inequality -/

/-- The transform of a weight on a finite set of integers. -/
noncomputable def phi (I : Finset ℤ) (m : ℤ → ℝ) (θ : ℝ) : ℂ := ∑ y ∈ I, (m y : ℂ) * TwoPrimesFormula.e (θ * y)

lemma normSq_sum_e (I : Finset ℤ) (a θ : ℤ → ℝ) :
    Complex.normSq (∑ y ∈ I, (a y : ℂ) * TwoPrimesFormula.e (θ y))
      = ∑ y ∈ I, ∑ y' ∈ I, a y * a y' * Real.cos (2 * π * (θ y - θ y')) := by
  have hre : (∑ y ∈ I, (a y : ℂ) * TwoPrimesFormula.e (θ y)).re = ∑ y ∈ I, a y * Real.cos (2 * π * θ y) := by
    rw [Complex.re_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [Complex.re_ofReal_mul, TwoPrimesFormula.e_re]
  have him : (∑ y ∈ I, (a y : ℂ) * TwoPrimesFormula.e (θ y)).im = ∑ y ∈ I, a y * Real.sin (2 * π * θ y) := by
    rw [Complex.im_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [Complex.im_ofReal_mul]
    congr 1
    unfold TwoPrimesFormula.e
    exact Complex.exp_ofReal_mul_I_im _
  rw [Complex.normSq_apply, hre, him, sum_mul_sum, sum_mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun y _ => ?_
  rw [← sum_add_distrib]
  refine sum_congr rfl fun y' _ => ?_
  rw [mul_sub, Real.cos_sub]
  ring

/-- Parseval modulo `g` for real coefficients. -/
lemma parseval (I : Finset ℤ) (a : ℤ → ℝ) (g : ℕ) (hg : 0 < g) :
    ∑ k ∈ range g, Complex.normSq (∑ y ∈ I, (a y : ℂ) * TwoPrimesFormula.e ((k : ℝ) * y / g))
      = (g : ℝ) * ∑ y ∈ I, ∑ y' ∈ I, a y * a y' * (if (g : ℤ) ∣ y - y' then 1 else 0) := by
  simp_rw [normSq_sum_e I a]
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [sum_comm, mul_sum]
  refine sum_congr rfl fun y' _ => ?_
  have h : ∀ k : ℕ, 2 * π * ((k : ℝ) * y / g - (k : ℝ) * y' / g)
      = 2 * π * ((k : ℝ) * ((y - y' : ℤ) : ℝ) / g) := by
    intro k; push_cast; ring
  simp_rw [h]
  rw [← mul_sum, sum_cos_mod g hg]
  split <;> ring

lemma ee_int (n : ℤ) : TwoPrimesFormula.e (n : ℝ) = 1 := by
  unfold TwoPrimesFormula.e
  rw [show (((2 * π * (n : ℝ) : ℝ)) : ℂ) * Complex.I = (n : ℂ) * (2 * (π : ℂ) * Complex.I) by
    push_cast; ring]
  exact Complex.exp_int_mul_two_pi_mul_I n

/-- The sampled inequality: `ι` indexes distinct non-zero classes `κ i` modulo `g`. -/
theorem sampling (I : Finset ℤ) (m : ℤ → ℝ) (hm : ∀ y ∈ I, 0 ≤ m y) (hm1 : ∑ y ∈ I, m y = 1)
    {A Δ : ℝ} (hA0 : 0 ≤ A) (hΔ : 0 ≤ Δ) (hA : ∀ y ∈ I, |(y : ℝ)| ≤ A)
    (g : ℕ) (hg : 0 < g) {ι : Type*} (K : Finset ι) (κ : ι → ℕ) (hκ : ∀ i ∈ K, κ i ∈ Ico 1 g)
    (hinj : Set.InjOn κ K) (δ : ι → ℝ) (hδ : ∀ i ∈ K, |δ i| ≤ Δ) :
    ∑ i ∈ K, Complex.normSq (phi I m ((κ i : ℝ) / g + δ i))
      ≤ (sqrt (∑ k ∈ Ico 1 g, Complex.normSq (phi I m ((k : ℝ) / g)))
        + (exp (2 * π * A * Δ) - 1)
          * sqrt (1 + ∑ k ∈ Ico 1 g, Complex.normSq (phi I m ((k : ℝ) / g)))) ^ 2 := by
  set E : ℝ := ∑ k ∈ Ico 1 g, Complex.normSq (phi I m ((k : ℝ) / g)) with hE
  have hE0 : 0 ≤ E := sum_nonneg fun _ _ => Complex.normSq_nonneg _
  -- the moments
  set Mo : ℕ → ℕ → ℂ := fun n k =>
    ∑ y ∈ I, ((m y * (y : ℝ) ^ n : ℝ) : ℂ) * TwoPrimesFormula.e ((k : ℝ) * y / g) with hMo
  have hMo0 : ∀ k : ℕ, Mo 0 k = phi I m ((k : ℝ) / g) := by
    intro k
    simp only [hMo, phi, pow_zero, mul_one]
    refine sum_congr rfl fun y _ => ?_
    rw [div_mul_eq_mul_div]
  have hphi0 : phi I m (((0 : ℕ) : ℝ) / g) = 1 := by
    have h : ∀ y ∈ I, (m y : ℂ) * TwoPrimesFormula.e ((((0 : ℕ) : ℝ) / g) * y) = (m y : ℂ) := by
      intro y _
      simp [TwoPrimesFormula.e]
    unfold phi
    rw [sum_congr rfl h, ← Complex.ofReal_sum, hm1, Complex.ofReal_one]
  have hsplit : ∑ k ∈ range g, Complex.normSq (Mo 0 k) = 1 + E := by
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot hg, hMo0, hphi0, Complex.normSq_one, hE]
    exact congrArg _ (sum_congr rfl fun k _ => by rw [hMo0])
  have hmom : ∀ n : ℕ, ∑ k ∈ range g, Complex.normSq (Mo n k) ≤ (A ^ n) ^ 2 * (1 + E) := by
    intro n
    have h0 : ∑ k ∈ range g, Complex.normSq (Mo 0 k)
        = (g : ℝ) * ∑ y ∈ I, ∑ y' ∈ I, m y * m y' * (if (g : ℤ) ∣ y - y' then 1 else 0) := by
      have h := parseval I m g hg
      simp only [hMo, pow_zero, mul_one]
      exact h
    have hn := parseval I (fun y => m y * (y : ℝ) ^ n) g hg
    rw [← hsplit, h0]
    simp only [hMo]
    rw [hn, mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [mul_sum]
    refine sum_le_sum fun y hy => ?_
    rw [mul_sum]
    refine sum_le_sum fun y' hy' => ?_
    have hb : ∀ z ∈ I, |(z : ℝ) ^ n| ≤ A ^ n := fun z hz => by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hA z hz) n
    have hprod : (y : ℝ) ^ n * (y' : ℝ) ^ n ≤ (A ^ n) ^ 2 := by
      refine le_trans (le_abs_self _) ?_
      rw [abs_mul, sq]
      exact mul_le_mul (hb y hy) (hb y' hy') (abs_nonneg _) (pow_nonneg hA0 n)
    have hind : (0 : ℝ) ≤ (if (g : ℤ) ∣ y - y' then 1 else 0) := by split <;> norm_num
    have hmm : 0 ≤ m y * m y' := mul_nonneg (hm y hy) (hm y' hy')
    calc m y * (y : ℝ) ^ n * (m y' * (y' : ℝ) ^ n) * (if (g : ℤ) ∣ y - y' then 1 else 0)
        = ((y : ℝ) ^ n * (y' : ℝ) ^ n)
            * (m y * m y' * (if (g : ℤ) ∣ y - y' then 1 else 0)) := by ring
      _ ≤ (A ^ n) ^ 2 * (m y * m y' * (if (g : ℤ) ∣ y - y' then 1 else 0)) :=
          mul_le_mul_of_nonneg_right hprod (mul_nonneg hmm hind)
  -- the Taylor expansion
  set cf : ℕ → K → ℂ := fun n i =>
    (((2 * π * δ i : ℝ) : ℂ) * Complex.I) ^ n / (n.factorial : ℂ) with hcf
  set V : ℕ → EuclideanSpace ℂ K := fun n => WithLp.toLp 2 fun i => cf n i * Mo n (κ i) with hV
  set Wv : EuclideanSpace ℂ K :=
    WithLp.toLp 2 fun i => phi I m ((κ i : ℝ) / g + δ i) with hWv
  have hsum : HasSum V Wv := by
    have hpi : HasSum (fun n => fun i : K => cf n i * Mo n (κ i))
        (fun i : K => phi I m ((κ i : ℝ) / g + δ i)) := by
      rw [Pi.hasSum]
      intro i
      have hterm : ∀ y ∈ I, HasSum
          (fun n => cf n i * (((m y * (y : ℝ) ^ n : ℝ) : ℂ) * TwoPrimesFormula.e ((κ i : ℝ) * y / g)))
          ((m y : ℂ) * TwoPrimesFormula.e (((κ i : ℝ) / g + δ i) * y)) := by
        intro y _
        have hexp : HasSum (fun n : ℕ =>
            ((((2 * π * δ i : ℝ) : ℂ) * Complex.I) * (y : ℂ)) ^ n / (n.factorial : ℂ))
            (Complex.exp ((((2 * π * δ i : ℝ) : ℂ) * Complex.I) * (y : ℂ))) := by
          rw [Complex.exp_eq_exp_ℂ]
          exact NormedSpace.expSeries_div_hasSum_exp _
        have h2 := hexp.mul_left ((m y : ℂ) * TwoPrimesFormula.e ((κ i : ℝ) * y / g))
        have hval : (m y : ℂ) * TwoPrimesFormula.e ((κ i : ℝ) * y / g)
            * Complex.exp ((((2 * π * δ i : ℝ) : ℂ) * Complex.I) * (y : ℂ))
              = (m y : ℂ) * TwoPrimesFormula.e (((κ i : ℝ) / g + δ i) * y) := by
          have h3 : Complex.exp ((((2 * π * δ i : ℝ) : ℂ) * Complex.I) * (y : ℂ))
              = TwoPrimesFormula.e (δ i * y) := by
            unfold TwoPrimesFormula.e
            congr 1
            push_cast
            ring
          rw [h3, mul_assoc, ← TwoPrimesFormula.e_add]
          congr 2
          ring
        rw [hval] at h2
        refine h2.congr_fun fun n => ?_
        simp only [hcf]
        rw [mul_pow]
        push_cast
        ring
      have h := hasSum_sum hterm
      unfold phi
      refine h.congr_fun fun n => ?_
      simp only [hMo]
      rw [mul_sum]
    have h := hpi.map (PiLp.continuousLinearEquiv 2 ℂ (fun _ : K => ℂ)).symm
      (PiLp.continuousLinearEquiv 2 ℂ (fun _ : K => ℂ)).symm.continuous
    exact h
  -- the norms
  have hnormsq : ∀ f : K → ℂ, ‖(WithLp.toLp 2 f : EuclideanSpace ℂ K)‖ ^ 2
      = ∑ i : K, Complex.normSq (f i) := by
    intro f
    rw [EuclideanSpace.norm_sq_eq]
    refine sum_congr rfl fun i _ => ?_
    rw [Complex.normSq_eq_norm_sq]
  have hKsum : ∀ f : ℕ → ℝ, ∑ i : K, f (κ i) = ∑ k ∈ K.image κ, f k := by
    intro f
    rw [sum_image hinj]
    exact sum_coe_sort K fun i => f (κ i)
  have hVn : ∀ n : ℕ, ∑ i : K, Complex.normSq (cf n i * Mo n (κ i))
      ≤ ((2 * π * Δ) ^ n / n.factorial) ^ 2 * ∑ k ∈ K.image κ, Complex.normSq (Mo n k) := by
    intro n
    rw [← hKsum fun k => Complex.normSq (Mo n k), mul_sum]
    refine sum_le_sum fun i _ => ?_
    rw [Complex.normSq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Complex.normSq_nonneg _)
    rw [Complex.normSq_eq_norm_sq]
    refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
    simp only [hcf]
    rw [norm_div, norm_pow, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
      Complex.norm_natCast, Real.norm_eq_abs]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ n) (by positivity)
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * π)]
    exact mul_le_mul_of_nonneg_left (hδ i i.2) (by positivity)
  have hVb : ∀ n : ℕ, ‖V n‖ ≤ (2 * π * A * Δ) ^ n / n.factorial * sqrt (1 + E) := by
    intro n
    have h1 : ‖V n‖ ^ 2 ≤ ((2 * π * A * Δ) ^ n / n.factorial * sqrt (1 + E)) ^ 2 := by
      rw [hV]
      simp only
      rw [hnormsq]
      refine (hVn n).trans ?_
      have h2 : ∑ k ∈ K.image κ, Complex.normSq (Mo n k) ≤ (A ^ n) ^ 2 * (1 + E) := by
        refine le_trans (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Complex.normSq_nonneg _)
          (hmom n)
        intro k hk
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
        exact mem_range.2 (mem_Ico.1 (hκ i hi)).2
      refine (mul_le_mul_of_nonneg_left h2 (sq_nonneg _)).trans_eq ?_
      have h5 : ((2 * π * A * Δ) ^ n / n.factorial * sqrt (1 + E)) ^ 2
          = ((2 * π * A * Δ) ^ n / n.factorial) ^ 2 * (1 + E) := by
        rw [mul_pow, sq_sqrt (by linarith)]
      rw [h5, show 2 * π * A * Δ = (2 * π * Δ) * A by ring, mul_pow (2 * π * Δ) A]
      ring
    have h3 : 0 ≤ (2 * π * A * Δ) ^ n / n.factorial * sqrt (1 + E) := by positivity
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) h3 two_ne_zero).1 h1
  have hV0 : ‖V 0‖ ≤ sqrt E := by
    have h1 : ‖V 0‖ ^ 2 ≤ E := by
      rw [hV]
      simp only
      rw [hnormsq]
      refine (hVn 0).trans ?_
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, one_pow, one_mul]
      rw [hE]
      have hsub : K.image κ ⊆ Ico 1 g := by
        intro k hk
        obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
        exact hκ i hi
      refine le_trans (sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => Complex.normSq_nonneg _)
        (le_of_eq (sum_congr rfl fun k _ => by rw [hMo0]))
    exact le_sqrt_of_sq_le h1
  have hexpR : HasSum (fun n : ℕ => (2 * π * A * Δ) ^ n / (n.factorial : ℝ))
      (exp (2 * π * A * Δ)) := by
    rw [Real.exp_eq_exp_ℝ]
    exact NormedSpace.expSeries_div_hasSum_exp _
  have hnormsum : Summable fun n => ‖V n‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hVb (hexpR.summable.mul_right _)
  have hW : ‖Wv‖ ≤ sqrt E + (exp (2 * π * A * Δ) - 1) * sqrt (1 + E) := by
    have h1 : ‖Wv‖ ≤ ∑' n, ‖V n‖ := by
      rw [← hsum.tsum_eq]
      exact norm_tsum_le_tsum_norm hnormsum
    have h2 : HasSum (fun n : ℕ => (2 * π * A * Δ) ^ (n + 1) / ((n + 1).factorial : ℝ))
        (exp (2 * π * A * Δ) - 1) := by
      have h := (hasSum_nat_add_iff' 1).2 hexpR
      simpa using h
    have h3 : ∑' n, ‖V (n + 1)‖ ≤ (exp (2 * π * A * Δ) - 1) * sqrt (1 + E) := by
      have h4 := h2.mul_right (sqrt (1 + E))
      rw [← h4.tsum_eq]
      exact Summable.tsum_le_tsum (fun n => hVb (n + 1)) ((summable_nat_add_iff 1).2 hnormsum)
        h4.summable
    rw [hnormsum.tsum_eq_zero_add] at h1
    linarith
  have hfin : ‖Wv‖ ^ 2 = ∑ i ∈ K, Complex.normSq (phi I m ((κ i : ℝ) / g + δ i)) := by
    rw [hWv, hnormsq]
    exact sum_coe_sort K fun i => Complex.normSq (phi I m ((κ i : ℝ) / g + δ i))
  rw [← hfin]
  exact pow_le_pow_left₀ (norm_nonneg _) hW 2

/-! ## The band of high conductors -/

/-- The uniform weight on a finite set. -/
noncomputable def unif (Y : Finset ℤ) : ℤ → ℝ := fun _ => (Y.card : ℝ)⁻¹

lemma phi_unif (Y : Finset ℤ) (θ : ℝ) :
    phi Y (unif Y) θ = (∑ y ∈ Y, TwoPrimesFormula.e (θ * y)) / (Y.card : ℂ) := by
  unfold phi unif
  rw [← mul_sum, Complex.ofReal_inv, Complex.ofReal_natCast, inv_mul_eq_div]

lemma phi_shift (I : Finset ℤ) (m : ℤ → ℝ) (θ : ℝ) (n : ℤ) : phi I m (θ + n) = phi I m θ := by
  refine sum_congr rfl fun y _ => ?_
  rw [add_mul, TwoPrimesFormula.e_add, show (n : ℝ) * (y : ℝ) = ((n * y : ℤ) : ℝ) by push_cast; ring, ee_int,
    mul_one]

theorem band (u g D : ℕ) (hg : 2 ≤ g) (hgu : g < u) (hD : 1 ≤ D) (hco : Nat.Coprime g u)
    (Y : Finset ℤ) (hY : Y.Nonempty) (hYs : ∀ y ∈ Y, (D : ℤ) * |y| ≤ u)
    (R : Finset ℤ) (hR : ∀ r ∈ R, r ≠ 0 ∧ -(g : ℤ) < 2 * r ∧ 2 * r ≤ g)
    (b : ℤ → ℤ) (hb : ∀ r ∈ R, (u : ℤ) ∣ g * b r - r) :
    ∑ r ∈ R, Complex.normSq (phi Y (unif Y) ((b r : ℝ) / u))
      ≤ (sqrt (∑ k ∈ Ico 1 g, Complex.normSq (phi Y (unif Y) ((k : ℝ) / g)))
        + (exp (π / D) - 1)
          * sqrt (1 + ∑ k ∈ Ico 1 g, Complex.normSq (phi Y (unif Y) ((k : ℝ) / g)))) ^ 2 := by
  have hg0 : 0 < g := by omega
  have hu0 : 0 < u := by omega
  have hgz : (0 : ℤ) < g := by exact_mod_cast hg0
  have huz : (u : ℤ) ≠ 0 := by exact_mod_cast hu0.ne'
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  have hur : (0 : ℝ) < u := by exact_mod_cast hu0
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg0
  set kk : ℤ → ℤ := fun r => (g * b r - r) / u with hkk
  have hkku : ∀ r ∈ R, kk r * u = g * b r - r := fun r hr => Int.ediv_mul_cancel (hb r hr)
  set κ : ℤ → ℕ := fun r => (kk r % (g : ℤ)).toNat with hκ
  have hκz : ∀ r, (κ r : ℤ) = kk r % (g : ℤ) := fun r =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ hgz.ne')
  have hgcd : IsCoprime (g : ℤ) (u : ℤ) := Nat.isCoprime_iff_coprime.2 hco
  have hsmall : ∀ x : ℤ, (g : ℤ) ∣ x → |x| < g → x = 0 := fun x h1 h2 =>
    Int.eq_zero_of_abs_lt_dvd h1 h2
  have hκmem : ∀ r ∈ R, κ r ∈ Ico 1 g := by
    intro r hr
    obtain ⟨hr0, hr1, hr2⟩ := hR r hr
    refine mem_Ico.2 ⟨?_, ?_⟩
    · rcases Nat.eq_zero_or_pos (κ r) with h | h
      swap
      · exact h
      exfalso
      have h1 : (g : ℤ) ∣ kk r := by
        apply Int.dvd_of_emod_eq_zero
        rw [← hκz, h, Nat.cast_zero]
      have h2 : (g : ℤ) ∣ r := by
        have h3 : (g : ℤ) ∣ kk r * u := dvd_mul_of_dvd_left h1 _
        rw [hkku r hr] at h3
        have h4 := dvd_sub (dvd_mul_right (g : ℤ) (b r)) h3
        simpa using h4
      exact hr0 (hsmall r h2 (by rw [abs_lt]; omega))
    · have h := Int.emod_lt_of_pos (kk r) hgz
      rw [← hκz] at h
      exact_mod_cast h
  have hinj : Set.InjOn κ R := by
    intro r hr r' hr' h
    have h1 : kk r % (g : ℤ) = kk r' % (g : ℤ) := by
      rw [← hκz, ← hκz, h]
    have h2 : (g : ℤ) ∣ kk r - kk r' := Int.ModEq.dvd h1.symm
    have h3 : (g : ℤ) ∣ (kk r - kk r') * u := dvd_mul_of_dvd_left h2 _
    rw [sub_mul, hkku r hr, hkku r' hr'] at h3
    have h4 : (g : ℤ) ∣ r - r' := by
      have h5 := dvd_sub (dvd_sub (dvd_mul_right (g : ℤ) (b r)) (dvd_mul_right (g : ℤ) (b r'))) h3
      have e1 : (g : ℤ) * b r - g * b r' - (g * b r - r - (g * b r' - r')) = r - r' := by ring
      rwa [e1] at h5
    have h6 := hR r hr
    have h7 := hR r' hr'
    have h8 := hsmall (r - r') h4 (by rw [abs_lt]; omega)
    omega
  set δ : ℤ → ℝ := fun r => (r : ℝ) / ((g : ℝ) * u) with hδ
  have hδb : ∀ r ∈ R, |δ r| ≤ 1 / (2 * u) := by
    intro r hr
    obtain ⟨_, hr1, hr2⟩ := hR r hr
    have h1 : |(r : ℝ)| ≤ (g : ℝ) / 2 := by
      have h2 : |2 * r| ≤ (g : ℤ) := abs_le.2 ⟨by omega, hr2⟩
      have h3 : |2 * (r : ℝ)| ≤ (g : ℝ) := by exact_mod_cast h2
      rw [abs_mul, abs_two] at h3
      linarith
    simp only [hδ]
    rw [abs_div, abs_of_pos (mul_pos hgr hur), div_le_div_iff₀ (mul_pos hgr hur) (by positivity)]
    nlinarith
  have hval : ∀ r ∈ R, phi Y (unif Y) ((b r : ℝ) / u)
      = phi Y (unif Y) ((κ r : ℝ) / g + δ r) := by
    intro r hr
    have h1 : (b r : ℝ) / u = ((κ r : ℝ) / g + δ r) + ((kk r / (g : ℤ) : ℤ) : ℝ) := by
      have h2 : (kk r : ℝ) * u = g * b r - r := by exact_mod_cast hkku r hr
      have h3 : ((κ r : ℕ) : ℝ) + (g : ℝ) * ((kk r / (g : ℤ) : ℤ) : ℝ) = (kk r : ℝ) := by
        have h4 : (κ r : ℤ) + g * (kk r / (g : ℤ)) = kk r := by
          rw [hκz, add_comm]; exact Int.mul_ediv_add_emod (kk r) g
        exact_mod_cast h4
      have h5 : (b r : ℝ) = ((kk r : ℝ) * u + r) / g := by
        rw [h2]; field_simp; ring
      rw [h5, ← h3]
      simp only [hδ]
      field_simp
      ring
    rw [h1, phi_shift]
  rw [sum_congr rfl fun r hr => by rw [hval r hr]]
  have hcard : (0 : ℝ) < Y.card := by exact_mod_cast hY.card_pos
  have h := sampling Y (unif Y) (fun _ _ => inv_nonneg.2 hcard.le)
    (by simp only [unif, sum_const, nsmul_eq_mul]; exact mul_inv_cancel₀ hcard.ne')
    (A := (u : ℝ) / D) (Δ := 1 / (2 * u)) (by positivity) (by positivity)
    (fun y hy => by
      rw [le_div_iff₀ hDr, mul_comm]
      exact_mod_cast hYs y hy)
    g hg0 R κ hκmem hinj δ hδb
  have harg : 2 * π * ((u : ℝ) / D) * (1 / (2 * u)) = π / D := by
    field_simp
  rwa [harg] at h

/-- None of the frequencies of the band has a conductor dividing `Q`, if `g Q < 2 u`. -/
theorem band_conductor (u g Q : ℕ) (hQu : Q ∣ u) (hgQ : g * Q < 2 * u)
    (r b : ℤ) (hr : r ≠ 0) (hr1 : -(g : ℤ) < 2 * r) (hr2 : 2 * r ≤ g)
    (hb : (u : ℤ) ∣ g * b - r) : ¬ ((u / Q : ℕ) : ℤ) ∣ b := by
  intro h
  have h1 : ((u / Q : ℕ) : ℤ) ∣ (u : ℤ) := by exact_mod_cast Nat.div_dvd_of_dvd hQu
  have h2 : ((u / Q : ℕ) : ℤ) ∣ r := by
    have h3 := dvd_sub (dvd_mul_of_dvd_right h (g : ℤ)) (h1.trans hb)
    simpa using h3
  have h4 : ((u / Q : ℕ) : ℤ) ≤ |r| :=
    Int.le_of_dvd (abs_pos.2 hr) ((dvd_abs _ _).2 h2)
  have h5 : 2 * |r| ≤ (g : ℤ) := by
    rcases abs_cases r with ⟨h6, _⟩ | ⟨h6, _⟩ <;> omega
  have h7 : 2 * (u / Q) ≤ g := by
    have : 2 * ((u / Q : ℕ) : ℤ) ≤ (g : ℤ) := by omega
    exact_mod_cast this
  have h8 : 2 * u ≤ g * Q := by
    calc 2 * u = 2 * (u / Q) * Q := by rw [mul_assoc, Nat.div_mul_cancel hQu]
      _ ≤ g * Q := Nat.mul_le_mul_right _ h7
  omega


/-! ## The frequencies carried over by the inverse of `g` -/

/-- The second moment of the kernel weights. -/
lemma sum_F_moment (M : ℕ) :
    2 * ∑ j ∈ range M, ((j : ℝ) ^ 2 * ((j : ℝ) ^ 2 - 1) / 6) + (M : ℝ) ^ 2 * ((M : ℝ) ^ 2 - 1) / 6
      = (M : ℝ) * ((M : ℝ) ^ 4 - 1) / 15 := by
  induction M with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ]
    push_cast
    linear_combination ih

lemma sum_sq_diff (j : ℕ) :
    ∑ k ∈ range j, ∑ l ∈ range j, (((k : ℝ) - l) ^ 2) = (j : ℝ) ^ 2 * ((j : ℝ) ^ 2 - 1) / 6 := by
  have h1 : ∀ n : ℕ, ∑ k ∈ range n, (k : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have h2 : ∀ n : ℕ, ∑ k ∈ range n, (k : ℝ) ^ 2
      = (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [sum_range_succ, ih]; push_cast; ring
  have h3 : ∀ k : ℕ, ∑ l ∈ range j, (((k : ℝ) - l) ^ 2)
      = (j : ℝ) * (k : ℝ) ^ 2 - 2 * (∑ l ∈ range j, (l : ℝ)) * k + ∑ l ∈ range j, (l : ℝ) ^ 2 := by
    intro k
    have h : ∀ l : ℕ, ((k : ℝ) - l) ^ 2 = (k : ℝ) ^ 2 - 2 * (l : ℝ) * k + (l : ℝ) ^ 2 := by
      intro l; ring
    simp_rw [h]
    rw [sum_add_distrib, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, ← sum_mul,
      ← mul_sum]
  simp_rw [h3]
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, ← mul_sum, sum_const, card_range,
    nsmul_eq_mul, h1, h2]
  ring

/-- `1 - W_M(θ) ≤ π² M² θ² / 5`, in the form without division. -/
lemma H_ge_quadratic (M : ℕ) (θ : ℝ) :
    H M 0 - π ^ 2 * (M : ℝ) ^ 2 * θ ^ 2 / 5 * H M 0 ≤ H M θ := by
  have hF : ∀ j : ℕ, (j : ℝ) ^ 2 - 2 * π ^ 2 * θ ^ 2 * ((j : ℝ) ^ 2 * ((j : ℝ) ^ 2 - 1) / 6)
      ≤ TwoPrimesFormula.F j θ := by
    intro j
    have h1 : ∀ k l : ℕ, 1 - 2 * π ^ 2 * θ ^ 2 * (((k : ℝ) - l) ^ 2)
        ≤ c θ ((k : ℤ) - l) := by
      intro k l
      have h := Real.one_sub_sq_div_two_le_cos (x := 2 * π * θ * ((((k : ℤ) - l : ℤ)) : ℝ))
      unfold c
      refine le_trans (le_of_eq ?_) h
      push_cast
      ring
    have h2 := sum_le_sum (s := range j) fun k _ => sum_le_sum (s := range j) fun l _ => h1 k l
    have h3 : ∑ k ∈ range j, ∑ l ∈ range j, (1 - 2 * π ^ 2 * θ ^ 2 * (((k : ℝ) - l) ^ 2))
        = (j : ℝ) ^ 2 - 2 * π ^ 2 * θ ^ 2 * ((j : ℝ) ^ 2 * ((j : ℝ) ^ 2 - 1) / 6) := by
      simp_rw [sum_sub_distrib, ← mul_sum]
      rw [sum_sq_diff]
      simp only [sum_const, card_range, nsmul_eq_mul, mul_one]
      ring
    rw [h3] at h2
    exact h2
  have h0 : H M 0 = 2 * (∑ j ∈ range M, (j : ℝ) ^ 2) + (M : ℝ) ^ 2 := by
    rw [H_eq]
    simp only [F_at_zero]
  have h4 : H M 0 - 2 * π ^ 2 * θ ^ 2 * ((M : ℝ) * ((M : ℝ) ^ 4 - 1) / 15) ≤ H M θ := by
    have h5 := sum_le_sum (s := range M) fun j _ => hF j
    rw [sum_sub_distrib, ← mul_sum] at h5
    have h6 := hF M
    rw [H_eq M θ, h0, ← sum_F_moment]
    linear_combination 2 * h5 + h6
  have h7 : (M : ℝ) * ((M : ℝ) ^ 4 - 1) / 15 ≤ (M : ℝ) ^ 2 / 10 * H M 0 := by
    rw [H_at_zero]
    have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
    nlinarith [pow_nonneg hM 3, pow_nonneg hM 5, hM]
  have h8 : 2 * π ^ 2 * θ ^ 2 * ((M : ℝ) * ((M : ℝ) ^ 4 - 1) / 15)
      ≤ π ^ 2 * (M : ℝ) ^ 2 * θ ^ 2 / 5 * H M 0 := by
    refine (mul_le_mul_of_nonneg_left h7 (by positivity)).trans_eq ?_
    ring
  linarith

lemma H_add_int (N : ℕ) (θ : ℝ) (n : ℤ) : H N (θ + n) = H N θ := by
  rw [H_eq, H_eq]
  simp only [F_add_int]

/-- `|φ_Z(b/Q)|²` for a set of multiples of `g`, when `g b ≡ r` modulo `Q`. -/
lemma power_ge (g Q D v : ℕ) (hg : 0 < g) (hQ : 0 < Q) (hD : 0 < D) (Z : Finset ℤ)
    (hZ : Z.Nonempty) (hZg : ∀ z ∈ Z, (g : ℤ) ∣ z) (hZs : ∀ z ∈ Z, (D : ℤ) * |z| ≤ v)
    (r b : ℤ) (hb : (Q : ℤ) ∣ g * b - r) :
    1 - 4 * π ^ 2 * ((v : ℝ) / D) ^ 2 * ((r : ℝ) / (g * Q)) ^ 2
      ≤ Complex.normSq (phi Z (unif Z) ((b : ℝ) / Q)) := by
  have hZc : (0 : ℝ) < Z.card := by exact_mod_cast hZ.card_pos
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  set τ : ℝ := (r : ℝ) / (g * Q) with hτ
  have hcos : ∀ z ∈ Z, ∀ z' ∈ Z,
      Real.cos (2 * π * ((b : ℝ) / Q * z - (b : ℝ) / Q * z'))
        = Real.cos (2 * π * (τ * ((z : ℝ) - z'))) := by
    intro z hz z' hz'
    obtain ⟨z1, h1⟩ := hZg z hz
    obtain ⟨z2, h2⟩ := hZg z' hz'
    obtain ⟨k, hk⟩ := hb
    have hbr : (g : ℝ) * b - r = Q * k := by exact_mod_cast hk
    have e1 : 2 * π * ((b : ℝ) / Q * z - (b : ℝ) / Q * z')
        = 2 * π * (τ * ((z : ℝ) - z')) + ((k * (z1 - z2) : ℤ) : ℝ) * (2 * π) := by
      have hbb : (b : ℝ) = (r + Q * k) / g := by
        rw [eq_div_iff hgr.ne']; linear_combination hbr
      rw [hτ, h1, h2, hbb]
      push_cast
      field_simp
    rw [e1, Real.cos_add_int_mul_two_pi]
  have hns : Complex.normSq (phi Z (unif Z) ((b : ℝ) / Q))
      = ∑ z ∈ Z, ∑ z' ∈ Z, (Z.card : ℝ)⁻¹ * (Z.card : ℝ)⁻¹
          * Real.cos (2 * π * (τ * ((z : ℝ) - z'))) := by
    unfold phi unif
    rw [normSq_sum_e Z (fun _ => (Z.card : ℝ)⁻¹) (fun y => (b : ℝ) / Q * y)]
    exact sum_congr rfl fun z hz => sum_congr rfl fun z' hz' => by rw [hcos z hz z' hz']
  have hlow : ∀ z ∈ Z, ∀ z' ∈ Z,
      1 - 2 * π ^ 2 * τ ^ 2 * (((z : ℝ) - z') ^ 2)
        ≤ Real.cos (2 * π * (τ * ((z : ℝ) - z'))) := by
    intro z _ z' _
    refine le_trans (le_of_eq ?_) (Real.one_sub_sq_div_two_le_cos)
    ring
  have hvar : ∑ z ∈ Z, ∑ z' ∈ Z, (((z : ℝ) - z') ^ 2)
      ≤ 2 * (Z.card : ℝ) ^ 2 * ((v : ℝ) / D) ^ 2 := by
    have h1 : ∑ z ∈ Z, ∑ z' ∈ Z, (((z : ℝ) - z') ^ 2)
        = 2 * (Z.card : ℝ) * (∑ z ∈ Z, (z : ℝ) ^ 2) - 2 * (∑ z ∈ Z, (z : ℝ)) ^ 2 := by
      have h : ∀ z : ℤ, ∑ z' ∈ Z, (((z : ℝ) - z') ^ 2)
          = (Z.card : ℝ) * (z : ℝ) ^ 2 - 2 * (z : ℝ) * (∑ z' ∈ Z, (z' : ℝ))
            + ∑ z' ∈ Z, (z' : ℝ) ^ 2 := by
        intro z
        have h' : ∀ z' : ℤ, ((z : ℝ) - z') ^ 2
            = (z : ℝ) ^ 2 - 2 * (z : ℝ) * z' + (z' : ℝ) ^ 2 := by intro z'; ring
        simp_rw [h']
        rw [sum_add_distrib, sum_sub_distrib, sum_const, nsmul_eq_mul, ← mul_sum]
      simp_rw [h]
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, nsmul_eq_mul, ← sum_mul,
        ← mul_sum]
      ring
    have h2 : ∑ z ∈ Z, (z : ℝ) ^ 2 ≤ (Z.card : ℝ) * ((v : ℝ) / D) ^ 2 := by
      have h : ∀ z ∈ Z, (z : ℝ) ^ 2 ≤ ((v : ℝ) / D) ^ 2 := by
        intro z hz
        have hh : (D : ℝ) * |(z : ℝ)| ≤ v := by exact_mod_cast hZs z hz
        have h3 : |(z : ℝ)| ≤ (v : ℝ) / D := by rw [le_div_iff₀ hDr, mul_comm]; exact hh
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) h3 2
      exact (sum_le_sum h).trans_eq (by rw [sum_const, nsmul_eq_mul])
    rw [h1]
    have h4 := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 2 * Z.card by positivity)
    nlinarith [sq_nonneg (∑ z ∈ Z, (z : ℝ))]
  rw [hns]
  have h5 : ∑ z ∈ Z, ∑ z' ∈ Z, (Z.card : ℝ)⁻¹ * (Z.card : ℝ)⁻¹
        * (1 - 2 * π ^ 2 * τ ^ 2 * (((z : ℝ) - z') ^ 2))
      ≤ ∑ z ∈ Z, ∑ z' ∈ Z, (Z.card : ℝ)⁻¹ * (Z.card : ℝ)⁻¹
          * Real.cos (2 * π * (τ * ((z : ℝ) - z'))) :=
    sum_le_sum fun z hz => sum_le_sum fun z' hz' =>
      mul_le_mul_of_nonneg_left (hlow z hz z' hz') (by positivity)
  refine le_trans ?_ h5
  have h6 : ∑ z ∈ Z, ∑ z' ∈ Z, (Z.card : ℝ)⁻¹ * (Z.card : ℝ)⁻¹
        * (1 - 2 * π ^ 2 * τ ^ 2 * (((z : ℝ) - z') ^ 2))
      = 1 - (Z.card : ℝ)⁻¹ * (Z.card : ℝ)⁻¹ * (2 * π ^ 2 * τ ^ 2)
          * ∑ z ∈ Z, ∑ z' ∈ Z, (((z : ℝ) - z') ^ 2) := by
    simp_rw [← mul_sum, sum_sub_distrib, ← mul_sum]
    simp only [sum_const, nsmul_eq_mul, mul_one]
    field_simp
  rw [h6]
  have h7 := mul_le_mul_of_nonneg_left hvar
    (show (0 : ℝ) ≤ (Z.card : ℝ)⁻¹ * (Z.card : ℝ)⁻¹ * (2 * π ^ 2 * τ ^ 2) by positivity)
  have h8 : (Z.card : ℝ)⁻¹ * (Z.card : ℝ)⁻¹ * (2 * π ^ 2 * τ ^ 2)
        * (2 * (Z.card : ℝ) ^ 2 * ((v : ℝ) / D) ^ 2)
      = 4 * π ^ 2 * ((v : ℝ) / D) ^ 2 * τ ^ 2 := by
    field_simp
    ring
  linarith

/-- **Resonance, part (a).** -/
theorem resonance (g Q D v M : ℕ) (hg : 0 < g) (hQ : 0 < Q) (hD : 7 ≤ D) (hM : 1 ≤ M)
    (Z : Finset ℤ) (hZ : Z.Nonempty) (hZg : ∀ z ∈ Z, (g : ℤ) ∣ z)
    (hZs : ∀ z ∈ Z, (D : ℤ) * |z| ≤ v) (hvg : g ∣ v) (r b : ℤ) (hb : (Q : ℤ) ∣ g * b - r) :
    1 - 3 * ((M : ℝ) * v / (g * Q)) ^ 2 * (r : ℝ) ^ 2
      ≤ Complex.normSq (phi Z (unif Z) ((b : ℝ) / Q)) * (H M ((b : ℝ) * v / Q) / H M 0) := by
  have hgr : (0 : ℝ) < g := by exact_mod_cast hg
  have hQr : (0 : ℝ) < Q := by exact_mod_cast hQ
  have hDr : (7 : ℝ) ≤ D := by exact_mod_cast hD
  have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hH0 : 0 < H M 0 := H_at_zero_pos M hM
  set τ : ℝ := (r : ℝ) / (g * Q) with hτ
  have h1 := power_ge g Q D v hg hQ (by omega) Z hZ hZg hZs r b hb
  rw [← hτ] at h1
  have h2 : 1 - π ^ 2 * (M : ℝ) ^ 2 * ((v : ℝ) * τ) ^ 2 / 5 ≤ H M ((b : ℝ) * v / Q) / H M 0 := by
    obtain ⟨w, hw⟩ := hvg
    obtain ⟨k, hk⟩ := hb
    have hbr : (g : ℝ) * b - r = Q * k := by exact_mod_cast hk
    have e1 : (b : ℝ) * v / Q = (v : ℝ) * τ + ((k * w : ℤ) : ℝ) := by
      have hbb : (b : ℝ) = (r + Q * k) / g := by
        rw [eq_div_iff hgr.ne']; linear_combination hbr
      rw [hτ, hbb, hw]
      push_cast
      field_simp
    rw [e1, H_add_int, le_div_iff₀ hH0, sub_mul, one_mul]
    exact H_ge_quadratic M _
  have hA1 : Complex.normSq (phi Z (unif Z) ((b : ℝ) / Q)) ≤ 1 := by
    have h : ‖phi Z (unif Z) ((b : ℝ) / Q)‖ ≤ 1 := by
      unfold phi unif
      refine (norm_sum_le _ _).trans ?_
      have h' : ∀ y ∈ Z, ‖(((Z.card : ℝ)⁻¹ : ℝ) : ℂ) * TwoPrimesFormula.e ((b : ℝ) / Q * y)‖
          = (Z.card : ℝ)⁻¹ := by
        intro y _
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Z.card : ℝ)⁻¹)]
        unfold TwoPrimesFormula.e
        rw [Complex.norm_exp_ofReal_mul_I, mul_one]
      rw [sum_congr rfl h', sum_const, nsmul_eq_mul]
      have hZc : (0 : ℝ) < Z.card := by exact_mod_cast hZ.card_pos
      rw [mul_inv_cancel₀ hZc.ne']
    rw [Complex.normSq_eq_norm_sq]
    exact pow_le_one₀ (norm_nonneg _) h
  have hB1 : H M ((b : ℝ) * v / Q) / H M 0 ≤ 1 :=
    (div_le_one hH0).2 (H_le_at_zero _ _)
  have hAB : Complex.normSq (phi Z (unif Z) ((b : ℝ) / Q))
        + H M ((b : ℝ) * v / Q) / H M 0 - 1
      ≤ Complex.normSq (phi Z (unif Z) ((b : ℝ) / Q)) * (H M ((b : ℝ) * v / Q) / H M 0) := by
    nlinarith [mul_nonneg (sub_nonneg.2 hA1) (sub_nonneg.2 hB1)]
  have hkey : 4 * π ^ 2 * ((v : ℝ) / D) ^ 2 * τ ^ 2 + π ^ 2 * (M : ℝ) ^ 2 * ((v : ℝ) * τ) ^ 2 / 5
      ≤ 3 * (M : ℝ) ^ 2 * ((v : ℝ) * τ) ^ 2 := by
    have hpi : π ^ 2 ≤ 10 := by
      nlinarith [Real.pi_lt_d2, Real.pi_pos]
    have h3 : 4 * π ^ 2 / (D : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 := by
      have h4 : (49 : ℝ) ≤ (D : ℝ) ^ 2 := by nlinarith
      have h5 : 4 * π ^ 2 / (D : ℝ) ^ 2 ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact h5.trans (one_le_pow₀ hMr)
    have h6 : π ^ 2 * (M : ℝ) ^ 2 / 5 ≤ 2 * (M : ℝ) ^ 2 := by
      nlinarith [sq_nonneg (M : ℝ)]
    have h7 := mul_le_mul_of_nonneg_right (add_le_add h3 h6) (sq_nonneg ((v : ℝ) * τ))
    calc 4 * π ^ 2 * ((v : ℝ) / D) ^ 2 * τ ^ 2 + π ^ 2 * (M : ℝ) ^ 2 * ((v : ℝ) * τ) ^ 2 / 5
        = (4 * π ^ 2 / (D : ℝ) ^ 2 + π ^ 2 * (M : ℝ) ^ 2 / 5) * ((v : ℝ) * τ) ^ 2 := by ring
      _ ≤ ((M : ℝ) ^ 2 + 2 * (M : ℝ) ^ 2) * ((v : ℝ) * τ) ^ 2 := h7
      _ = 3 * (M : ℝ) ^ 2 * ((v : ℝ) * τ) ^ 2 := by ring
  have htarget : 3 * ((M : ℝ) * v / (g * Q)) ^ 2 * (r : ℝ) ^ 2
      = 3 * (M : ℝ) ^ 2 * ((v : ℝ) * τ) ^ 2 := by
    rw [hτ]; ring
  rw [htarget]
  linarith

lemma power_div (u : ℕ) (Y : Finset ℤ) (ξ : ℕ) :
    power u Y ξ / (Y.card : ℝ) ^ 2 = Complex.normSq (phi Y (unif Y) ((ξ : ℝ) / u)) := by
  rw [phi_unif, Complex.normSq_div, Complex.normSq_natCast, ← sq]
  unfold power
  congr 2
  exact sum_congr rfl fun y _ => by rw [div_mul_eq_mul_div]

lemma kappaD_term (M u v : ℕ) (Y Z : Finset ℤ) (ξ : ℕ) :
    G u Y Z ξ * (H M ((ξ : ℝ) * v / u) / H M 0)
      = Complex.normSq (phi Y (unif Y) ((ξ : ℝ) / u))
        * (Complex.normSq (phi Z (unif Z) ((ξ : ℝ) / u)) * (H M ((ξ : ℝ) * v / u) / H M 0)) := by
  rw [← power_div, ← power_div]
  unfold G
  ring

/-- **Resonance, part (e)**: a lower bound for the weighted sum. -/
theorem kappaD_ge_resonant (u g D v M : ℕ) (hu : 1 < u) (hg : 0 < g) (hD : 7 ≤ D) (hM : 1 ≤ M)
    (Y Z : Finset ℤ) (hY : Y.Nonempty) (hZ : Z.Nonempty) (hZg : ∀ z ∈ Z, (g : ℤ) ∣ z)
    (hZs : ∀ z ∈ Z, (D : ℤ) * |z| ≤ v) (hvg : g ∣ v) {ε : ℝ}
    (R : Finset ℤ) (hR : ∀ r ∈ R, r ≠ 0 ∧ 2 * |r| < u ∧
      3 * ((M : ℝ) * v / (g * u)) ^ 2 * (r : ℝ) ^ 2 ≤ ε)
    (b : ℤ → ℤ) (hb : ∀ r ∈ R, (u : ℤ) ∣ g * b r - r) :
    (1 - ε) * ∑ r ∈ R, Complex.normSq (phi Y (unif Y) ((b r : ℝ) / u))
      ≤ kappaD M u v Y Z - 1 := by
  have hu0 : 0 < u := by omega
  have huz : (0 : ℤ) < u := by exact_mod_cast hu0
  have hur : (u : ℝ) ≠ 0 := by exact_mod_cast hu0.ne'
  set ξ : ℤ → ℕ := fun r => (b r % (u : ℤ)).toNat with hξ
  have hξz : ∀ r, (ξ r : ℤ) = b r % (u : ℤ) := fun r =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ huz.ne')
  have hξlt : ∀ r, ξ r < u := fun r => by
    have h := Int.emod_lt_of_pos (b r) huz
    rw [← hξz] at h
    exact_mod_cast h
  have hsmall : ∀ x : ℤ, (u : ℤ) ∣ x → |x| < u → x = 0 := fun x h1 h2 =>
    Int.eq_zero_of_abs_lt_dvd h1 h2
  have hξ0 : ∀ r ∈ R, ξ r ≠ 0 := by
    intro r hr h
    obtain ⟨hr0, hr1, _⟩ := hR r hr
    have h1 : (u : ℤ) ∣ b r := by
      apply Int.dvd_of_emod_eq_zero
      rw [← hξz, h, Nat.cast_zero]
    have h2 : (u : ℤ) ∣ r := by
      have h3 := dvd_sub (dvd_mul_of_dvd_right h1 (g : ℤ)) (hb r hr)
      simpa using h3
    exact hr0 (hsmall r h2 (by have := abs_nonneg r; omega))
  have hinj : Set.InjOn ξ R := by
    intro r hr r' hr' h
    have h1 : b r % (u : ℤ) = b r' % (u : ℤ) := by rw [← hξz, ← hξz, h]
    have h2 : (u : ℤ) ∣ b r - b r' := Int.ModEq.dvd h1.symm
    have h3 : (u : ℤ) ∣ r - r' := by
      have h4 := dvd_sub (dvd_mul_of_dvd_right h2 (g : ℤ)) (dvd_sub (hb r hr) (hb r' hr'))
      have e1 : (g : ℤ) * (b r - b r') - (g * b r - r - (g * b r' - r')) = r - r' := by ring
      rwa [e1] at h4
    have h5 := (hR r hr).2.1
    have h6 := (hR r' hr').2.1
    have h7 : |r - r'| < u := by
      have h8 := abs_sub r r'
      omega
    have h9 := hsmall (r - r') h3 h7
    omega
  have hval : ∀ r, (b r : ℝ) / u = (ξ r : ℝ) / u + ((b r / (u : ℤ) : ℤ) : ℝ) := by
    intro r
    have h4 : (ξ r : ℤ) + u * (b r / (u : ℤ)) = b r := by
      rw [hξz, add_comm]; exact Int.mul_ediv_add_emod (b r) u
    have h3 : ((ξ r : ℕ) : ℝ) + (u : ℝ) * ((b r / (u : ℤ) : ℤ) : ℝ) = (b r : ℝ) := by
      exact_mod_cast h4
    rw [← h3]
    field_simp
  set term : ℕ → ℝ := fun k => G u Y Z k * (H M ((k : ℝ) * v / u) / H M 0) with hterm
  have hH0 : 0 < H M 0 := H_at_zero_pos M hM
  have hnn : ∀ k, 0 ≤ term k := by
    intro k
    simp only [hterm]
    refine mul_nonneg ?_ (div_nonneg (H_nonneg _ _) hH0.le)
    unfold G
    exact div_nonneg (mul_nonneg (power_nonneg _ _ _) (power_nonneg _ _ _)) (by positivity)
  have h00 : term 0 = 1 := by
    simp only [hterm, G, power_zero, Nat.cast_zero, zero_mul, zero_div]
    have hYc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hY.card_pos.ne'
    have hZc : (Z.card : ℝ) ≠ 0 := by exact_mod_cast hZ.card_pos.ne'
    rw [div_self hH0.ne', mul_one, div_self (mul_ne_zero (pow_ne_zero 2 hYc) (pow_ne_zero 2 hZc))]
  have hlow : ∀ r ∈ R,
      (1 - ε) * Complex.normSq (phi Y (unif Y) ((b r : ℝ) / u)) ≤ term (ξ r) := by
    intro r hr
    have hb' : (u : ℤ) ∣ g * (ξ r : ℤ) - r := by
      have h1 : (u : ℤ) ∣ g * (b r % u) - g * b r := by
        rw [← mul_sub]
        refine dvd_mul_of_dvd_right ?_ _
        exact Int.ModEq.dvd (Int.mod_modEq (b r) u).symm
      have h2 := dvd_add h1 (hb r hr)
      rw [hξz]
      have e1 : (g : ℤ) * (b r % u) - g * b r + (g * b r - r) = g * (b r % u) - r := by ring
      rwa [e1] at h2
    have h3 := resonance g u D v M hg hu0 hD hM Z hZ hZg hZs hvg r (ξ r : ℤ) hb'
    have h4 : 1 - ε ≤ Complex.normSq (phi Z (unif Z) ((ξ r : ℝ) / u))
        * (H M ((ξ r : ℝ) * v / u) / H M 0) := by
      have h5 := (hR r hr).2.2
      have h6 : ((ξ r : ℤ) : ℝ) = (ξ r : ℝ) := Int.cast_natCast _
      rw [h6] at h3
      linarith
    have h7 : phi Y (unif Y) ((b r : ℝ) / u) = phi Y (unif Y) ((ξ r : ℝ) / u) := by
      rw [hval r, phi_shift]
    simp only [hterm]
    rw [kappaD_term, h7, mul_comm (1 - ε)]
    exact mul_le_mul_of_nonneg_left h4 (Complex.normSq_nonneg _)
  have hsub : insert 0 (R.image ξ) ⊆ range u := by
    intro k hk
    rcases mem_insert.1 hk with rfl | hk
    · exact mem_range.2 hu0
    · obtain ⟨r, _, rfl⟩ := mem_image.1 hk
      exact mem_range.2 (hξlt r)
  have h0mem : (0 : ℕ) ∉ R.image ξ := by
    intro h
    obtain ⟨r, hr, h'⟩ := mem_image.1 h
    exact hξ0 r hr h'
  have hfin : 1 + ∑ r ∈ R, term (ξ r) ≤ kappaD M u v Y Z := by
    unfold kappaD
    refine le_trans (le_of_eq ?_) (sum_le_sum_of_subset_of_nonneg hsub fun k _ _ => hnn k)
    rw [sum_insert h0mem, sum_image hinj]
    show 1 + ∑ r ∈ R, term (ξ r) = term 0 + ∑ r ∈ R, term (ξ r)
    rw [h00]
  have h10 := sum_le_sum hlow
  rw [← mul_sum] at h10
  linarith


/-! ## The range claim from short bases -/

open TwoPrimesClaims TwoPrimesShortBasis Filter Matrix

/-- A short basis at the radius parameter `D` for digit levels `r`, `s`, with column sums at most
`ρ` times the digit ranges.  These are the hypotheses of the short-basis proposition. -/
def HasBasis (p q D r s : ℕ) (ρ : ℝ) : Prop :=
  ∃ (h : ℕ) (base num : Fin h → ℕ), (Function.Injective fun j => (base j, num j)) ∧
    (∀ j, base j = p ∨ base j = q) ∧ (∀ j, 1 ≤ num j) ∧ (∀ j, base j = q → num j ≤ s) ∧
    (∀ j, base j = p → num j ≤ r) ∧ (∀ j, 1 ≤ base j ^ (2 * num j - 1) / D) ∧
    (∃ j, base j = p) ∧ ∃ B : Matrix (Fin h) (Fin h) ℤ, B.det ≠ 0 ∧
      (∀ i, (q : ℤ) ^ (s ^ 2) ∣ ∑ j, B i j * (base j : ℤ) ^ ((num j - 1) ^ 2)) ∧
      ∀ j, ((∑ i, |B i j| : ℤ) : ℝ) ≤ ρ * (2 * ((base j ^ (2 * num j - 1) / D : ℕ) : ℝ) + 1)

/-- **The range claim from short bases.** -/
theorem claimA_of_short_bases {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (hpq : Nat.Coprime p q)
    {x σ : ℝ} (hx : 0 < x) (hσ0 : 0 ≤ σ) (hσ1 : σ < 1)
    (h : ∀ ω : ℝ, 0 < ω → ∃ D1 : ℝ, ∀ D0 : ℝ, D1 ≤ D0 → ∃ D r s : ℕ, D0 ≤ (D : ℝ) ∧
      (D : ℝ) ≤ D0 ^ (1 + ω) ∧ log ((p : ℝ) ^ (r ^ 2)) ≤ (x + ω) * log D ^ 2 ∧
      2 * p ^ (r ^ 2) < q ^ ((s + 1) ^ 2) ∧ HasBasis p q D r s ((D : ℝ) ^ (σ + ω)))
    (B : ℝ) (hB : x / (1 - σ) ^ 2 < B) : ClaimA p q B := by
  have h1σ : 0 < 1 - σ := by linarith
  set κ : ℝ := 1 / (1 - σ) with hκ
  have hκ0 : 0 < κ := by rw [hκ]; positivity
  -- the slack
  have hcont : ContinuousAt (fun ζ : ℝ => (x + ζ) * (1 + ζ) ^ 2 * (κ + ζ) ^ 2) 0 := by
    fun_prop
  have h0 : (fun ζ : ℝ => (x + ζ) * (1 + ζ) ^ 2 * (κ + ζ) ^ 2) 0 < B := by
    have e : (x + 0) * (1 + 0) ^ 2 * (κ + 0) ^ 2 = x / (1 - σ) ^ 2 := by
      rw [hκ, add_zero, add_zero, add_zero, one_pow, mul_one, div_pow, one_pow, mul_one_div]
    exact e.trans_lt hB
  obtain ⟨d, hd0, hd⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually_lt_const h0)
  set ζ : ℝ := min (d / 2) 1 with hζ
  have hζ0 : 0 < ζ := lt_min (by linarith) one_pos
  have hζB : (x + ζ) * (1 + ζ) ^ 2 * (κ + ζ) ^ 2 < B := by
    refine hd ?_
    rw [Real.dist_eq, sub_zero, abs_of_pos hζ0]
    exact lt_of_le_of_lt (min_le_left _ _) (by linarith)
  set ω : ℝ := min ζ (min (ζ * (1 - σ) ^ 2 / 4) ((1 - σ) / 4)) with hω
  have hω0 : 0 < ω := lt_min hζ0 (lt_min (by positivity) (by positivity))
  have hωζ : ω ≤ ζ := min_le_left _ _
  have hω1 : ω ≤ ζ * (1 - σ) ^ 2 / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hω2 : ω ≤ (1 - σ) / 4 := (min_le_right _ _).trans (min_le_right _ _)
  set τ : ℝ := ζ * (1 - σ) / 2 with hτ
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  have hexpo : 1 + τ ≤ (κ + ζ) * (1 - σ - ω) := by
    have h1 : ω / (1 - σ) ≤ ζ * (1 - σ) / 4 := by
      rw [div_le_iff₀ h1σ]; linear_combination hω1
    have hζ1 : ζ ≤ 1 := min_le_right _ _
    have h2 : ζ * ω ≤ ζ * ((1 - σ) / 4) := mul_le_mul_of_nonneg_left hω2 hζ0.le
    have h3 : (κ + ζ) * (1 - σ - ω) = 1 - ω / (1 - σ) + ζ * (1 - σ) - ζ * ω := by
      rw [hκ]; field_simp; ring
    rw [h3, hτ]
    linarith
  obtain ⟨D1, hD1⟩ := h ω hω0
  -- the small radius
  set M : ℝ := max (max D1 ((p : ℝ) ^ 5)) 1 with hM
  have hM1 : 1 ≤ M := le_max_right _ _
  have hM0 : 0 < M := by linarith
  set ε0 : ℝ := min (min (1 / 2) (M⁻¹ ^ ((κ + ζ)⁻¹))) ((1 / 4) ^ (τ⁻¹)) with hε0
  have hκζ : 0 < κ + ζ := by linarith
  have hε00 : 0 < ε0 :=
    lt_min (lt_min (by norm_num) (rpow_pos_of_pos (inv_pos.2 hM0) _))
      (rpow_pos_of_pos (by norm_num) _)
  refine ⟨1 / 5, by norm_num, ε0, hε00, ?_⟩
  intro ε hε hεlt
  have hεhalf : ε ≤ 1 / 2 := le_of_lt (hεlt.trans_le ((min_le_left _ _).trans (min_le_left _ _)))
  have hε1 : ε < 1 := by linarith
  have hεM : ε ≤ M⁻¹ ^ ((κ + ζ)⁻¹) :=
    le_of_lt (hεlt.trans_le ((min_le_left _ _).trans (min_le_right _ _)))
  have hετ : ε ^ τ ≤ 1 / 4 := by
    have h1 : ε ≤ (1 / 4 : ℝ) ^ (τ⁻¹) := le_of_lt (hεlt.trans_le (min_le_right _ _))
    have h2 := rpow_le_rpow hε.le h1 hτ0.le
    rwa [rpow_inv_rpow (by norm_num) hτ0.ne'] at h2
  set D0 : ℝ := ε ^ (-(κ + ζ)) with hD0
  have hD00 : 0 < D0 := rpow_pos_of_pos hε _
  have hMD0 : M ≤ D0 := by
    have h1 := rpow_le_rpow hε.le hεM hκζ.le
    rw [rpow_inv_rpow (inv_nonneg.2 hM0.le) hκζ.ne'] at h1
    rw [hD0, rpow_neg hε.le]
    have h2 := inv_anti₀ (rpow_pos_of_pos hε _) h1
    rwa [inv_inv] at h2
  obtain ⟨D, r, s, hDlo, hDhi, hpr, hq2, hbas⟩ :=
    hD1 D0 (le_trans (le_max_left _ _) ((le_max_left _ _).trans hMD0))
  have hD01 : 1 ≤ D0 := hM1.trans hMD0
  have hDr1 : (1 : ℝ) ≤ D := hD01.trans hDlo
  have hDr0 : (0 : ℝ) < D := by linarith
  have hDnat : 1 ≤ D := by exact_mod_cast hDr1
  have hp5 : p ^ 5 ≤ D := by
    have : (p : ℝ) ^ 5 ≤ D := le_trans (le_max_right _ _) ((le_max_left _ _).trans
      (hMD0.trans hDlo))
    exact_mod_cast this
  set ρ : ℝ := (D : ℝ) ^ (σ + ω) with hρ
  have hρ0 : 0 < ρ := rpow_pos_of_pos hDr0 _
  have hρ1 : 1 ≤ ρ := one_le_rpow hDr1 (by linarith)
  have hrad : 3 * ρ / D ≤ ε := by
    have h1 : ρ / D = (D : ℝ) ^ (-(1 - σ - ω)) := by
      rw [hρ, div_eq_mul_inv, ← rpow_neg_one, ← rpow_add hDr0]
      congr 1
      ring
    have h2 : (D : ℝ) ^ (-(1 - σ - ω)) ≤ D0 ^ (-(1 - σ - ω)) :=
      rpow_le_rpow_of_nonpos hD00 hDlo (by linarith)
    have h3 : D0 ^ (-(1 - σ - ω)) = ε ^ ((κ + ζ) * (1 - σ - ω)) := by
      rw [hD0, ← rpow_mul hε.le]
      congr 1
      ring
    have h4 : ε ^ ((κ + ζ) * (1 - σ - ω)) ≤ ε ^ (1 + τ) :=
      rpow_le_rpow_of_exponent_ge hε hε1.le hexpo
    have h5 : ε ^ (1 + τ) = ε * ε ^ τ := by rw [rpow_add hε, rpow_one]
    have h6 : ρ / D ≤ ε * (1 / 4) := by
      rw [h1]
      refine h2.trans ?_
      rw [h3]
      exact h4.trans (h5.le.trans (mul_le_mul_of_nonneg_left hετ hε.le))
    rw [mul_div_assoc]
    linarith
  set Hh : ℝ := 3 * ρ * (p : ℝ) ^ (r ^ 2) / D with hHh
  have hpr0 : (0 : ℝ) < (p : ℝ) ^ (r ^ 2) := by positivity
  obtain ⟨hh, base, num, hinj, hbase, hnum, hnq, hnp, hJ, ⟨j0, hj0⟩, Bm, hdet, hrow, hcol⟩ := hbas
  -- the height is large
  have hHbig : 5 / 2 ≤ Hh := by
    have h1 := hJ j0
    rw [hj0] at h1
    have h2 : D ≤ p ^ (2 * num j0 - 1) := by
      have := (Nat.one_le_div_iff (by omega : 0 < D)).1 h1
      exact this
    have h3 : 5 ≤ 2 * num j0 - 1 := by
      have h4 : p ^ 5 ≤ p ^ (2 * num j0 - 1) := hp5.trans h2
      exact (Nat.pow_le_pow_iff_right (by omega : 1 < p)).1 h4
    have h5 : num j0 ≤ r := hnp j0 hj0
    have h6 : D * p ≤ p ^ (r ^ 2) := by
      have h7 : p ^ (2 * num j0 - 1) * p ≤ p ^ (r ^ 2) := by
        rw [← pow_succ]
        refine Nat.pow_le_pow_right (by omega) ?_
        have h8 : 3 ≤ r := by omega
        have h9 : 2 * num j0 - 1 + 1 ≤ 2 * r := by omega
        exact h9.trans (by rw [sq]; exact Nat.mul_le_mul_right r (by omega))
      exact (Nat.mul_le_mul_right p h2).trans h7
    have h10 : (D : ℝ) * 2 ≤ (p : ℝ) ^ (r ^ 2) := by
      have : D * 2 ≤ p ^ (r ^ 2) := (Nat.mul_le_mul_left D hp).trans h6
      exact_mod_cast this
    have h11 : (2 : ℝ) ≤ (p : ℝ) ^ (r ^ 2) / D := by
      rw [le_div_iff₀ hDr0]; linarith
    have h12 : Hh = 3 * ρ * ((p : ℝ) ^ (r ^ 2) / D) := by rw [hHh]; ring
    rw [h12]
    have h13 := mul_le_mul (mul_le_mul_of_nonneg_left hρ1 (by norm_num : (0 : ℝ) ≤ 3)) h11
      (by norm_num) (by positivity)
    linarith
  refine ⟨2 * Hh, by norm_num; linarith, ?_, ?_⟩
  · -- the size of the height
    have hlogD : log D ≤ (1 + ω) * ((κ + ζ) * log (1 / ε)) := by
      have h1 := log_le_log hDr0 hDhi
      rw [log_rpow hD00] at h1
      have h2 : log D0 = (κ + ζ) * log (1 / ε) := by
        rw [hD0, log_rpow hε, one_div, log_inv]; ring
      rwa [h2] at h1
    have hlogD0 : 0 ≤ log D := log_nonneg hDr1
    have hL : 0 ≤ log (1 / ε) := log_nonneg (by rw [le_div_iff₀ hε]; linarith)
    have h3 : 2 * Hh ≤ (p : ℝ) ^ (r ^ 2) := by
      have h4 : 6 * ρ / D ≤ 1 := by
        have e : 6 * ρ / D = 2 * (3 * ρ / D) := by ring
        linarith
      have e : 2 * Hh = (6 * ρ / D) * (p : ℝ) ^ (r ^ 2) := by rw [hHh]; ring
      rw [e]
      exact mul_le_of_le_one_left hpr0.le h4
    have h5 : log ((p : ℝ) ^ (r ^ 2)) ≤ B * log (1 / ε) ^ 2 := by
      refine hpr.trans ?_
      have h6 : log D ^ 2 ≤ ((1 + ω) * ((κ + ζ) * log (1 / ε))) ^ 2 :=
        pow_le_pow_left₀ hlogD0 hlogD 2
      have h7 : (x + ω) * (1 + ω) ^ 2 * (κ + ζ) ^ 2 ≤ B := by
        refine le_trans (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)) hζB.le
        exact mul_le_mul (by linarith) (pow_le_pow_left₀ (by linarith) (by linarith) 2)
          (sq_nonneg _) (by linarith)
      calc (x + ω) * log D ^ 2 ≤ (x + ω) * ((1 + ω) * ((κ + ζ) * log (1 / ε))) ^ 2 :=
            mul_le_mul_of_nonneg_left h6 (by linarith)
        _ = ((x + ω) * (1 + ω) ^ 2 * (κ + ζ) ^ 2) * log (1 / ε) ^ 2 := by ring
        _ ≤ B * log (1 / ε) ^ 2 := mul_le_mul_of_nonneg_right h7 (sq_nonneg _)
    refine h3.trans ?_
    have h8 := exp_le_exp.2 h5
    rwa [exp_log hpr0] at h8
  · intro t ht
    have ht' : |(t : ℝ)| ≤ Hh / 2 := by linarith
    have hqr : 2 * Hh < 3 * ρ * (q : ℝ) ^ ((s + 1) ^ 2) / D := by
      have h1 : (2 : ℝ) * (p : ℝ) ^ (r ^ 2) < (q : ℝ) ^ ((s + 1) ^ 2) := by exact_mod_cast hq2
      have e : 2 * Hh = 3 * ρ * (2 * (p : ℝ) ^ (r ^ 2)) / D := by rw [hHh]; ring
      rw [e]
      exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left h1 (by positivity)) hDr0
    have ha : |(t : ℝ)| + 3 * ρ * (p : ℝ) ^ (r ^ 2) / D
        < 3 * ρ * (q : ℝ) ^ ((s + 1) ^ 2) / D := by
      rw [← hHh]
      linarith
    obtain ⟨k, hk1, hk2, hk3⟩ := witness_of_short_basis hp hq hpq hDnat hρ0 base num hinj hbase
      hnum hnq hnp hJ ⟨j0, hj0⟩ Bm hdet hrow hcol t ha
    rw [← hHh] at hk1
    refine ⟨k, ?_, ?_, ?_⟩
    · have h1 : (k : ℝ) = ((k - t : ℤ) : ℝ) + (t : ℝ) := by push_cast; ring
      have h2 := abs_add_le (((k - t : ℤ) : ℝ)) (t : ℝ)
      rw [← h1] at h2
      linarith
    · exact fun n => lt_of_lt_of_le (hk2 n) hrad
    · exact fun n => lt_of_lt_of_le (hk3 n) hrad

/-! ## Short matrices: the dual gap and the determinant -/

/-- **Short matrices force a dual gap.** -/
theorem dual_gap_of_short {h : ℕ} (u : ℕ) (hu : 0 < u) (w : Fin h → ℤ)
    (B : Matrix (Fin h) (Fin h) ℤ) (hdet : B.det ≠ 0)
    (hrow : ∀ i, (u : ℤ) ∣ ∑ j, B i j * w j) {ρ : ℝ} (N : Fin h → ℝ)
    (hcol : ∀ j, ∑ i, |(B i j : ℝ)| ≤ ρ * N j)
    (b : ℤ) (m : Fin h → ℤ) (y : Fin h → ℝ) (hy : ∀ j, y j = (b : ℝ) * w j / u + m j)
    (hy0 : y ≠ 0) : 1 ≤ ρ ^ 2 * h * ∑ j, (N j * y j) ^ 2 := by
  have hur : (u : ℝ) ≠ 0 := by exact_mod_cast hu.ne'
  set M : Matrix (Fin h) (Fin h) ℝ := B.map (Int.castRingHom ℝ) with hM
  have hMdet : IsUnit M.det := by
    have e : M.det = ((B.det : ℤ) : ℝ) := ((Int.castRingHom ℝ).map_det B).symm
    rw [e, isUnit_iff_ne_zero]
    exact_mod_cast hdet
  have hint : ∀ i, ∃ n : ℤ, ∑ j, (B i j : ℝ) * y j = n := by
    intro i
    obtain ⟨k, hk⟩ := hrow i
    refine ⟨b * k + ∑ j, B i j * m j, ?_⟩
    have h1 : ∑ j, (B i j : ℝ) * w j = (u : ℝ) * k := by exact_mod_cast hk
    have h2 : ∑ j, (B i j : ℝ) * y j
        = (b : ℝ) / u * ∑ j, (B i j : ℝ) * w j + ∑ j, (B i j : ℝ) * m j := by
      rw [mul_sum, ← sum_add_distrib]
      exact sum_congr rfl fun j _ => by rw [hy]; ring
    rw [h2, h1]
    push_cast
    field_simp
  have hne : ∃ i, ∑ j, (B i j : ℝ) * y j ≠ 0 := by
    by_contra hc
    push Not at hc
    apply hy0
    have h1 : M *ᵥ y = 0 := by
      funext i
      exact hc i
    have h2 := congrArg (fun z => M⁻¹ *ᵥ z) h1
    simpa [mulVec_mulVec, nonsing_inv_mul _ hMdet] using h2
  obtain ⟨i, hi⟩ := hne
  obtain ⟨n, hn⟩ := hint i
  have h1 : (1 : ℝ) ≤ |∑ j, (B i j : ℝ) * y j| := by
    rw [hn] at hi ⊢
    have : n ≠ 0 := by exact_mod_cast hi
    exact_mod_cast Int.one_le_abs this
  have h2 : |∑ j, (B i j : ℝ) * y j| ≤ ρ * ∑ j, N j * |y j| := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    rw [mul_sum]
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul, ← mul_assoc]
    refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
    refine le_trans ?_ (hcol j)
    exact single_le_sum (f := fun i => |(B i j : ℝ)|) (fun _ _ => abs_nonneg _) (mem_univ i)
  have h3 : (∑ j, N j * |y j|) ^ 2 ≤ h * ∑ j, (N j * y j) ^ 2 := by
    have h4 := sq_sum_le_card_mul_sum_sq (s := univ) (f := fun j => N j * |y j|)
    rw [card_univ, Fintype.card_fin] at h4
    refine h4.trans (le_of_eq ?_)
    exact congrArg _ (sum_congr rfl fun j _ => by rw [mul_pow, mul_pow, sq_abs])
  have h5 : 1 ≤ ρ * ∑ j, N j * |y j| := h1.trans h2
  have h6 : (1 : ℝ) ≤ (ρ * ∑ j, N j * |y j|) ^ 2 := one_le_pow₀ h5
  rw [mul_pow] at h6
  refine h6.trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left h3 (sq_nonneg _)

/-- **What a short matrix must pay**: `u` divides the determinant, which is at most the product of
the column sums. -/
theorem modulus_le_prod_columns {h : ℕ} (u : ℕ) (w : Fin h → ℤ) (B : Matrix (Fin h) (Fin h) ℤ)
    (hdet : B.det ≠ 0) (hrow : ∀ i, (u : ℤ) ∣ ∑ j, B i j * w j) (j0 : Fin h)
    (hunit : IsCoprime (w j0) (u : ℤ)) : (u : ℤ) ≤ ∏ j, ∑ i, |B i j| := by
  have h1 : (u : ℤ) ∣ B.det := by
    have h2 : (u : ℤ) ∣ B.det * w j0 := by
      have h3 : B.adjugate *ᵥ (B *ᵥ w) = B.det • w := by
        rw [mulVec_mulVec, adjugate_mul, smul_mulVec, one_mulVec]
      have h4 := congrFun h3 j0
      rw [Pi.smul_apply, smul_eq_mul] at h4
      rw [← h4]
      show (u : ℤ) ∣ ∑ i, B.adjugate j0 i * (B *ᵥ w) i
      exact dvd_sum fun i _ => dvd_mul_of_dvd_right (hrow i) _
    exact hunit.symm.dvd_of_dvd_mul_right h2
  have h5 : (u : ℤ) ≤ |B.det| := Int.le_of_dvd (abs_pos.2 hdet) ((dvd_abs _ _).2 h1)
  refine h5.trans ?_
  rw [det_apply]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h6 : ∀ σ : Equiv.Perm (Fin h), |Equiv.Perm.sign σ • ∏ i, B (σ i) i| = ∏ i, |B (σ i) i| := by
    intro σ
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hs | hs <;>
      simp [hs, abs_prod, Units.smul_def]
  simp_rw [h6]
  rw [prod_univ_sum]
  have h7 : ∑ σ : Equiv.Perm (Fin h), ∏ i, |B (σ i) i|
      = ∑ f ∈ (univ : Finset (Equiv.Perm (Fin h))).image (fun σ : Equiv.Perm (Fin h) => ⇑σ),
          ∏ i, |B (f i) i| := by
    rw [sum_image]
    exact fun a _ b _ hab => Equiv.coe_fn_injective hab
  rw [h7]
  refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => prod_nonneg fun _ _ => abs_nonneg _
  intro f _
  exact Fintype.mem_piFinset.2 fun _ => mem_univ _

/-! ## The kernel inside the certificate -/

/-- The factor of one coordinate of the box. -/
noncomputable def fac (Q : ℕ) (w a : ℤ) (N b : ℕ) : ℝ :=
  Complex.normSq (∑ x ∈ Ico a (a + N), TwoPrimesFormula.e ((b : ℝ) * ((w : ℝ) * x) / Q))
    / (N : ℝ) ^ 2

lemma e_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    TwoPrimesFormula.e (∑ i ∈ s, f i) = ∏ i ∈ s, TwoPrimesFormula.e (f i) := by
  unfold TwoPrimesFormula.e
  rw [← Complex.exp_sum]
  congr 1
  push_cast
  rw [mul_sum, sum_mul]

/-- The coefficient of the box is the product of the coordinate factors. -/
lemma coeff_eq_prod {h : ℕ} (T : TwoPrimesBox.Data h) (a : Fin h → ℤ) (N : Fin h → ℕ) (b : ℕ) :
    T.coeff a N b = ∏ j, fac T.Q (T.w j) (a j) (N j) b := by
  have h1 : ∑ z ∈ TwoPrimesBox.Data.box a N, TwoPrimesFormula.e ((b : ℝ) * T.res z / T.Q)
      = ∏ j, ∑ x ∈ Ico (a j) (a j + N j),
          TwoPrimesFormula.e ((b : ℝ) * ((T.w j : ℝ) * x) / T.Q) := by
    unfold TwoPrimesBox.Data.box
    rw [prod_univ_sum]
    refine sum_congr rfl fun z _ => ?_
    rw [← e_sum]
    congr 1
    unfold TwoPrimesBox.Data.res
    push_cast
    rw [mul_sum, sum_div]
  unfold TwoPrimesBox.Data.coeff fac
  rw [h1, map_prod, prod_div_distrib, Nat.cast_prod, prod_pow]

/-- **The kernel inside the certificate**: the further coordinate has `j` values and the weight of
the last column of the matrix. -/
theorem top_bound {h : ℕ} (T : TwoPrimesBox.Data (h + 1)) (a : Fin h → ℤ) (N : Fin h → ℕ)
    (hN : ∀ i, 1 ≤ N i) (j : ℕ) (hj : 1 ≤ j) (Gf : ℕ → ℝ)
    (hG : ∀ b ∈ Ico 1 T.Q, Gf b ≤ ∏ i : Fin h, fac T.Q (T.w i.castSucc) (a i) (N i) b) :
    ∑ b ∈ Ico 1 T.Q, Gf b * fac T.Q (T.w (Fin.last h)) 0 j b
      ≤ ((∏ i : Fin h, ((N i : ℝ) - 1 + T.r i.castSucc) / N i)
            * (1 + (T.r (Fin.last h) - 1) / j) - 1)
          * (1 - (∏ i : Fin h, max ((N i : ℝ) + 1 - T.r i.castSucc) 0 / N i)
            * max (1 - (T.r (Fin.last h) - 1) / j) 0) := by
  have hjr : (0 : ℝ) < j := by exact_mod_cast hj
  set N' : Fin (h + 1) → ℕ := Fin.snoc N j with hN'
  set a' : Fin (h + 1) → ℤ := Fin.snoc a 0 with ha'
  have hN1 : ∀ i, 1 ≤ N' i := by
    intro i
    induction i using Fin.lastCases with
    | last => simpa [hN'] using hj
    | cast i => simpa [hN'] using hN i
  have hbox := T.box_energy a' N' hN1
  have hU : T.U N' = (∏ i : Fin h, ((N i : ℝ) - 1 + T.r i.castSucc) / N i)
      * (1 + (T.r (Fin.last h) - 1) / j) := by
    unfold TwoPrimesBox.Data.U
    rw [Fin.prod_univ_castSucc]
    congr 1
    · exact prod_congr rfl fun i _ => by simp [hN']
    · simp only [hN', Fin.snoc_last]
      field_simp
      ring
  have hL : T.L N' = (∏ i : Fin h, max ((N i : ℝ) + 1 - T.r i.castSucc) 0 / N i)
      * max (1 - (T.r (Fin.last h) - 1) / j) 0 := by
    unfold TwoPrimesBox.Data.L
    rw [Fin.prod_univ_castSucc]
    congr 1
    · exact prod_congr rfl fun i _ => by simp [hN']
    · simp only [hN', Fin.snoc_last]
      have e1 : (1 - (T.r (Fin.last h) - 1) / j) = ((j : ℝ) + 1 - T.r (Fin.last h)) / j := by
        field_simp
        ring
      rw [e1, ← max_div_div_right hjr.le, zero_div]
  rw [hU, hL] at hbox
  refine le_trans (sum_le_sum fun b hb => ?_) hbox
  rw [coeff_eq_prod, Fin.prod_univ_castSucc]
  simp only [hN', ha', Fin.snoc_castSucc, Fin.snoc_last]
  refine mul_le_mul_of_nonneg_right (hG b hb) ?_
  unfold fac
  exact div_nonneg (Complex.normSq_nonneg _) (sq_nonneg _)

/-- The bound of the certificate does not increase with the number `j`. -/
theorem E_antitone {U L α j j' : ℝ} (hU : 1 ≤ U) (hL0 : 0 ≤ L) (hL1 : L ≤ 1) (hα : 0 ≤ α)
    (hj : 0 < j) (hjj : j ≤ j') :
    (U * (1 + α / j') - 1) * (1 - L * max (1 - α / j') 0)
      ≤ (U * (1 + α / j) - 1) * (1 - L * max (1 - α / j) 0) := by
  have hj' : 0 < j' := hj.trans_le hjj
  have h1 : α / j' ≤ α / j := div_le_div_of_nonneg_left hα hj hjj
  have h0 : 0 ≤ α / j' := div_nonneg hα hj'.le
  have h2 : max (1 - α / j) 0 ≤ max (1 - α / j') 0 := max_le_max (by linarith) le_rfl
  have h3 : max (1 - α / j') 0 ≤ 1 := max_le (by linarith) zero_le_one
  refine mul_le_mul (sub_le_sub_right (mul_le_mul_of_nonneg_left (by linarith) (by linarith)) 1)
    (sub_le_sub_left (mul_le_mul_of_nonneg_left h2 hL0) 1) ?_ ?_
  · have h4 : L * max (1 - α / j') 0 ≤ 1 * 1 :=
      mul_le_mul hL1 h3 (le_max_right _ _) zero_le_one
    linarith
  · have h5 : (1 : ℝ) * 1 ≤ U * (1 + α / j) :=
      mul_le_mul hU (by linarith) zero_le_one (by linarith)
    linarith

/-- The averaged quantity with `j` consecutive multiples of `v`. -/
noncomputable def kappaTop (u v : ℕ) (Y Z : Finset ℤ) (j : ℕ) : ℝ :=
  ∑ ξ ∈ range u, G u Y Z ξ * (TwoPrimesFormula.F j ((ξ : ℝ) * v / u) / (j : ℝ) ^ 2)

/-- **The mixture identity** for the weighted sum. -/
theorem kappaD_mixture (M u v : ℕ) (hM : 1 ≤ M) (Y Z : Finset ℤ) :
    kappaD M u v Y Z * H M 0
      = 2 * (∑ j ∈ range M, (j : ℝ) ^ 2 * kappaTop u v Y Z j)
        + (M : ℝ) ^ 2 * kappaTop u v Y Z M := by
  have hH0 : H M 0 ≠ 0 := (H_at_zero_pos M hM).ne'
  have hterm : ∀ j : ℕ, (j : ℝ) ^ 2 * kappaTop u v Y Z j
      = ∑ ξ ∈ range u, G u Y Z ξ * TwoPrimesFormula.F j ((ξ : ℝ) * v / u) := by
    intro j
    unfold kappaTop
    rw [mul_sum]
    refine sum_congr rfl fun ξ _ => ?_
    rcases Nat.eq_zero_or_pos j with hj | hj
    · subst hj
      simp [TwoPrimesFormula.F]
    · have : (j : ℝ) ≠ 0 := by exact_mod_cast hj.ne'
      field_simp
  rw [sum_congr rfl fun j _ => hterm j, hterm M]
  unfold kappaD
  rw [sum_mul, sum_comm, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun ξ _ => ?_
  rw [mul_assoc, div_mul_cancel₀ _ hH0, H_eq, ← mul_sum]
  ring


/-! ## The two statements in the form of the article -/

lemma normSq_phi_unif_le_one (Z : Finset ℤ) (θ : ℝ) : Complex.normSq (phi Z (unif Z) θ) ≤ 1 := by
  have h : ‖phi Z (unif Z) θ‖ ≤ 1 := by
    unfold phi unif
    refine (norm_sum_le _ _).trans ?_
    have h' : ∀ y ∈ Z, ‖(((Z.card : ℝ)⁻¹ : ℝ) : ℂ) * TwoPrimesFormula.e (θ * y)‖
        = (Z.card : ℝ)⁻¹ := by
      intro y _
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ (Z.card : ℝ)⁻¹)]
      unfold TwoPrimesFormula.e
      rw [Complex.norm_exp_ofReal_mul_I, mul_one]
    rw [sum_congr rfl h', sum_const, nsmul_eq_mul]
    rcases Z.eq_empty_or_nonempty with rfl | hZ
    · simp
    have hZc : (0 : ℝ) < Z.card := by exact_mod_cast hZ.card_pos
    rw [mul_inv_cancel₀ hZc.ne']
  rw [Complex.normSq_eq_norm_sq]
  exact pow_le_one₀ (norm_nonneg _) h

/-- **The band, with the other digit set and the kernel.** -/
theorem band_weighted (u g D M v : ℕ) (hg : 2 ≤ g) (hgu : g < u) (hD : 1 ≤ D) (hM : 1 ≤ M)
    (hco : Nat.Coprime g u) (Y Z : Finset ℤ) (hY : Y.Nonempty)
    (hYs : ∀ y ∈ Y, (D : ℤ) * |y| ≤ u)
    (R : Finset ℤ) (hR : ∀ r ∈ R, r ≠ 0 ∧ -(g : ℤ) < 2 * r ∧ 2 * r ≤ g)
    (b : ℤ → ℕ) (hb : ∀ r ∈ R, (u : ℤ) ∣ g * (b r : ℤ) - r) :
    ∑ r ∈ R, G u Y Z (b r) * (H M ((b r : ℝ) * v / u) / H M 0)
      ≤ (sqrt (∑ k ∈ Ico 1 g, Complex.normSq (phi Y (unif Y) ((k : ℝ) / g)))
        + (exp (π / D) - 1)
          * sqrt (1 + ∑ k ∈ Ico 1 g, Complex.normSq (phi Y (unif Y) ((k : ℝ) / g)))) ^ 2 := by
  refine le_trans (sum_le_sum fun r _ => ?_)
    (band u g D hg hgu hD hco Y hY hYs R hR (fun r => (b r : ℤ)) hb)
  have hH0 : 0 < H M 0 := H_at_zero_pos M hM
  rw [kappaD_term, Int.cast_natCast]
  refine mul_le_of_le_one_right (Complex.normSq_nonneg _) ?_
  exact (mul_le_of_le_one_left (div_nonneg (H_nonneg _ _) hH0.le)
    (normSq_phi_unif_le_one _ _)).trans ((div_le_one hH0).2 (H_le_at_zero _ _))

lemma F_eq_normSq (j : ℕ) (θ : ℝ) :
    TwoPrimesFormula.F j θ = Complex.normSq (∑ l ∈ range j, TwoPrimesFormula.e ((l : ℝ) * θ)) := by
  have h := normSq_sum_e ((range j).image fun l : ℕ => (l : ℤ)) (fun _ => (1 : ℝ))
    (fun y => (y : ℝ) * θ)
  have hinj : Set.InjOn (fun l : ℕ => (l : ℤ)) (range j) :=
    fun a _ b _ hab => Int.ofNat_inj.1 hab
  simp only [Complex.ofReal_one, one_mul, sum_image hinj, Int.cast_natCast] at h
  rw [h]
  unfold TwoPrimesFormula.F c
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  congr 1
  push_cast
  ring

lemma fac_eq_F (Q : ℕ) (w : ℤ) (j b : ℕ) :
    fac Q w 0 j b = TwoPrimesFormula.F j ((b : ℝ) * w / Q) / (j : ℝ) ^ 2 := by
  unfold fac
  rw [F_eq_normSq]
  congr 2
  have h : Ico (0 : ℤ) (0 + j) = (range j).image fun l : ℕ => (l : ℤ) := by
    ext x
    simp only [mem_Ico, mem_image, mem_range, zero_add]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨x.toNat, by omega, by omega⟩
    · rintro ⟨l, h1, rfl⟩
      omega
  rw [h, sum_image fun a _ b _ hab => Int.ofNat_inj.1 hab]
  refine sum_congr rfl fun l _ => ?_
  congr 1
  push_cast
  ring

lemma G_zero (u : ℕ) (Y Z : Finset ℤ) (hY : Y.Nonempty) (hZ : Z.Nonempty) : G u Y Z 0 = 1 := by
  have hYc : (Y.card : ℝ) ≠ 0 := by exact_mod_cast hY.card_pos.ne'
  have hZc : (Z.card : ℝ) ≠ 0 := by exact_mod_cast hZ.card_pos.ne'
  unfold G
  rw [power_zero, power_zero, div_self (mul_ne_zero (pow_ne_zero 2 hYc) (pow_ne_zero 2 hZc))]

/-- The averaged quantity is at most the collision quantity. -/
theorem kappaTop_le_kappa (u v : ℕ) (Y Z : Finset ℤ) (j : ℕ) :
    kappaTop u v Y Z j ≤ kappa u Y Z := by
  refine sum_le_sum fun ξ _ => mul_le_of_le_one_right ?_ ?_
  · unfold G
    exact div_nonneg (mul_nonneg (power_nonneg _ _ _) (power_nonneg _ _ _)) (by positivity)
  · refine div_le_one_of_le₀ ?_ (sq_nonneg _)
    rw [← F_at_zero]
    exact F_le_at_zero _ _

/-- **The bound for the averaged quantity.** -/
theorem kappaTop_le {h : ℕ} (T : TwoPrimesBox.Data (h + 1)) (v : ℕ)
    (hv : T.w (Fin.last h) = v) (a : Fin h → ℤ) (N : Fin h → ℕ) (hN : ∀ i, 1 ≤ N i)
    (j : ℕ) (hj : 1 ≤ j) (Y Z : Finset ℤ) (hY : Y.Nonempty) (hZ : Z.Nonempty)
    (hG : ∀ b ∈ Ico 1 T.Q,
      G T.Q Y Z b ≤ ∏ i : Fin h, fac T.Q (T.w i.castSucc) (a i) (N i) b) :
    kappaTop T.Q v Y Z j - 1
      ≤ ((∏ i : Fin h, ((N i : ℝ) - 1 + T.r i.castSucc) / N i)
            * (1 + (T.r (Fin.last h) - 1) / j) - 1)
          * (1 - (∏ i : Fin h, max ((N i : ℝ) + 1 - T.r i.castSucc) 0 / N i)
            * max (1 - (T.r (Fin.last h) - 1) / j) 0) := by
  have hjr : (j : ℝ) ≠ 0 := by exact_mod_cast (by omega : j ≠ 0)
  refine le_trans (le_of_eq ?_) (top_bound T a N hN j hj (G T.Q Y Z) hG)
  have h0 : G T.Q Y Z 0
      * (TwoPrimesFormula.F j (((0 : ℕ) : ℝ) * v / T.Q) / (j : ℝ) ^ 2) = 1 := by
    rw [G_zero _ _ _ hY hZ, Nat.cast_zero, zero_mul, zero_div, F_at_zero,
      div_self (pow_ne_zero 2 hjr), one_mul]
  unfold kappaTop
  rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot T.hQ, h0, add_sub_cancel_left, zero_add]
  refine sum_congr rfl fun b _ => ?_
  rw [fac_eq_F, hv, Int.cast_natCast]

end TwoPrimesAdded
