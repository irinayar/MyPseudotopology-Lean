import LeanCheck.ThreePrimesEffMainM31

/-!
# ThreePrimesQuadFormsM36: the quadratic-form hypothesis from two-term bounds

`quadForms_of_feldman` derives `ThreePrimesEffMainM31.QuadForms` from

* `ThreePrimesMainM28.TwoLogForms` (used for the linear case), and
* `FeldmanTwo`: a power lower bound for `log (p i) - φ * log (p j)` when the complex number `φ`
  is a root of an integer quadratic with a nonzero leading coefficient and all coefficients of
  modulus at most `H`.

`FeldmanTwo` is the case of Fel'dman's theorem on linear forms in logarithms with algebraic
coefficients which is used; it is a hypothesis and is not proved here. Passing from the height of
the minimal polynomial to the coefficients of an arbitrary quadratic with root `φ` is also not
formalised.
-/

namespace ThreePrimesQuadFormsM36

open Real

/-- The two-term lower bound with a quadratic algebraic coefficient. -/
def FeldmanTwo (p : Fin 3 → ℕ) : Prop :=
  ∀ i j : Fin 3, i ≠ j → ∃ A : ℕ, ∀ φ : ℂ, ∀ a b c : ℤ, a ≠ 0 →
    ∀ H : ℝ, 2 ≤ H → |(a : ℝ)| ≤ H → |(b : ℝ)| ≤ H → |(c : ℝ)| ≤ H →
      (a : ℂ) * φ ^ 2 + b * φ + c = 0 →
        1 / H ^ A ≤ ‖(log (p i) : ℂ) - φ * (log (p j) : ℂ)‖

/-- A bound for the modulus of a root of `a x² - b x + c` with `a ≠ 0`. -/
lemma root_le {a b c : ℤ} (ha : a ≠ 0) {H : ℝ} (hH : 2 ≤ H) (hb : |(b : ℝ)| ≤ H)
    (hc : |(c : ℝ)| ≤ H) {θ : ℂ} (h : (a : ℂ) * θ ^ 2 - b * θ + c = 0) : ‖θ‖ ≤ H + 1 := by
  by_contra hcon
  have hθ : H + 1 < ‖θ‖ := lt_of_not_ge hcon
  have haR : (1 : ℝ) ≤ ‖(a : ℂ)‖ := by
    rw [Complex.norm_intCast]
    exact_mod_cast Int.one_le_abs ha
  have heq : (a : ℂ) * θ ^ 2 = b * θ - c := by linear_combination h
  have h1 : ‖θ‖ ^ 2 ≤ H * ‖θ‖ + H := by
    calc ‖θ‖ ^ 2 ≤ ‖(a : ℂ)‖ * ‖θ‖ ^ 2 := le_mul_of_one_le_left (sq_nonneg _) haR
      _ = ‖(b : ℂ) * θ - c‖ := by rw [← heq, norm_mul, norm_pow]
      _ ≤ ‖(b : ℂ) * θ‖ + ‖(c : ℂ)‖ := norm_sub_le _ _
      _ ≤ H * ‖θ‖ + H := by
          rw [norm_mul, Complex.norm_intCast, Complex.norm_intCast]
          exact add_le_add (mul_le_mul_of_nonneg_right hb (norm_nonneg _)) hc
  nlinarith

/-- The distance from `α = sqrt (log (p i) / log (p j))` to a root of an integer quadratic. -/
lemma root_dist (p : Fin 3 → ℕ) (hp : ∀ i, 2 ≤ p i) (i j : Fin 3) (A : ℕ)
    (hF : ∀ φ : ℂ, ∀ a b c : ℤ, a ≠ 0 → ∀ H : ℝ, 2 ≤ H → |(a : ℝ)| ≤ H → |(b : ℝ)| ≤ H →
      |(c : ℝ)| ≤ H → (a : ℂ) * φ ^ 2 + b * φ + c = 0 →
        1 / H ^ A ≤ ‖(log (p i) : ℂ) - φ * (log (p j) : ℂ)‖)
    (u v w : ℤ) (hu : u ≠ 0) (H : ℝ) (hH : 2 ≤ H) (huH : |(u : ℝ)| ≤ H)
    (hvH : |(v : ℝ)| ≤ H) (hwH : |(w : ℝ)| ≤ H) (θ : ℂ)
    (hθ : (u : ℂ) * θ ^ 2 - v * θ + w = 0) :
    1 / ((3 : ℝ) ^ A * log (p j) * (sqrt (log (p i) / log (p j)) + 2)) / H ^ (2 * A + 1)
      ≤ ‖(sqrt (log (p i) / log (p j)) : ℂ) - θ‖ := by
  have hli : 0 < log (p i) := log_pos (by exact_mod_cast lt_of_lt_of_le one_lt_two (hp i))
  have hlj : 0 < log (p j) := log_pos (by exact_mod_cast lt_of_lt_of_le one_lt_two (hp j))
  set α : ℝ := sqrt (log (p i) / log (p j)) with hα
  have hα0 : 0 ≤ α := sqrt_nonneg _
  have hα2 : α ^ 2 = log (p i) / log (p j) := by
    rw [hα, sq_sqrt (le_of_lt (div_pos hli hlj))]
  have hH0 : 0 < H := by linarith
  -- the square of the root satisfies an integer quadratic
  have hsq : ((u ^ 2 : ℤ) : ℂ) * (θ ^ 2) ^ 2 + ((2 * u * w - v ^ 2 : ℤ) : ℂ) * (θ ^ 2)
      + ((w ^ 2 : ℤ) : ℂ) = 0 := by
    push_cast
    linear_combination ((u : ℂ) * θ ^ 2 + v * θ + w) * hθ
  have h3 : 2 ≤ 3 * H ^ 2 := by nlinarith
  have hb1 : |((u ^ 2 : ℤ) : ℝ)| ≤ 3 * H ^ 2 := by
    push_cast
    rw [abs_pow]
    have := pow_le_pow_left₀ (abs_nonneg (u : ℝ)) huH 2
    nlinarith
  have hb2 : |((2 * u * w - v ^ 2 : ℤ) : ℝ)| ≤ 3 * H ^ 2 := by
    push_cast
    have h1 : |(2 : ℝ) * u * w| ≤ 2 * H ^ 2 := by
      rw [abs_mul, abs_mul, abs_two]
      have := mul_le_mul huH hwH (abs_nonneg _) (le_of_lt hH0)
      nlinarith
    have h2 : |(v : ℝ) ^ 2| ≤ H ^ 2 := by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hvH 2
    calc |(2 : ℝ) * u * w - (v : ℝ) ^ 2| ≤ |(2 : ℝ) * u * w| + |(v : ℝ) ^ 2| := abs_sub _ _
      _ ≤ 3 * H ^ 2 := by linarith
  have hb3 : |((w ^ 2 : ℤ) : ℝ)| ≤ 3 * H ^ 2 := by
    push_cast
    rw [abs_pow]
    have := pow_le_pow_left₀ (abs_nonneg (w : ℝ)) hwH 2
    nlinarith
  have hlow := hF (θ ^ 2) (u ^ 2) (2 * u * w - v ^ 2) (w ^ 2) (pow_ne_zero 2 hu)
    (3 * H ^ 2) h3 hb1 hb2 hb3 hsq
  -- rewrite the two-term form through the factorisation of `α² - θ²`
  have hfac : (log (p i) : ℂ) - θ ^ 2 * (log (p j) : ℂ)
      = (log (p j) : ℂ) * (((α : ℂ) - θ) * ((α : ℂ) + θ)) := by
    have h : (log (p i) : ℂ) = (log (p j) : ℂ) * (α : ℂ) ^ 2 := by
      have hr : log (p i) = log (p j) * α ^ 2 := by
        rw [hα2]; field_simp
      exact_mod_cast hr
    rw [h]; ring
  have hsum : ‖(α : ℂ) + θ‖ ≤ (α + 2) * H := by
    have h1 := norm_add_le (α : ℂ) θ
    have h2 : ‖(α : ℂ)‖ = α := by rw [Complex.norm_real, Real.norm_of_nonneg hα0]
    have h3' := root_le hu hH hvH hwH hθ
    rw [h2] at h1
    nlinarith
  have hup : ‖(log (p i) : ℂ) - θ ^ 2 * (log (p j) : ℂ)‖
      ≤ log (p j) * (‖(α : ℂ) - θ‖ * ((α + 2) * H)) := by
    rw [hfac, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hlj)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hsum (norm_nonneg _)) (le_of_lt hlj)
  have hmain := le_trans hlow hup
  have hden : 0 < log (p j) * ((α + 2) * H) := by
    have : 0 < α + 2 := by linarith
    positivity
  have hd2 : 1 / (3 * H ^ 2) ^ A / (log (p j) * ((α + 2) * H)) ≤ ‖(α : ℂ) - θ‖ := by
    rw [div_le_iff₀ hden]
    calc 1 / (3 * H ^ 2) ^ A ≤ log (p j) * (‖(α : ℂ) - θ‖ * ((α + 2) * H)) := hmain
      _ = ‖(α : ℂ) - θ‖ * (log (p j) * ((α + 2) * H)) := by ring
  refine le_trans (le_of_eq ?_) hd2
  have hα2' : 0 < α + 2 := by linarith
  rw [mul_pow, ← pow_mul, pow_succ]
  field_simp

theorem quadForms_of_feldman (p : Fin 3 → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hM : ThreePrimesMainM28.TwoLogForms p) (hF : FeldmanTwo p) :
    ThreePrimesEffMainM31.QuadForms p := by
  intro i j hij
  obtain ⟨cM, hcM, K, hlin⟩ := hM
  obtain ⟨A, hA⟩ := hF i j hij
  have hli : 0 < log (p i) := log_pos (by exact_mod_cast lt_of_lt_of_le one_lt_two (hp i))
  have hlj : 0 < log (p j) := log_pos (by exact_mod_cast lt_of_lt_of_le one_lt_two (hp j))
  set α : ℝ := sqrt (log (p i) / log (p j)) with hα
  have hα0 : 0 ≤ α := sqrt_nonneg _
  have hα2 : α ^ 2 = log (p i) / log (p j) := by
    rw [hα, sq_sqrt (le_of_lt (div_pos hli hlj))]
  have hα1 : 0 < α + 1 := by linarith
  have hα2' : 0 < α + 2 := by linarith
  have h2α : 0 < 2 * α + 1 := by linarith
  set c1 : ℝ := 1 / ((3 : ℝ) ^ A * log (p j) * (α + 2)) with hc1
  have hc1p : 0 < c1 := by rw [hc1]; positivity
  set c2 : ℝ := cM / ((α + 1) ^ (2 * K) * (log (p j) * (2 * α + 1))) with hc2
  have hc2p : 0 < c2 := by rw [hc2]; positivity
  set c : ℝ := min 1 (min (c1 ^ 2) c2) with hc
  have hcp : 0 < c := lt_min one_pos (lt_min (pow_pos hc1p 2) hc2p)
  set N : ℕ := max (4 * A + 2) (2 * K + 1) with hN
  refine ⟨c, hcp, N, ?_⟩
  intro u v w hne H hH huH hvH hwH
  have hH0 : 0 < H := by linarith
  have hH1 : (1 : ℝ) ≤ H := by linarith
  have hHN : 0 < H ^ N := pow_pos hH0 _
  -- `c / H ^ N` is below each of the bounds obtained
  have weaken : ∀ (d : ℝ) (e : ℕ), c ≤ d → e ≤ N → c / H ^ N ≤ d / H ^ e := by
    intro d e hd he
    exact div_le_div₀ (le_trans (le_of_lt hcp) hd) hd (pow_pos hH0 _) (pow_le_pow_right₀ hH1 he)
  have hone : c / H ^ N ≤ 1 := by
    rw [div_le_one hHN]
    exact le_trans (min_le_left _ _) (one_le_pow₀ hH1)
  by_cases hu : u = 0
  · subst hu
    simp only [Int.cast_zero, zero_mul, zero_sub]
    by_cases hv : v = 0
    · subst hv
      have hw : w ≠ 0 := by
        rcases hne with h | h | h
        · exact absurd rfl h
        · exact absurd rfl h
        · exact h
      have hw1 : (1 : ℝ) ≤ |(w : ℝ)| := by exact_mod_cast Int.one_le_abs hw
      simp only [Int.cast_zero, zero_mul, neg_zero, zero_add]
      exact le_trans hone hw1
    · have habs : |-((v : ℝ) * α) + w| = |(v : ℝ) * α - w| := by
        rw [← abs_neg]; congr 1; ring
      rw [habs]
      by_cases hbig : 1 ≤ |(v : ℝ) * α - w|
      · exact le_trans hone hbig
      have hsmall : |(v : ℝ) * α - w| < 1 := lt_of_not_ge hbig
      have hvα : |(v : ℝ) * α| ≤ α * H := by
        rw [abs_mul, abs_of_nonneg hα0, mul_comm]
        exact mul_le_mul_of_nonneg_left hvH hα0
      have hwle : |(w : ℝ)| ≤ (α + 1) * H := by
        have h1 : |(w : ℝ)| ≤ |(v : ℝ) * α| + |(v : ℝ) * α - w| := by
          have h2 := abs_sub ((v : ℝ) * α) ((v : ℝ) * α - w)
          rwa [sub_sub_cancel] at h2
        nlinarith
      set M : ℝ := ((α + 1) * H) ^ 2 with hMdef
      have hav : |((v ^ 2 : ℤ) : ℝ)| ≤ M := by
        push_cast
        rw [abs_pow]
        refine pow_le_pow_left₀ (abs_nonneg _) (le_trans hvH ?_) 2
        nlinarith
      have haw : |((w ^ 2 : ℤ) : ℝ)| ≤ M := by
        push_cast
        rw [abs_pow]
        exact pow_le_pow_left₀ (abs_nonneg _) hwle 2
      have hlow := hlin i j hij (v ^ 2) (w ^ 2) (Or.inl (pow_ne_zero 2 hv)) M hav haw
      have hfac : ((v ^ 2 : ℤ) : ℝ) * log (p i) - ((w ^ 2 : ℤ) : ℝ) * log (p j)
          = log (p j) * (((v : ℝ) * α - w) * ((v : ℝ) * α + w)) := by
        have h : log (p i) = log (p j) * α ^ 2 := by rw [hα2]; field_simp
        push_cast
        rw [h]; ring
      have hplus : |(v : ℝ) * α + w| ≤ (2 * α + 1) * H := by
        have := abs_add_le ((v : ℝ) * α) (w : ℝ)
        nlinarith
      have hup : |((v ^ 2 : ℤ) : ℝ) * log (p i) - ((w ^ 2 : ℤ) : ℝ) * log (p j)|
          ≤ log (p j) * (|(v : ℝ) * α - w| * ((2 * α + 1) * H)) := by
        rw [hfac, abs_mul, abs_mul, abs_of_pos hlj]
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hplus (abs_nonneg _)) (le_of_lt hlj)
      have hmain := le_trans hlow hup
      have hden : 0 < log (p j) * ((2 * α + 1) * H) := by positivity
      have h5 : cM / M ^ K / (log (p j) * ((2 * α + 1) * H)) ≤ |(v : ℝ) * α - w| := by
        rw [div_le_iff₀ hden]
        calc cM / M ^ K ≤ log (p j) * (|(v : ℝ) * α - w| * ((2 * α + 1) * H)) := hmain
          _ = |(v : ℝ) * α - w| * (log (p j) * ((2 * α + 1) * H)) := by ring
      have h6 : cM / M ^ K / (log (p j) * ((2 * α + 1) * H)) = c2 / H ^ (2 * K + 1) := by
        rw [hc2, hMdef, ← pow_mul, mul_pow, pow_succ H]
        field_simp
      rw [h6] at h5
      exact le_trans (weaken c2 _ (le_trans (min_le_right _ _) (min_le_right _ _))
        (le_max_right _ _)) h5
  · -- the quadratic case
    obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (((v : ℂ) ^ 2 - 4 * u * w)) (n := 2) two_pos
    have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu
    set θ : ℂ := ((v : ℂ) + s) / (2 * u) with hθ
    set θ' : ℂ := ((v : ℂ) - s) / (2 * u) with hθ'
    have hr : (u : ℂ) * θ ^ 2 - v * θ + w = 0 := by
      rw [hθ]; field_simp; linear_combination hs
    have hr' : (u : ℂ) * θ' ^ 2 - v * θ' + w = 0 := by
      rw [hθ']; field_simp; linear_combination hs
    have hfac : ((u : ℂ) * (α : ℂ) ^ 2 - v * α + w)
        = (u : ℂ) * (((α : ℂ) - θ) * ((α : ℂ) - θ')) := by
      rw [hθ, hθ']; field_simp; linear_combination hs
    have h1 := root_dist p hp i j A hA u v w hu H hH huH hvH hwH θ hr
    have h2 := root_dist p hp i j A hA u v w hu H hH huH hvH hwH θ' hr'
    rw [← hα, ← hc1] at h1 h2
    have hnorm : |(u : ℝ) * α ^ 2 - v * α + w|
        = |(u : ℝ)| * (‖(α : ℂ) - θ‖ * ‖(α : ℂ) - θ'‖) := by
      have e : (((u : ℝ) * α ^ 2 - v * α + w : ℝ) : ℂ)
          = (u : ℂ) * (α : ℂ) ^ 2 - v * α + w := by push_cast; ring
      rw [← Real.norm_eq_abs, ← Complex.norm_real, e, hfac, norm_mul, norm_mul,
        Complex.norm_intCast]
    have hu1 : (1 : ℝ) ≤ |(u : ℝ)| := by exact_mod_cast Int.one_le_abs hu
    have hb0 : 0 ≤ c1 / H ^ (2 * A + 1) := le_of_lt (div_pos hc1p (pow_pos hH0 _))
    have hprod : (c1 / H ^ (2 * A + 1)) * (c1 / H ^ (2 * A + 1))
        ≤ ‖(α : ℂ) - θ‖ * ‖(α : ℂ) - θ'‖ := mul_le_mul h1 h2 hb0 (norm_nonneg _)
    have hsqe : (c1 / H ^ (2 * A + 1)) * (c1 / H ^ (2 * A + 1)) = c1 ^ 2 / H ^ (4 * A + 2) := by
      rw [div_mul_div_comm, ← pow_add, ← sq]
      congr 2
      omega
    rw [hnorm]
    calc c / H ^ N ≤ c1 ^ 2 / H ^ (4 * A + 2) :=
          weaken _ _ (le_trans (min_le_right _ _) (min_le_left _ _)) (le_max_left _ _)
      _ ≤ ‖(α : ℂ) - θ‖ * ‖(α : ℂ) - θ'‖ := hsqe ▸ hprod
      _ ≤ |(u : ℝ)| * (‖(α : ℂ) - θ‖ * ‖(α : ℂ) - θ'‖) :=
          le_mul_of_one_le_left (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hu1

end ThreePrimesQuadFormsM36
