import LeanCheck.ThreePrimesRelationM21

/-!
# An effective form of diagonal density, first part: the lemmas for an almost exact relation

Formalises parts of Section 7.5 of the article.
Contents: the quadratic bound `QuadBound` (the form of Lemma 7.2 used; a hypothesis), Lemma 7.9
(`near_root`), Lemma 7.10 (`three_triples`), Lemma 7.11 (`four_triples`), and the analysis of the
three-term function (Lemma 7.8 and the ranges of Section 7.5: `kindS`, `kindN_near`, `kindN_eq`,
`kindN_double`, `kindN_simple`).
-/

namespace ThreePrimesEffLocalM29

open Real Filter Topology ThreePrimesCountsM18 ThreePrimesLinesM19 ThreePrimesIndepM20
open ThreePrimesRelationM21

/-! ### The quadratic form hypothesis and the root lemma -/

/-- A polynomial lower bound for `u α² - v α + w` (Lemma 7.2 of the article, a consequence of
Fel'dman's theorem; here a hypothesis). -/
def QuadBound (α c : ℝ) (A : ℕ) : Prop :=
  ∀ u v w : ℤ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) → ∀ H : ℝ, 2 ≤ H → |(u:ℝ)| ≤ H → |(v:ℝ)| ≤ H →
    |(w:ℝ)| ≤ H → c / H ^ A ≤ |(u:ℝ) * α ^ 2 - v * α + w|

lemma quadBound_mono {α c c' : ℝ} {A A' : ℕ} (h : QuadBound α c A) (hc : c' ≤ c) (hc' : 0 ≤ c')
    (hA : A ≤ A') : QuadBound α c' A' := by
  intro u v w hne H hH hu hv hw
  refine le_trans ?_ (h u v w hne H hH hu hv hw)
  have hH1 : (1:ℝ) ≤ H := by linarith
  exact div_le_div₀ (le_trans hc' hc) hc (pow_pos (by linarith) _)
    (pow_le_pow_right₀ hH1 hA)

lemma quadBound_notQuadratic {α c : ℝ} {A : ℕ} (hc : 0 < c) (h : QuadBound α c A) :
    ThreePrimesRaysM17.NotQuadratic α := by
  intro a b d heq
  by_contra hne
  have hne' : a ≠ 0 ∨ -b ≠ 0 ∨ d ≠ 0 := by
    by_contra h0
    simp only [not_or, not_not, neg_eq_zero] at h0
    exact hne h0
  set H : ℝ := |(a:ℝ)| + |(b:ℝ)| + |(d:ℝ)| + 2 with hH
  have a0 := abs_nonneg (a:ℝ)
  have b0 := abs_nonneg (b:ℝ)
  have d0 := abs_nonneg (d:ℝ)
  have h2 : 2 ≤ H := by rw [hH]; linarith
  have h3 := h a (-b) d hne' H h2 (by rw [hH]; linarith)
    (by push_cast; rw [abs_neg, hH]; linarith) (by rw [hH]; linarith)
  have e : (a:ℝ) * α ^ 2 - ((-b : ℤ) : ℝ) * α + d = 0 := by
    push_cast; linear_combination heq
  rw [e, abs_zero] at h3
  exact absurd h3 (not_le.mpr (div_pos hc (pow_pos (by linarith) _)))

/-- Lemma 7.9: a number `r` bounded away from `1` at which an integer reciprocal quadratic is
small is near a simple real root of it. -/
lemma near_root {A B : ℤ} (hA : A ≠ 0) {r η D : ℝ} (hη : 0 < η) (hr : 1 + η ≤ r)
    (hAD : |(A:ℝ)| ≤ D)
    (h1 : |(A:ℝ) * r ^ 2 + B * r + A| < 1 / (4 * D))
    (h2 : |(A:ℝ) * r ^ 2 + B * r + A| < η ^ 2) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∃ r0 : ℝ,
      r0 = (-(B:ℝ) + s * sqrt ((B:ℝ) ^ 2 - 4 * (A:ℝ) ^ 2)) / (2 * A) ∧
      (A:ℝ) * r0 ^ 2 + B * r0 + A = 0 ∧
      |r - r0| ≤ 2 * |(A:ℝ) * r ^ 2 + B * r + A| := by
  have hA1 : (1:ℝ) ≤ |(A:ℝ)| := by exact_mod_cast Int.one_le_abs hA
  have hAr : (A:ℝ) ≠ 0 := by exact_mod_cast hA
  have hD : 0 < D := lt_of_lt_of_le (lt_of_lt_of_le one_pos hA1) hAD
  set Q : ℝ := (A:ℝ) * r ^ 2 + B * r + A with hQ
  rcases lt_trichotomy (B ^ 2 - 4 * A ^ 2) 0 with hd | hd | hd
  · exfalso
    have hd1 : B ^ 2 - 4 * A ^ 2 ≤ -1 := by omega
    have hdr : (B:ℝ) ^ 2 - 4 * (A:ℝ) ^ 2 ≤ -1 := by exact_mod_cast hd1
    have e : 4 * (A:ℝ) * Q = (2 * A * r + B) ^ 2 - ((B:ℝ) ^ 2 - 4 * (A:ℝ) ^ 2) := by
      rw [hQ]; ring
    have h3 : (1:ℝ) ≤ 4 * (A:ℝ) * Q := by
      have := sq_nonneg (2 * (A:ℝ) * r + B)
      linarith
    have h4 : (1:ℝ) ≤ 4 * D * |Q| := by
      have h5 := le_trans h3 (le_abs_self _)
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 4)] at h5
      refine le_trans h5 ?_
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hAD (by norm_num))
        (abs_nonneg _)
    rw [lt_div_iff₀ (by positivity), mul_comm] at h1
    linarith
  · exfalso
    have hdr : (B:ℝ) ^ 2 = (2 * (A:ℝ)) ^ 2 := by
      have : (B:ℝ) ^ 2 - 4 * (A:ℝ) ^ 2 = 0 := by exact_mod_cast hd
      linear_combination this
    have h3 : η ^ 2 ≤ |Q| := by
      have key : ∀ t : ℝ, η ≤ |t| → Q = A * t ^ 2 → η ^ 2 ≤ |Q| := by
        intro t ht e
        rw [e, abs_mul, abs_pow]
        calc η ^ 2 ≤ |t| ^ 2 := pow_le_pow_left₀ hη.le ht 2
          _ = 1 * |t| ^ 2 := (one_mul _).symm
          _ ≤ |(A:ℝ)| * |t| ^ 2 := mul_le_mul_of_nonneg_right hA1 (sq_nonneg _)
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hdr with e | e
      · refine key (r + 1) (le_trans (by linarith) (le_abs_self _)) ?_
        rw [hQ, e]; ring
      · refine key (r - 1) (le_trans (by linarith) (le_abs_self _)) ?_
        rw [hQ, e]; ring
    exact absurd h2 (not_lt.mpr h3)
  · have hd1 : 1 ≤ B ^ 2 - 4 * A ^ 2 := by omega
    have hdr : (1:ℝ) ≤ (B:ℝ) ^ 2 - 4 * (A:ℝ) ^ 2 := by exact_mod_cast hd1
    set S : ℝ := sqrt ((B:ℝ) ^ 2 - 4 * (A:ℝ) ^ 2) with hS
    have hS1 : 1 ≤ S := by
      rw [hS]
      exact le_trans (by rw [sqrt_one]) (sqrt_le_sqrt hdr)
    have hS2 : S ^ 2 = (B:ℝ) ^ 2 - 4 * (A:ℝ) ^ 2 := sq_sqrt (by linarith)
    have fac : ∀ t s : ℝ, s ^ 2 = 1 → (A:ℝ) * t ^ 2 + B * t + A
        = A * (t - (-(B:ℝ) + s * S) / (2 * A)) * (t - (-(B:ℝ) + (-s) * S) / (2 * A)) := by
      intro t s hs
      have e : (A:ℝ) * (t - (-(B:ℝ) + s * S) / (2 * A)) * (t - (-(B:ℝ) + (-s) * S) / (2 * A))
          = A * t ^ 2 + B * t + ((B:ℝ) ^ 2 - s ^ 2 * S ^ 2) / (4 * A) := by
        field_simp
        ring
      rw [e, hs, one_mul, hS2]
      have e2 : ((B:ℝ) ^ 2 - ((B:ℝ) ^ 2 - 4 * (A:ℝ) ^ 2)) / (4 * A) = A := by
        field_simp
        ring
      rw [e2]
    have main : ∀ s : ℝ, s ^ 2 = 1 →
        |r - (-(B:ℝ) + s * S) / (2 * A)| ≤ |r - (-(B:ℝ) + (-s) * S) / (2 * A)| →
        |r - (-(B:ℝ) + s * S) / (2 * A)| ≤ 2 * |Q| := by
      intro s hs hle
      set u := (-(B:ℝ) + s * S) / (2 * A) with hu
      set w := (-(B:ℝ) + (-s) * S) / (2 * A) with hw
      have huw : u - w = s * S / A := by
        rw [hu, hw]; field_simp; ring
      have habs : |s| = 1 := by
        rcases sq_eq_one_iff.mp hs with e | e <;> rw [e] <;> norm_num
      have h3 : S / |(A:ℝ)| ≤ |u - w| := by
        rw [huw, abs_div, abs_mul, habs, one_mul, abs_of_nonneg (le_trans zero_le_one hS1)]
      have h4 : |u - w| ≤ 2 * |r - w| := by
        have := abs_sub_le u r w
        rw [abs_sub_comm u r] at this
        linarith
      have h5 : 1 ≤ 2 * (|(A:ℝ)| * |r - w|) := by
        have h6 := le_trans h3 h4
        rw [div_le_iff₀ (lt_of_lt_of_le one_pos hA1)] at h6
        have e : 2 * |r - w| * |(A:ℝ)| = 2 * (|(A:ℝ)| * |r - w|) := by ring
        linarith
      have h7 : |Q| = (|(A:ℝ)| * |r - w|) * |r - u| := by
        rw [hQ, fac r s hs, abs_mul, abs_mul]
        ring
      have h8 := mul_le_mul_of_nonneg_right h5 (abs_nonneg (r - u))
      rw [one_mul] at h8
      rw [h7]
      linarith
    have root : ∀ s : ℝ, s ^ 2 = 1 →
        (A:ℝ) * ((-(B:ℝ) + s * S) / (2 * A)) ^ 2 + B * ((-(B:ℝ) + s * S) / (2 * A)) + A = 0 := by
      intro s hs
      rw [fac _ s hs, sub_self, mul_zero, zero_mul]
    rcases le_total |r - (-(B:ℝ) + 1 * S) / (2 * A)| |r - (-(B:ℝ) + (-1) * S) / (2 * A)|
      with h | h
    · exact ⟨1, Or.inl rfl, _, rfl, root 1 (by norm_num), main 1 (by norm_num) h⟩
    · refine ⟨-1, Or.inr rfl, _, rfl, root (-1) (by norm_num), main (-1) (by norm_num) ?_⟩
      rw [neg_neg]
      exact h

/-! ### Elementary facts on `g t = 1/t - t` and the determinants -/

noncomputable def gg (t : ℝ) : ℝ := 1 / t - t

noncomputable def ll (t : ℝ) : ℝ := 1 / t ^ 2 - t

/-- The determinant of two points, in terms of `ξ = m (z - α m)`. -/
lemma det_xi (α m0 m1 z0 z1 : ℝ) (h0 : m0 ≠ 0) (h1 : m1 ≠ 0) :
    m0 * z1 - m1 * z0 = (m0 / m1) * (m1 * (z1 - α * m1)) - (m1 / m0) * (m0 * (z0 - α * m0)) := by
  field_simp
  ring

lemma det_bound (α m0 m1 z0 z1 K Z : ℝ) (h0 : 0 < m0) (h1 : 0 < m1) (hK0 : m0 ≤ K * m1)
    (hK1 : m1 ≤ K * m0) (x0 : |m0 * (z0 - α * m0)| ≤ Z) (x1 : |m1 * (z1 - α * m1)| ≤ Z) :
    |m0 * z1 - m1 * z0| ≤ 2 * K * Z := by
  have hZ : 0 ≤ Z := le_trans (abs_nonneg _) x0
  rw [det_xi α m0 m1 z0 z1 h0.ne' h1.ne']
  have a : |m0 / m1| ≤ K := by
    rw [abs_of_pos (div_pos h0 h1), div_le_iff₀ h1]; exact hK0
  have b : |m1 / m0| ≤ K := by
    rw [abs_of_pos (div_pos h1 h0), div_le_iff₀ h0]; exact hK1
  have hK : 0 ≤ K := le_trans (abs_nonneg _) a
  have t1 : |m0 / m1 * (m1 * (z1 - α * m1))| ≤ K * Z := by
    rw [abs_mul]; exact mul_le_mul a x1 (abs_nonneg _) hK
  have t2 : |m1 / m0 * (m0 * (z0 - α * m0))| ≤ K * Z := by
    rw [abs_mul]; exact mul_le_mul b x0 (abs_nonneg _) hK
  refine le_trans (abs_sub _ _) ?_
  linarith

/-- The quadratic attached to the three determinants, and its link with `gg`. -/
lemma quad_eq_g {d p q r r' : ℝ} (hd : d ≠ 0) (hr : r ≠ 0) (hr' : r' ≠ 0)
    (e : r' = (p / d) * r + (-q / d)) :
    -(p * q) * r ^ 2 + (p ^ 2 + q ^ 2 - d ^ 2) * r + -(p * q)
      = -(d ^ 2) * r * r' * (gg r' - (p / d) * gg r) := by
  have h : d * r' = p * r - q := by rw [e]; field_simp; ring
  have e1 : -(d ^ 2) * r * r' * (gg r' - (p / d) * gg r)
      = -(d ^ 2) * r * (1 - r' ^ 2) + d * p * r' * (1 - r ^ 2) := by
    unfold gg
    field_simp
    ring
  rw [e1]
  linear_combination (-(d * r' + p * r - q) * r + p * (r ^ 2 - 1)) * h

/-! ### Lemma 7.10: simple types, three triples -/

set_option maxHeartbeats 1000000 in
theorem three_triples {α c0 : ℝ} (hc0 : 0 < c0) {A : ℕ} (hA : 1 ≤ A) (hq : QuadBound α c0 A)
    {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m z : Fin 3 → ℤ) (W ζ : ℝ), 1 ≤ W → C * W ^ A ≤ (m 0 : ℝ) →
      (∀ i, m 0 ≤ m i) → (∀ i, (m i : ℝ) ≤ K * m 0) → 1 / K ≤ ζ → ζ ≤ K →
      (∀ i, |(m i : ℝ) * ((z i : ℝ) - α * m i) - ζ| ≤ W / (m i : ℝ) ^ 2) →
      m 0 * z 1 - m 1 * z 0 ≠ 0 → m 0 * z 2 - m 2 * z 0 ≠ 0 → m 1 * z 2 - m 2 * z 1 ≠ 0 →
      False := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  set Z : ℝ := K + 1 with hZ
  set D : ℝ := 2 * K * Z with hD
  set D2 : ℝ := D ^ 2 with hD2
  set E : ℝ := 1 + K with hE
  set C1 : ℝ := D2 * K * K * ((D + 1) * E * K) with hC1
  set η : ℝ := 1 / (4 * K) with hη
  set C2 : ℝ := |α| * (2 * C1) + (K + 2) * Z with hC2
  set F1 : ℝ := 2 * C1 + C2 with hF1
  set F2 : ℝ := (K + 1) + 2 * (|α| * K + Z) with hF2
  set C4 : ℝ := D2 * F1 * F2 with hC4
  set C5 : ℝ := 5 * D2 * Z ^ 2 with hC5
  have hZ1 : 1 ≤ Z := by rw [hZ]; linarith
  have hD1 : 1 ≤ D := by
    have := mul_le_mul hK hZ1 zero_le_one hK0.le
    rw [hD]; linarith
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD1
  have hD20 : 0 < D2 := by rw [hD2]; positivity
  have hE0 : 0 < E := by rw [hE]; linarith
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have hη0 : 0 < η := by rw [hη]; positivity
  have hα := abs_nonneg α
  have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
  have hF10 : 0 ≤ F1 := by rw [hF1]; linarith
  have hF20 : 0 ≤ F2 := by rw [hF2]; positivity
  have hC40 : 0 ≤ C4 := by rw [hC4]; positivity
  have hC50 : 0 ≤ C5 := by rw [hC5]; positivity
  set μ : ℝ := min (1 / (4 * D2)) (η ^ 2) with hμ
  have hμ0 : 0 < μ := lt_min (by positivity) (pow_pos hη0 2)
  set t1 : ℝ := 2 * E with ht1
  set t2 : ℝ := C1 / μ with ht2
  set t3 : ℝ := 4 * C1 / η with ht3
  set t4 : ℝ := C5 * (3 * C4 + 2) ^ A / c0 with ht4
  have n1 : 0 ≤ t1 := by rw [ht1]; positivity
  have n2 : 0 ≤ t2 := by rw [ht2]; positivity
  have n3 : 0 ≤ t3 := by rw [ht3]; positivity
  have n4 : 0 ≤ t4 := by rw [ht4]; positivity
  set C : ℝ := t1 + t2 + t3 + t4 + 2 with hC
  have hC1' : 1 ≤ C := by rw [hC]; linarith
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1'
  refine ⟨C, hC1', fun m z W ζ hW hm0 hmin hmax hζ1 hζ2 hξ d01 d02 d12 => ?_⟩
  have hWA : W ≤ W ^ A := le_self_pow₀ hW (by omega)
  have hCW : C * W ≤ (m 0 : ℝ) := le_trans (mul_le_mul_of_nonneg_left hWA hC0.le) hm0
  have hM1 : 1 ≤ (m 0 : ℝ) := le_trans (one_le_mul_of_one_le_of_one_le hC1' hW) hCW
  set M : ℝ := (m 0 : ℝ) with hM
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  have hWM : W / M ^ 2 ≤ 1 / C := by
    rw [div_le_div_iff₀ (pow_pos hM0 2) hC0, one_mul, mul_comm]
    have h1 := mul_le_mul_of_nonneg_left hM1 hM0.le
    rw [mul_one, ← sq] at h1
    exact le_trans hCW h1
  have hW0 : 0 ≤ W / M ^ 2 := div_nonneg (le_trans zero_le_one hW) (sq_nonneg _)
  have hWM1 : W / M ^ 2 ≤ 1 := le_trans hWM (by rw [div_le_one hC0]; exact hC1')
  have hmi : ∀ i, M ≤ (m i : ℝ) := fun i => by rw [hM]; exact_mod_cast hmin i
  have hmi0 : ∀ i, (0:ℝ) < m i := fun i => lt_of_lt_of_le hM0 (hmi i)
  have herr : ∀ i, |(m i : ℝ) * ((z i : ℝ) - α * m i) - ζ| ≤ W / M ^ 2 := fun i =>
    le_trans (hξ i) (div_le_div_of_nonneg_left (le_trans zero_le_one hW) (pow_pos hM0 2)
      (pow_le_pow_left₀ hM0.le (hmi i) 2))
  have hζ0 : 0 < ζ := lt_of_lt_of_le (by positivity) hζ1
  have hξZ : ∀ i, |(m i : ℝ) * ((z i : ℝ) - α * m i)| ≤ Z := by
    intro i
    have h1 := abs_le.mp (le_trans (herr i) hWM1)
    rw [abs_le, hZ]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
  have hv : ∀ i, |(z i : ℝ) - α * m i| ≤ Z / M := by
    intro i
    have h1 := hξZ i
    rw [abs_mul, abs_of_pos (hmi0 i), mul_comm] at h1
    rw [le_div_iff₀ hM0]
    exact le_trans (mul_le_mul_of_nonneg_left (hmi i) (abs_nonneg _)) h1
  -- the three determinants
  set d : ℤ := m 0 * z 1 - m 1 * z 0 with hd
  set p : ℤ := m 0 * z 2 - m 2 * z 0 with hp
  set q : ℤ := m 1 * z 2 - m 2 * z 1 with hqq
  have hdb : ∀ i j : Fin 3, |((m i * z j - m j * z i : ℤ) : ℝ)| ≤ D := by
    intro i j
    have hr : ∀ i j : Fin 3, (m i : ℝ) ≤ K * m j := fun i j =>
      le_trans (hmax i) (mul_le_mul_of_nonneg_left (hmi j) hK0.le)
    push_cast
    exact det_bound α _ _ _ _ K Z (hmi0 i) (hmi0 j) (hr i j) (hr j i) (hξZ i) (hξZ j)
  have hdD : |(d:ℝ)| ≤ D := hdb 0 1
  have hpD : |(p:ℝ)| ≤ D := hdb 0 2
  have hqD : |(q:ℝ)| ≤ D := hdb 1 2
  have hd1 : (1:ℝ) ≤ |(d:ℝ)| := by exact_mod_cast Int.one_le_abs d01
  have hdr : (d:ℝ) ≠ 0 := by exact_mod_cast d01
  set r : ℝ := (m 1 : ℝ) / M with hr
  set r' : ℝ := (m 2 : ℝ) / M with hr'
  have hr1 : 1 ≤ r := by rw [hr, le_div_iff₀ hM0, one_mul]; exact hmi 1
  have hr'1 : 1 ≤ r' := by rw [hr', le_div_iff₀ hM0, one_mul]; exact hmi 2
  have hrK : r ≤ K := by rw [hr, div_le_iff₀ hM0]; exact hmax 1
  have hr'K : r' ≤ K := by rw [hr', div_le_iff₀ hM0]; exact hmax 2
  have hr0 : 0 < r := lt_of_lt_of_le one_pos hr1
  have hr'0 : 0 < r' := lt_of_lt_of_le one_pos hr'1
  have hm1M : (m 1 : ℝ) = r * M := by rw [hr]; field_simp
  have hm2M : (m 2 : ℝ) = r' * M := by rw [hr']; field_simp
  have haff : r' = ((p:ℝ) / d) * r + (-(q:ℝ) / d) := by
    have hid : m 0 * q - m 1 * p + m 2 * d = 0 := by rw [hd, hp, hqq]; ring
    have hidr : M * (q:ℝ) - (m 1 : ℝ) * p + (m 2 : ℝ) * d = 0 := by
      rw [hM]; exact_mod_cast hid
    rw [hm1M, hm2M] at hidr
    have h : M * ((q:ℝ) - r * p + r' * d) = 0 := by linear_combination hidr
    have h' := (mul_eq_zero.mp h).resolve_left hM0.ne'
    field_simp
    linear_combination h'
  -- the expansions of the determinants
  have hdet : ∀ j : Fin 3, ∀ s : ℝ, 1 ≤ s → s ≤ K → (m j : ℝ) = s * M →
      |((m 0 * z j - m j * z 0 : ℤ) : ℝ) - ζ * gg s| ≤ E * (W / M ^ 2) := by
    intro j s hs1 hsK hms
    have hs0 : 0 < s := lt_of_lt_of_le one_pos hs1
    have e : ((m 0 * z j - m j * z 0 : ℤ) : ℝ) - ζ * gg s
        = (1 / s) * ((m j : ℝ) * ((z j : ℝ) - α * m j) - ζ)
          - s * (M * ((z 0 : ℝ) - α * M) - ζ) := by
      have h := det_xi α M (m j) (z 0) (z j) hM0.ne' (hmi0 j).ne'
      have c1 : ((m 0 * z j - m j * z 0 : ℤ) : ℝ) = M * (z j : ℝ) - (m j : ℝ) * (z 0 : ℝ) := by
        push_cast; rw [hM]
      have c2 : M / (m j : ℝ) = 1 / s := by rw [hms]; field_simp
      have c3 : (m j : ℝ) / M = s := by rw [hms]; field_simp
      rw [c1, h, c2, c3]
      unfold gg
      ring
    rw [e]
    have t1 : |(1 / s) * ((m j : ℝ) * ((z j : ℝ) - α * m j) - ζ)| ≤ W / M ^ 2 := by
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / s)]
      have h1 : 1 / s ≤ 1 := by rw [div_le_one hs0]; exact hs1
      exact le_trans (mul_le_mul h1 (herr j) (abs_nonneg _) zero_le_one) (by rw [one_mul])
    have t2 : |s * (M * ((z 0 : ℝ) - α * M) - ζ)| ≤ K * (W / M ^ 2) := by
      rw [abs_mul, abs_of_pos hs0]
      have h := herr 0
      rw [← hM] at h
      exact mul_le_mul hsK h (abs_nonneg _) hK0.le
    refine le_trans (abs_sub _ _) ?_
    have e2 : E * (W / M ^ 2) = W / M ^ 2 + K * (W / M ^ 2) := by rw [hE]; ring
    linarith
  have e1 : |(d:ℝ) - ζ * gg r| ≤ E * (W / M ^ 2) := hdet 1 r hr1 hrK hm1M
  have e2 : |(p:ℝ) - ζ * gg r'| ≤ E * (W / M ^ 2) := hdet 2 r' hr'1 hr'K hm2M
  -- `r` is away from one
  have hrη : 1 + η ≤ r := by
    have h1 : E * (W / M ^ 2) ≤ 1 / 2 := by
      have h2 : E * (W / M ^ 2) ≤ E * (1 / C) := mul_le_mul_of_nonneg_left hWM hE0.le
      have h3 : E * (1 / C) ≤ 1 / 2 := by
        rw [mul_one_div, div_le_div_iff₀ hC0 two_pos]
        have : t1 ≤ C := by rw [hC]; linarith
        rw [ht1] at this
        linarith
      exact le_trans h2 h3
    have h4 : 1 / 2 ≤ |ζ * gg r| := by
      have h5 := le_trans e1 h1
      have h6 := abs_sub_abs_le_abs_sub (d:ℝ) (ζ * gg r)
      linarith
    have hg : |gg r| ≤ 2 * (r - 1) := by
      have e : gg r = -((r - 1) * ((r + 1) / r)) := by unfold gg; field_simp; ring
      have h7 : (r + 1) / r ≤ 2 := by rw [div_le_iff₀ hr0]; linarith
      rw [e, abs_neg, abs_of_nonneg (mul_nonneg (by linarith) (by positivity)), mul_comm 2]
      exact mul_le_mul_of_nonneg_left h7 (by linarith)
    have h8 : 1 / 2 ≤ K * (2 * (r - 1)) := by
      rw [abs_mul, abs_of_pos hζ0] at h4
      exact le_trans h4 (mul_le_mul hζ2 hg (abs_nonneg _) hK0.le)
    have h9 : η ≤ r - 1 := by
      rw [hη, div_le_iff₀ (by positivity)]
      have e : (r - 1) * (4 * K) = 2 * (K * (2 * (r - 1))) := by ring
      linarith
    linarith
  -- the quadratic
  set Aq : ℤ := -(p * q) with hAq
  set Bq : ℤ := p ^ 2 + q ^ 2 - d ^ 2 with hBq
  have hAq0 : Aq ≠ 0 := neg_ne_zero.mpr (mul_ne_zero d02 d12)
  have hAqr : (Aq:ℝ) = -((p:ℝ) * q) := by rw [hAq]; push_cast; ring
  have hBqr : (Bq:ℝ) = (p:ℝ) ^ 2 + (q:ℝ) ^ 2 - (d:ℝ) ^ 2 := by rw [hBq]; push_cast; ring
  have hsqD : ∀ x : ℝ, |x| ≤ D → x ^ 2 ≤ D2 := by
    intro x hx
    rw [hD2, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hAqD : |(Aq:ℝ)| ≤ D2 := by
    rw [hAqr, abs_neg, abs_mul, hD2, sq]
    exact mul_le_mul hpD hqD (abs_nonneg _) hD0.le
  have hBqD : |(Bq:ℝ)| ≤ 3 * D2 := by
    rw [hBqr, abs_le]
    have a := hsqD _ hpD
    have b := hsqD _ hqD
    have c := hsqD _ hdD
    exact ⟨by linarith [sq_nonneg (p:ℝ), sq_nonneg (q:ℝ)], by linarith [sq_nonneg (d:ℝ)]⟩
  have hQ : |(Aq:ℝ) * r ^ 2 + Bq * r + Aq| ≤ C1 * (W / M ^ 2) := by
    have hg : gg r' - ((p:ℝ) / d) * gg r
        = (((p:ℝ) / d) * ((d:ℝ) - ζ * gg r) - ((p:ℝ) - ζ * gg r')) / ζ := by
      have := hζ0.ne'
      field_simp
      ring
    have hpd : |(p:ℝ) / d| ≤ D := by
      rw [abs_div, div_le_iff₀ (lt_of_lt_of_le one_pos hd1)]
      exact le_trans hpD (le_mul_of_one_le_right hD0.le hd1)
    have hgb : |gg r' - ((p:ℝ) / d) * gg r| ≤ (D + 1) * E * K * (W / M ^ 2) := by
      rw [hg, abs_div, abs_of_pos hζ0, div_le_iff₀ hζ0]
      have t1 : |(p:ℝ) / d * ((d:ℝ) - ζ * gg r)| ≤ D * (E * (W / M ^ 2)) := by
        rw [abs_mul]; exact mul_le_mul hpd e1 (abs_nonneg _) hD0.le
      have h1 : |(p:ℝ) / d * ((d:ℝ) - ζ * gg r) - ((p:ℝ) - ζ * gg r')|
          ≤ (D + 1) * (E * (W / M ^ 2)) := by
        refine le_trans (abs_sub _ _) ?_
        linarith
      refine le_trans h1 ?_
      have hKζ : 1 ≤ K * ζ := by
        have := (div_le_iff₀ hK0).mp hζ1
        linarith
      have h2 : 0 ≤ (D + 1) * (E * (W / M ^ 2)) :=
        mul_nonneg (by linarith) (mul_nonneg hE0.le hW0)
      have e : (D + 1) * E * K * (W / M ^ 2) * ζ = (D + 1) * (E * (W / M ^ 2)) * (K * ζ) := by ring
      rw [e]
      exact le_mul_of_one_le_right h2 hKζ
    rw [hAqr, hBqr, quad_eq_g hdr hr0.ne' hr'0.ne' haff]
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (d:ℝ)), abs_of_pos hr0,
      abs_of_pos hr'0]
    have h1 : (d:ℝ) ^ 2 * r * r' ≤ D2 * K * K :=
      mul_le_mul (mul_le_mul (hsqD _ hdD) hrK hr0.le hD20.le) hr'K hr'0.le
        (mul_nonneg hD20.le hK0.le)
    have h2 := mul_le_mul h1 hgb (abs_nonneg _) (by positivity)
    refine le_trans h2 (le_of_eq ?_)
    rw [hC1]; ring
  have hQsmall : |(Aq:ℝ) * r ^ 2 + Bq * r + Aq| < μ := by
    refine lt_of_le_of_lt (le_trans hQ (mul_le_mul_of_nonneg_left hWM hC10)) ?_
    rw [mul_one_div, div_lt_iff₀ hC0]
    have h1 : t2 < C := by rw [hC]; linarith
    rw [ht2, div_lt_iff₀ hμ0, mul_comm C] at h1
    exact h1
  obtain ⟨-, -, r0, -, hroot, hnear⟩ := near_root hAq0 hη0 hrη hAqD
    (lt_of_lt_of_le hQsmall (min_le_left _ _)) (lt_of_lt_of_le hQsmall (min_le_right _ _))
  have hnear' : |r - r0| ≤ 2 * C1 * (W / M ^ 2) := by
    refine le_trans hnear ?_
    have e : 2 * C1 * (W / M ^ 2) = 2 * (C1 * (W / M ^ 2)) := by ring
    linarith
  have hr0η : |r - r0| ≤ η / 2 := by
    refine le_trans hnear' (le_trans (mul_le_mul_of_nonneg_left hWM (by linarith)) ?_)
    rw [mul_one_div, div_le_div_iff₀ hC0 two_pos]
    have h1 : t3 ≤ C := by rw [hC]; linarith
    rw [ht3, div_le_iff₀ hη0] at h1
    linarith
  have hr0low : 1 ≤ r0 := by
    have := (abs_le.mp hr0η).2
    linarith
  have hr0up : r0 ≤ K + 1 := by
    have h1 : η ≤ 1 := by
      rw [hη, div_le_one (by positivity)]; linarith
    have := (abs_le.mp hr0η).1
    linarith
  have hr00 : 0 < r0 := lt_of_lt_of_le one_pos hr0low
  -- the quadratic form
  set qf : ℝ → ℝ → ℝ := fun s t => (Aq:ℝ) * t ^ 2 + Bq * s * t + Aq * s ^ 2 with hqf
  have hfac : ∀ s t : ℝ, qf s t = (Aq:ℝ) * (t - r0 * s) * (t - s / r0) := by
    intro s t
    have hB : (Bq:ℝ) = -(Aq:ℝ) * (r0 + 1 / r0) := by
      have h : (Bq:ℝ) * r0 = -(Aq:ℝ) * (r0 ^ 2 + 1) := by linear_combination hroot
      field_simp
      linear_combination h
    simp only [hqf, hB]
    field_simp
    ring
  set Pi : ℤ := Aq * m 1 ^ 2 + Bq * m 0 * m 1 + Aq * m 0 ^ 2 with hPi
  set Si : ℤ := Aq * z 1 ^ 2 + Bq * z 0 * z 1 + Aq * z 0 ^ 2 with hSi
  set Up : ℤ := Aq * (m 1 + z 1) ^ 2 + Bq * (m 0 + z 0) * (m 1 + z 1) + Aq * (m 0 + z 0) ^ 2
    - Pi - Si with hUp
  have cPi : (Pi:ℝ) = qf M (m 1) := by simp only [hPi, hqf, hM]; push_cast; ring
  have cSi : (Si:ℝ) = qf (z 0) (z 1) := by simp only [hSi, hqf]; push_cast; ring
  have cUp : (Up:ℝ) = qf (M + z 0) ((m 1 : ℝ) + z 1) - Pi - Si := by
    simp only [hUp, hqf, hM]; push_cast; ring
  have a1 : |(m 1 : ℝ) - r0 * M| ≤ 2 * C1 * (W / M) := by
    have e : (m 1 : ℝ) - r0 * M = M * (r - r0) := by rw [hm1M]; ring
    rw [e, abs_mul, abs_of_pos hM0]
    refine le_trans (mul_le_mul_of_nonneg_left hnear' hM0.le) (le_of_eq ?_)
    field_simp
  have hWM' : 1 / M ≤ W / M := div_le_div_of_nonneg_right hW hM0.le
  have hWMn : 0 ≤ W / M := le_trans (by positivity) hWM'
  have a2 : |(z 1 : ℝ) - r0 * z 0| ≤ C2 * (W / M) := by
    have e : (z 1 : ℝ) - r0 * z 0
        = α * ((m 1 : ℝ) - r0 * M) + (((z 1 : ℝ) - α * m 1) - r0 * ((z 0 : ℝ) - α * M)) := by
      ring
    rw [e]
    have t1 : |α * ((m 1 : ℝ) - r0 * M)| ≤ |α| * (2 * C1) * (W / M) := by
      rw [abs_mul, mul_assoc]; exact mul_le_mul_of_nonneg_left a1 hα
    have t2 : |((z 1 : ℝ) - α * m 1) - r0 * ((z 0 : ℝ) - α * M)| ≤ (K + 2) * Z * (W / M) := by
      have v0 := hv 0
      rw [← hM] at v0
      have t3 : |r0 * ((z 0 : ℝ) - α * M)| ≤ (K + 1) * (Z / M) := by
        rw [abs_mul, abs_of_pos hr00]
        exact mul_le_mul hr0up v0 (abs_nonneg _) (by linarith)
      have t4 : |((z 1 : ℝ) - α * m 1) - r0 * ((z 0 : ℝ) - α * M)| ≤ (K + 2) * Z * (1 / M) := by
        refine le_trans (abs_sub _ _) ?_
        have e : (K + 2) * Z * (1 / M) = Z / M + (K + 1) * (Z / M) := by ring
        linarith [hv 1]
      exact le_trans t4 (mul_le_mul_of_nonneg_left hWM' (mul_nonneg (by linarith) (by linarith)))
    have e2 : C2 * (W / M) = |α| * (2 * C1) * (W / M) + (K + 2) * Z * (W / M) := by rw [hC2]; ring
    refine le_trans (abs_add_le _ _) ?_
    linarith
  have hZM : ∀ i, |(z i : ℝ)| ≤ (|α| * K + Z) * M := by
    intro i
    have e : (z i : ℝ) = α * m i + ((z i : ℝ) - α * m i) := by ring
    rw [e]
    have t1 : |α * (m i : ℝ)| ≤ |α| * K * M := by
      rw [abs_mul, abs_of_pos (hmi0 i), mul_assoc]
      exact mul_le_mul_of_nonneg_left (hmax i) hα
    have t2 : |(z i : ℝ) - α * m i| ≤ Z * M := by
      refine le_trans (hv i) ?_
      rw [div_le_iff₀ hM0]
      have h1 : 1 ≤ M * M := one_le_mul_of_one_le_of_one_le hM1 hM1
      rw [mul_assoc]
      exact le_mul_of_one_le_right (by linarith) h1
    have e2 : (|α| * K + Z) * M = |α| * K * M + Z * M := by ring
    refine le_trans (abs_add_le _ _) ?_
    linarith
  have b1 : |(m 1 : ℝ) - M / r0| ≤ (K + 1) * M := by
    have t1 : |M / r0| ≤ M := by
      rw [abs_of_pos (div_pos hM0 hr00), div_le_iff₀ hr00]
      exact le_mul_of_one_le_right hM0.le hr0low
    refine le_trans (abs_sub _ _) ?_
    rw [abs_of_pos (hmi0 1)]
    have := hmax 1
    linarith
  have b2 : |(z 1 : ℝ) - z 0 / r0| ≤ 2 * (|α| * K + Z) * M := by
    have t1 : |(z 0 : ℝ) / r0| ≤ |(z 0 : ℝ)| := by
      rw [abs_div, abs_of_pos hr00]
      exact div_le_self (abs_nonneg _) hr0low
    refine le_trans (abs_sub _ _) ?_
    have := hZM 0
    have := hZM 1
    linarith
  have hqb : ∀ s t : ℝ, |t - r0 * s| ≤ F1 * (W / M) → |t - s / r0| ≤ F2 * M →
      |qf s t| ≤ C4 * W := by
    intro s t h1 h2
    rw [hfac, abs_mul, abs_mul]
    have h3 := mul_le_mul (mul_le_mul hAqD h1 (abs_nonneg _) hD20.le) h2 (abs_nonneg _)
      (mul_nonneg hD20.le (mul_nonneg hF10 hWMn))
    refine le_trans h3 (le_of_eq ?_)
    rw [hC4]; field_simp
  have hF2a : (K + 1) * M ≤ F2 * M := by
    refine mul_le_mul_of_nonneg_right ?_ hM0.le
    have : 0 ≤ |α| * K + Z := by positivity
    rw [hF2]; linarith
  have hF2b : 2 * (|α| * K + Z) * M ≤ F2 * M := by
    refine mul_le_mul_of_nonneg_right ?_ hM0.le
    rw [hF2]; linarith
  have hPib : |(Pi:ℝ)| ≤ C4 * W := by
    rw [cPi]
    refine hqb _ _ (le_trans a1 (mul_le_mul_of_nonneg_right ?_ hWMn)) (le_trans b1 hF2a)
    rw [hF1]; linarith
  have hSib : |(Si:ℝ)| ≤ C4 * W := by
    rw [cSi]
    refine hqb _ _ (le_trans a2 (mul_le_mul_of_nonneg_right ?_ hWMn)) (le_trans b2 hF2b)
    rw [hF1]; linarith
  have hsum : |qf (M + z 0) ((m 1 : ℝ) + z 1)| ≤ C4 * W := by
    refine hqb _ _ ?_ ?_
    · have e : (m 1 : ℝ) + z 1 - r0 * (M + z 0)
          = ((m 1 : ℝ) - r0 * M) + ((z 1 : ℝ) - r0 * z 0) := by ring
      rw [e]
      have e2 : F1 * (W / M) = 2 * C1 * (W / M) + C2 * (W / M) := by rw [hF1]; ring
      refine le_trans (abs_add_le _ _) ?_
      linarith
    · have e : (m 1 : ℝ) + z 1 - (M + z 0) / r0
          = ((m 1 : ℝ) - M / r0) + ((z 1 : ℝ) - z 0 / r0) := by ring
      rw [e]
      have e2 : F2 * M = (K + 1) * M + 2 * (|α| * K + Z) * M := by rw [hF2]; ring
      refine le_trans (abs_add_le _ _) ?_
      linarith
  have hUpb : |(Up:ℝ)| ≤ 3 * C4 * W := by
    rw [cUp]
    refine le_trans (abs_sub _ _) (le_trans (add_le_add (abs_sub _ _) le_rfl) ?_)
    have e : 3 * C4 * W = C4 * W + C4 * W + C4 * W := by ring
    linarith
  -- not all zero
  have hne : Pi ≠ 0 ∨ Up ≠ 0 ∨ Si ≠ 0 := by
    by_contra h0
    simp only [not_or, not_not] at h0
    obtain ⟨h1, h2, h3⟩ := h0
    have key : Aq * d ^ 2 = z 0 ^ 2 * Pi + m 0 ^ 2 * Si - z 0 * m 0 * Up := by
      rw [hUp, hPi, hSi, hd]; ring
    rw [h1, h2, h3] at key
    simp only [mul_zero, add_zero, sub_zero] at key
    exact absurd key (mul_ne_zero hAq0 (pow_ne_zero 2 d01))
  -- the value at the deviations
  set v0 : ℝ := (z 0 : ℝ) - α * M with hv0
  set v1 : ℝ := (z 1 : ℝ) - α * m 1 with hv1
  have hval : (Pi:ℝ) * α ^ 2 - Up * α + Si = qf v0 v1 := by
    rw [cUp, cPi, cSi]
    simp only [hqf, hv0, hv1]
    ring
  have hv0b : |v0| ≤ Z / M := by rw [hv0, hM]; exact hv 0
  have hv1b : |v1| ≤ Z / M := hv 1
  have hqV : |qf v0 v1| ≤ C5 / M ^ 2 := by
    have hZM0 : 0 ≤ Z / M := le_trans (abs_nonneg _) hv0b
    have pr : ∀ x y c Bd : ℝ, |c| ≤ Bd → |x| ≤ Z / M → |y| ≤ Z / M →
        |c * x * y| ≤ Bd * (Z / M) * (Z / M) := by
      intro x y c Bd hc hx hy
      rw [abs_mul, abs_mul]
      have hB : 0 ≤ Bd := le_trans (abs_nonneg _) hc
      exact mul_le_mul (mul_le_mul hc hx (abs_nonneg _) hB) hy (abs_nonneg _)
        (mul_nonneg hB hZM0)
    have t1 := pr v1 v1 _ _ hAqD hv1b hv1b
    have t2 := pr v0 v1 _ _ hBqD hv0b hv1b
    have t3 := pr v0 v0 _ _ hAqD hv0b hv0b
    have e : qf v0 v1 = (Aq:ℝ) * v1 * v1 + Bq * v0 * v1 + Aq * v0 * v0 := by
      simp only [hqf]; ring
    have e2 : C5 / M ^ 2 = D2 * (Z / M) * (Z / M) + 3 * D2 * (Z / M) * (Z / M)
        + D2 * (Z / M) * (Z / M) := by
      rw [hC5]; field_simp; ring
    rw [e, e2]
    refine le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add t1 t2)) t3)
  -- the contradiction
  set H : ℝ := 3 * C4 * W + 2 with hH
  have hC4W : 0 ≤ C4 * W := mul_nonneg hC40 (le_trans zero_le_one hW)
  have hH2 : 2 ≤ H := by
    have e : 3 * C4 * W = 3 * (C4 * W) := by ring
    rw [hH]; linarith
  have e3 : 3 * C4 * W = 3 * (C4 * W) := by ring
  have hlow := hq Pi Up Si hne H hH2 (le_trans hPib (by rw [hH]; linarith))
    (le_trans hUpb (by rw [hH]; linarith)) (le_trans hSib (by rw [hH]; linarith))
  rw [hval] at hlow
  have h1 := le_trans hlow hqV
  rw [div_le_div_iff₀ (pow_pos (by linarith) _) (pow_pos hM0 2)] at h1
  have hHW : H ≤ (3 * C4 + 2) * W := by
    have e : (3 * C4 + 2) * W = 3 * C4 * W + 2 * W := by ring
    rw [hH]; linarith
  have h2 : C5 * H ^ A ≤ C5 * (3 * C4 + 2) ^ A * W ^ A := by
    have e : C5 * (3 * C4 + 2) ^ A * W ^ A = C5 * ((3 * C4 + 2) * W) ^ A := by
      rw [mul_pow]; ring
    rw [e]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hHW A) hC50
  have hWA1 : 1 ≤ W ^ A := one_le_pow₀ hW
  have h3 : C ^ 2 * W ^ A ≤ M ^ 2 := by
    have h4 : (C * W ^ A) ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (mul_nonneg hC0.le (le_trans zero_le_one hWA1)) hm0 2
    refine le_trans ?_ h4
    rw [mul_pow, sq (W ^ A)]
    exact mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (le_trans zero_le_one hWA1) hWA1)
      (sq_nonneg _)
  have h5 : c0 * C ^ 2 * W ^ A ≤ C5 * (3 * C4 + 2) ^ A * W ^ A := by
    refine le_trans ?_ (le_trans h1 h2)
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left h3 hc0.le
  have h6 := le_of_mul_le_mul_right h5 (lt_of_lt_of_le one_pos hWA1)
  have h7 : t4 < C := by rw [hC]; linarith
  rw [ht4, div_lt_iff₀ hc0, mul_comm C] at h7
  have h8 : C ≤ C ^ 2 := le_self_pow₀ hC1' two_ne_zero
  have h9 := mul_le_mul_of_nonneg_left h8 hc0.le
  linarith

/-! ### Lemma 7.11: double types, four triples -/

lemma finset_gap (S : Finset ℝ) : ∃ ε : ℝ, 0 < ε ∧ ∀ y ∈ S, y ≠ 0 → ε ≤ |y| := by
  classical
  set T : Finset ℝ := insert 1 ((S.filter (fun y => y ≠ 0)).image (fun y => |y|)) with hT
  have hne : T.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  refine ⟨T.min' hne, ?_, fun y hy hy0 => ?_⟩
  · have h := T.min'_mem hne
    rcases Finset.mem_insert.mp h with h1 | h1
    · rw [h1]; exact one_pos
    · obtain ⟨y, hy, e⟩ := Finset.mem_image.mp h1
      rw [← e]
      exact abs_pos.mpr (Finset.mem_filter.mp hy).2
  · exact T.min'_le _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hy0⟩, rfl⟩))

noncomputable def GG (s : ℝ) : ℝ := -1 - 1 / s ^ 2

noncomputable def MM (s : ℝ) : ℝ := 1 + 1 / (s ^ 2 + s)

noncomputable def det3 (s1 s2 s3 : ℝ) : ℝ :=
  (GG s2 * MM s3 - MM s2 * GG s3) - (GG s1 * MM s3 - MM s1 * GG s3)
    + (GG s1 * MM s2 - MM s1 * GG s2)

lemma ll_eq {s : ℝ} (hs : 0 < s) : ll s = gg s * MM s := by
  have h1 : s ^ 2 + s ≠ 0 := by positivity
  have h2 : s ≠ 0 := hs.ne'
  have h3 : s + 1 ≠ 0 := by positivity
  unfold ll gg MM
  field_simp
  ring

/-- The strict concavity: three distinct positive numbers give independent rows. -/
lemma det3_ne {s1 s2 s3 : ℝ} (h1 : 0 < s1) (h2 : 0 < s2) (h3 : 0 < s3) (n12 : s1 ≠ s2)
    (n13 : s1 ≠ s3) (n23 : s2 ≠ s3) : det3 s1 s2 s3 ≠ 0 := by
  have key : ∀ p u w : ℝ, 0 < p → 0 < u → 0 < w →
      det3 (1 / p) (1 / u) (1 / w) = -((u - p) * (w - p) * (u - w)
        * (p * u + p * w + u * w + p * u * w) / ((1 + p) * (1 + u) * (1 + w))) := by
    intro p u w hp hu hw
    have hG : ∀ q : ℝ, 0 < q → GG (1 / q) = -1 - q ^ 2 := by
      intro q hq
      unfold GG
      have := hq.ne'
      field_simp
    have hM : ∀ q : ℝ, 0 < q → MM (1 / q) = 1 + q ^ 2 / (1 + q) := by
      intro q hq
      unfold MM
      have := hq.ne'
      have : 1 + q ≠ 0 := by positivity
      have e : (1 / q) ^ 2 + 1 / q = (1 + q) / q ^ 2 := by field_simp
      rw [e, one_div_div]
    unfold det3
    rw [hG p hp, hG u hu, hG w hw, hM p hp, hM u hu, hM w hw]
    have a : 1 + p ≠ 0 := by positivity
    have b : 1 + u ≠ 0 := by positivity
    have c : 1 + w ≠ 0 := by positivity
    field_simp
    ring
  have p1 : 0 < 1 / s1 := by positivity
  have p2 : 0 < 1 / s2 := by positivity
  have p3 : 0 < 1 / s3 := by positivity
  have h := key _ _ _ p1 p2 p3
  rw [one_div_one_div, one_div_one_div, one_div_one_div] at h
  rw [h, neg_ne_zero]
  have inj : ∀ a b : ℝ, a ≠ b → 1 / a - 1 / b ≠ 0 := by
    intro a b hab hc
    rw [sub_eq_zero, one_div, one_div, inv_inj] at hc
    exact hab hc
  refine div_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (inj _ _ n12.symm) (inj _ _ n13.symm))
    (inj _ _ n23)) (ne_of_gt ?_)) (ne_of_gt (by positivity))
  positivity

set_option maxHeartbeats 2000000 in
theorem four_triples (α : ℝ) {K : ℝ} (hK : 1 ≤ K) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ (m z : Fin 4 → ℤ) (W ζ L : ℝ), 1 ≤ W → C * W ≤ (m 0 : ℝ) →
      (∀ i, m 0 ≤ m i) → (∀ i, (m i : ℝ) ≤ K * m 0) → m 1 ≠ m 2 → m 1 ≠ m 3 → m 2 ≠ m 3 →
      1 / K ≤ ζ → ζ ≤ K → 1 / K ≤ |L| → |L| ≤ K →
      (∀ i, |(m i : ℝ) * ((z i : ℝ) - α * m i) - ζ - L / m i| ≤ W / (m i : ℝ) ^ 2) →
      (∀ i j, i ≠ j → m i * z j - m j * z i ≠ 0) → False := by
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK
  set Z : ℝ := 2 * K + 1 with hZ
  set D : ℝ := 2 * K * Z with hD
  set D2 : ℝ := D ^ 2 with hD2
  set E1 : ℝ := K ^ 2 + K + 1 with hE1
  set C1 : ℝ := D2 * K * K * ((D + 1) * E1 * K) with hC1
  set η : ℝ := 1 / (4 * K) with hη
  set C6 : ℝ := C1 + 2 * C1 * (D2 * (2 * K + 2) + 3 * D2) with hC6
  set C7 : ℝ := D * (16 * K * D ^ 2 * C1 ^ 2 + 14 * K * D * C1 + 1 + K) with hC7
  have hZ1 : 1 ≤ Z := by rw [hZ]; linarith
  have hD1 : 1 ≤ D := by
    have := mul_le_mul hK hZ1 zero_le_one hK0.le
    rw [hD]; linarith
  have hD0 : 0 < D := lt_of_lt_of_le one_pos hD1
  have hD20 : 0 < D2 := by rw [hD2]; positivity
  have hE10 : 0 < E1 := by rw [hE1]; positivity
  have hC10 : 0 ≤ C1 := by rw [hC1]; positivity
  have hη0 : 0 < η := by rw [hη]; positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]; linarith
  have hC60 : 0 ≤ C6 := by rw [hC6]; positivity
  have hC70 : 0 ≤ C7 := by rw [hC7]; positivity
  -- the finite sets
  set NN : ℕ := ⌈3 * D2⌉₊ with hNN
  set I : Finset ℤ := Finset.Icc (-(NN:ℤ)) NN with hI
  have memI : ∀ x : ℤ, |(x:ℝ)| ≤ 3 * D2 → x ∈ I := by
    intro x hx
    have h1 : |(x:ℝ)| ≤ (NN:ℝ) := le_trans hx (Nat.le_ceil _)
    have h2 : |x| ≤ (NN:ℤ) := by exact_mod_cast h1
    rw [hI, Finset.mem_Icc]
    exact abs_le.mp h2
  set Roots : Finset ℝ := ((I ×ˢ I) ×ˢ ({1, -1} : Finset ℝ)).image
    (fun p => (-(p.1.2:ℝ) + p.2 * sqrt ((p.1.2:ℝ) ^ 2 - 4 * (p.1.1:ℝ) ^ 2)) / (2 * p.1.1))
    with hRoots
  set Vals : Finset ℝ := (Roots ×ˢ (I ×ˢ I)).image
    (fun p => (p.2.1:ℝ) * p.1 ^ 2 + p.2.2 * p.1 + p.2.1) with hVals
  set Svals : Finset ℝ := (Roots ×ˢ (I ×ˢ (I ×ˢ I))).image
    (fun p => ((p.2.2.1:ℝ) / p.2.1) * p.1 + (-(p.2.2.2:ℝ) / p.2.1)) with hSvals
  set Dets : Finset ℝ := (Svals ×ˢ (Svals ×ˢ Svals)).image
    (fun p => det3 p.1 p.2.1 p.2.2) with hDets
  obtain ⟨ε1, hε1, gap1⟩ := finset_gap Vals
  obtain ⟨ε2, hε2, gap2⟩ := finset_gap Dets
  set μ : ℝ := min (1 / (4 * D2)) (η ^ 2) with hμ
  have hμ0 : 0 < μ := lt_min (by positivity) (pow_pos hη0 2)
  set t1 : ℝ := 2 * E1 with ht1
  set t2 : ℝ := C1 / μ with ht2
  set t3 : ℝ := 4 * C1 / η with ht3
  set t4 : ℝ := 4 * D * C1 with ht4
  set t5 : ℝ := C6 / ε1 with ht5
  set t6 : ℝ := 60 * K * C7 / (ε2 * η) with ht6
  have n1 : 0 ≤ t1 := by rw [ht1]; positivity
  have n2 : 0 ≤ t2 := by rw [ht2]; positivity
  have n3 : 0 ≤ t3 := by rw [ht3]; positivity
  have n4 : 0 ≤ t4 := by rw [ht4]; positivity
  have n5 : 0 ≤ t5 := by rw [ht5]; positivity
  have n6 : 0 ≤ t6 := by rw [ht6]; positivity
  set C : ℝ := t1 + t2 + t3 + t4 + t5 + t6 + 2 with hC
  have hC1' : 1 ≤ C := by rw [hC]; linarith
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1'
  refine ⟨C, hC1', fun m z W ζ L hW hm0 hmin hmax n12 n13 n23 hζ1 hζ2 hL1 hL2 hξ hdne => ?_⟩
  have hW0 : 0 < W := lt_of_lt_of_le one_pos hW
  have hM1 : 1 ≤ (m 0 : ℝ) := le_trans (one_le_mul_of_one_le_of_one_le hC1' hW) hm0
  set M : ℝ := (m 0 : ℝ) with hM
  have hM0 : 0 < M := lt_of_lt_of_le one_pos hM1
  have hWleM : W ≤ M := le_trans (le_mul_of_one_le_left hW0.le hC1') hm0
  have hWM2 : W / M ^ 2 ≤ 1 / M := by
    rw [div_le_div_iff₀ (pow_pos hM0 2) hM0, one_mul, sq]
    exact mul_le_mul_of_nonneg_right hWleM hM0.le
  have hWM1 : W / M ^ 2 ≤ 1 := le_trans hWM2 (by rw [div_le_one hM0]; exact hM1)
  have hCM : ∀ X : ℝ, 0 ≤ X → ∀ y : ℝ, 0 < y → X / y < C → X / M < y := by
    intro X hX y hy h
    rw [div_lt_iff₀ hy] at h
    rw [div_lt_iff₀ hM0]
    refine lt_of_lt_of_le h ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (le_trans (le_mul_of_one_le_right hC0.le hW) hm0) hy.le
  have hmi : ∀ i, M ≤ (m i : ℝ) := fun i => by rw [hM]; exact_mod_cast hmin i
  have hmi0 : ∀ i, (0:ℝ) < m i := fun i => lt_of_lt_of_le hM0 (hmi i)
  have herr : ∀ i, |(m i : ℝ) * ((z i : ℝ) - α * m i) - ζ - L / m i| ≤ W / M ^ 2 := fun i =>
    le_trans (hξ i) (div_le_div_of_nonneg_left hW0.le (pow_pos hM0 2)
      (pow_le_pow_left₀ hM0.le (hmi i) 2))
  have hζ0 : 0 < ζ := lt_of_lt_of_le (by positivity) hζ1
  have hξZ : ∀ i, |(m i : ℝ) * ((z i : ℝ) - α * m i)| ≤ Z := by
    intro i
    have h1 := le_trans (herr i) hWM1
    have h2 : |L / (m i : ℝ)| ≤ K := by
      rw [abs_div, abs_of_pos (hmi0 i), div_le_iff₀ (hmi0 i)]
      exact le_trans hL2 (le_mul_of_one_le_right hK0.le (le_trans hM1 (hmi i)))
    have e : (m i : ℝ) * ((z i : ℝ) - α * m i)
        = ((m i : ℝ) * ((z i : ℝ) - α * m i) - ζ - L / m i) + ζ + L / m i := by ring
    rw [e]
    refine le_trans (abs_add_le _ _) (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
    rw [abs_of_pos hζ0, hZ]
    linarith
  have hdb : ∀ i j : Fin 4, |((m i * z j - m j * z i : ℤ) : ℝ)| ≤ D := by
    intro i j
    have hr : ∀ i j : Fin 4, (m i : ℝ) ≤ K * m j := fun i j =>
      le_trans (hmax i) (mul_le_mul_of_nonneg_left (hmi j) hK0.le)
    push_cast
    exact det_bound α _ _ _ _ K Z (hmi0 i) (hmi0 j) (hr i j) (hr j i) (hξZ i) (hξZ j)
  set d : ℤ := m 0 * z 1 - m 1 * z 0 with hd
  have d01 : d ≠ 0 := hdne 0 1 (by decide)
  have hdr : (d:ℝ) ≠ 0 := by exact_mod_cast d01
  have hdD : |(d:ℝ)| ≤ D := hdb 0 1
  have hd1 : (1:ℝ) ≤ |(d:ℝ)| := by exact_mod_cast Int.one_le_abs d01
  set p : Fin 4 → ℤ := fun i => m 0 * z i - m i * z 0 with hp
  set q : Fin 4 → ℤ := fun i => m 1 * z i - m i * z 1 with hq
  set r : Fin 4 → ℝ := fun i => (m i : ℝ) / M with hr
  have hr1 : ∀ i, 1 ≤ r i := fun i => by
    simp only [hr]; rw [le_div_iff₀ hM0, one_mul]; exact hmi i
  have hrK : ∀ i, r i ≤ K := fun i => by
    simp only [hr]; rw [div_le_iff₀ hM0]; exact hmax i
  have hr0 : ∀ i, 0 < r i := fun i => lt_of_lt_of_le one_pos (hr1 i)
  have hmr : ∀ i, (m i : ℝ) = r i * M := fun i => by simp only [hr]; field_simp
  have hpD : ∀ i, |(p i:ℝ)| ≤ D := fun i => hdb 0 i
  have hqD : ∀ i, |(q i:ℝ)| ≤ D := fun i => hdb 1 i
  have hid : ∀ i, M * (q i : ℝ) - (m 1 : ℝ) * (p i) + (m i : ℝ) * d = 0 := by
    intro i
    have h : m 0 * q i - m 1 * p i + m i * d = 0 := by simp only [hp, hq, hd]; ring
    rw [hM]; exact_mod_cast h
  have haff : ∀ i, r i = ((p i:ℝ) / d) * r 1 + (-(q i:ℝ) / d) := by
    intro i
    have h := hid i
    rw [hmr i, hmr 1] at h
    have h' : M * ((q i:ℝ) - r 1 * p i + r i * d) = 0 := by linear_combination h
    have h'' := (mul_eq_zero.mp h').resolve_left hM0.ne'
    field_simp
    linear_combination h''
  -- the expansions
  have hll : ∀ s : ℝ, 1 ≤ s → s ≤ K → |ll s| ≤ K := by
    intro s h1 h2
    have hs : 0 < s := lt_of_lt_of_le one_pos h1
    have h3 : 1 / s ^ 2 ≤ 1 := by
      rw [div_le_one (pow_pos hs 2)]; exact one_le_pow₀ h1
    have h4 : 0 ≤ 1 / s ^ 2 := by positivity
    unfold ll
    rw [abs_le]
    exact ⟨by linarith, by linarith⟩
  have hdet : ∀ i, |(p i : ℝ) - ζ * gg (r i) - (L / M) * ll (r i)| ≤ (1 + K) * (W / M ^ 2) := by
    intro i
    set η0 : ℝ := M * ((z 0 : ℝ) - α * M) - ζ - L / M with hη0'
    set ηi : ℝ := (m i : ℝ) * ((z i : ℝ) - α * m i) - ζ - L / m i with hηi
    have b0 : |η0| ≤ W / M ^ 2 := by
      have h := herr 0
      rw [← hM] at h
      exact h
    have bi : |ηi| ≤ W / M ^ 2 := herr i
    have e : (p i : ℝ) - ζ * gg (r i) - (L / M) * ll (r i) = (1 / r i) * ηi - r i * η0 := by
      have h := det_xi α M (m i) (z 0) (z i) hM0.ne' (hmi0 i).ne'
      have c1 : (p i : ℝ) = M * (z i : ℝ) - (m i : ℝ) * (z 0 : ℝ) := by
        simp only [hp]; push_cast; rw [hM]
      have c2 : M / (m i : ℝ) = 1 / r i := by
        rw [hmr i]; have := (hr0 i).ne'; field_simp
      have c3 : (m i : ℝ) / M = r i := rfl
      have e1 : (m i : ℝ) * ((z i : ℝ) - α * m i) = ηi + ζ + L / (r i * M) := by
        rw [hηi, ← hmr i]; ring
      have e0 : M * ((z 0 : ℝ) - α * M) = η0 + ζ + L / M := by rw [hη0']; ring
      rw [c1, h, c2, c3, e1, e0]
      unfold gg ll
      have := (hr0 i).ne'
      have := hM0.ne'
      field_simp
      ring
    rw [e]
    have a1 : |(1 / r i) * ηi| ≤ W / M ^ 2 := by
      have hri := hr0 i
      rw [abs_mul, abs_of_pos (by positivity : (0:ℝ) < 1 / r i)]
      have h1 : 1 / r i ≤ 1 := by rw [div_le_one (hr0 i)]; exact hr1 i
      exact le_trans (mul_le_mul h1 bi (abs_nonneg _) zero_le_one) (by rw [one_mul])
    have a2 : |r i * η0| ≤ K * (W / M ^ 2) := by
      rw [abs_mul, abs_of_pos (hr0 i)]
      exact mul_le_mul (hrK i) b0 (abs_nonneg _) hK0.le
    refine le_trans (abs_sub _ _) ?_
    have e2 : (1 + K) * (W / M ^ 2) = W / M ^ 2 + K * (W / M ^ 2) := by ring
    linarith
  have he : ∀ i, |(p i : ℝ) - ζ * gg (r i)| ≤ E1 / M := by
    intro i
    have a1 : |(L / M) * ll (r i)| ≤ K ^ 2 / M := by
      rw [abs_mul, abs_div, abs_of_pos hM0, div_mul_eq_mul_div, sq]
      exact div_le_div_of_nonneg_right
        (mul_le_mul hL2 (hll _ (hr1 i) (hrK i)) (abs_nonneg _) hK0.le) hM0.le
    have a2 : (1 + K) * (W / M ^ 2) ≤ (1 + K) * (1 / M) :=
      mul_le_mul_of_nonneg_left hWM2 (by linarith)
    have e : (p i : ℝ) - ζ * gg (r i)
        = ((p i : ℝ) - ζ * gg (r i) - (L / M) * ll (r i)) + (L / M) * ll (r i) := by ring
    have e2 : E1 / M = (1 + K) * (1 / M) + K ^ 2 / M := by rw [hE1]; ring
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    linarith [hdet i]
  have hpd : ((p 1 : ℤ) : ℝ) = (d:ℝ) := by simp only [hp, hd]
  have e1 : |(d:ℝ) - ζ * gg (r 1)| ≤ E1 / M := by rw [← hpd]; exact he 1
  have hrη : 1 + η ≤ r 1 := by
    have h1 : E1 / M ≤ 1 / 2 := by
      have h := hCM E1 hE10.le (1 / 2) (by norm_num) (by
        have : t1 < C := by rw [hC]; linarith
        rw [ht1] at this
        have e : E1 / (1 / 2) = 2 * E1 := by ring
        rw [e]; exact this)
      exact h.le
    have h4 : 1 / 2 ≤ |ζ * gg (r 1)| := by
      have h5 := le_trans e1 h1
      have h6 := abs_sub_abs_le_abs_sub (d:ℝ) (ζ * gg (r 1))
      linarith
    have hg : |gg (r 1)| ≤ 2 * (r 1 - 1) := by
      have hs := hr0 1
      have e : gg (r 1) = -((r 1 - 1) * ((r 1 + 1) / r 1)) := by
        have := hs.ne'
        unfold gg; field_simp; ring
      have h7 : (r 1 + 1) / r 1 ≤ 2 := by
        rw [div_le_iff₀ hs]; have := hr1 1; linarith
      have h8 : 0 ≤ r 1 - 1 := by have := hr1 1; linarith
      rw [e, abs_neg, abs_of_nonneg (mul_nonneg h8 (by positivity)), mul_comm 2]
      exact mul_le_mul_of_nonneg_left h7 h8
    have h8 : 1 / 2 ≤ K * (2 * (r 1 - 1)) := by
      rw [abs_mul, abs_of_pos hζ0] at h4
      exact le_trans h4 (mul_le_mul hζ2 hg (abs_nonneg _) hK0.le)
    have h9 : η ≤ r 1 - 1 := by
      rw [hη, div_le_iff₀ (by positivity)]
      have e : (r 1 - 1) * (4 * K) = 2 * (K * (2 * (r 1 - 1))) := by ring
      linarith
    linarith
  -- the quadratics
  set Aq : Fin 4 → ℤ := fun i => -(p i * q i) with hAq
  set Bq : Fin 4 → ℤ := fun i => p i ^ 2 + q i ^ 2 - d ^ 2 with hBq
  have hAqr : ∀ i, (Aq i:ℝ) = -((p i:ℝ) * q i) := fun i => by simp only [hAq]; push_cast; ring
  have hBqr : ∀ i, (Bq i:ℝ) = (p i:ℝ) ^ 2 + (q i:ℝ) ^ 2 - (d:ℝ) ^ 2 := fun i => by
    simp only [hBq]; push_cast; ring
  have hsqD : ∀ x : ℝ, |x| ≤ D → x ^ 2 ≤ D2 := by
    intro x hx
    rw [hD2, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hx 2
  have hAqD : ∀ i, |(Aq i:ℝ)| ≤ D2 := fun i => by
    rw [hAqr, abs_neg, abs_mul, hD2, sq]
    exact mul_le_mul (hpD i) (hqD i) (abs_nonneg _) hD0.le
  have hBqD : ∀ i, |(Bq i:ℝ)| ≤ 3 * D2 := fun i => by
    rw [hBqr, abs_le]
    have a := hsqD _ (hpD i)
    have b := hsqD _ (hqD i)
    have c := hsqD _ hdD
    exact ⟨by linarith [sq_nonneg (p i:ℝ), sq_nonneg (q i:ℝ)], by linarith [sq_nonneg (d:ℝ)]⟩
  have hQ : ∀ i, |(Aq i:ℝ) * r 1 ^ 2 + Bq i * r 1 + Aq i| ≤ C1 / M := by
    intro i
    have hg : gg (r i) - ((p i:ℝ) / d) * gg (r 1)
        = (((p i:ℝ) / d) * ((d:ℝ) - ζ * gg (r 1)) - ((p i:ℝ) - ζ * gg (r i))) / ζ := by
      have := hζ0.ne'
      field_simp
      ring
    have hpd' : |(p i:ℝ) / d| ≤ D := by
      rw [abs_div, div_le_iff₀ (lt_of_lt_of_le one_pos hd1)]
      exact le_trans (hpD i) (le_mul_of_one_le_right hD0.le hd1)
    have hE1M : 0 ≤ E1 / M := div_nonneg hE10.le hM0.le
    have hgb : |gg (r i) - ((p i:ℝ) / d) * gg (r 1)| ≤ (D + 1) * E1 * K / M := by
      rw [hg, abs_div, abs_of_pos hζ0, div_le_iff₀ hζ0]
      have t1 : |(p i:ℝ) / d * ((d:ℝ) - ζ * gg (r 1))| ≤ D * (E1 / M) := by
        rw [abs_mul]; exact mul_le_mul hpd' e1 (abs_nonneg _) hD0.le
      have h1 : |(p i:ℝ) / d * ((d:ℝ) - ζ * gg (r 1)) - ((p i:ℝ) - ζ * gg (r i))|
          ≤ (D + 1) * (E1 / M) := by
        refine le_trans (abs_sub _ _) ?_
        have := he i
        linarith
      refine le_trans h1 ?_
      have hKζ : 1 ≤ K * ζ := by
        have := (div_le_iff₀ hK0).mp hζ1
        linarith
      have h2 : 0 ≤ (D + 1) * (E1 / M) := mul_nonneg (by linarith) hE1M
      have e : (D + 1) * E1 * K / M * ζ = (D + 1) * (E1 / M) * (K * ζ) := by ring
      rw [e]
      exact le_mul_of_one_le_right h2 hKζ
    have hri := (hr0 i).ne'
    have hr1' := (hr0 1).ne'
    rw [hAqr, hBqr, quad_eq_g hdr hr1' hri (haff i)]
    rw [abs_mul, abs_mul, abs_mul, abs_neg, abs_of_nonneg (sq_nonneg (d:ℝ)), abs_of_pos (hr0 1),
      abs_of_pos (hr0 i)]
    have h1 : (d:ℝ) ^ 2 * r 1 * r i ≤ D2 * K * K :=
      mul_le_mul (mul_le_mul (hsqD _ hdD) (hrK 1) (hr0 1).le hD20.le) (hrK i) (hr0 i).le
        (mul_nonneg hD20.le hK0.le)
    have h2 := mul_le_mul h1 hgb (abs_nonneg _) (mul_nonneg (mul_nonneg hD20.le hK0.le) hK0.le)
    refine le_trans h2 (le_of_eq ?_)
    rw [hC1]; ring
  -- the common root
  have d02 : p 2 ≠ 0 := hdne 0 2 (by decide)
  have d12 : q 2 ≠ 0 := hdne 1 2 (by decide)
  have hAq2 : Aq 2 ≠ 0 := neg_ne_zero.mpr (mul_ne_zero d02 d12)
  have hC1M : C1 / M < μ := hCM C1 hC10 μ hμ0 (by
    have : t2 < C := by rw [hC]; linarith
    rwa [ht2] at this)
  have hQ2 := lt_of_le_of_lt (hQ 2) hC1M
  obtain ⟨s, hs, r0, hr0f, hroot, hnear⟩ := near_root hAq2 hη0 hrη (hAqD 2)
    (lt_of_lt_of_le hQ2 (min_le_left _ _)) (lt_of_lt_of_le hQ2 (min_le_right _ _))
  have hnear' : |r 1 - r0| ≤ 2 * C1 / M := by
    refine le_trans hnear ?_
    have e : 2 * C1 / M = 2 * (C1 / M) := by ring
    linarith [hQ 2]
  have hsmallη : 2 * C1 / M ≤ η / 2 := by
    refine (hCM (2 * C1) (by linarith) (η / 2) (by linarith) ?_).le
    have : t3 < C := by rw [hC]; linarith
    rw [ht3] at this
    have e : 2 * C1 / (η / 2) = 4 * C1 / η := by ring
    rwa [e]
  have hr0η := le_trans hnear' hsmallη
  have hr0low : 1 + η / 2 ≤ r0 := by
    have := (abs_le.mp hr0η).2
    linarith
  have hr0up : r0 ≤ K + 1 := by
    have h := (abs_le.mp hr0η).1
    have := hrK 1
    linarith
  have hr00 : 0 < r0 := by linarith
  have hr0mem : r0 ∈ Roots := by
    rw [hRoots, Finset.mem_image]
    refine ⟨((Aq 2, Bq 2), s), ?_, hr0f.symm⟩
    rw [Finset.mem_product, Finset.mem_product]
    refine ⟨⟨memI _ (le_trans (hAqD 2) (by linarith)), memI _ (hBqD 2)⟩, ?_⟩
    rcases hs with h | h <;> simp [h]
  have hroot3 : (Aq 3:ℝ) * r0 ^ 2 + Bq 3 * r0 + Aq 3 = 0 := by
    set v : ℝ := (Aq 3:ℝ) * r0 ^ 2 + Bq 3 * r0 + Aq 3 with hv
    have hvmem : v ∈ Vals := by
      rw [hVals, Finset.mem_image]
      refine ⟨(r0, (Aq 3, Bq 3)), ?_, rfl⟩
      rw [Finset.mem_product, Finset.mem_product]
      exact ⟨hr0mem, memI _ (le_trans (hAqD 3) (by linarith)), memI _ (hBqD 3)⟩
    have hvb : |v| ≤ C6 / M := by
      have e : v = ((Aq 3:ℝ) * r 1 ^ 2 + Bq 3 * r 1 + Aq 3)
          + (r0 - r 1) * ((Aq 3:ℝ) * (r0 + r 1) + Bq 3) := by rw [hv]; ring
      have b1 : |(Aq 3:ℝ) * (r0 + r 1) + Bq 3| ≤ D2 * (2 * K + 2) + 3 * D2 := by
        have h1 : |(Aq 3:ℝ) * (r0 + r 1)| ≤ D2 * (2 * K + 2) := by
          rw [abs_mul]
          refine mul_le_mul (hAqD 3) ?_ (abs_nonneg _) hD20.le
          rw [abs_of_pos (add_pos hr00 (hr0 1))]
          have := hrK 1
          linarith
        exact le_trans (abs_add_le _ _) (add_le_add h1 (hBqD 3))
      have b2 : |(r0 - r 1) * ((Aq 3:ℝ) * (r0 + r 1) + Bq 3)|
          ≤ 2 * C1 / M * (D2 * (2 * K + 2) + 3 * D2) := by
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul hnear' b1 (abs_nonneg _) (div_nonneg (by linarith) hM0.le)
      have e2 : C6 / M = C1 / M + 2 * C1 / M * (D2 * (2 * K + 2) + 3 * D2) := by
        rw [hC6]; ring
      rw [e, e2]
      exact le_trans (abs_add_le _ _) (add_le_add (hQ 3) b2)
    by_contra hne
    have h1 := gap1 v hvmem hne
    have h2 : C6 / M < ε1 := hCM C6 hC60 ε1 hε1 (by
      have : t5 < C := by rw [hC]; linarith
      rwa [ht5] at this)
    linarith
  have hrootAll : ∀ i : Fin 4, i ≠ 0 → (Aq i:ℝ) * r0 ^ 2 + Bq i * r0 + Aq i = 0 := by
    intro i hi
    have cases : ∀ j : Fin 4, j ≠ 0 → j = 1 ∨ j = 2 ∨ j = 3 := by decide
    rcases cases i hi with h | h | h
    · have q1 : (q 1 : ℝ) = 0 := by simp only [hq, sub_self, Int.cast_zero]
      rw [h, hAqr, hBqr, q1, hpd]
      ring
    · rw [h]; exact hroot
    · rw [h]; exact hroot3
  -- the three numbers
  set S : Fin 4 → ℝ := fun i => ((p i:ℝ) / d) * r0 + (-(q i:ℝ) / d) with hS
  have hSmem : ∀ i, S i ∈ Svals := by
    intro i
    rw [hSvals, Finset.mem_image]
    refine ⟨(r0, (d, p i, q i)), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_product, Finset.mem_product]
    have h3 : D ≤ 3 * D2 := by
      have : D ≤ D2 := by rw [hD2]; exact le_self_pow₀ hD1 two_ne_zero
      linarith
    exact ⟨hr0mem, memI _ (le_trans hdD h3), memI _ (le_trans (hpD i) h3),
      memI _ (le_trans (hqD i) h3)⟩
  have hrS : ∀ i, r i - S i = ((p i:ℝ) / d) * (r 1 - r0) := by
    intro i
    rw [haff i]
    simp only [hS]; ring
  have hpd0 : ∀ i : Fin 4, i ≠ 0 → 1 / D ≤ |(p i:ℝ) / d| ∧ |(p i:ℝ) / d| ≤ D := by
    intro i hi
    have p1 : (1:ℝ) ≤ |(p i:ℝ)| := by exact_mod_cast Int.one_le_abs (hdne 0 i hi.symm)
    rw [abs_div]
    constructor
    · exact div_le_div₀ (abs_nonneg _) p1 (lt_of_lt_of_le one_pos hd1) hdD
    · rw [div_le_iff₀ (lt_of_lt_of_le one_pos hd1)]
      exact le_trans (hpD i) (le_mul_of_one_le_right hD0.le hd1)
  have hrSb : ∀ i : Fin 4, i ≠ 0 → |r i - S i| ≤ 2 * D * C1 / M := by
    intro i hi
    rw [hrS, abs_mul]
    refine le_trans (mul_le_mul (hpd0 i hi).2 hnear' (abs_nonneg _) hD0.le) (le_of_eq (by ring))
  have hSlow : ∀ i : Fin 4, i ≠ 0 → 1 / 2 ≤ S i := by
    intro i hi
    have h1 : 2 * D * C1 / M ≤ 1 / 2 := by
      refine (hCM (2 * D * C1) (mul_nonneg (by linarith) hC10) (1 / 2) (by norm_num) ?_).le
      have : t4 < C := by rw [hC]; linarith
      rw [ht4] at this
      have e : 2 * D * C1 / (1 / 2) = 4 * D * C1 := by ring
      rwa [e]
    have h2 := (abs_le.mp (le_trans (hrSb i hi) h1)).2
    have := hr1 i
    linarith
  have hS0 : ∀ i : Fin 4, i ≠ 0 → 0 < S i := fun i hi =>
    lt_of_lt_of_le (by norm_num) (hSlow i hi)
  have hgg0 : gg r0 ≠ 0 ∧ η / 2 ≤ |gg r0| := by
    have h1 : 1 / r0 ≤ 1 := by rw [div_le_one hr00]; linarith
    have h2 : η / 2 ≤ -(gg r0) := by unfold gg; linarith
    exact ⟨fun h => by rw [h] at h2; linarith, le_trans h2 (neg_le_abs _)⟩
  have hggS : ∀ i : Fin 4, i ≠ 0 → gg (S i) = ((p i:ℝ) / d) * gg r0 := by
    intro i hi
    have h := hrootAll i hi
    have hSi := (hS0 i hi).ne'
    rw [hAqr, hBqr, quad_eq_g hdr hr00.ne' hSi rfl] at h
    have hne : -((d:ℝ) ^ 2) * r0 * S i ≠ 0 :=
      mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 hdr)) hr00.ne') hSi
    have h' := (mul_eq_zero.mp h).resolve_left hne
    exact sub_eq_zero.mp h'
  have hSne : ∀ i j : Fin 4, i ≠ 0 → j ≠ 0 → m i ≠ m j → S i ≠ S j := by
    intro i j hi hj hm heq
    have h1 := hggS i hi
    have h2 := hggS j hj
    rw [heq, h2] at h1
    have h3 := mul_right_cancel₀ hgg0.1 h1
    have h4 : (p j : ℝ) = p i := by
      field_simp at h3
      exact h3
    have h5 : (q j : ℝ) = q i := by
      have h6 := heq
      simp only [hS] at h6
      rw [← h4] at h6
      have h7 := add_left_cancel h6
      field_simp at h7
      linear_combination h7
    have a := hid i
    have b := hid j
    rw [h4, h5] at b
    have h8 : ((m i : ℝ) - m j) * d = 0 := by linear_combination a - b
    have h9 := (mul_eq_zero.mp h8).resolve_right hdr
    rw [sub_eq_zero] at h9
    exact hm (by exact_mod_cast h9)
  set δ : ℝ := r 1 - r0 with hδ
  set e : ℝ := ζ * gg r0 - d with hee
  set u3 : ℝ := L * gg r0 / M with hu3
  have heqn : ∀ i : Fin 4, i ≠ 0 → |e + ζ * δ * GG (S i) + u3 * MM (S i)| ≤ C7 * (W / M ^ 2) := by
    intro i hi
    set a : ℝ := (p i:ℝ) / d with ha
    have ha1 := (hpd0 i hi).1
    have ha0 : a ≠ 0 := by
      intro h
      rw [← ha, h, abs_zero] at ha1
      exact absurd ha1 (not_le.mpr (by positivity))
    have hsi := hS0 i hi
    have hsl := hSlow i hi
    have hri := hr0 i
    have hri1 := hr1 i
    set θ : ℝ := (p i : ℝ) - ζ * gg (r i) - (L / M) * ll (r i) with hθ
    set τ : ℝ := (r i - S i) ^ 2 / (r i * S i ^ 2) with hτ
    set Δ : ℝ := ll (r i) - ll (S i) with hΔ
    have hgr : gg (r i) = gg (S i) + GG (S i) * (r i - S i) + τ := by
      have := hri.ne'
      have := hsi.ne'
      rw [hτ]; unfold gg GG; field_simp; ring
    have hrsa : r i - S i = a * δ := hrS i
    have hpa : (p i : ℝ) = a * d := by rw [ha]; field_simp
    have hlla : ll (S i) = a * gg r0 * MM (S i) := by rw [ll_eq hsi, hggS i hi]
    have key : a * (e + ζ * δ * GG (S i) + u3 * MM (S i)) = -(ζ * τ + (L / M) * Δ + θ) := by
      have h1 : (p i : ℝ) = ζ * gg (r i) + (L / M) * ll (r i) + θ := by rw [hθ]; ring
      have h2 : ll (r i) = ll (S i) + Δ := by rw [hΔ]; ring
      have h4 : gg (S i) = a * gg r0 := hggS i hi
      rw [h2, hgr, h4, hlla, hrsa] at h1
      have h3 : u3 = L / M * gg r0 := by rw [hu3]; ring
      rw [h3, hee]
      linear_combination -h1 + hpa
    have hτb : |τ| ≤ 16 * D ^ 2 * C1 ^ 2 / M ^ 2 := by
      have h1 : 1 / 4 ≤ r i * S i ^ 2 := by
        have h2 : (1 / 2 : ℝ) ^ 2 ≤ S i ^ 2 := pow_le_pow_left₀ (by norm_num) hsl 2
        have h3 : S i ^ 2 ≤ r i * S i ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hri1
        have e4 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
        linarith
      have h4 : |τ| = (r i - S i) ^ 2 / (r i * S i ^ 2) := by
        rw [hτ, abs_of_nonneg (div_nonneg (sq_nonneg _) (by linarith))]
      have h5 : (r i - S i) ^ 2 ≤ (2 * D * C1 / M) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hrSb i hi) 2
      have h6 := div_le_div₀ (sq_nonneg _) h5 (by norm_num : (0:ℝ) < 1 / 4) h1
      rw [h4]
      refine le_trans h6 (le_of_eq ?_)
      ring
    have hΔb : |Δ| ≤ 14 * D * C1 / M := by
      have h1 : Δ = -((r i - S i) * (1 / (r i * S i ^ 2) + 1 / (r i ^ 2 * S i) + 1)) := by
        have := hri.ne'
        have := hsi.ne'
        rw [hΔ]; unfold ll; field_simp; ring
      have h2 : (1 / 2 : ℝ) ^ 2 ≤ S i ^ 2 := pow_le_pow_left₀ (by norm_num) hsl 2
      have h3 : 1 / (r i * S i ^ 2) ≤ 4 := by
        rw [div_le_iff₀ (mul_pos hri (pow_pos hsi 2))]
        have := le_mul_of_one_le_left (sq_nonneg (S i)) hri1
        have e4 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
        linarith
      have h4 : 1 / (r i ^ 2 * S i) ≤ 2 := by
        rw [div_le_iff₀ (mul_pos (pow_pos hri 2) hsi)]
        have := le_mul_of_one_le_left hsi.le (one_le_pow₀ hri1 (n := 2))
        linarith
      have h5 : |1 / (r i * S i ^ 2) + 1 / (r i ^ 2 * S i) + 1| ≤ 7 := by
        have p1 : 0 ≤ 1 / (r i * S i ^ 2) := by positivity
        have p2 : 0 ≤ 1 / (r i ^ 2 * S i) := by positivity
        rw [abs_of_nonneg (by linarith)]
        linarith
      rw [h1, abs_neg, abs_mul]
      refine le_trans (mul_le_mul (hrSb i hi) h5 (abs_nonneg _)
        (div_nonneg (mul_nonneg (by linarith) hC10) hM0.le)) (le_of_eq (by ring))
    have hrhs : |-(ζ * τ + (L / M) * Δ + θ)|
        ≤ (16 * K * D ^ 2 * C1 ^ 2 + 14 * K * D * C1 + 1 + K) * (W / M ^ 2) := by
      have hunit : 1 / M ^ 2 ≤ W / M ^ 2 := div_le_div_of_nonneg_right hW (sq_nonneg _)
      have a1 : |ζ * τ| ≤ 16 * K * D ^ 2 * C1 ^ 2 * (W / M ^ 2) := by
        rw [abs_mul, abs_of_pos hζ0]
        refine le_trans (mul_le_mul hζ2 hτb (abs_nonneg _) hK0.le) ?_
        have e1 : K * (16 * D ^ 2 * C1 ^ 2 / M ^ 2) = 16 * K * D ^ 2 * C1 ^ 2 * (1 / M ^ 2) := by
          ring
        rw [e1]
        exact mul_le_mul_of_nonneg_left hunit
          (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) hK0.le) (sq_nonneg _)) (sq_nonneg _))
      have a2 : |(L / M) * Δ| ≤ 14 * K * D * C1 * (W / M ^ 2) := by
        rw [abs_mul, abs_div, abs_of_pos hM0]
        refine le_trans (mul_le_mul (div_le_div_of_nonneg_right hL2 hM0.le) hΔb (abs_nonneg _)
          (div_nonneg hK0.le hM0.le)) ?_
        have e1 : K / M * (14 * D * C1 / M) = 14 * K * D * C1 * (1 / M ^ 2) := by ring
        rw [e1]
        exact mul_le_mul_of_nonneg_left hunit
          (mul_nonneg (mul_nonneg (by linarith) hD0.le) hC10)
      have a3 : |θ| ≤ (1 + K) * (W / M ^ 2) := hdet i
      rw [abs_neg]
      have e2 : (16 * K * D ^ 2 * C1 ^ 2 + 14 * K * D * C1 + 1 + K) * (W / M ^ 2)
          = 16 * K * D ^ 2 * C1 ^ 2 * (W / M ^ 2) + 14 * K * D * C1 * (W / M ^ 2)
            + (1 + K) * (W / M ^ 2) := by ring
      rw [e2]
      exact le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add a1 a2)) a3)
    rw [← key, abs_mul] at hrhs
    set X : ℝ := e + ζ * δ * GG (S i) + u3 * MM (S i) with hX
    have h1 : 1 / D * |X| ≤ |a| * |X| := mul_le_mul_of_nonneg_right ha1 (abs_nonneg _)
    have h2 := le_trans h1 hrhs
    rw [one_div_mul_eq_div, div_le_iff₀ hD0] at h2
    refine le_trans h2 (le_of_eq ?_)
    rw [hC7]; ring
  have n01 : (1 : Fin 4) ≠ 0 := by decide
  have n02 : (2 : Fin 4) ≠ 0 := by decide
  have n03 : (3 : Fin 4) ≠ 0 := by decide
  have hdetne := det3_ne (hS0 1 n01) (hS0 2 n02) (hS0 3 n03) (hSne 1 2 n01 n02 n12)
    (hSne 1 3 n01 n03 n13) (hSne 2 3 n02 n03 n23)
  have hdetmem : det3 (S 1) (S 2) (S 3) ∈ Dets := by
    rw [hDets, Finset.mem_image]
    refine ⟨(S 1, S 2, S 3), ?_, rfl⟩
    rw [Finset.mem_product, Finset.mem_product]
    exact ⟨hSmem 1, hSmem 2, hSmem 3⟩
  have hdetlow := gap2 _ hdetmem hdetne
  have hGb : ∀ i : Fin 4, i ≠ 0 → -5 ≤ GG (S i) ∧ GG (S i) ≤ -1 := by
    intro i hi
    have h2 : (1 / 2 : ℝ) ^ 2 ≤ S i ^ 2 := pow_le_pow_left₀ (by norm_num) (hSlow i hi) 2
    have h3 : 1 / S i ^ 2 ≤ 4 := by
      rw [div_le_iff₀ (pow_pos (hS0 i hi) 2)]
      have e4 : (1 / 2 : ℝ) ^ 2 = 1 / 4 := by norm_num
      linarith
    have h4 : 0 ≤ 1 / S i ^ 2 := by positivity
    unfold GG
    exact ⟨by linarith, by linarith⟩
  have hcramer : det3 (S 1) (S 2) (S 3) * u3
      = (GG (S 3) - GG (S 2)) * (e + ζ * δ * GG (S 1) + u3 * MM (S 1))
        + (GG (S 1) - GG (S 3)) * (e + ζ * δ * GG (S 2) + u3 * MM (S 2))
        + (GG (S 2) - GG (S 1)) * (e + ζ * δ * GG (S 3) + u3 * MM (S 3)) := by
    unfold det3; ring
  have hbig : |det3 (S 1) (S 2) (S 3) * u3| ≤ 30 * C7 * (W / M ^ 2) := by
    rw [hcramer]
    have term : ∀ (i j k : Fin 4), i ≠ 0 → j ≠ 0 → k ≠ 0 →
        |(GG (S i) - GG (S j)) * (e + ζ * δ * GG (S k) + u3 * MM (S k))|
          ≤ 10 * (C7 * (W / M ^ 2)) := by
      intro i j k hi hj hk
      rw [abs_mul]
      refine mul_le_mul ?_ (heqn k hk) (abs_nonneg _) (by norm_num)
      have a := hGb i hi
      have b := hGb j hj
      rw [abs_le]
      exact ⟨by linarith [a.1, b.2], by linarith [a.2, b.1]⟩
    have e1 : 30 * C7 * (W / M ^ 2)
        = 10 * (C7 * (W / M ^ 2)) + 10 * (C7 * (W / M ^ 2)) + 10 * (C7 * (W / M ^ 2)) := by ring
    rw [e1]
    exact le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _)
      (add_le_add (term 3 2 1 n03 n02 n01) (term 1 3 2 n01 n03 n02))) (term 2 1 3 n02 n01 n03))
  have hu3low : η / (2 * K) / M ≤ |u3| := by
    rw [hu3, abs_div, abs_mul, abs_of_pos hM0]
    refine div_le_div_of_nonneg_right ?_ hM0.le
    have e1 : η / (2 * K) = 1 / K * (η / 2) := by ring
    rw [e1]
    exact mul_le_mul hL1 hgg0.2 (by linarith) (abs_nonneg _)
  have hfin : ε2 * (η / (2 * K) / M) ≤ 30 * C7 * (W / M ^ 2) := by
    refine le_trans ?_ hbig
    rw [abs_mul]
    exact mul_le_mul hdetlow hu3low (div_nonneg (div_nonneg hη0.le (by linarith)) hM0.le)
      (abs_nonneg _)
  have h1 : M * (ε2 * η) ≤ 60 * K * C7 * W := by
    have h2 := mul_le_mul_of_nonneg_right hfin
      (show 0 ≤ 2 * K * M ^ 2 from mul_nonneg (by linarith) (sq_nonneg _))
    have e1 : ε2 * (η / (2 * K) / M) * (2 * K * M ^ 2) = M * (ε2 * η) := by
      field_simp
    have e2 : 30 * C7 * (W / M ^ 2) * (2 * K * M ^ 2) = 60 * K * C7 * W := by
      field_simp
      ring
    rwa [e1, e2] at h2
  have h3 : t6 < C := by rw [hC]; linarith
  rw [ht6, div_lt_iff₀ (mul_pos hε2 hη0)] at h3
  have h4 : 60 * K * C7 * W < C * (ε2 * η) * W := mul_lt_mul_of_pos_right h3 hW0
  have h5 : C * W * (ε2 * η) ≤ M * (ε2 * η) :=
    mul_le_mul_of_nonneg_right hm0 (mul_pos hε2 hη0).le
  have e6 : C * (ε2 * η) * W = C * W * (ε2 * η) := by ring
  linarith

/-! ### Lemmas 7.7-7.8: the three-term function and the two kinds -/

noncomputable def F0 (a b c χ x : ℝ) : ℝ := a + b * exp (-x) + c * exp (-(χ * x))

noncomputable def F1 (b c χ x : ℝ) : ℝ := -(b * exp (-x)) - χ * (c * exp (-(χ * x)))

noncomputable def F2 (b c χ x : ℝ) : ℝ := b * exp (-x) + χ ^ 2 * (c * exp (-(χ * x)))

lemma hasDerivAt_F0 (a b c χ x : ℝ) : HasDerivAt (F0 a b c χ) (F1 b c χ x) x := by
  have e1 : HasDerivAt (fun x => exp (-x)) (-exp (-x)) x :=
    ((hasDerivAt_id x).neg.exp).congr_deriv (by simp)
  have e2 : HasDerivAt (fun x => exp (-(χ * x))) (-(χ * exp (-(χ * x)))) x :=
    (((hasDerivAt_id x).const_mul χ).neg.exp).congr_deriv (by simp [mul_comm])
  exact (((e1.const_mul b).const_add a).add (e2.const_mul c)).congr_deriv (by
    unfold F1; ring)

lemma continuous_F0 (a b c χ : ℝ) : Continuous (F0 a b c χ) := by
  unfold F0; fun_prop

lemma continuous_F1 (b c χ : ℝ) : Continuous (F1 b c χ) := by
  unfold F1; fun_prop

lemma exp_T2 {u : ℝ} (h : |u| ≤ 1) : |exp u - 1 - u - u ^ 2 / 2| ≤ |u| ^ 3 := by
  have h1 := Real.exp_bound h (n := 3) (by norm_num)
  have e : ∑ m ∈ Finset.range 3, u ^ m / (m.factorial : ℝ) = 1 + u + u ^ 2 / 2 := by
    simp [Finset.sum_range_succ, Nat.factorial]
  rw [e] at h1
  have e2 : exp u - 1 - u - u ^ 2 / 2 = exp u - (1 + u + u ^ 2 / 2) := by ring
  rw [e2]
  refine le_trans h1 ?_
  have h2 : ((Nat.succ 3 : ℕ) : ℝ) / ((Nat.factorial 3 : ℕ) * (3 : ℕ)) ≤ 1 := by
    norm_num [Nat.factorial]
  exact mul_le_of_le_one_right (pow_nonneg (abs_nonneg _) 3) h2

lemma exp_neg_T1 {u : ℝ} (h : |u| ≤ 1) : |exp (-u) - 1 + u| ≤ u ^ 2 := by
  have h1 := Real.abs_exp_sub_one_sub_id_le (x := -u) (by rwa [abs_neg])
  have e : exp (-u) - 1 + u = exp (-u) - 1 - -u := by ring
  rw [e]
  exact le_trans h1 (le_of_eq (by ring))

lemma exp_neg_T2 {u : ℝ} (h : |u| ≤ 1) : |exp (-u) - 1 + u - u ^ 2 / 2| ≤ |u| ^ 3 := by
  have h1 := exp_T2 (u := -u) (by rwa [abs_neg])
  have e : exp (-u) - 1 + u - u ^ 2 / 2 = exp (-u) - 1 - -u - (-u) ^ 2 / 2 := by ring
  rw [e]
  exact le_trans h1 (le_of_eq (by rw [abs_neg]))

lemma exp_add_h (χ x h : ℝ) : exp (-(x + h)) = exp (-x) * exp (-h) ∧
    exp (-(χ * (x + h))) = exp (-(χ * x)) * exp (-(χ * h)) := by
  constructor
  · rw [← exp_add]; ring_nf
  · rw [← exp_add]; ring_nf

lemma F0_taylor1 (a b c χ x h : ℝ) (hh : |h| ≤ 1) (hc : |χ * h| ≤ 1) :
    |F0 a b c χ (x + h) - F0 a b c χ x - F1 b c χ x * h|
      ≤ |b * exp (-x)| * h ^ 2 + |c * exp (-(χ * x))| * (χ * h) ^ 2 := by
  have e : F0 a b c χ (x + h) - F0 a b c χ x - F1 b c χ x * h
      = (b * exp (-x)) * (exp (-h) - 1 + h)
        + (c * exp (-(χ * x))) * (exp (-(χ * h)) - 1 + χ * h) := by
    unfold F0 F1
    rw [(exp_add_h χ x h).1, (exp_add_h χ x h).2]; ring
  rw [e]
  refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (exp_neg_T1 hh) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (exp_neg_T1 hc) (abs_nonneg _)

lemma F0_taylor2 (a b c χ x h : ℝ) (hh : |h| ≤ 1) (hc : |χ * h| ≤ 1) :
    |F0 a b c χ (x + h) - F0 a b c χ x - F1 b c χ x * h - F2 b c χ x * h ^ 2 / 2|
      ≤ |b * exp (-x)| * |h| ^ 3 + |c * exp (-(χ * x))| * |χ * h| ^ 3 := by
  have e : F0 a b c χ (x + h) - F0 a b c χ x - F1 b c χ x * h - F2 b c χ x * h ^ 2 / 2
      = (b * exp (-x)) * (exp (-h) - 1 + h - h ^ 2 / 2)
        + (c * exp (-(χ * x))) * (exp (-(χ * h)) - 1 + χ * h - (χ * h) ^ 2 / 2) := by
    unfold F0 F1 F2
    rw [(exp_add_h χ x h).1, (exp_add_h χ x h).2]; ring
  rw [e]
  refine le_trans (abs_add_le _ _) (add_le_add ?_ ?_)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (exp_neg_T2 hh) (abs_nonneg _)
  · rw [abs_mul]; exact mul_le_mul_of_nonneg_left (exp_neg_T2 hc) (abs_nonneg _)

lemma F1_taylor1 (b c χ x h : ℝ) (hh : |h| ≤ 1) (hc : |χ * h| ≤ 1) :
    |F1 b c χ (x + h) - F1 b c χ x - F2 b c χ x * h|
      ≤ |b * exp (-x)| * h ^ 2 + |χ| * |c * exp (-(χ * x))| * (χ * h) ^ 2 := by
  have e : F1 b c χ (x + h) - F1 b c χ x - F2 b c χ x * h
      = -((b * exp (-x)) * (exp (-h) - 1 + h))
        - χ * (c * exp (-(χ * x))) * (exp (-(χ * h)) - 1 + χ * h) := by
    unfold F1 F2
    rw [(exp_add_h χ x h).1, (exp_add_h χ x h).2]; ring
  rw [e]
  refine le_trans (abs_sub _ _) (add_le_add ?_ ?_)
  · rw [abs_neg, abs_mul]; exact mul_le_mul_of_nonneg_left (exp_neg_T1 hh) (abs_nonneg _)
  · rw [abs_mul, abs_mul χ]
    exact mul_le_mul_of_nonneg_left (exp_neg_T1 hc) (mul_nonneg (abs_nonneg _) (abs_nonneg _))

lemma ivt_zero {f : ℝ → ℝ} (hf : Continuous f) {a b : ℝ} (hab : a ≤ b) (h : f a * f b ≤ 0) :
    ∃ x, a ≤ x ∧ x ≤ b ∧ f x = 0 := by
  rcases mul_nonpos_iff.mp h with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · obtain ⟨x, hx, e⟩ := intermediate_value_Icc' hab hf.continuousOn
      (show (0:ℝ) ∈ Set.Icc (f b) (f a) from ⟨h2, h1⟩)
    exact ⟨x, hx.1, hx.2, e⟩
  · obtain ⟨x, hx, e⟩ := intermediate_value_Icc hab hf.continuousOn
      (show (0:ℝ) ∈ Set.Icc (f a) (f b) from ⟨h1, h2⟩)
    exact ⟨x, hx.1, hx.2, e⟩

/-- Values with a dominant middle term of opposite signs. -/
lemma sign_change {f0 d u v r1 r2 : ℝ} (hu : u = f0 + d + r1) (hv : v = f0 - d + r2)
    (h : |f0| + |r1| ≤ |d|) (h' : |f0| + |r2| ≤ |d|) : v * u ≤ 0 := by
  have a := abs_le.mp (le_refl |f0|)
  have b := abs_le.mp (le_refl |r1|)
  have c := abs_le.mp (le_refl |r2|)
  rcases le_total 0 d with hd | hd
  · rw [abs_of_nonneg hd] at h h'
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith [a.2, c.2]) (by linarith [a.1, b.1])
  · rw [abs_of_nonpos hd] at h h'
    exact mul_nonpos_of_nonneg_of_nonpos (by linarith [a.1, c.1]) (by linarith [a.2, b.2])

/-- The data of one pair (order, coefficient vector) at scale `H`. -/
structure Setup (b c χ l Θ X K H : ℝ) : Prop where
  hK : 100 ≤ K
  hH : K ^ 40 ≤ H
  hb : 1 ≤ |b|
  hbK : |b| ≤ K
  hc : 1 ≤ |c|
  hcK : |c| ≤ K
  hχlo : 1 / (K * H) ≤ |χ|
  hχup : |χ| ≤ K * H
  h1lo : 1 / (K * H) ≤ |χ - 1|
  h1up : |χ - 1| ≤ K * H
  hl : 1 / 2 ≤ l
  hlK : l ≤ K
  hΘ : 1 ≤ Θ
  hX0 : 0 ≤ X
  hXK : X + 1 ≤ K
  hXe : exp (X + 1) ≤ K

/-- The facts about one triple in the plane (Lemma 7.7). -/
structure Pt (a b c χ l Θ X K H m v x : ℝ) : Prop where
  hm : H ^ 20 ≤ m
  hx0 : 0 < x
  hxX : x ≤ X
  hmv : |m * v - x / Θ| ≤ K / m ^ 2
  heq : |F0 a b c χ x - c * χ * (χ - 1) / (4 * l) * exp (-(χ * x)) * x ^ 2 / m ^ 2|
    ≤ K * H ^ 4 / m ^ 4
  hexp : exp (-(χ * x)) ≤ 2
  hF : |F0 a b c χ x| ≤ K * H ^ 2 / m ^ 2

/-- Kind (N): a critical point near the range with a very small value. -/
def KindN (a b c χ X H xc : ℝ) : Prop :=
  F1 b c χ xc = 0 ∧ -(1 / 2) ≤ xc ∧ xc ≤ X + 1 / 2 ∧ exp (-(χ * xc)) ≤ 3
    ∧ |F0 a b c χ xc| ≤ 1 / H ^ 12

variable {a b c χ l Θ X K H m v x xc : ℝ}

namespace Setup

variable (S : Setup b c χ l Θ X K H)

include S

lemma K1 : 1 ≤ K := le_trans (by norm_num) S.hK

lemma K0 : 0 < K := lt_of_lt_of_le one_pos S.K1

lemma pow (n : ℕ) (hn : n ≤ 40) : K ^ n ≤ H := le_trans (pow_le_pow_right₀ S.K1 hn) S.hH

lemma H1 : 1 ≤ H := by
  have := S.pow 0 (by norm_num)
  simpa using this

lemma H0 : 0 < H := lt_of_lt_of_le one_pos S.H1

/-- A small constant times a power of `K` is at most `H`. -/
lemma cst (C : ℝ) (n : ℕ) (hC : C ≤ 10000) (hn : n ≤ 38) : C * K ^ n ≤ H := by
  have h1 : C ≤ K ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 100) S.hK 2
    exact le_trans (le_trans hC (by norm_num)) this
  have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg S.K0.le n)
  rw [← pow_add] at h2
  exact le_trans h2 (S.pow _ (by omega))

lemma inv_le (C : ℝ) (hC : C ≤ H) (p q : ℕ) (h : q < p) : C / H ^ p ≤ 1 / H ^ q := by
  have hH := S.H0
  rw [div_le_div_iff₀ (pow_pos hH p) (pow_pos hH q), one_mul]
  have h1 := mul_le_mul_of_nonneg_right hC (pow_nonneg hH.le q)
  rw [← pow_succ'] at h1
  exact le_trans h1 (pow_le_pow_right₀ S.H1 h)

lemma le_pow (C : ℝ) (hC : C ≤ H) (n : ℕ) (hn : 1 ≤ n) : C ≤ H ^ n :=
  le_trans hC (le_self_pow₀ S.H1 (by omega))

lemma P_bounds {y : ℝ} (hy : -1 ≤ y) (hy' : y ≤ X + 1) :
    |b * exp (-y)| ≤ 3 * K ∧ 1 / K ≤ |b * exp (-y)| := by
  rw [abs_mul, abs_of_pos (exp_pos _)]
  constructor
  · have h1 : exp (-y) ≤ 3 := by
      refine le_trans (exp_le_exp.2 (show -y ≤ 1 by linarith)) ?_
      exact le_trans exp_one_lt_d9.le (by norm_num)
    have h2 := mul_le_mul S.hbK h1 (exp_pos _).le S.K0.le
    linarith
  · have h1 : 1 / K ≤ exp (-y) := by
      rw [exp_neg, ← one_div]
      exact one_div_le_one_div_of_le (exp_pos _) (le_trans (exp_le_exp.2 hy') S.hXe)
    exact le_trans h1 (le_mul_of_one_le_left (exp_pos _).le S.hb)

lemma Q_bound {y : ℝ} (hy : exp (-(χ * y)) ≤ 4) : |c * exp (-(χ * y))| ≤ 4 * K := by
  rw [abs_mul, abs_of_pos (exp_pos _)]
  have h2 := mul_le_mul S.hcK hy (exp_pos _).le S.K0.le
  linarith

lemma small_step {h : ℝ} (hh : |h| ≤ 1 / H ^ 2) : |h| ≤ 1 ∧ |χ * h| ≤ 1 := by
  have hH := S.H0
  have h1 : (1:ℝ) / H ^ 2 ≤ 1 := by
    rw [div_le_one (pow_pos hH 2)]; exact one_le_pow₀ S.H1
  refine ⟨le_trans hh h1, ?_⟩
  rw [abs_mul]
  refine le_trans (mul_le_mul S.hχup hh (abs_nonneg _) (mul_nonneg S.K0.le hH.le)) ?_
  have e : K * H * (1 / H ^ 2) = K / H := by field_simp
  rw [e, div_le_one hH]
  have := S.pow 1 (by norm_num)
  rwa [pow_one] at this

lemma KH1 : 1 ≤ K * H := one_le_mul_of_one_le_of_one_le S.K1 S.H1

lemma T1 (a : ℝ) {y h : ℝ} (hy : -1 ≤ y) (hy' : y ≤ X + 1) (he : exp (-(χ * y)) ≤ 4)
    (hh : |h| ≤ 1 / H ^ 2) :
    |F0 a b c χ (y + h) - F0 a b c χ y - F1 b c χ y * h| ≤ 5 * K ^ 3 * H ^ 2 * h ^ 2 := by
  obtain ⟨s1, s2⟩ := S.small_step hh
  refine le_trans (F0_taylor1 a b c χ y h s1 s2) ?_
  have hP := (S.P_bounds hy hy').1
  have hQ := S.Q_bound he
  have hK := S.K0
  have hH := S.H0
  have h1 : (χ * h) ^ 2 ≤ (K * H) ^ 2 * h ^ 2 := by
    rw [mul_pow, ← sq_abs χ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) S.hχup 2) (sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right hP (sq_nonneg h)
  have h3 := mul_le_mul hQ h1 (sq_nonneg _) (by linarith : (0:ℝ) ≤ 4 * K)
  have h4 : 3 * K ≤ K ^ 3 * H ^ 2 := by
    have a1 : 3 * K ≤ K ^ 3 := by
      have : (3:ℝ) ≤ K ^ 2 := le_trans (le_trans (by norm_num : (3:ℝ) ≤ 100) S.hK)
        (le_self_pow₀ S.K1 two_ne_zero)
      have := mul_le_mul_of_nonneg_right this hK.le
      rwa [← pow_succ] at this
    exact le_trans a1 (le_mul_of_one_le_right (pow_nonneg hK.le 3) (one_le_pow₀ S.H1))
  have h5 := mul_le_mul_of_nonneg_right h4 (sq_nonneg h)
  have e : 4 * K * ((K * H) ^ 2 * h ^ 2) = 4 * (K ^ 3 * H ^ 2 * h ^ 2) := by ring
  have e2 : 5 * K ^ 3 * H ^ 2 * h ^ 2 = 5 * (K ^ 3 * H ^ 2 * h ^ 2) := by ring
  linarith

lemma three_K : 3 * K ≤ K ^ 4 * H ^ 3 := by
  have hK := S.K0
  have a1 : 3 * K ≤ K ^ 4 := by
    have : (3:ℝ) ≤ K ^ 3 := le_trans (le_trans (by norm_num : (3:ℝ) ≤ 100) S.hK)
      (le_self_pow₀ S.K1 three_ne_zero)
    have := mul_le_mul_of_nonneg_right this hK.le
    rwa [← pow_succ] at this
  exact le_trans a1 (le_mul_of_one_le_right (pow_nonneg hK.le 4) (one_le_pow₀ S.H1))

lemma chi_cube {h : ℝ} : |χ * h| ^ 3 ≤ (K * H) ^ 3 * |h| ^ 3 := by
  rw [abs_mul, mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) S.hχup 3)
    (pow_nonneg (abs_nonneg _) 3)

lemma T2 (a : ℝ) {y h : ℝ} (hy : -1 ≤ y) (hy' : y ≤ X + 1) (he : exp (-(χ * y)) ≤ 4)
    (hh : |h| ≤ 1 / H ^ 2) :
    |F0 a b c χ (y + h) - F0 a b c χ y - F1 b c χ y * h - F2 b c χ y * h ^ 2 / 2|
      ≤ 5 * K ^ 4 * H ^ 3 * |h| ^ 3 := by
  obtain ⟨s1, s2⟩ := S.small_step hh
  refine le_trans (F0_taylor2 a b c χ y h s1 s2) ?_
  have hP := (S.P_bounds hy hy').1
  have hQ := S.Q_bound he
  have hK := S.K0
  have hh3 : 0 ≤ |h| ^ 3 := pow_nonneg (abs_nonneg _) 3
  have h2 := mul_le_mul_of_nonneg_right hP hh3
  have h3 := mul_le_mul hQ (S.chi_cube (h := h)) (pow_nonneg (abs_nonneg _) 3)
    (by linarith : (0:ℝ) ≤ 4 * K)
  have h5 := mul_le_mul_of_nonneg_right S.three_K hh3
  have e : 4 * K * ((K * H) ^ 3 * |h| ^ 3) = 4 * (K ^ 4 * H ^ 3 * |h| ^ 3) := by ring
  have e2 : 5 * K ^ 4 * H ^ 3 * |h| ^ 3 = 5 * (K ^ 4 * H ^ 3 * |h| ^ 3) := by ring
  linarith

lemma D1 {y h : ℝ} (hy : -1 ≤ y) (hy' : y ≤ X + 1) (he : exp (-(χ * y)) ≤ 4)
    (hh : |h| ≤ 1 / H ^ 2) :
    |F1 b c χ (y + h) - F1 b c χ y - F2 b c χ y * h| ≤ 5 * K ^ 4 * H ^ 3 * h ^ 2 := by
  obtain ⟨s1, s2⟩ := S.small_step hh
  refine le_trans (F1_taylor1 b c χ y h s1 s2) ?_
  have hP := (S.P_bounds hy hy').1
  have hQ := S.Q_bound he
  have hK := S.K0
  have hKH : 0 ≤ K * H := mul_nonneg hK.le S.H0.le
  have h1 : (χ * h) ^ 2 ≤ (K * H) ^ 2 * h ^ 2 := by
    rw [mul_pow, ← sq_abs χ]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) S.hχup 2) (sq_nonneg _)
  have h2 := mul_le_mul_of_nonneg_right hP (sq_nonneg h)
  have h3 := mul_le_mul (mul_le_mul S.hχup hQ (abs_nonneg _) hKH) h1 (sq_nonneg _)
    (mul_nonneg hKH (by linarith : (0:ℝ) ≤ 4 * K))
  have h5 := mul_le_mul_of_nonneg_right S.three_K (sq_nonneg h)
  have e : K * H * (4 * K) * ((K * H) ^ 2 * h ^ 2) = 4 * (K ^ 4 * H ^ 3 * h ^ 2) := by ring
  have e2 : 5 * K ^ 4 * H ^ 3 * h ^ 2 = 5 * (K ^ 4 * H ^ 3 * h ^ 2) := by ring
  linarith

lemma chi_ne0 : χ ≠ 0 ∧ χ ≠ 1 := by
  have h : (0:ℝ) < 1 / (K * H) := by
    have := S.KH1
    positivity
  constructor
  · intro e
    have := lt_of_lt_of_le h S.hχlo
    rw [e, abs_zero] at this
    exact lt_irrefl _ this
  · intro e
    have := lt_of_lt_of_le h S.h1lo
    rw [e, sub_self, abs_zero] at this
    exact lt_irrefl _ this

/-- `F'' + χ F'` is not small. -/
lemma nondeg {y : ℝ} (hy : -1 ≤ y) (hy' : y ≤ X + 1) :
    1 / (K ^ 2 * H) ≤ |F2 b c χ y + χ * F1 b c χ y| := by
  have e : F2 b c χ y + χ * F1 b c χ y = (b * exp (-y)) * (1 - χ) := by
    unfold F1 F2; ring
  rw [e, abs_mul, abs_sub_comm]
  have h := mul_le_mul (S.P_bounds hy hy').2 S.h1lo
    (div_nonneg zero_le_one (mul_nonneg S.K0.le S.H0.le)) (abs_nonneg _)
  refine le_trans (le_of_eq ?_) h
  have := S.K0.ne'
  have := S.H0.ne'
  field_simp

end Setup

/-- Facts about `m` for a point. -/
lemma Pt.big (P : Pt a b c χ l Θ X K H m v x) (S : Setup b c χ l Θ X K H) :
    1 ≤ m ∧ 0 < m ∧ H ^ 40 ≤ m ^ 2 ∧ H ≤ m := by
  have h1 : 1 ≤ m := le_trans (one_le_pow₀ S.H1) P.hm
  refine ⟨h1, lt_of_lt_of_le one_pos h1, ?_, le_trans (le_self_pow₀ S.H1 (by norm_num)) P.hm⟩
  have h2 := pow_le_pow_left₀ (pow_nonneg S.H0.le 20) P.hm 2
  rwa [← pow_mul] at h2

lemma Pt.F_small (P : Pt a b c χ l Θ X K H m v x) (S : Setup b c χ l Θ X K H) :
    |F0 a b c χ x| ≤ K / H ^ 38 := by
  obtain ⟨-, m0, m2, -⟩ := P.big S
  refine le_trans P.hF ?_
  have h1 := div_le_div_of_nonneg_left (mul_nonneg S.K0.le (pow_nonneg S.H0.le 2))
    (pow_pos S.H0 40) m2
  refine le_trans h1 (le_of_eq ?_)
  have := S.H0.ne'
  field_simp

/-- Lemma 7.8, kind (S): every solution is near an exact zero. -/
theorem kindS (S : Setup b c χ l Θ X K H) (P : Pt a b c χ l Θ X K H m v x)
    (hS : ¬ ∃ xc, KindN a b c χ X H xc) :
    ∃ xs, F0 a b c χ xs = 0 ∧ |m * v - xs / Θ| ≤ 3 * K * H ^ 12 / m ^ 2 := by
  obtain ⟨m1, m0, m2, mH⟩ := P.big S
  have hH := S.H0
  have hK := S.K0
  have hXu : x ≤ X + 1 := by linarith [P.hxX]
  have hxl : -1 ≤ x := by linarith [P.hx0]
  have hx4 : exp (-(χ * x)) ≤ 4 := le_trans P.hexp (by norm_num)
  have hF1 : 1 / H ^ 10 < |F1 b c χ x| := by
    by_contra hcon
    rw [not_lt] at hcon
    set s : ℝ := F2 b c χ x with hs
    have hslow : 1 / (2 * K ^ 2 * H) ≤ |s| := by
      have h1 := S.nondeg hxl hXu
      have h2 : |χ * F1 b c χ x| ≤ 1 / (2 * K ^ 2 * H) := by
        rw [abs_mul]
        refine le_trans (mul_le_mul S.hχup hcon (abs_nonneg _) (mul_nonneg hK.le hH.le)) ?_
        have h3 : 2 * K ^ 3 / H ^ 9 ≤ 1 / H ^ 1 :=
          S.inv_le _ (S.cst 2 3 (by norm_num) (by norm_num)) 9 1 (by norm_num)
        have e1 : K * H * (1 / H ^ 10) = (2 * K ^ 3 / H ^ 9) * (1 / (2 * K ^ 2)) := by
          have := hH.ne'; have := hK.ne'; field_simp
        have e2 : 1 / (2 * K ^ 2 * H) = (1 / H ^ 1) * (1 / (2 * K ^ 2)) := by
          have := hH.ne'; have := hK.ne'; field_simp
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right h3 (by positivity)
      have h4 := abs_add_le s (χ * F1 b c χ x)
      have e3 : 1 / (K ^ 2 * H) = 1 / (2 * K ^ 2 * H) + 1 / (2 * K ^ 2 * H) := by
        have := hH.ne'; have := hK.ne'; field_simp; ring
      linarith
    set r : ℝ := 4 * K ^ 2 / H ^ 9 with hr
    have hr0 : 0 < r := by rw [hr]; positivity
    have hr2 : r ≤ 1 / H ^ 2 :=
      S.inv_le _ (S.cst 4 2 (by norm_num) (by norm_num)) 9 2 (by norm_num)
    have hr4 : r ≤ 1 / 4 := by
      have h1 : r ≤ 1 / H ^ 1 :=
        S.inv_le _ (S.cst 4 2 (by norm_num) (by norm_num)) 9 1 (by norm_num)
      refine le_trans h1 ?_
      rw [pow_one]
      exact one_div_le_one_div_of_le (by norm_num)
        (le_trans (by norm_num) (le_trans S.hK (by simpa using S.pow 1 (by norm_num))))
    have habsr : |r| ≤ 1 / H ^ 2 := by rwa [abs_of_pos hr0]
    have habsr' : |-r| ≤ 1 / H ^ 2 := by rwa [abs_neg]
    have d1 := S.D1 hxl hXu hx4 habsr
    have d2 := S.D1 hxl hXu hx4 habsr'
    have hR : 5 * K ^ 4 * H ^ 3 * r ^ 2 ≤ 1 / (2 * H ^ 10) := by
      have h1 : 160 * K ^ 8 / H ^ 15 ≤ 1 / H ^ 10 :=
        S.inv_le _ (S.cst 160 8 (by norm_num) (by norm_num)) 15 10 (by norm_num)
      have e1 : 5 * K ^ 4 * H ^ 3 * r ^ 2 = (160 * K ^ 8 / H ^ 15) * (1 / 2) := by
        rw [hr]; have := hH.ne'; field_simp; ring
      have e2 : 1 / (2 * H ^ 10) = (1 / H ^ 10) * (1 / 2) := by
        have := hH.ne'; field_simp
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right h1 (by norm_num)
    have hsr : 2 / H ^ 10 ≤ |s * r| := by
      rw [abs_mul, abs_of_pos hr0]
      have h1 := mul_le_mul_of_nonneg_right hslow hr0.le
      refine le_trans (le_of_eq ?_) h1
      rw [hr]; have := hH.ne'; have := hK.ne'; field_simp; ring
    have hsign : F1 b c χ (x + -r) * F1 b c χ (x + r) ≤ 0 := by
      set R1 : ℝ := F1 b c χ (x + r) - F1 b c χ x - s * r with hR1
      set R2 : ℝ := F1 b c χ (x + -r) - F1 b c χ x - s * -r with hR2
      have b1 : |R1| ≤ 1 / (2 * H ^ 10) := le_trans d1 hR
      have b2 : |R2| ≤ 1 / (2 * H ^ 10) := le_trans d2 (by rw [neg_sq]; exact hR)
      have e3 : 1 / H ^ 10 + 1 / (2 * H ^ 10) ≤ 2 / H ^ 10 := by
        have e4 : 2 / H ^ 10 = 1 / H ^ 10 + 1 / (2 * H ^ 10) + 1 / (2 * H ^ 10) := by
          have := hH.ne'; field_simp; ring
        have : 0 ≤ 1 / (2 * H ^ 10) := by positivity
        linarith
      refine sign_change (f0 := F1 b c χ x) (d := s * r) (r1 := R1) (r2 := R2)
        (by rw [hR1]; ring) (by rw [hR2]; ring) ?_ ?_
      · linarith
      · linarith
    obtain ⟨xc, h1, h2, h3⟩ := ivt_zero ((continuous_F1 b c χ).comp (show Continuous (fun u : ℝ => x + u) by fun_prop))
      (show -r ≤ r by linarith) hsign
    simp only [Function.comp_apply] at h3
    set h : ℝ := xc with hh
    have habsh : |h| ≤ r := abs_le.mpr ⟨h1, h2⟩
    apply hS
    refine ⟨x + h, h3, ?_, ?_, ?_, ?_⟩
    · linarith [P.hx0, (abs_le.mp habsh).1]
    · linarith [P.hxX, (abs_le.mp habsh).2]
    · have e := (exp_add_h χ x h).2
      rw [e]
      have h5 : |-(χ * h)| ≤ 1 / 4 := by
        rw [abs_neg, abs_mul]
        refine le_trans (mul_le_mul S.hχup habsh (abs_nonneg _) (mul_nonneg hK.le hH.le)) ?_
        have h6 : 16 * K ^ 3 / H ^ 8 ≤ 1 / H ^ 0 :=
          S.inv_le _ (S.cst 16 3 (by norm_num) (by norm_num)) 8 0 (by norm_num)
        have e1 : K * H * r = (16 * K ^ 3 / H ^ 8) * (1 / 4) := by
          rw [hr]; have := hH.ne'; field_simp; ring
        rw [e1]
        rw [pow_zero, div_one] at h6
        exact le_trans (mul_le_mul_of_nonneg_right h6 (by norm_num)) (by norm_num)
      have h7 : exp (-(χ * h)) ≤ 3 / 2 := by
        have h8 := Real.abs_exp_sub_one_sub_id_le (x := -(χ * h)) (le_trans h5 (by norm_num))
        have h9 := (abs_le.mp h8).2
        have h10 := (abs_le.mp h5).2
        have h11 : (-(χ * h)) ^ 2 ≤ (1 / 4) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) h5 2
        have e2 : ((1:ℝ) / 4) ^ 2 = 1 / 16 := by norm_num
        linarith
      exact le_trans (mul_le_mul P.hexp h7 (exp_pos _).le (by norm_num)) (by norm_num)
    · have t1 := S.T1 a hxl hXu hx4 (le_trans habsh hr2)
      have b1 : |F0 a b c χ x| ≤ 1 / (3 * H ^ 12) := by
        refine le_trans (P.F_small S) ?_
        have h4 : 3 * K ^ 1 / H ^ 38 ≤ 1 / H ^ 12 :=
          S.inv_le _ (S.cst 3 1 (by norm_num) (by norm_num)) 38 12 (by norm_num)
        have e1 : K / H ^ 38 = (3 * K ^ 1 / H ^ 38) * (1 / 3) := by ring
        have e2 : 1 / (3 * H ^ 12) = (1 / H ^ 12) * (1 / 3) := by
          have := hH.ne'; field_simp
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right h4 (by norm_num)
      have b2 : |F1 b c χ x * h| ≤ 1 / (3 * H ^ 12) := by
        rw [abs_mul]
        refine le_trans (mul_le_mul hcon habsh (abs_nonneg _) (by positivity)) ?_
        have h4 : 12 * K ^ 2 / H ^ 19 ≤ 1 / H ^ 12 :=
          S.inv_le _ (S.cst 12 2 (by norm_num) (by norm_num)) 19 12 (by norm_num)
        have e1 : 1 / H ^ 10 * r = (12 * K ^ 2 / H ^ 19) * (1 / 3) := by
          rw [hr]; have := hH.ne'; field_simp; ring
        have e2 : 1 / (3 * H ^ 12) = (1 / H ^ 12) * (1 / 3) := by
          have := hH.ne'; field_simp
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right h4 (by norm_num)
      have b3 : 5 * K ^ 3 * H ^ 2 * h ^ 2 ≤ 1 / (3 * H ^ 12) := by
        have h5 : h ^ 2 ≤ r ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habsh 2
        refine le_trans (mul_le_mul_of_nonneg_left h5 (by positivity)) ?_
        have h4 : 240 * K ^ 7 / H ^ 16 ≤ 1 / H ^ 12 :=
          S.inv_le _ (S.cst 240 7 (by norm_num) (by norm_num)) 16 12 (by norm_num)
        have e1 : 5 * K ^ 3 * H ^ 2 * r ^ 2 = (240 * K ^ 7 / H ^ 16) * (1 / 3) := by
          rw [hr]; have := hH.ne'; field_simp; ring
        have e2 : 1 / (3 * H ^ 12) = (1 / H ^ 12) * (1 / 3) := by
          have := hH.ne'; field_simp
        rw [e1, e2]
        exact mul_le_mul_of_nonneg_right h4 (by norm_num)
      have e5 : F0 a b c χ (x + h) = (F0 a b c χ (x + h) - F0 a b c χ x - F1 b c χ x * h)
          + F0 a b c χ x + F1 b c χ x * h := by ring
      have e6 : 1 / H ^ 12 = 1 / (3 * H ^ 12) + 1 / (3 * H ^ 12) + 1 / (3 * H ^ 12) := by
        have := hH.ne'; field_simp; ring
      rw [e5, e6]
      refine le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) ?_) b2)
      exact add_le_add (le_trans t1 b3) b1
  -- the zero near `x`
  set r : ℝ := 2 * K * H ^ 12 / m ^ 2 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr2 : r ≤ 1 / H ^ 2 := by
    have h1 : r ≤ 2 * K * H ^ 12 / H ^ 40 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hH 40) m2
    have e1 : 2 * K * H ^ 12 / H ^ 40 = 2 * K ^ 1 / H ^ 28 := by
      have := hH.ne'; field_simp
    rw [e1] at h1
    exact le_trans h1 (S.inv_le _ (S.cst 2 1 (by norm_num) (by norm_num)) 28 2 (by norm_num))
  have habsr : |r| ≤ 1 / H ^ 2 := by rwa [abs_of_pos hr0]
  have t1 := S.T1 a hxl hXu hx4 habsr
  have t2 := S.T1 a hxl hXu hx4 (show |-r| ≤ 1 / H ^ 2 by rwa [abs_neg])
  have hR : 5 * K ^ 3 * H ^ 2 * r ^ 2 ≤ K * H ^ 2 / m ^ 2 := by
    have h1 : 20 * K ^ 4 * H ^ 24 ≤ m ^ 2 := by
      refine le_trans ?_ m2
      have h2 := mul_le_mul_of_nonneg_right (S.cst 20 4 (by norm_num) (by norm_num))
        (pow_nonneg hH.le 24)
      rw [← pow_succ'] at h2
      exact le_trans h2 (pow_le_pow_right₀ S.H1 (by norm_num))
    have e1 : 5 * K ^ 3 * H ^ 2 * r ^ 2 = (K * H ^ 2 / m ^ 2) * (20 * K ^ 4 * H ^ 24 / m ^ 2) := by
      rw [hr]; have := m0.ne'; field_simp; ring
    rw [e1]
    refine mul_le_of_le_one_right (by positivity) ?_
    rw [div_le_one (pow_pos m0 2)]; exact h1
  have hdr : 2 * (K * H ^ 2 / m ^ 2) ≤ |F1 b c χ x * r| := by
    rw [abs_mul, abs_of_pos hr0]
    have h1 := mul_le_mul_of_nonneg_right hF1.le hr0.le
    refine le_trans (le_of_eq ?_) h1
    rw [hr]; have := hH.ne'; have := m0.ne'; field_simp
  have hsign : F0 a b c χ (x + -r) * F0 a b c χ (x + r) ≤ 0 := by
    set R1 : ℝ := F0 a b c χ (x + r) - F0 a b c χ x - F1 b c χ x * r with hR1
    set R2 : ℝ := F0 a b c χ (x + -r) - F0 a b c χ x - F1 b c χ x * -r with hR2
    have b1 : |R1| ≤ K * H ^ 2 / m ^ 2 := le_trans t1 hR
    have b2 : |R2| ≤ K * H ^ 2 / m ^ 2 := le_trans t2 (by rw [neg_sq]; exact hR)
    refine sign_change (f0 := F0 a b c χ x) (d := F1 b c χ x * r) (r1 := R1) (r2 := R2)
      (by rw [hR1]; ring) (by rw [hR2]; ring) ?_ ?_
    · linarith [P.hF]
    · linarith [P.hF]
  obtain ⟨h, h1, h2, h3⟩ := ivt_zero ((continuous_F0 a b c χ).comp (show Continuous (fun u : ℝ => x + u) by fun_prop))
    (show -r ≤ r by linarith) hsign
  simp only [Function.comp_apply] at h3
  refine ⟨x + h, h3, ?_⟩
  have habsh : |h| ≤ r := abs_le.mpr ⟨h1, h2⟩
  have e : m * v - (x + h) / Θ = (m * v - x / Θ) - h / Θ := by ring
  have b1 : |h / Θ| ≤ r := by
    rw [abs_div, abs_of_pos (lt_of_lt_of_le one_pos S.hΘ)]
    exact le_trans (div_le_self (abs_nonneg _) S.hΘ) habsh
  have b2 : K / m ^ 2 ≤ K * H ^ 12 / m ^ 2 :=
    div_le_div_of_nonneg_right (le_mul_of_one_le_right hK.le (one_le_pow₀ S.H1)) (sq_nonneg _)
  have e2 : 3 * K * H ^ 12 / m ^ 2 = K * H ^ 12 / m ^ 2 + r := by rw [hr]; ring
  rw [e, e2]
  exact le_trans (abs_sub _ _) (add_le_add (le_trans P.hmv b2) b1)

/-! ### Kind (N) -/

/-- At a critical point `χ Q = -P`, and the second derivative is `P (1 - χ)`. -/
lemma crit_eq (h : F1 b c χ xc = 0) :
    χ * (c * exp (-(χ * xc))) = -(b * exp (-xc)) ∧ F2 b c χ xc = b * exp (-xc) * (1 - χ) := by
  unfold F1 at h
  have h1 : χ * (c * exp (-(χ * xc))) = -(b * exp (-xc)) := by linarith
  refine ⟨h1, ?_⟩
  unfold F2
  rw [sq, mul_assoc, h1]; ring

lemma kindN_range (S : Setup b c χ l Θ X K H) (N : KindN a b c χ X H xc) :
    -1 ≤ xc ∧ xc ≤ X + 1 ∧ exp (-(χ * xc)) ≤ 4 ∧ 1 / (K ^ 2 * H) ≤ |F2 b c χ xc| := by
  obtain ⟨h1, h2, h3, h4, -⟩ := N
  have a1 : -1 ≤ xc := by linarith
  have a2 : xc ≤ X + 1 := by linarith
  refine ⟨a1, a2, le_trans h4 (by norm_num), ?_⟩
  have h := S.nondeg a1 a2
  rwa [h1, mul_zero, add_zero] at h

/-- Lemma 7.8, kind (N): every solution is near the critical point. -/
theorem kindN_near (S : Setup b c χ l Θ X K H) (P : Pt a b c χ l Θ X K H m v x)
    (N : KindN a b c χ X H xc) : |x - xc| < 1 / H ^ 5 := by
  obtain ⟨m1, m0, m2, mH⟩ := P.big S
  have hH := S.H0
  have hK := S.K0
  obtain ⟨y1, y2, y3, y4⟩ := kindN_range S N
  obtain ⟨hc1, hc2⟩ := crit_eq N.1
  set Φ : ℝ := F2 b c χ xc with hΦ
  set Pp : ℝ := b * exp (-xc) with hPp
  have hΦ0 : 0 < |Φ| := lt_of_lt_of_le (by
    have := S.KH1
    positivity) y4
  set G : ℝ → ℝ := fun u => Φ * (F0 a b c χ (xc + u) - F0 a b c χ xc) with hG
  have hGd : ∀ u, HasDerivAt G (Φ * F1 b c χ (xc + u)) u := by
    intro u
    have h1 := (hasDerivAt_F0 a b c χ (xc + u)).comp_const_add xc u
    exact (h1.sub_const _).const_mul Φ
  have hF1u : ∀ u, Φ * F1 b c χ (xc + u)
      = Pp ^ 2 * ((1 - χ) * (exp (-(χ * u)) - exp (-u))) := by
    intro u
    have e : F1 b c χ (xc + u) = Pp * (exp (-(χ * u)) - exp (-u)) := by
      unfold F1
      rw [(exp_add_h χ xc u).1, (exp_add_h χ xc u).2]
      have e2 : χ * (c * (exp (-(χ * xc)) * exp (-(χ * u))))
          = χ * (c * exp (-(χ * xc))) * exp (-(χ * u)) := by ring
      rw [e2, hc1, hPp]; ring
    rw [e, hc2]; ring
  have hsign : ∀ u, 0 ≤ u → 0 ≤ Φ * F1 b c χ (xc + u) := by
    intro u hu
    rw [hF1u]
    refine mul_nonneg (sq_nonneg _) ?_
    rcases le_total χ 1 with h | h
    · refine mul_nonneg (by linarith) (sub_nonneg.mpr (exp_le_exp.2 ?_))
      have := mul_le_mul_of_nonneg_right h hu
      linarith
    · refine mul_nonneg_of_nonpos_of_nonpos (by linarith) (sub_nonpos.mpr (exp_le_exp.2 ?_))
      have := mul_le_mul_of_nonneg_right h hu
      linarith
  have hsign' : ∀ u, u ≤ 0 → Φ * F1 b c χ (xc + u) ≤ 0 := by
    intro u hu
    rw [hF1u]
    refine mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) ?_
    rcases le_total χ 1 with h | h
    · refine mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr (exp_le_exp.2 ?_))
      have := mul_le_mul_of_nonpos_right h hu
      linarith
    · refine mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr (exp_le_exp.2 ?_))
      have := mul_le_mul_of_nonpos_right h hu
      linarith
  have hGc : Continuous G := by
    refine continuous_iff_continuousAt.mpr (fun u => (hGd u).continuousAt)
  have hmono : MonotoneOn G (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) hGc.continuousOn
      (fun u _ => (hGd u).differentiableAt.differentiableWithinAt) (fun u hu => ?_)
    rw [interior_Ici] at hu
    rw [(hGd u).deriv]
    exact hsign u (le_of_lt hu)
  have hanti : AntitoneOn G (Set.Iic 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Iic 0) hGc.continuousOn
      (fun u _ => (hGd u).differentiableAt.differentiableWithinAt) (fun u hu => ?_)
    rw [interior_Iic] at hu
    rw [(hGd u).deriv]
    exact hsign' u (le_of_lt hu)
  by_contra hcon
  rw [not_lt] at hcon
  set r : ℝ := 1 / H ^ 5 with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  have hr2 : r ≤ 1 / H ^ 2 := by
    rw [hr]
    exact one_div_le_one_div_of_le (pow_pos hH 2) (pow_le_pow_right₀ S.H1 (by norm_num))
  have hGr : ∀ s : ℝ, s = r ∨ s = -r → |Φ| * (1 / (4 * K ^ 2 * H ^ 11)) ≤ G s := by
    intro s hs
    have habs : |s| = r := by
      rcases hs with h | h <;> rw [h]
      · exact abs_of_pos hr0
      · rw [abs_neg]; exact abs_of_pos hr0
    have hs2 : s ^ 2 = r ^ 2 := by rw [← sq_abs, habs]
    have t := S.T2 a y1 y2 y3 (h := s) (by rw [habs]; exact hr2)
    rw [N.1, zero_mul, sub_zero, habs, hs2, ← hΦ] at t
    set R : ℝ := F0 a b c χ (xc + s) - F0 a b c χ xc - Φ * r ^ 2 / 2 with hR
    have e : G s = Φ ^ 2 * r ^ 2 / 2 + Φ * R := by simp only [hG, hR]; ring
    have h1 : |Φ * R| ≤ |Φ| * (5 * K ^ 4 * H ^ 3 * r ^ 3) := by
      rw [abs_mul]; exact mul_le_mul_of_nonneg_left t (abs_nonneg _)
    have h2 : 5 * K ^ 4 * H ^ 3 * r ^ 3 ≤ 1 / (4 * K ^ 2 * H ^ 11) := by
      have h3 : 20 * K ^ 6 / H ^ 12 ≤ 1 / H ^ 11 :=
        S.inv_le _ (S.cst 20 6 (by norm_num) (by norm_num)) 12 11 (by norm_num)
      have e1 : 5 * K ^ 4 * H ^ 3 * r ^ 3 = (20 * K ^ 6 / H ^ 12) * (1 / (4 * K ^ 2)) := by
        rw [hr]; have := hH.ne'; have := hK.ne'; field_simp; ring
      have e2 : 1 / (4 * K ^ 2 * H ^ 11) = (1 / H ^ 11) * (1 / (4 * K ^ 2)) := by
        have := hH.ne'; have := hK.ne'; field_simp
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right h3 (by positivity)
    have h4 : |Φ| * (1 / (2 * K ^ 2 * H ^ 11)) ≤ Φ ^ 2 * r ^ 2 / 2 := by
      have h5 := mul_le_mul_of_nonneg_left y4 (show 0 ≤ |Φ| * r ^ 2 / 2 by positivity)
      have e1 : |Φ| * r ^ 2 / 2 * (1 / (K ^ 2 * H)) = |Φ| * (1 / (2 * K ^ 2 * H ^ 11)) := by
        rw [hr]; have := hH.ne'; have := hK.ne'; field_simp
      have e2 : |Φ| * r ^ 2 / 2 * |Φ| = Φ ^ 2 * r ^ 2 / 2 := by rw [← sq_abs Φ]; ring
      rwa [e1, e2] at h5
    have h6 := mul_le_mul_of_nonneg_left h2 (abs_nonneg Φ)
    have h7 := (abs_le.mp (le_trans h1 h6)).1
    have e3 : |Φ| * (1 / (2 * K ^ 2 * H ^ 11))
        = |Φ| * (1 / (4 * K ^ 2 * H ^ 11)) + |Φ| * (1 / (4 * K ^ 2 * H ^ 11)) := by
      have := hH.ne'; have := hK.ne'; field_simp; ring
    rw [e]
    linarith
  set t : ℝ := x - xc with ht
  have hGt : |Φ| * (1 / (4 * K ^ 2 * H ^ 11)) ≤ G t := by
    rcases le_total 0 t with h | h
    · rw [abs_of_nonneg h] at hcon
      exact le_trans (hGr r (Or.inl rfl)) (hmono (Set.mem_Ici.mpr hr0.le) (Set.mem_Ici.mpr h) hcon)
    · rw [abs_of_nonpos h] at hcon
      exact le_trans (hGr (-r) (Or.inr rfl)) (hanti (Set.mem_Iic.mpr h)
        (Set.mem_Iic.mpr (neg_nonpos.mpr hr0.le)) (by linarith))
  have hGt2 : G t ≤ |Φ| * (K / H ^ 38 + 1 / H ^ 12) := by
    have e : G t = Φ * (F0 a b c χ x - F0 a b c χ xc) := by
      simp only [hG]
      have e1 : xc + t = x := by rw [ht]; ring
      rw [e1]
    rw [e]
    refine le_trans (le_abs_self _) ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left
      (le_trans (abs_sub _ _) (add_le_add (P.F_small S) N.2.2.2.2)) (abs_nonneg _)
  have h1 := le_of_mul_le_mul_left (le_trans hGt hGt2) hΦ0
  have b1 : K / H ^ 38 ≤ 1 / (10 * K ^ 2 * H ^ 11) := by
    have h3 : 10 * K ^ 3 / H ^ 38 ≤ 1 / H ^ 11 :=
      S.inv_le _ (S.cst 10 3 (by norm_num) (by norm_num)) 38 11 (by norm_num)
    have e1 : K / H ^ 38 = (10 * K ^ 3 / H ^ 38) * (1 / (10 * K ^ 2)) := by
      have := hH.ne'; have := hK.ne'; field_simp
    have e2 : 1 / (10 * K ^ 2 * H ^ 11) = (1 / H ^ 11) * (1 / (10 * K ^ 2)) := by
      have := hH.ne'; have := hK.ne'; field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have b2 : 1 / H ^ 12 ≤ 1 / (10 * K ^ 2 * H ^ 11) := by
    have h3 : 10 * K ^ 2 / H ^ 12 ≤ 1 / H ^ 11 :=
      S.inv_le _ (S.cst 10 2 (by norm_num) (by norm_num)) 12 11 (by norm_num)
    have e1 : 1 / H ^ 12 = (10 * K ^ 2 / H ^ 12) * (1 / (10 * K ^ 2)) := by
      have := hH.ne'; have := hK.ne'; field_simp
    have e2 : 1 / (10 * K ^ 2 * H ^ 11) = (1 / H ^ 11) * (1 / (10 * K ^ 2)) := by
      have := hH.ne'; have := hK.ne'; field_simp
    rw [e1, e2]
    exact mul_le_mul_of_nonneg_right h3 (by positivity)
  have hpos : 0 < 1 / (20 * K ^ 2 * H ^ 11) := by positivity
  have e4 : 1 / (4 * K ^ 2 * H ^ 11)
      = 1 / (10 * K ^ 2 * H ^ 11) + 1 / (10 * K ^ 2 * H ^ 11) + 1 / (20 * K ^ 2 * H ^ 11) := by
    have := hH.ne'; have := hK.ne'; field_simp; ring
  linarith

noncomputable def sig (a b c χ xc : ℝ) : ℝ := -2 * F0 a b c χ xc / F2 b c χ xc

/-- The equation (20) of the article, together with the size of `σ₂`. -/
theorem kindN_eq (S : Setup b c χ l Θ X K H) (P : Pt a b c χ l Θ X K H m v x)
    (N : KindN a b c χ X H xc) :
    |(x - xc) ^ 2 - sig a b c χ xc - exp (-(χ * (x - xc))) * x ^ 2 / (2 * l * m ^ 2)|
        ≤ 10 * K ^ 6 * H ^ 4 * |x - xc| ^ 3 + 2 * K ^ 3 * H ^ 5 / m ^ 4 ∧
      0 ≤ exp (-(χ * (x - xc))) * x ^ 2 / (2 * l * m ^ 2) ∧
      exp (-(χ * (x - xc))) * x ^ 2 / (2 * l * m ^ 2) ≤ 2 * K ^ 2 / m ^ 2 ∧
      |sig a b c χ xc| ≤ 1 / H ^ 10 := by
  obtain ⟨m1, m0, m2, mH⟩ := P.big S
  have hH := S.H0
  have hK := S.K0
  have hl : 0 < l := lt_of_lt_of_le (by norm_num) S.hl
  obtain ⟨y1, y2, y3, y4⟩ := kindN_range S N
  obtain ⟨hc1, hc2⟩ := crit_eq N.1
  have hnear := kindN_near S P N
  set t : ℝ := x - xc with ht
  have hx : xc + t = x := by rw [ht]; ring
  set Φ : ℝ := F2 b c χ xc with hΦ
  have hΦ0 : 0 < |Φ| := lt_of_lt_of_le (by
    have := S.KH1
    positivity) y4
  have hΦne : Φ ≠ 0 := abs_pos.mp hΦ0
  have hΦinv : 1 / |Φ| ≤ K ^ 2 * H := by
    have h1 := one_div_le_one_div_of_le (show (0:ℝ) < 1 / (K ^ 2 * H) by positivity) y4
    rwa [one_div_one_div] at h1
  have htr : |t| ≤ 1 / H ^ 2 := le_trans hnear.le
    (one_div_le_one_div_of_le (pow_pos hH 2) (pow_le_pow_right₀ S.H1 (by norm_num)))
  have t2 := S.T2 a y1 y2 y3 htr
  rw [N.1, zero_mul, sub_zero, hx, ← hΦ] at t2
  set R : ℝ := F0 a b c χ x - F0 a b c χ xc - Φ * t ^ 2 / 2 with hR
  set T : ℝ := exp (-(χ * t)) * x ^ 2 / (2 * l * m ^ 2) with hT
  have hexpx : exp (-(χ * x)) = exp (-(χ * xc)) * exp (-(χ * t)) := by
    rw [← hx]; exact (exp_add_h χ xc t).2
  have hmain : c * χ * (χ - 1) / (4 * l) * exp (-(χ * x)) * x ^ 2 / m ^ 2 = Φ * T / 2 := by
    have e1 : c * χ * (χ - 1) / (4 * l) * exp (-(χ * x)) * x ^ 2 / m ^ 2
        = (χ * (c * exp (-(χ * xc)))) * (χ - 1) * T / 2 := by
      rw [hexpx, hT]
      have := hl.ne'
      have := m0.ne'
      field_simp
      ring
    rw [e1, hc1, hc2]; ring
  set err : ℝ := F0 a b c χ x - Φ * T / 2 with herr
  have herrb : |err| ≤ K * H ^ 4 / m ^ 4 := by
    have h := P.heq
    rwa [hmain] at h
  have hsig : F0 a b c χ xc = -(sig a b c χ xc) * Φ / 2 := by
    unfold sig
    rw [← hΦ]
    field_simp
  have key : Φ / 2 * (t ^ 2 - sig a b c χ xc - T) = err - R := by
    rw [herr, hR, hsig]; ring
  have hbound : |t ^ 2 - sig a b c χ xc - T|
      ≤ 10 * K ^ 6 * H ^ 4 * |t| ^ 3 + 2 * K ^ 3 * H ^ 5 / m ^ 4 := by
    have h1 : |Φ| / 2 * |t ^ 2 - sig a b c χ xc - T|
        ≤ K * H ^ 4 / m ^ 4 + 5 * K ^ 4 * H ^ 3 * |t| ^ 3 := by
      have e : |Φ| / 2 * |t ^ 2 - sig a b c χ xc - T| = |err - R| := by
        rw [← key, abs_mul, abs_div, abs_two]
      rw [e]
      exact le_trans (abs_sub _ _) (add_le_add herrb t2)
    set Y : ℝ := |t ^ 2 - sig a b c χ xc - T| with hY
    set Z : ℝ := K * H ^ 4 / m ^ 4 + 5 * K ^ 4 * H ^ 3 * |t| ^ 3 with hZ
    have hZ0 : 0 ≤ Z := by rw [hZ]; positivity
    have h2 : Y ≤ 2 * Z * (1 / |Φ|) := by
      rw [mul_one_div, le_div_iff₀ hΦ0]
      have e : |Φ| / 2 * Y = Y * |Φ| / 2 := by ring
      linarith
    refine le_trans h2 (le_trans (mul_le_mul_of_nonneg_left hΦinv (by linarith)) (le_of_eq ?_))
    rw [hZ]; ring
  have hχt : |χ * t| ≤ 1 / 4 := by
    rw [abs_mul]
    refine le_trans (mul_le_mul S.hχup hnear.le (abs_nonneg _) (mul_nonneg hK.le hH.le)) ?_
    have h6 : 4 * K ^ 1 / H ^ 4 ≤ 1 / H ^ 0 :=
      S.inv_le _ (S.cst 4 1 (by norm_num) (by norm_num)) 4 0 (by norm_num)
    have e1 : K * H * (1 / H ^ 5) = (4 * K ^ 1 / H ^ 4) * (1 / 4) := by
      have := hH.ne'; field_simp
    rw [e1]
    rw [pow_zero, div_one] at h6
    exact le_trans (mul_le_mul_of_nonneg_right h6 (by norm_num)) (by norm_num)
  have hexpt : exp (-(χ * t)) ≤ 2 := by
    have h8 := Real.abs_exp_sub_one_sub_id_le (x := -(χ * t))
      (by rw [abs_neg]; exact le_trans hχt (by norm_num))
    have h9 := (abs_le.mp h8).2
    have h10 := abs_le.mp hχt
    have h11 : (-(χ * t)) ^ 2 ≤ (1 / 4) ^ 2 := by
      rw [← sq_abs, abs_neg]
      exact pow_le_pow_left₀ (abs_nonneg _) hχt 2
    have e2 : ((1:ℝ) / 4) ^ 2 = 1 / 16 := by norm_num
    linarith [h10.1]
  have hxK : x ≤ K := by linarith [P.hxX, S.hXK]
  have hden : m ^ 2 ≤ 2 * l * m ^ 2 :=
    le_mul_of_one_le_left (sq_nonneg _) (by linarith [S.hl])
  have hT0 : 0 ≤ T := by
    rw [hT]
    exact div_nonneg (mul_nonneg (exp_pos _).le (sq_nonneg _))
      (le_trans (sq_nonneg _) hden)
  have hTup : T ≤ 2 * K ^ 2 / m ^ 2 := by
    rw [hT]
    refine div_le_div₀ (by positivity) ?_ (pow_pos m0 2) hden
    exact mul_le_mul hexpt (pow_le_pow_left₀ P.hx0.le hxK 2) (sq_nonneg _) (by norm_num)
  refine ⟨hbound, hT0, hTup, ?_⟩
  have h1 : |sig a b c χ xc| = 2 * |F0 a b c χ xc| * (1 / |Φ|) := by
    unfold sig
    rw [← hΦ, abs_div, abs_mul, abs_neg, abs_two]
    ring
  rw [h1]
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left N.2.2.2.2 (by norm_num)) hΦinv
    (by positivity) (by positivity)) ?_
  have e : 2 * (1 / H ^ 12) * (K ^ 2 * H) = 2 * K ^ 2 / H ^ 11 := by
    have := hH.ne'; field_simp
  rw [e]
  exact S.inv_le _ (S.cst 2 2 (by norm_num) (by norm_num)) 11 10 (by norm_num)

/-- The double range of Section 7.5. -/
theorem kindN_double (S : Setup b c χ l Θ X K H) (P : Pt a b c χ l Θ X K H m v x)
    (N : KindN a b c χ X H xc) (hD : |sig a b c χ xc| ≤ 1 / m ^ 3) {Λ : ℝ} (hΛ : 1 ≤ Λ)
    (hζ : 1 / (16 * Λ) ≤ xc / Θ) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧
      |m * v - xc / Θ - s * (xc / Θ) / sqrt (2 * l) / m| ≤ 17 * Λ * K * H ^ 5 / m ^ 2 := by
  obtain ⟨m1, m0, m2, mH⟩ := P.big S
  have hH := S.H0
  have hK := S.K0
  have hΘ : 0 < Θ := lt_of_lt_of_le one_pos S.hΘ
  have hl : 0 < l := lt_of_lt_of_le (by norm_num) S.hl
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  obtain ⟨hE, hT0, hTup, -⟩ := kindN_eq S P N
  have hnear := kindN_near S P N
  set t : ℝ := x - xc with ht
  set T : ℝ := exp (-(χ * t)) * x ^ 2 / (2 * l * m ^ 2) with hT
  set σ2 : ℝ := sig a b c χ xc with hσ2
  have hm3 : m ^ 2 ≤ m ^ 3 := pow_le_pow_right₀ m1 (by norm_num)
  have hKm : ∀ C : ℝ, C ≤ H → C ≤ m := fun C h => le_trans h mH
  have herr1 : 2 * K ^ 3 * H ^ 5 / m ^ 4 ≤ 1 / m ^ 2 := by
    rw [div_le_div_iff₀ (pow_pos m0 4) (pow_pos m0 2), one_mul]
    have h1 : 2 * K ^ 3 * H ^ 5 ≤ m ^ 2 := by
      refine le_trans ?_ m2
      have h2 := mul_le_mul_of_nonneg_right (S.cst 2 3 (by norm_num) (by norm_num))
        (pow_nonneg hH.le 5)
      rw [← pow_succ'] at h2
      exact le_trans h2 (pow_le_pow_right₀ S.H1 (by norm_num))
    have h3 := mul_le_mul_of_nonneg_right h1 (sq_nonneg m)
    rw [← pow_add] at h3
    exact h3
  have htsmall : 10 * K ^ 6 * H ^ 4 * |t| ^ 3 ≤ t ^ 2 / 10 := by
    have h1 : 100 * K ^ 6 * H ^ 4 * |t| ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left hnear.le (by positivity)) ?_
      have h6 : 100 * K ^ 6 / H ^ 1 ≤ 1 / H ^ 0 :=
        S.inv_le _ (S.cst 100 6 (by norm_num) (by norm_num)) 1 0 (by norm_num)
      have e1 : 100 * K ^ 6 * H ^ 4 * (1 / H ^ 5) = 100 * K ^ 6 / H ^ 1 := by
        have := hH.ne'; field_simp
      rw [e1]
      rwa [pow_zero, div_one] at h6
    have e : 10 * K ^ 6 * H ^ 4 * |t| ^ 3 = (100 * K ^ 6 * H ^ 4 * |t|) * (t ^ 2 / 10) := by
      rw [← sq_abs t]; ring
    rw [e]
    exact mul_le_of_le_one_left (by positivity) h1
  have ht3K : |t| ≤ 3 * K / m := by
    have h1 : t ^ 2 ≤ |σ2| + T + (t ^ 2 / 10 + 1 / m ^ 2) := by
      have h2 := le_trans hE (add_le_add htsmall herr1)
      have h3 := (abs_le.mp h2).2
      linarith [le_abs_self σ2]
    have h4 : |σ2| ≤ 1 / m ^ 2 := le_trans hD (one_div_le_one_div_of_le (pow_pos m0 2) hm3)
    have h5 : t ^ 2 ≤ (3 * K / m) ^ 2 := by
      have e1 : (3 * K / m) ^ 2 = 9 * (K ^ 2 / m ^ 2) := by ring
      have e2 : 2 * K ^ 2 / m ^ 2 = 2 * (K ^ 2 / m ^ 2) := by ring
      have h6 : 1 / m ^ 2 ≤ K ^ 2 / m ^ 2 :=
        div_le_div_of_nonneg_right (one_le_pow₀ S.K1) (sq_nonneg _)
      have h7 : 0 ≤ K ^ 2 / m ^ 2 := by positivity
      rw [e1]
      linarith
    have h8 := abs_le_abs_of_nonneg (show 0 ≤ 3 * K / m by positivity) (le_refl (3 * K / m))
    exact abs_le_of_sq_le_sq h5 (by positivity)
  have hsharp : |t ^ 2 - xc ^ 2 / (2 * l * m ^ 2)| ≤ H ^ 5 / m ^ 3 := by
    have hq : 0 ≤ H ^ 5 / m ^ 3 / 4 := by positivity
    have b1 : 10 * K ^ 6 * H ^ 4 * |t| ^ 3 ≤ H ^ 5 / m ^ 3 / 4 := by
      refine le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) ht3K 3)
        (by positivity)) ?_
      have h6 : 1080 * K ^ 9 ≤ H := S.cst 1080 9 (by norm_num) (by norm_num)
      have e1 : 10 * K ^ 6 * H ^ 4 * (3 * K / m) ^ 3 = (1080 * K ^ 9) * (H ^ 4 / m ^ 3 / 4) := by
        have := m0.ne'; field_simp; ring
      have e2 : H ^ 5 / m ^ 3 / 4 = H * (H ^ 4 / m ^ 3 / 4) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right h6 (by positivity)
    have b2 : 2 * K ^ 3 * H ^ 5 / m ^ 4 ≤ H ^ 5 / m ^ 3 / 4 := by
      have h6 : 8 * K ^ 3 ≤ m := hKm _ (S.cst 8 3 (by norm_num) (by norm_num))
      have e1 : 2 * K ^ 3 * H ^ 5 / m ^ 4 = (8 * K ^ 3 / m) * (H ^ 5 / m ^ 3 / 4) := by
        have := m0.ne'; field_simp; ring
      rw [e1]
      refine mul_le_of_le_one_left hq ?_
      rw [div_le_one m0]; exact h6
    have b3 : |σ2| ≤ H ^ 5 / m ^ 3 / 4 := by
      refine le_trans hD ?_
      have h6 : 4 ≤ H ^ 5 := S.le_pow 4 (le_trans (by norm_num : (4:ℝ) ≤ 100)
        (le_trans S.hK (by simpa using S.pow 1 (by norm_num)))) 5 (by norm_num)
      have e1 : H ^ 5 / m ^ 3 / 4 = (H ^ 5 / 4) * (1 / m ^ 3) := by ring
      rw [e1]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    have b4 : |T - xc ^ 2 / (2 * l * m ^ 2)| ≤ H ^ 5 / m ^ 3 / 4 := by
      have e : T - xc ^ 2 / (2 * l * m ^ 2)
          = (exp (-(χ * t)) * x ^ 2 - xc ^ 2) / (2 * l * m ^ 2) := by rw [hT]; ring
      have hxK : |x| ≤ K := by
        rw [abs_of_pos P.hx0]; linarith [P.hxX, S.hXK]
      have hχt : |χ * t| ≤ 3 * K ^ 2 * H / m := by
        rw [abs_mul]
        refine le_trans (mul_le_mul S.hχup ht3K (abs_nonneg _) (mul_nonneg hK.le hH.le))
          (le_of_eq (by ring))
      have hχt1 : |χ * t| ≤ 1 := by
        refine le_trans hχt ?_
        rw [div_le_one m0]
        refine le_trans ?_ P.hm
        have h2 := mul_le_mul_of_nonneg_right (S.cst 3 2 (by norm_num) (by norm_num)) hH.le
        rw [← sq] at h2
        exact le_trans h2 (pow_le_pow_right₀ S.H1 (by norm_num))
      have hexp : |exp (-(χ * t)) - 1| ≤ 6 * K ^ 2 * H / m := by
        have h1 := Real.abs_exp_sub_one_le (x := -(χ * t)) (by rwa [abs_neg])
        rw [abs_neg] at h1
        refine le_trans h1 (le_trans (mul_le_mul_of_nonneg_left hχt (by norm_num))
          (le_of_eq (by ring)))
      have hxx : |x ^ 2 - xc ^ 2| ≤ 9 * K ^ 2 / m := by
        have e1 : x ^ 2 - xc ^ 2 = t * (x + xc) := by rw [ht]; ring
        have h1 : |x + xc| ≤ 3 * K := by
          have h2 : |xc| ≤ 2 * K := by
            rw [abs_le]
            exact ⟨by linarith [(kindN_range S N).1, S.K1], by linarith [N.2.2.1, S.hXK, S.K1]⟩
          exact le_trans (abs_add_le _ _) (by linarith)
        rw [e1, abs_mul]
        refine le_trans (mul_le_mul ht3K h1 (abs_nonneg _) (by positivity)) (le_of_eq (by ring))
      have hnum : |exp (-(χ * t)) * x ^ 2 - xc ^ 2| ≤ 15 * K ^ 4 * H / m := by
        have e1 : exp (-(χ * t)) * x ^ 2 - xc ^ 2
            = (exp (-(χ * t)) - 1) * x ^ 2 + (x ^ 2 - xc ^ 2) := by ring
        have h1 : |(exp (-(χ * t)) - 1) * x ^ 2| ≤ 6 * K ^ 4 * H / m := by
          rw [abs_mul, abs_pow]
          refine le_trans (mul_le_mul hexp (pow_le_pow_left₀ (abs_nonneg _) hxK 2)
            (sq_nonneg _) (by positivity)) (le_of_eq (by ring))
        have h2 : 9 * K ^ 2 / m ≤ 9 * K ^ 4 * H / m := by
          refine div_le_div_of_nonneg_right ?_ m0.le
          have h3 : K ^ 2 ≤ K ^ 4 := pow_le_pow_right₀ S.K1 (by norm_num)
          have h4 : K ^ 4 ≤ K ^ 4 * H := le_mul_of_one_le_right (by positivity) S.H1
          linarith
        have e2 : 15 * K ^ 4 * H / m = 6 * K ^ 4 * H / m + 9 * K ^ 4 * H / m := by ring
        rw [e1, e2]
        exact le_trans (abs_add_le _ _) (add_le_add h1 (le_trans hxx h2))
      have hden : m ^ 2 ≤ 2 * l * m ^ 2 :=
        le_mul_of_one_le_left (sq_nonneg _) (by linarith [S.hl])
      rw [e, abs_div, abs_of_pos (lt_of_lt_of_le (pow_pos m0 2) hden)]
      refine le_trans (div_le_div₀ (by positivity) hnum (pow_pos m0 2) hden) ?_
      have h6 : 60 * K ^ 4 ≤ H ^ 4 := S.le_pow _ (S.cst 60 4 (by norm_num) (by norm_num)) 4
        (by norm_num)
      have e1 : 15 * K ^ 4 * H / m / m ^ 2 = (60 * K ^ 4) * (H / m ^ 3 / 4) := by
        have := m0.ne'; field_simp; ring
      have e2 : H ^ 5 / m ^ 3 / 4 = H ^ 4 * (H / m ^ 3 / 4) := by ring
      rw [e1, e2]
      exact mul_le_mul_of_nonneg_right h6 (by positivity)
    have e : t ^ 2 - xc ^ 2 / (2 * l * m ^ 2)
        = (t ^ 2 - σ2 - T) + σ2 + (T - xc ^ 2 / (2 * l * m ^ 2)) := by ring
    have e2 : H ^ 5 / m ^ 3
        = (H ^ 5 / m ^ 3 / 4 + H ^ 5 / m ^ 3 / 4) + H ^ 5 / m ^ 3 / 4 + H ^ 5 / m ^ 3 / 4 := by
      ring
    rw [e, e2]
    refine le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _)
      (add_le_add (le_trans hE (add_le_add b1 b2)) b3)) b4)
  -- the square root
  have hxc : 1 / (16 * Λ) ≤ xc := by
    have h1 := mul_le_mul hζ S.hΘ zero_le_one (le_trans (by positivity) hζ)
    rw [mul_one, div_mul_cancel₀ _ hΘ.ne'] at h1
    exact h1
  have hxc0 : 0 < xc := lt_of_lt_of_le (by positivity) hxc
  set w : ℝ := sqrt (2 * l) with hw
  have hw1 : 1 ≤ w := by
    rw [hw]
    exact le_trans (by rw [sqrt_one]) (sqrt_le_sqrt (by linarith [S.hl]))
  have hw0 : 0 < w := lt_of_lt_of_le one_pos hw1
  have hwK : w ≤ K := by
    rw [hw, ← sqrt_sq hK.le]
    refine sqrt_le_sqrt ?_
    have h1 : 2 * K ≤ K ^ 2 := by
      rw [sq]
      exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) S.hK) hK.le
    linarith [S.hlK]
  have hw2 : w ^ 2 = 2 * l := sq_sqrt (by linarith)
  set q : ℝ := xc / w / m with hq
  have hq0 : 0 < q := by rw [hq]; positivity
  have hqlow : 1 / (16 * Λ * K * m) ≤ q := by
    have h1 : 1 / (16 * Λ) / K ≤ xc / w := div_le_div₀ hxc0.le hxc hw0 hwK
    have h2 := div_le_div_of_nonneg_right h1 m0.le
    refine le_trans (le_of_eq ?_) h2
    ring
  have hq2 : q ^ 2 = xc ^ 2 / (2 * l * m ^ 2) := by
    rw [hq, ← hw2]; ring
  have habsq : |(|t| - q)| ≤ 16 * Λ * K * H ^ 5 / m ^ 2 := by
    have h1 : |(|t| - q)| * q ≤ H ^ 5 / m ^ 3 := by
      have h2 : |(|t| - q)| * (|t| + q) = |t ^ 2 - q ^ 2| := by
        rw [← sq_abs t]
        have e : |t| ^ 2 - q ^ 2 = (|t| - q) * (|t| + q) := by ring
        rw [e, abs_mul, abs_of_nonneg (add_nonneg (abs_nonneg t) hq0.le)]
      have h3 : q ≤ |t| + q := le_add_of_nonneg_left (abs_nonneg _)
      have h4 := mul_le_mul_of_nonneg_left h3 (abs_nonneg (|t| - q))
      rw [h2, hq2] at h4
      rw [← hq2] at h4
      exact le_trans h4 (by rw [hq2]; exact hsharp)
    have h5 := le_trans (mul_le_mul_of_nonneg_left hqlow (abs_nonneg _)) h1
    rw [mul_one_div, div_le_iff₀ (by positivity)] at h5
    refine le_trans h5 (le_of_eq ?_)
    have := m0.ne'; field_simp
  set s : ℝ := if 0 ≤ t then 1 else -1 with hs
  have hs1 : s = 1 ∨ s = -1 := by
    rw [hs]; split <;> simp
  have hts : |t - s * q| = |(|t| - q)| := by
    rw [hs]
    split
    · rename_i h
      rw [one_mul, abs_of_nonneg h]
    · rename_i h
      rw [abs_of_neg (not_le.mp h)]
      have e : t - -1 * q = -(-t - q) := by ring
      rw [e, abs_neg]
  refine ⟨s, hs1, ?_⟩
  have e : m * v - xc / Θ - s * (xc / Θ) / w / m = (m * v - x / Θ) + (t - s * q) / Θ := by
    rw [hq, ht]; ring
  have b1 : |(t - s * q) / Θ| ≤ 16 * Λ * K * H ^ 5 / m ^ 2 := by
    rw [abs_div, abs_of_pos hΘ]
    refine le_trans (div_le_self (abs_nonneg _) S.hΘ) ?_
    rw [hts]; exact habsq
  have b2 : K / m ^ 2 ≤ Λ * K * H ^ 5 / m ^ 2 := by
    refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
    have h1 : K ≤ Λ * K := le_mul_of_one_le_left hK.le hΛ
    exact le_trans h1 (le_mul_of_one_le_right (mul_nonneg hΛ0.le hK.le) (one_le_pow₀ S.H1))
  have e2 : 17 * Λ * K * H ^ 5 / m ^ 2
      = Λ * K * H ^ 5 / m ^ 2 + 16 * Λ * K * H ^ 5 / m ^ 2 := by ring
  rw [e, e2]
  exact le_trans (abs_add_le _ _) (add_le_add (le_trans P.hmv b2) b1)

/-- The simple range of Section 7.5. -/
theorem kindN_simple (S : Setup b c χ l Θ X K H) (P : Pt a b c χ l Θ X K H m v x)
    (N : KindN a b c χ X H xc) {ρ : ℝ} (hρ : ρ = sqrt |sig a b c χ xc|) (hρ0 : 0 < ρ)
    (hm : (H / ρ) ^ 10 ≤ m) :
    ∃ xs, F0 a b c χ xs = 0 ∧ |m * v - xs / Θ| ≤ 4 * K ^ 3 * H ^ 3 / ρ / m ^ 2 := by
  obtain ⟨m1, m0, m2, mH⟩ := P.big S
  have hH := S.H0
  have hK := S.K0
  have hΘ : 0 < Θ := lt_of_lt_of_le one_pos S.hΘ
  obtain ⟨y1, y2, y3, y4⟩ := kindN_range S N
  obtain ⟨hE, hT0, hTup, hsig10⟩ := kindN_eq S P N
  have hnear := kindN_near S P N
  set t : ℝ := x - xc with ht
  set T : ℝ := exp (-(χ * t)) * x ^ 2 / (2 * l * m ^ 2) with hT
  set σ2 : ℝ := sig a b c χ xc with hσ2
  set Φ : ℝ := F2 b c χ xc with hΦ
  have hΦ0 : 0 < |Φ| := lt_of_lt_of_le (by
    have := S.KH1
    positivity) y4
  have hΦne : Φ ≠ 0 := abs_pos.mp hΦ0
  have hΦinv : 1 / |Φ| ≤ K ^ 2 * H := by
    have h1 := one_div_le_one_div_of_le (show (0:ℝ) < 1 / (K ^ 2 * H) by positivity) y4
    rwa [one_div_one_div] at h1
  have hρ2 : ρ ^ 2 = |σ2| := by rw [hρ]; exact sq_sqrt (abs_nonneg _)
  have hρ5 : ρ ≤ 1 / H ^ 5 := by
    have h1 : ρ ^ 2 ≤ (1 / H ^ 5) ^ 2 := by
      rw [hρ2, div_pow, one_pow, ← pow_mul]; exact hsig10
    have h2 := abs_le_of_sq_le_sq h1 (by positivity)
    rwa [abs_of_pos hρ0] at h2
  have hρ1 : ρ ≤ 1 := le_trans hρ5 (by
    rw [div_le_one (pow_pos hH 5)]; exact one_le_pow₀ S.H1)
  have hρm : H ^ 10 ≤ ρ * m := by
    have h1 := mul_le_mul_of_nonneg_left hm hρ0.le
    refine le_trans ?_ h1
    have e : ρ * (H / ρ) ^ 10 = H ^ 10 / ρ ^ 9 := by
      have := hρ0.ne'; field_simp
    rw [e, le_div_iff₀ (pow_pos hρ0 9)]
    exact mul_le_of_le_one_right (pow_nonneg hH.le 10) (pow_le_one₀ hρ0.le hρ1)
  have hρm2 : H ^ 20 ≤ (ρ * m) ^ 2 := by
    have h1 := pow_le_pow_left₀ (pow_nonneg hH.le 10) hρm 2
    rwa [← pow_mul] at h1
  have hTρ : T ≤ ρ ^ 2 / 20 := by
    refine le_trans hTup ?_
    rw [div_le_div_iff₀ (pow_pos m0 2) (by norm_num : (0:ℝ) < 20)]
    have h1 : 40 * K ^ 2 ≤ (ρ * m) ^ 2 :=
      le_trans (S.le_pow _ (S.cst 40 2 (by norm_num) (by norm_num)) 20 (by norm_num)) hρm2
    rw [mul_pow] at h1
    have e : 2 * K ^ 2 * 20 = 40 * K ^ 2 := by ring
    linarith
  have herrρ : 2 * K ^ 3 * H ^ 5 / m ^ 4 ≤ ρ ^ 2 / 20 := by
    rw [div_le_div_iff₀ (pow_pos m0 4) (by norm_num : (0:ℝ) < 20)]
    have h1 : 40 * K ^ 3 * H ^ 5 ≤ (ρ * m) ^ 2 := by
      refine le_trans ?_ hρm2
      have h2 := mul_le_mul_of_nonneg_right (S.cst 40 3 (by norm_num) (by norm_num))
        (pow_nonneg hH.le 5)
      rw [← pow_succ'] at h2
      exact le_trans h2 (pow_le_pow_right₀ S.H1 (by norm_num))
    have h3 : (ρ * m) ^ 2 ≤ ρ ^ 2 * m ^ 4 := by
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ m1 (by norm_num)) (sq_nonneg _)
    have e : 2 * K ^ 3 * H ^ 5 * 20 = 40 * K ^ 3 * H ^ 5 := by ring
    linarith
  have htsmall : 10 * K ^ 6 * H ^ 4 * |t| ^ 3 ≤ t ^ 2 / 10 := by
    have h1 : 100 * K ^ 6 * H ^ 4 * |t| ≤ 1 := by
      refine le_trans (mul_le_mul_of_nonneg_left hnear.le (by positivity)) ?_
      have h6 : 100 * K ^ 6 / H ^ 1 ≤ 1 / H ^ 0 :=
        S.inv_le _ (S.cst 100 6 (by norm_num) (by norm_num)) 1 0 (by norm_num)
      have e1 : 100 * K ^ 6 * H ^ 4 * (1 / H ^ 5) = 100 * K ^ 6 / H ^ 1 := by
        have := hH.ne'; field_simp
      rw [e1]
      rwa [pow_zero, div_one] at h6
    have e : 10 * K ^ 6 * H ^ 4 * |t| ^ 3 = (100 * K ^ 6 * H ^ 4 * |t|) * (t ^ 2 / 10) := by
      rw [← sq_abs t]; ring
    rw [e]
    exact mul_le_of_le_one_left (by positivity) h1
  have hE' := abs_le.mp (le_trans hE (add_le_add htsmall herrρ))
  have hρsq : 0 < ρ ^ 2 := pow_pos hρ0 2
  have hσpos : σ2 = ρ ^ 2 := by
    rcases le_total 0 σ2 with h | h
    · rw [hρ2, abs_of_nonneg h]
    · exfalso
      have e : σ2 = -ρ ^ 2 := by rw [hρ2, abs_of_nonpos h]; ring
      have := hE'.2
      have := sq_nonneg t
      linarith
  have htlo : 9 / 10 * ρ ≤ |t| := by
    have h1 : (9 / 10 * ρ) ^ 2 ≤ t ^ 2 := by
      have := hE'.1
      have e : (9 / 10 * ρ) ^ 2 = 81 / 100 * ρ ^ 2 := by ring
      linarith
    have h2 := abs_le_abs_of_nonneg (show 0 ≤ 9 / 10 * ρ by positivity) (le_refl _)
    have h3 := sq_le_sq.mp h1
    rwa [abs_of_pos (show 0 < 9 / 10 * ρ by positivity)] at h3
  have hthi : |t| ≤ 12 / 10 * ρ := by
    have h1 : t ^ 2 ≤ (12 / 10 * ρ) ^ 2 := by
      have := hE'.2
      have e : (12 / 10 * ρ) ^ 2 = 144 / 100 * ρ ^ 2 := by ring
      linarith
    exact abs_le_of_sq_le_sq h1 (by positivity)
  set s : ℝ := if 0 ≤ t then 1 else -1 with hs
  have hs2 : s ^ 2 = 1 := by rw [hs]; split <;> norm_num
  have hsabs : |s| = 1 := by rw [hs]; split <;> norm_num
  set u0 : ℝ := |t| with hu0
  have hsu0 : s * u0 = t := by
    rw [hs, hu0]
    split
    · rename_i h
      rw [one_mul, abs_of_nonneg h]
    · rename_i h
      rw [abs_of_neg (not_le.mp h)]; ring
  set g : ℝ → ℝ := fun u => F0 a b c χ (xc + s * u) / Φ with hg
  have hgd : ∀ u, HasDerivAt g (F1 b c χ (xc + s * u) * s / Φ) u := by
    intro u
    have h1 : HasDerivAt (fun u => xc + s * u) s u :=
      (((hasDerivAt_id u).const_mul s).const_add xc).congr_deriv (by simp)
    exact ((hasDerivAt_F0 a b c χ (xc + s * u)).comp u h1).div_const Φ
  have hgc : Continuous g := continuous_iff_continuousAt.mpr (fun u => (hgd u).continuousAt)
  have hsmallu : ∀ u, 0 ≤ u → u ≤ 2 * ρ → |s * u| ≤ 1 / H ^ 2 ∧ 1000 * K ^ 6 * H ^ 4 * u ≤ 1 := by
    intro u hu0' hu
    have h1 : u ≤ 2 / H ^ 5 := by
      refine le_trans hu ?_
      have e : 2 / H ^ 5 = 2 * (1 / H ^ 5) := by ring
      linarith
    constructor
    · rw [abs_mul, hsabs, one_mul, abs_of_nonneg hu0']
      refine le_trans h1 (S.inv_le 2 ?_ 5 2 (by norm_num))
      exact le_trans (le_trans (by norm_num : (2:ℝ) ≤ 100) S.hK)
        (by simpa using S.pow 1 (by norm_num))
    · refine le_trans (mul_le_mul_of_nonneg_left h1 (by positivity)) ?_
      have h6 : 2000 * K ^ 6 / H ^ 1 ≤ 1 / H ^ 0 :=
        S.inv_le _ (S.cst 2000 6 (by norm_num) (by norm_num)) 1 0 (by norm_num)
      have e1 : 1000 * K ^ 6 * H ^ 4 * (2 / H ^ 5) = 2000 * K ^ 6 / H ^ 1 := by
        have := hH.ne'; field_simp; ring
      rw [e1]
      rwa [pow_zero, div_one] at h6
  have hgval : ∀ u, 0 ≤ u → u ≤ 2 * ρ → |g u - (-ρ ^ 2 / 2 + u ^ 2 / 2)| ≤ u ^ 2 / 100 := by
    intro u hu0' hu
    obtain ⟨h1, h2⟩ := hsmallu u hu0' hu
    have t2 := S.T2 a y1 y2 y3 h1
    have e0 : F0 a b c χ xc = -σ2 * Φ / 2 := by
      rw [hσ2]; unfold sig; rw [← hΦ]; field_simp
    have habs : |s * u| = u := by rw [abs_mul, hsabs, one_mul, abs_of_nonneg hu0']
    have hsq : (s * u) ^ 2 = u ^ 2 := by rw [mul_pow, hs2, one_mul]
    rw [N.1, zero_mul, sub_zero, habs, hsq, ← hΦ] at t2
    set R : ℝ := F0 a b c χ (xc + s * u) - F0 a b c χ xc - Φ * u ^ 2 / 2 with hR
    have e : g u - (-ρ ^ 2 / 2 + u ^ 2 / 2) = R * (1 / Φ) := by
      have e1 : F0 a b c χ (xc + s * u) = R + F0 a b c χ xc + Φ * u ^ 2 / 2 := by rw [hR]; ring
      simp only [hg]
      rw [e1, e0, hσpos]
      field_simp
      ring
    rw [e, abs_mul, abs_div, abs_one]
    refine le_trans (mul_le_mul t2 hΦinv (by positivity) (by positivity)) ?_
    have e2 : 5 * K ^ 4 * H ^ 3 * u ^ 3 * (K ^ 2 * H)
        = (500 * K ^ 6 * H ^ 4 * u) * (u ^ 2 / 100) := by ring
    rw [e2]
    refine mul_le_of_le_one_left (by positivity) ?_
    have : 500 * K ^ 6 * H ^ 4 * u ≤ 1000 * K ^ 6 * H ^ 4 * u := by
      have h4 : 0 ≤ K ^ 6 * H ^ 4 * u := by positivity
      have e3 : 500 * K ^ 6 * H ^ 4 * u = 500 * (K ^ 6 * H ^ 4 * u) := by ring
      have e4 : 1000 * K ^ 6 * H ^ 4 * u = 1000 * (K ^ 6 * H ^ 4 * u) := by ring
      linarith
    linarith
  have hgder : ∀ u, ρ / 2 ≤ u → u ≤ 2 * ρ → 4 / 10 * ρ ≤ F1 b c χ (xc + s * u) * s / Φ := by
    intro u hl' hu
    have hu0' : 0 ≤ u := le_trans (by positivity) hl'
    obtain ⟨h1, h2⟩ := hsmallu u hu0' hu
    have d1 := S.D1 y1 y2 y3 h1
    have hsq : (s * u) ^ 2 = u ^ 2 := by rw [mul_pow, hs2, one_mul]
    rw [N.1, sub_zero, hsq, ← hΦ] at d1
    set R : ℝ := F1 b c χ (xc + s * u) - Φ * (s * u) with hR
    have e : F1 b c χ (xc + s * u) * s / Φ = u + R * s * (1 / Φ) := by
      have e1 : F1 b c χ (xc + s * u) = R + Φ * (s * u) := by rw [hR]; ring
      have e2 : F1 b c χ (xc + s * u) * s / Φ = R * s / Φ + s ^ 2 * u := by
        rw [e1]; field_simp
      rw [e2, hs2]; ring
    have h3 : |R * s * (1 / Φ)| ≤ u / 100 := by
      rw [abs_mul, abs_mul, hsabs, mul_one, abs_div, abs_one]
      refine le_trans (mul_le_mul d1 hΦinv (by positivity) (by positivity)) ?_
      have e2 : 5 * K ^ 4 * H ^ 3 * u ^ 2 * (K ^ 2 * H)
          = (500 * K ^ 6 * H ^ 4 * u) * (u / 100) := by ring
      rw [e2]
      refine mul_le_of_le_one_left (by positivity) ?_
      have h4 : 0 ≤ K ^ 6 * H ^ 4 * u := by positivity
      have e3 : 500 * K ^ 6 * H ^ 4 * u = 500 * (K ^ 6 * H ^ 4 * u) := by ring
      have e4 : 1000 * K ^ 6 * H ^ 4 * u = 1000 * (K ^ 6 * H ^ 4 * u) := by ring
      linarith
    have h5 := (abs_le.mp h3).1
    rw [e]
    linarith
  have hρ2' : ρ / 2 ≤ 2 * ρ := by linarith
  have hsign : g (ρ / 2) * g (2 * ρ) ≤ 0 := by
    have a1 := (abs_le.mp (hgval (ρ / 2) (by positivity) hρ2')).2
    have a2 := (abs_le.mp (hgval (2 * ρ) (by positivity) le_rfl)).1
    have e1 : (ρ / 2) ^ 2 = ρ ^ 2 / 4 := by ring
    have e2 : (2 * ρ) ^ 2 = 4 * ρ ^ 2 := by ring
    rw [e1] at a1
    rw [e2] at a2
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  obtain ⟨us, u1, u2, ugz⟩ := ivt_zero hgc hρ2' hsign
  have hu0mem : u0 ∈ Set.Icc (ρ / 2) (2 * ρ) := ⟨by linarith, by linarith⟩
  have husmem : us ∈ Set.Icc (ρ / 2) (2 * ρ) := ⟨u1, u2⟩
  have hmvt : ∀ p ∈ Set.Icc (ρ / 2) (2 * ρ), ∀ q ∈ Set.Icc (ρ / 2) (2 * ρ), p ≤ q →
      4 / 10 * ρ * (q - p) ≤ g q - g p := by
    refine (convex_Icc (ρ / 2) (2 * ρ)).mul_sub_le_image_sub_of_le_deriv hgc.continuousOn
      (fun u _ => (hgd u).differentiableAt.differentiableWithinAt) (fun u hu => ?_)
    rw [interior_Icc] at hu
    rw [(hgd u).deriv]
    exact hgder u hu.1.le hu.2.le
  have hgu0 : |g u0| ≤ K ^ 3 * H ^ 3 / m ^ 2 := by
    have e : g u0 = F0 a b c χ x * (1 / Φ) := by
      simp only [hg, hsu0]
      have e1 : xc + t = x := by rw [ht]; ring
      rw [e1]; ring
    rw [e, abs_mul, abs_div, abs_one]
    refine le_trans (mul_le_mul P.hF hΦinv (by positivity) (by positivity)) (le_of_eq (by ring))
  have hdiff : 4 / 10 * ρ * |u0 - us| ≤ |g u0| := by
    rcases le_total u0 us with h | h
    · have h1 := hmvt u0 hu0mem us husmem h
      rw [ugz, zero_sub] at h1
      rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
      exact le_trans h1 (neg_le_abs _)
    · have h1 := hmvt us husmem u0 hu0mem h
      rw [ugz, sub_zero] at h1
      rw [abs_of_nonneg (sub_nonneg.mpr h)]
      exact le_trans h1 (le_abs_self _)
  have hudiff : |u0 - us| ≤ 5 / 2 * (K ^ 3 * H ^ 3 / m ^ 2) / ρ := by
    rw [le_div_iff₀ hρ0]
    have h := le_trans hdiff hgu0
    have e : 4 / 10 * ρ * |u0 - us| = 4 / 10 * (|u0 - us| * ρ) := by ring
    linarith
  refine ⟨xc + s * us, ?_, ?_⟩
  · have h := ugz
    simp only [hg] at h
    exact (div_eq_zero_iff.mp h).resolve_right hΦne
  have hx : x - (xc + s * us) = s * (u0 - us) := by
    have e : x = xc + t := by rw [ht]; ring
    rw [e, ← hsu0]; ring
  have e : m * v - (xc + s * us) / Θ = (m * v - x / Θ) + (x - (xc + s * us)) / Θ := by ring
  have b1 : |(x - (xc + s * us)) / Θ| ≤ 5 / 2 * (K ^ 3 * H ^ 3 / m ^ 2) / ρ := by
    rw [abs_div, abs_of_pos hΘ]
    refine le_trans (div_le_self (abs_nonneg _) S.hΘ) ?_
    rw [hx, abs_mul, hsabs, one_mul]; exact hudiff
  have b2 : K / m ^ 2 ≤ K ^ 3 * H ^ 3 / m ^ 2 / ρ := by
    have h1 : K ≤ K ^ 3 * H ^ 3 := le_trans (le_self_pow₀ S.K1 three_ne_zero)
      (le_mul_of_one_le_right (by positivity) (one_le_pow₀ S.H1))
    refine le_trans (div_le_div_of_nonneg_right h1 (sq_nonneg _)) ?_
    rw [le_div_iff₀ hρ0]
    exact mul_le_of_le_one_right (by positivity) hρ1
  have e2 : 4 * K ^ 3 * H ^ 3 / ρ / m ^ 2
      = K ^ 3 * H ^ 3 / m ^ 2 / ρ + 5 / 2 * (K ^ 3 * H ^ 3 / m ^ 2) / ρ
        + 1 / 2 * (K ^ 3 * H ^ 3 / m ^ 2 / ρ) := by ring
  have h3 : 0 ≤ 1 / 2 * (K ^ 3 * H ^ 3 / m ^ 2 / ρ) := by positivity
  rw [e, e2]
  have := le_trans (abs_add_le _ _) (add_le_add (le_trans P.hmv b2) b1)
  linarith

end ThreePrimesEffLocalM29
