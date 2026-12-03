import Mathlib
import LeanCheck.TwoPrimesTwoDichotomy

/-!
# TwoPrimes: the exact condition for digit changes at the ratio 2

For digits `d ≤ p - 1`, `e ≤ q - 1` put `θ = d / (p - 1)`, `φ = e / (q - 1)`.  A number `ν > 0` is
admissible for `n, m` if `ν - θ q ^ m + φ p ^ n` is an integer, and the pair of bases is
`Separating` if, for all large `n, m`, every admissible `ν` satisfies
`θ + (1 - φ) / q ≤ ν √p` and `θ / p + (1 - φ) ≤ ν √q`.

* `change_of_separating`: for a separating pair and irrational `ξ`, one of the two bases has a digit
  change with position in `(Y, 2Y]` for all large `Y`.
* `not_meagre_of_not_separating`: if the pair is not separating and every window `Λ p q [c, d]` is the
  whole circle, then the irrational numbers with arbitrarily large `Y` without a digit change in
  `(Y, 2Y]` do not form a meagre set.
-/

namespace TwoPrimesTwoExact

open Filter Topology Set TwoPrimesTwoBases TwoPrimesTwoDichotomy

/-- `ν` is an admissible value for the digits `d, e` at the places `n, m`. -/
def Admissible (p q n m d e : ℕ) (ν : ℝ) : Prop :=
  d ≤ p - 1 ∧ e ≤ q - 1 ∧ 0 < ν ∧
    ∃ z : ℤ, ν - (d : ℝ) / ((p : ℝ) - 1) * (q : ℝ) ^ m + (e : ℝ) / ((q : ℝ) - 1) * (p : ℝ) ^ n = z

/-- The two inequalities. -/
def Good (p q d e : ℕ) (ν : ℝ) : Prop :=
  (d : ℝ) / ((p : ℝ) - 1) + (1 - (e : ℝ) / ((q : ℝ) - 1)) / q ≤ ν * Real.sqrt p ∧
    (d : ℝ) / ((p : ℝ) - 1) / p + (1 - (e : ℝ) / ((q : ℝ) - 1)) ≤ ν * Real.sqrt q

def Separating (p q : ℕ) : Prop :=
  ∃ K : ℕ, ∀ n m d e : ℕ, ∀ ν : ℝ, K ≤ n → K ≤ m → Admissible p q n m d e ν → Good p q d e ν

/-- The signed form of the approximation by a number with a constant tail of digits. -/
lemma approx_signed {l n M : ℕ} (hl : 2 ≤ l) (hnM : n ≤ M) (ξ : ℝ)
    (hc : ∀ k, n < k → k ≤ M → digit l ξ k = digit l ξ (k + 1)) :
    ∃ (T : ℤ) (d : ℕ), d ≤ l - 1 ∧
      -((d : ℝ) / ((l : ℝ) - 1) * (1 / (l : ℝ) ^ (M + 1))) ≤ ξ - (T + (d : ℝ) / ((l : ℝ) - 1)) / (l : ℝ) ^ n ∧
      ξ - (T + (d : ℝ) / ((l : ℝ) - 1)) / (l : ℝ) ^ n
        < (1 - (d : ℝ) / ((l : ℝ) - 1)) * (1 / (l : ℝ) ^ (M + 1)) := by
  have hb := digit_bounds (by omega : 1 ≤ l) ξ n
  obtain ⟨d, hd⟩ : ∃ d : ℕ, (d : ℤ) = digit l ξ (n + 1) := ⟨(digit l ξ (n + 1)).toNat,
    Int.toNat_of_nonneg hb.1⟩
  have hdl : d ≤ l - 1 := by omega
  have hsame : ∀ j, j ≤ M - n → digit l ξ (n + j + 1) = (d : ℤ) := by
    intro j
    induction j with
    | zero => intro _; simp [hd]
    | succ j ih =>
      intro hj
      have h1 := hc (n + j + 1) (by omega) (by omega)
      have h2 := ih (by omega)
      rw [show n + (j + 1) + 1 = n + j + 1 + 1 by omega, ← h1, h2]
  set T : ℤ := ⌊(l : ℝ) ^ n * ξ⌋ with hT
  set A : ℤ := ((l : ℤ) - 1) * T + d with hA
  have hF : ∀ j, j ≤ M + 1 - n →
      ((l : ℤ) - 1) * ⌊(l : ℝ) ^ (n + j) * ξ⌋ + d = (l : ℤ) ^ j * A := by
    intro j
    induction j with
    | zero => intro _; simp [hA, hT]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : digit l ξ (n + j + 1) = (d : ℤ) := hsame j (by omega)
      rw [show n + (j + 1) = n + j + 1 by omega, floor_succ, h2, pow_succ]
      linear_combination (l : ℤ) * h1
  have hJ := hF (M + 1 - n) le_rfl
  rw [show n + (M + 1 - n) = M + 1 by omega] at hJ
  set F : ℤ := ⌊(l : ℝ) ^ (M + 1) * ξ⌋ with hFdef
  have hl1 : (0 : ℝ) < (l : ℝ) - 1 := by
    have : (2 : ℝ) ≤ l := by exact_mod_cast hl
    linarith
  have hl0 : (0 : ℝ) < l := by linarith
  have hJR : ((l : ℝ) - 1) * F + d = (l : ℝ) ^ (M + 1 - n) * A := by exact_mod_cast hJ
  have hpow : (l : ℝ) ^ (M + 1 - n) * (l : ℝ) ^ n = (l : ℝ) ^ (M + 1) := by
    rw [← pow_add, show M + 1 - n + n = M + 1 by omega]
  have hAR : (A : ℝ) = ((l : ℝ) - 1) * T + d := by rw [hA]; push_cast; ring
  have hα : ((T : ℝ) + (d : ℝ) / ((l : ℝ) - 1)) / (l : ℝ) ^ n
      = (F + (d : ℝ) / ((l : ℝ) - 1)) / (l : ℝ) ^ (M + 1) := by
    have e1 : (T : ℝ) + (d : ℝ) / ((l : ℝ) - 1) = A / ((l : ℝ) - 1) := by
      rw [hAR]; field_simp
    have e2 : (F : ℝ) + (d : ℝ) / ((l : ℝ) - 1)
        = (l : ℝ) ^ (M + 1 - n) * A / ((l : ℝ) - 1) := by
      rw [← hJR]; field_simp
    rw [e1, e2, ← hpow]
    field_simp
  have hlo : (F : ℝ) ≤ (l : ℝ) ^ (M + 1) * ξ := Int.floor_le _
  have hhi : (l : ℝ) ^ (M + 1) * ξ < F + 1 := Int.lt_floor_add_one _
  have hQ : (0 : ℝ) < (l : ℝ) ^ (M + 1) := by positivity
  have hrw : ξ - (F + (d : ℝ) / ((l : ℝ) - 1)) / (l : ℝ) ^ (M + 1)
      = ((l : ℝ) ^ (M + 1) * ξ - F - (d : ℝ) / ((l : ℝ) - 1)) * (1 / (l : ℝ) ^ (M + 1)) := by
    field_simp
    ring
  have hQi : (0 : ℝ) < 1 / (l : ℝ) ^ (M + 1) := by positivity
  refine ⟨T, d, hdl, ?_, ?_⟩
  · rw [hα, hrw, ← neg_mul]
    exact mul_le_mul_of_nonneg_right (by linarith) hQi.le
  · rw [hα, hrw]
    exact mul_lt_mul_of_pos_right (by linarith) hQi

/-- The two inequalities give the inequality on the whole rectangle. -/
lemma rectangle {s r θ ψ ν X Z : ℝ} (hs : 0 < s) (hr : 0 < r) (hθ : 0 ≤ θ)
    (h1 : θ + ψ / r ^ 2 ≤ ν * s) (h2 : θ / s ^ 2 + ψ ≤ ν * r) (hX0 : 1 / s ≤ X) (hX1 : X ≤ 1)
    (hZ0 : 1 / r ≤ Z) (hZ1 : Z ≤ 1) : θ * X ^ 2 + ψ * Z ^ 2 ≤ ν * (s * r) * (X * Z) := by
  have hZpos : 0 < Z := lt_of_lt_of_le (by positivity) hZ0
  have a1 : X ≤ r * Z := by
    have := mul_le_mul_of_nonneg_left hZ0 hr.le
    rw [mul_one_div, div_self hr.ne'] at this
    linarith
  have a2 : Z / s ≤ X := le_trans (div_le_div_of_nonneg_right hZ1 hs.le) hX0
  have hprod : (X - r * Z) * (X - Z / s) ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  have hXsq : X ^ 2 ≤ (r + 1 / s) * (X * Z) - r / s * Z ^ 2 := by
    have e : (X - r * Z) * (X - Z / s)
        = X ^ 2 - ((r + 1 / s) * (X * Z) - r / s * Z ^ 2) := by
      field_simp
      ring
    linarith
  -- a linear inequality in X, checked at the two ends
  have hlin : θ * (r + 1 / s) * X + (ψ - θ * r / s) * Z ≤ ν * (s * r) * X := by
    have e1 : θ * (r + 1 / s) * (r * Z) + (ψ - θ * r / s) * Z ≤ ν * (s * r) * (r * Z) := by
      have h := mul_le_mul_of_nonneg_right h1 (mul_nonneg (sq_nonneg r) hZpos.le)
      have l : (θ + ψ / r ^ 2) * (r ^ 2 * Z)
          = θ * (r + 1 / s) * (r * Z) + (ψ - θ * r / s) * Z := by
        field_simp
        ring
      have rr : ν * s * (r ^ 2 * Z) = ν * (s * r) * (r * Z) := by ring
      linarith
    have e2 : θ * (r + 1 / s) * (Z / s) + (ψ - θ * r / s) * Z ≤ ν * (s * r) * (Z / s) := by
      have h := mul_le_mul_of_nonneg_right h2 hZpos.le
      have l : (θ / s ^ 2 + ψ) * Z
          = θ * (r + 1 / s) * (Z / s) + (ψ - θ * r / s) * Z := by
        field_simp
        ring
      have rr : ν * r * Z = ν * (s * r) * (Z / s) := by field_simp
      linarith
    by_cases hc : θ * (r + 1 / s) ≤ ν * (s * r)
    · have := mul_le_mul_of_nonneg_left a2 (sub_nonneg.2 hc)
      nlinarith
    · push Not at hc
      have := mul_le_mul_of_nonneg_left a1 (sub_nonneg.2 hc.le)
      nlinarith
  have h3 := mul_le_mul_of_nonneg_left hXsq hθ
  have h4 := mul_le_mul_of_nonneg_right hlin hZpos.le
  have e3 : θ * ((r + 1 / s) * (X * Z) - r / s * Z ^ 2) + ψ * Z ^ 2
      = (θ * (r + 1 / s) * X + (ψ - θ * r / s) * Z) * Z := by ring
  have e4 : ν * (s * r) * X * Z = ν * (s * r) * (X * Z) := by ring
  linarith

set_option maxHeartbeats 2000000 in
/-- For a separating pair one of the two bases has a change in `(Y, 2Y]` for all large `Y`. -/
theorem change_of_separating {p q : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hco : Nat.Coprime p q)
    (hsep : Separating p q) (ξ : ℝ) (hξ : Irrational ξ) :
    ∃ Y0 : ℝ, ∀ Y, Y0 ≤ Y → ¬ (NoChange p ξ Y ∧ NoChange q ξ Y) := by
  obtain ⟨K, hK⟩ := hsep
  have hq : 2 ≤ q := by omega
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hLp : 0 < Real.log p := Real.log_pos (by linarith)
  have hLq : 0 < Real.log q := Real.log_pos (by linarith)
  have hpm : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hqm : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  set G : ℝ := ((p : ℝ) - 1) * ((q : ℝ) - 1) with hG
  have hG0 : 0 < G := mul_pos hpm hqm
  set Gn : ℕ := (p - 1) * (q - 1) with hGn
  have hGn0 : Gn ≠ 0 := by rw [hGn]; exact Nat.mul_ne_zero (by omega) (by omega)
  have hGnR : (Gn : ℝ) = G := by
    rw [hGn, hG, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q)]
    simp
  have hGirr : Irrational (G * ξ) := by
    rw [← hGnR, mul_comm]
    exact hξ.mul_natCast hGn0
  set d0 : ℝ := |G * ξ - round (G * ξ)| with hd0
  have hd0pos : 0 < d0 := by
    rw [hd0, abs_pos, sub_ne_zero]
    exact hGirr.ne_int _
  -- a rational is never equal to the irrational ξ
  have hne : ∀ a b : ℝ, (∃ r : ℚ, a = r) → (∃ r : ℚ, b = r) → ξ - a ≠ b := by
    rintro a b ⟨r, rfl⟩ ⟨s, rfl⟩ h
    exact hξ.ne_rat (r + s) (by push_cast; linarith)
  refine ⟨max (-(Real.log (d0 / (2 * G))) / 2 + 1) (max 0
    (max (((K : ℝ) + 1) * Real.log p) (((K : ℝ) + 1) * Real.log q))), ?_⟩
  intro Y hY ⟨hcp, hcq⟩
  have hY1 : -(Real.log (d0 / (2 * G))) / 2 + 1 ≤ Y := le_trans (le_max_left _ _) hY
  have hrest := le_trans (le_max_right _ _) hY
  have hY0 : 0 ≤ Y := le_trans (le_max_left _ _) hrest
  have hrest2 := le_trans (le_max_right _ _) hrest
  have hKp : ((K : ℝ) + 1) * Real.log p ≤ Y := le_trans (le_max_left _ _) hrest2
  have hKq : ((K : ℝ) + 1) * Real.log q ≤ Y := le_trans (le_max_right _ _) hrest2
  have base : ∀ l : ℕ, 2 ≤ l → NoChange l ξ Y →
      ∃ (T : ℤ) (d : ℕ), d ≤ l - 1 ∧
        -((d : ℝ) / ((l : ℝ) - 1) * (1 / (l : ℝ) ^ (⌊2 * Y / Real.log l⌋₊ + 1)))
          ≤ ξ - (T + (d : ℝ) / ((l : ℝ) - 1)) / (l : ℝ) ^ ⌊Y / Real.log l⌋₊ ∧
        ξ - (T + (d : ℝ) / ((l : ℝ) - 1)) / (l : ℝ) ^ ⌊Y / Real.log l⌋₊
          < (1 - (d : ℝ) / ((l : ℝ) - 1)) * (1 / (l : ℝ) ^ (⌊2 * Y / Real.log l⌋₊ + 1)) := by
    intro l hl hc
    have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
    have hL : 0 < Real.log l := Real.log_pos (by linarith)
    have h2Y : 0 ≤ 2 * Y / Real.log l := div_nonneg (by linarith) hL.le
    apply approx_signed hl
    · exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hL.le)
    · intro k hk1 hk2
      apply hc k
      · have := (Nat.floor_lt (div_nonneg hY0 hL.le)).1 hk1
        rwa [div_lt_iff₀ hL] at this
      · have := (Nat.le_floor_iff h2Y).1 hk2
        rwa [le_div_iff₀ hL] at this
  obtain ⟨Tp, d, hdp, hlo1, hhi1⟩ := base p hp hcp
  obtain ⟨Tq, e, heq', hlo2, hhi2⟩ := base q hq hcq
  obtain ⟨X, hX0, hX1, hX2, hX3⟩ := size hp hY0
  obtain ⟨Z, hZ0, hZ1, hZ2, hZ3⟩ := size hq hY0
  set n := ⌊Y / Real.log p⌋₊ with hn
  set m := ⌊Y / Real.log q⌋₊ with hm
  have hKn : K ≤ n := by
    apply Nat.le_floor
    rw [le_div_iff₀ hLp]
    nlinarith
  have hKm : K ≤ m := by
    apply Nat.le_floor
    rw [le_div_iff₀ hLq]
    nlinarith
  set θ : ℝ := (d : ℝ) / ((p : ℝ) - 1) with hθ
  set φ : ℝ := (e : ℝ) / ((q : ℝ) - 1) with hφ
  have hθ0 : 0 ≤ θ := div_nonneg (Nat.cast_nonneg d) hpm.le
  have hφ0 : 0 ≤ φ := div_nonneg (Nat.cast_nonneg e) hqm.le
  have hθ1 : θ ≤ 1 := by
    rw [hθ, div_le_one hpm]
    have : (d : ℝ) ≤ ((p - 1 : ℕ) : ℝ) := by exact_mod_cast hdp
    rwa [Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one] at this
  have hφ1 : φ ≤ 1 := by
    rw [hφ, div_le_one hqm]
    have : (e : ℝ) ≤ ((q - 1 : ℕ) : ℝ) := by exact_mod_cast heq'
    rwa [Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one] at this
  set L1 : ℝ := 1 / (p : ℝ) ^ (⌊2 * Y / Real.log p⌋₊ + 1) with hL1
  set L2 : ℝ := 1 / (q : ℝ) ^ (⌊2 * Y / Real.log q⌋₊ + 1) with hL2
  have hL1pos : 0 < L1 := by rw [hL1]; positivity
  have hL2pos : 0 < L2 := by rw [hL2]; positivity
  set αp : ℝ := (Tp + θ) / (p : ℝ) ^ n with hαp
  set αq : ℝ := (Tq + φ) / (q : ℝ) ^ m with hαq
  have hrat1 : ∃ r : ℚ, αp = r := ⟨(Tp + (d : ℚ) / ((p : ℚ) - 1)) / (p : ℚ) ^ n, by
    rw [hαp, hθ]; push_cast; ring⟩
  have hrat2 : ∃ r : ℚ, αq = r := ⟨(Tq + (e : ℚ) / ((q : ℚ) - 1)) / (q : ℚ) ^ m, by
    rw [hαq, hφ]; push_cast; ring⟩
  have hs1 : -(θ * L1) < ξ - αp := by
    refine lt_of_le_of_ne hlo1 (fun h => hne αp (-(θ * L1)) hrat1 ?_ h.symm)
    exact ⟨-((d : ℚ) / ((p : ℚ) - 1) * (1 / (p : ℚ) ^ (⌊2 * Y / Real.log p⌋₊ + 1))), by
      rw [hθ, hL1]; push_cast; ring⟩
  have hs2 : -(φ * L2) < ξ - αq := by
    refine lt_of_le_of_ne hlo2 (fun h => hne αq (-(φ * L2)) hrat2 ?_ h.symm)
    exact ⟨-((e : ℚ) / ((q : ℚ) - 1) * (1 / (q : ℚ) ^ (⌊2 * Y / Real.log q⌋₊ + 1))), by
      rw [hφ, hL2]; push_cast; ring⟩
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  have hqmm : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  set ν : ℝ := (αp - αq) * ((p : ℝ) ^ n * (q : ℝ) ^ m) with hν
  have hνform : ν = (Tp : ℝ) * (q : ℝ) ^ m - Tq * (p : ℝ) ^ n + θ * (q : ℝ) ^ m
      - φ * (p : ℝ) ^ n := by
    rw [hν, hαp, hαq]
    field_simp
    ring
  have hν0 : ν ≠ 0 := by
    intro h0
    have heq : αp = αq := by
      rcases mul_eq_zero.1 (hν ▸ h0 : (αp - αq) * ((p : ℝ) ^ n * (q : ℝ) ^ m) = 0) with h1 | h1
      · linarith
      · exact absurd h1 (mul_pos hpn hqmm).ne'
    have hcop : IsCoprime ((p : ℤ) ^ n) ((q : ℤ) ^ m) := (Nat.isCoprime_iff_coprime.2 hco).pow
    obtain ⟨u, v, huv⟩ := hcop
    set z : ℤ := u * (((q : ℤ) - 1) * (((p : ℤ) - 1) * Tp + d))
      + v * (((p : ℤ) - 1) * (((q : ℤ) - 1) * Tq + e)) with hz
    have huvR : (u : ℝ) * (p : ℝ) ^ n + v * (q : ℝ) ^ m = 1 := by exact_mod_cast huv
    have g1 : G * αp * (p : ℝ) ^ n = ((q : ℝ) - 1) * (((p : ℝ) - 1) * Tp + d) := by
      rw [hαp, hθ, hG]; field_simp
    have g2 : G * αp * (q : ℝ) ^ m = ((p : ℝ) - 1) * (((q : ℝ) - 1) * Tq + e) := by
      rw [heq, hαq, hφ, hG]; field_simp
    have hzR : (z : ℝ) = G * αp := by
      rw [hz]
      push_cast
      linear_combination (-(u : ℝ)) * g1 + (-(v : ℝ)) * g2 + (G * αp) * huvR
    have h1 : d0 ≤ |G * ξ - z| := round_le _ _
    have hLY : ∀ l : ℕ, 2 ≤ l → 1 / (l : ℝ) ^ (⌊2 * Y / Real.log l⌋₊ + 1) ≤ Real.exp (-(2 * Y)) := by
      intro l hl
      have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
      have hl0 : (0 : ℝ) < l := by linarith
      have hL : 0 < Real.log l := Real.log_pos (by linarith)
      have h1 := Nat.lt_floor_add_one (2 * Y / Real.log l)
      rw [div_lt_iff₀ hL] at h1
      have h2 : (l : ℝ) ^ (⌊2 * Y / Real.log l⌋₊ + 1)
          = Real.exp (((⌊2 * Y / Real.log l⌋₊ + 1 : ℕ) : ℝ) * Real.log l) := by
        rw [Real.exp_nat_mul, Real.exp_log hl0]
      rw [h2, Real.exp_neg, one_div]
      apply inv_anti₀ (Real.exp_pos _)
      apply Real.exp_le_exp.2
      push_cast
      exact h1.le
    have habs : |ξ - αp| ≤ L1 := by
      rw [abs_le]
      have h1 : θ * L1 ≤ L1 := mul_le_of_le_one_left hL1pos.le hθ1
      have h2 : (1 - θ) * L1 ≤ L1 := mul_le_of_le_one_left hL1pos.le (by linarith)
      constructor <;> linarith
    have h2 : |G * ξ - z| ≤ G * Real.exp (-(2 * Y)) := by
      rw [hzR, ← mul_sub, abs_mul, abs_of_pos hG0]
      exact mul_le_mul_of_nonneg_left (habs.trans (hLY p hp)) hG0.le
    have h3 : G * Real.exp (-(2 * Y)) < d0 := by
      have h4 : -(2 * Y) < Real.log (d0 / (2 * G)) := by linarith
      have h5 := Real.exp_lt_exp.2 h4
      rw [Real.exp_log (div_pos hd0pos (by linarith))] at h5
      have h6 := mul_lt_mul_of_pos_left h5 hG0
      have e : G * (d0 / (2 * G)) = d0 / 2 := by field_simp
      rw [e] at h6
      linarith
    exact absurd (lt_of_le_of_lt (h1.trans h2) h3) (lt_irrefl _)
  -- the inequality for the digits θ', φ' and the positive value ν'
  have key : ∀ (d' e' : ℕ) (ν' θ' φ' : ℝ), θ' = (d' : ℝ) / ((p : ℝ) - 1) →
      φ' = (e' : ℝ) / ((q : ℝ) - 1) → Admissible p q n m d' e' ν' → 0 ≤ θ' → φ' ≤ 1 →
      ν' / ((p : ℝ) ^ n * (q : ℝ) ^ m) < θ' * L1 + (1 - φ') * L2 → False := by
    intro d' e' ν' θ' φ' hθ' hφ' hadm hθ'0 hφ'1 hlt
    have hgood := hK n m d' e' ν' hKn hKm hadm
    unfold Good at hgood
    rw [← hθ', ← hφ'] at hgood
    have hν'0 : 0 < ν' := hadm.2.2.1
    have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
    have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
    have hg1 : θ' + (1 - φ') / Real.sqrt q ^ 2 ≤ ν' * Real.sqrt p := by
      rw [Real.sq_sqrt hq0.le]; exact hgood.1
    have hg2 : θ' / Real.sqrt p ^ 2 + (1 - φ') ≤ ν' * Real.sqrt q := by
      rw [Real.sq_sqrt hp0.le]; exact hgood.2
    have hrect := rectangle hsp hsq hθ'0 hg1 hg2 hX0 hX1 hZ0 hZ1
    set x : ℝ := Real.exp Y / (p : ℝ) ^ n with hx
    set y : ℝ := Real.exp Y / (q : ℝ) ^ m with hy
    have hexp : Real.exp (2 * Y) = (x * (p : ℝ) ^ n) * (y * (q : ℝ) ^ m) := by
      have e1 : x * (p : ℝ) ^ n = Real.exp Y := by rw [hx]; field_simp
      have e2 : y * (q : ℝ) ^ m = Real.exp Y := by rw [hy]; field_simp
      rw [e1, e2, ← Real.exp_add]; ring_nf
    have h1 : ν' * (x * y) < θ' * (Real.exp (2 * Y) * L1) + (1 - φ') * (Real.exp (2 * Y) * L2) := by
      have h := mul_lt_mul_of_pos_left hlt (Real.exp_pos (2 * Y))
      have l : Real.exp (2 * Y) * (ν' / ((p : ℝ) ^ n * (q : ℝ) ^ m)) = ν' * (x * y) := by
        rw [hexp]; field_simp
      have r : Real.exp (2 * Y) * (θ' * L1 + (1 - φ') * L2)
          = θ' * (Real.exp (2 * Y) * L1) + (1 - φ') * (Real.exp (2 * Y) * L2) := by ring
      linarith
    have h2 : Real.exp (2 * Y) * L1 ≤ X ^ 2 := by rw [hL1, mul_one_div]; exact hX3
    have h3 : Real.exp (2 * Y) * L2 ≤ Z ^ 2 := by rw [hL2, mul_one_div]; exact hZ3
    have h4 : Real.sqrt p * Real.sqrt q * (X * Z) ≤ x * y := by
      have hXpos : 0 ≤ X := le_trans (by positivity) hX0
      have hZpos : 0 ≤ Z := le_trans (by positivity) hZ0
      have := mul_le_mul hX2 hZ2 (mul_nonneg hsq.le hZpos) (by positivity : 0 ≤ x)
      calc Real.sqrt p * Real.sqrt q * (X * Z) = (Real.sqrt p * X) * (Real.sqrt q * Z) := by ring
        _ ≤ x * y := this
    have h5 := mul_le_mul_of_nonneg_left h4 hν'0.le
    have h6 := mul_le_mul_of_nonneg_left h2 hθ'0
    have h7 := mul_le_mul_of_nonneg_left h3 (by linarith : (0 : ℝ) ≤ 1 - φ')
    have e8 : ν' * (Real.sqrt p * Real.sqrt q * (X * Z))
        = ν' * (Real.sqrt p * Real.sqrt q) * (X * Z) := by ring
    linarith
  have hαdiff : αp - αq = ν / ((p : ℝ) ^ n * (q : ℝ) ^ m) := by
    rw [hν]; field_simp
  rcases lt_or_gt_of_ne hν0 with hneg | hpos
  · -- the mirrored digits
    have c1 : ((p - 1 - d : ℕ) : ℝ) / ((p : ℝ) - 1) = 1 - θ := by
      rw [Nat.cast_sub hdp, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_one, hθ]
      field_simp
    have c2 : ((q - 1 - e : ℕ) : ℝ) / ((q : ℝ) - 1) = 1 - φ := by
      rw [Nat.cast_sub heq', Nat.cast_sub (by omega : 1 ≤ q), Nat.cast_one, hφ]
      field_simp
    refine key (p - 1 - d) (q - 1 - e) (-ν) (1 - θ) (1 - φ) c1.symm c2.symm
      ⟨by omega, by omega, by linarith, ?_⟩ (by linarith) (by linarith) ?_
    · refine ⟨-((Tp : ℤ) * (q : ℤ) ^ m - Tq * (p : ℤ) ^ n) - (q : ℤ) ^ m + (p : ℤ) ^ n, ?_⟩
      rw [c1, c2, hνform]
      push_cast
      ring
    · have e1 : -ν / ((p : ℝ) ^ n * (q : ℝ) ^ m) = (ξ - αp) - (ξ - αq) := by
        rw [neg_div, ← hαdiff]; ring
      rw [e1]
      have : (1 - (1 - φ)) * L2 = φ * L2 := by ring
      linarith
  · refine key d e ν θ φ hθ hφ ⟨hdp, heq', hpos, ?_⟩ hθ0 hφ1 ?_
    · refine ⟨(Tp : ℤ) * (q : ℤ) ^ m - Tq * (p : ℤ) ^ n, ?_⟩
      rw [← hθ, ← hφ, hνform]
      push_cast
      ring
    · rw [← hαdiff]
      have e1 : αp - αq = (ξ - αq) - (ξ - αp) := by ring
      linarith

end TwoPrimesTwoExact
