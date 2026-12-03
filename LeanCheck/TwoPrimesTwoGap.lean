import Mathlib
import LeanCheck.TwoPrimesTwoBases

/-!
# TwoPrimes: change-free intervals at the ratio 2 are far apart

`gap`: let `p < q` be coprime and `g ≥ 0`, and assume the theorem of Evertse on sums of
`S`-units in the form `EvertseHyp`.  There is `C` and for every `ε > 0` there is `Y0` such that: if
`Y0 ≤ Y1 < Y2`, the number `ξ` is at distance more than `exp (g - 2 Y1)` from every
`z / ((p-1)(q-1))`, and neither base has a digit change with position in `(Y, 2Y - g]` for
`Y = Y1` and `Y = Y2`, then `Y2 ≤ Y1 + C` or `Y1 / ε ≤ Y2`.
-/

namespace TwoPrimesTwoGap

open Finset TwoPrimesTwoBases

/-- The largest divisor of `|x|` which is prime to `s`. -/
def primePart (s : ℕ) (x : ℤ) : ℕ := (x.natAbs.divisors.filter (fun k => Nat.Coprime k s)).sup id

/-- Corollary 1 of Evertse, *On sums of S-units and linear recurrences* (1984), for sums of at most
four terms and the primes which divide `s`. -/
def EvertseHyp (s : ℕ) : Prop :=
  ∀ d : ℝ, 0 < d → d < 1 → ∃ κ : ℝ, 0 < κ ∧ ∀ m : ℕ, m ≤ 4 → ∀ w : Fin m → ℤ,
    ∑ i, w i = 0 → univ.gcd w = 1 →
    (∀ t : Finset (Fin m), t.Nonempty → t ≠ univ → ∑ i ∈ t, w i ≠ 0) →
    ∀ i, κ * (|w i| : ℝ) ^ d ≤ ∏ j, (primePart s (w j) : ℝ)

/-- Neither base has a digit change with position in `(Y, 2Y - g]`. -/
def Free (p q : ℕ) (g ξ Y : ℝ) : Prop :=
  ∀ l : ℕ, l = p ∨ l = q → ∀ k : ℕ, Y < k * Real.log l → (k : ℝ) * Real.log l ≤ 2 * Y - g →
    digit l ξ k = digit l ξ (k + 1)

lemma primePart_le {s : ℕ} {x : ℤ} {y : ℕ} (hy : 0 < y)
    (h : ∀ k : ℕ, k ∣ x.natAbs → Nat.Coprime k s → k ∣ y) : primePart s x ≤ y := by
  apply Finset.sup_le
  intro k hk
  rw [mem_filter, Nat.mem_divisors] at hk
  exact Nat.le_of_dvd hy (h k hk.1.1 hk.2)

lemma primePart_pos {s : ℕ} {x : ℤ} (hx : x ≠ 0) : 1 ≤ primePart s x := by
  have h1 : 1 ∈ x.natAbs.divisors.filter (fun k => Nat.Coprime k s) := by
    rw [mem_filter, Nat.mem_divisors]
    exact ⟨⟨one_dvd _, Int.natAbs_ne_zero.2 hx⟩, Nat.coprime_one_left s⟩
  exact Finset.le_sup (f := id) h1

variable {p q : ℕ}

/-- The data at one height without changes. -/
lemma data (hp : 2 ≤ p) (hq : 2 ≤ q) (hco : Nat.Coprime p q) {g ξ Y : ℝ} (hg : 0 ≤ g)
    (hY : g + 1 ≤ Y) (hfar : ∀ z : ℤ, Real.exp (g - 2 * Y) < |ξ - z / (((p : ℝ) - 1) * ((q : ℝ) - 1))|)
    (hfree : Free p q g ξ Y) :
    ∃ (u N k : ℤ),
      (((p ^ ⌊Y / Real.log p⌋₊ : ℕ)) : ℤ) ∣ u * (q : ℤ) ^ ⌊Y / Real.log q⌋₊ - 1 ∧
      N ≠ 0 ∧ |(N : ℝ)| ≤ 2 * (((p : ℝ) - 1) * ((q : ℝ) - 1)) * Real.exp g ∧
      |(N : ℝ) * u / (p : ℝ) ^ ⌊Y / Real.log p⌋₊ + k - ((p : ℝ) - 1) * ((q : ℝ) - 1) * ξ|
        ≤ ((p : ℝ) - 1) * ((q : ℝ) - 1) * Real.exp (g - 2 * Y) := by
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
  have hY0 : 0 ≤ Y := by linarith
  have h2Yg : 0 ≤ 2 * Y - g := by linarith
  have base : ∀ l : ℕ, l = p ∨ l = q → 2 ≤ l → ∃ A : ℤ,
      |ξ - A / (((l : ℝ) - 1) * (l : ℝ) ^ ⌊Y / Real.log l⌋₊)| ≤ Real.exp (g - 2 * Y) := by
    intro l hl h2l
    have hl1 : (1 : ℝ) < l := by exact_mod_cast (by omega : 1 < l)
    have hl0 : (0 : ℝ) < l := by linarith
    have hL : 0 < Real.log l := Real.log_pos hl1
    have hnM : ⌊Y / Real.log l⌋₊ ≤ ⌊(2 * Y - g) / Real.log l⌋₊ :=
      Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hL.le)
    obtain ⟨A, hA⟩ := approx h2l hnM ξ (fun k hk1 hk2 => by
      apply hfree l hl k
      · have := (Nat.floor_lt (div_nonneg hY0 hL.le)).1 hk1
        rwa [div_lt_iff₀ hL] at this
      · have := (Nat.le_floor_iff (div_nonneg h2Yg hL.le)).1 hk2
        rwa [le_div_iff₀ hL] at this)
    refine ⟨A, hA.trans ?_⟩
    have h1 := Nat.lt_floor_add_one ((2 * Y - g) / Real.log l)
    rw [div_lt_iff₀ hL] at h1
    have h2 : (l : ℝ) ^ (⌊(2 * Y - g) / Real.log l⌋₊ + 1)
        = Real.exp (((⌊(2 * Y - g) / Real.log l⌋₊ + 1 : ℕ) : ℝ) * Real.log l) := by
      rw [Real.exp_nat_mul, Real.exp_log hl0]
    have h3 : Real.exp (g - 2 * Y) = (Real.exp (2 * Y - g))⁻¹ := by
      rw [← Real.exp_neg]; congr 1; ring
    rw [h2, h3, one_div]
    apply inv_anti₀ (Real.exp_pos _)
    apply Real.exp_le_exp.2
    push_cast
    exact h1.le
  obtain ⟨Ap, hAp⟩ := base p (Or.inl rfl) hp
  obtain ⟨Aq, hAq⟩ := base q (Or.inr rfl) hq
  set n := ⌊Y / Real.log p⌋₊ with hn
  set m := ⌊Y / Real.log q⌋₊ with hm
  set αp : ℝ := Ap / (((p : ℝ) - 1) * (p : ℝ) ^ n) with hαp
  set αq : ℝ := Aq / (((q : ℝ) - 1) * (q : ℝ) ^ m) with hαq
  set N : ℤ := Ap * ((q : ℤ) - 1) * (q : ℤ) ^ m - Aq * ((p : ℤ) - 1) * (p : ℤ) ^ n with hNdef
  have hpn : (0 : ℝ) < (p : ℝ) ^ n := by positivity
  have hqmm : (0 : ℝ) < (q : ℝ) ^ m := by positivity
  have hpnY : (p : ℝ) ^ n ≤ Real.exp Y := by
    have e : (p : ℝ) ^ n = Real.exp (n * Real.log p) := by
      rw [Real.exp_nat_mul, Real.exp_log hp0]
    have := Nat.floor_le (div_nonneg hY0 hLp.le)
    rw [← hn, le_div_iff₀ hLp] at this
    rw [e]; exact Real.exp_le_exp.2 this
  have hqmY : (q : ℝ) ^ m ≤ Real.exp Y := by
    have e : (q : ℝ) ^ m = Real.exp (m * Real.log q) := by
      rw [Real.exp_nat_mul, Real.exp_log hq0]
    have := Nat.floor_le (div_nonneg hY0 hLq.le)
    rw [← hm, le_div_iff₀ hLq] at this
    rw [e]; exact Real.exp_le_exp.2 this
  have hNR : (N : ℝ) = G * ((p : ℝ) ^ n * (q : ℝ) ^ m) * (αp - αq) := by
    rw [hNdef, hαp, hαq, hG]
    push_cast
    field_simp
  have hclose : |G * αp - G * ξ| ≤ G * Real.exp (g - 2 * Y) := by
    rw [← mul_sub, abs_mul, abs_of_pos hG0, abs_sub_comm]
    exact mul_le_mul_of_nonneg_left hAp hG0.le
  have hN0 : N ≠ 0 := by
    intro h0
    have heq : αp = αq := by
      have : G * ((p : ℝ) ^ n * (q : ℝ) ^ m) * (αp - αq) = 0 := by rw [← hNR, h0]; simp
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 (mul_pos hG0 (mul_pos hpn hqmm)).ne'
      · linarith
    have hcop : IsCoprime ((p : ℤ) ^ n) ((q : ℤ) ^ m) := (Nat.isCoprime_iff_coprime.2 hco).pow
    obtain ⟨a, b, hab⟩ := hcop
    set z : ℤ := a * (((q : ℤ) - 1) * Ap) + b * (((p : ℤ) - 1) * Aq) with hz
    have habR : (a : ℝ) * (p : ℝ) ^ n + b * (q : ℝ) ^ m = 1 := by exact_mod_cast hab
    have g1 : G * αp * (p : ℝ) ^ n = ((q : ℝ) - 1) * Ap := by
      rw [hαp, hG]; field_simp
    have g2 : G * αp * (q : ℝ) ^ m = ((p : ℝ) - 1) * Aq := by
      rw [heq, hαq, hG]; field_simp
    have hzR : (z : ℝ) = G * αp := by
      rw [hz]
      push_cast
      linear_combination (-(a : ℝ)) * g1 + (-(b : ℝ)) * g2 + (G * αp) * habR
    have hzα : (z : ℝ) / G = αp := by rw [hzR]; field_simp
    have h1 := hfar z
    rw [hzα] at h1
    exact absurd (lt_of_lt_of_le h1 hAp) (lt_irrefl _)
  have hNB : |(N : ℝ)| ≤ 2 * G * Real.exp g := by
    rw [hNR, abs_mul, abs_of_pos (mul_pos hG0 (mul_pos hpn hqmm))]
    have h1 : |αp - αq| ≤ 2 * Real.exp (g - 2 * Y) := by
      have h2 := abs_sub_le αp ξ αq
      rw [abs_sub_comm αp ξ] at h2
      linarith
    have h3 : (p : ℝ) ^ n * (q : ℝ) ^ m ≤ Real.exp Y * Real.exp Y :=
      mul_le_mul hpnY hqmY hqmm.le (Real.exp_pos _).le
    have h4 : Real.exp Y * Real.exp Y * Real.exp (g - 2 * Y) = Real.exp g := by
      rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    calc G * ((p : ℝ) ^ n * (q : ℝ) ^ m) * |αp - αq|
        ≤ G * (Real.exp Y * Real.exp Y) * (2 * Real.exp (g - 2 * Y)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left h3 hG0.le) h1 (abs_nonneg _)
            (mul_nonneg hG0.le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le))
      _ = 2 * G * (Real.exp Y * Real.exp Y * Real.exp (g - 2 * Y)) := by ring
      _ = 2 * G * Real.exp g := by rw [h4]
  -- the inverse of q^m modulo p^n
  have hcop : IsCoprime ((q : ℤ) ^ m) ((p : ℤ) ^ n) := (Nat.isCoprime_iff_coprime.2 hco.symm).pow
  obtain ⟨u, v, huv⟩ := hcop
  have hpz : ((p : ℤ) ^ n) ∣ u * (q : ℤ) ^ m - 1 := ⟨-v, by linear_combination huv⟩
  have hdiv : ((p : ℤ) ^ n) ∣ Ap * ((q : ℤ) - 1) - N * u := by
    have e : Ap * ((q : ℤ) - 1) - N * u
        = (-(Ap * ((q : ℤ) - 1))) * (u * (q : ℤ) ^ m - 1)
          + (u * Aq * ((p : ℤ) - 1)) * (p : ℤ) ^ n := by
      rw [hNdef]; ring
    rw [e]
    exact dvd_add (hpz.mul_left _) (dvd_mul_left _ _)
  obtain ⟨k, hk⟩ := hdiv
  have hkR : (Ap : ℝ) * ((q : ℝ) - 1) - N * u = (p : ℝ) ^ n * k := by exact_mod_cast hk
  refine ⟨u, N, k, by exact_mod_cast hpz, hN0, hNB, ?_⟩
  have e : (N : ℝ) * u / (p : ℝ) ^ n + k = G * αp := by
    have e1 : G * αp = (Ap : ℝ) * ((q : ℝ) - 1) / (p : ℝ) ^ n := by rw [hαp, hG]; field_simp
    rw [e1, div_add' _ _ _ hpn.ne', div_left_inj' hpn.ne']
    linear_combination -hkR
  rw [e]
  exact hclose

set_option maxHeartbeats 2000000 in
/-- Two heights without changes are close together or very far apart. -/
theorem gap (hp : 2 ≤ p) (hpq : p < q) (hco : Nat.Coprime p q) (hE : EvertseHyp (p * q))
    (g : ℝ) (hg : 0 ≤ g) :
    ∃ C : ℝ, ∀ ε : ℝ, 0 < ε → ∃ Y0 : ℝ, ∀ ξ Y1 Y2 : ℝ, Y0 ≤ Y1 → Y1 < Y2 →
      (∀ z : ℤ, Real.exp (g - 2 * Y1) < |ξ - z / (((p : ℝ) - 1) * ((q : ℝ) - 1))|) →
      Free p q g ξ Y1 → Free p q g ξ Y2 → Y2 ≤ Y1 + C ∨ Y1 / ε ≤ Y2 := by
  have hq : 2 ≤ q := by omega
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hLp : 0 < Real.log p := Real.log_pos (by linarith)
  have hLq : 0 < Real.log q := Real.log_pos (by linarith)
  set G : ℝ := ((p : ℝ) - 1) * ((q : ℝ) - 1) with hG
  have hG0 : 0 < G := mul_pos (by linarith) (by linarith)
  set B : ℝ := 2 * G * Real.exp g with hB
  have hB0 : 0 < B := by rw [hB]; positivity
  have hG1 : 1 ≤ G := by
    have h1 : (1 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    have h2 : (1 : ℝ) ≤ (q : ℝ) - 1 := by linarith
    rw [hG]; nlinarith
  have hB1 : 1 ≤ B := by
    have h1 : 1 ≤ Real.exp g := Real.one_le_exp hg
    rw [hB]; nlinarith
  set c1 : ℝ := p * B + p * q * B + B + 1 with hc1
  have hpqB : (0 : ℝ) ≤ p * q * B := mul_nonneg (mul_nonneg hp0.le hq0.le) hB0.le
  have hpB : (0 : ℝ) ≤ p * B := mul_nonneg hp0.le hB0.le
  have hc11 : 1 ≤ c1 := by rw [hc1]; linarith
  -- the inequality given by Evertse for every exponent d
  have main : ∀ d : ℝ, 0 < d → d < 1 → ∃ c4 : ℝ, ∃ Y0 : ℝ, ∀ ξ Y1 Y2 : ℝ, Y0 ≤ Y1 → Y1 < Y2 →
      (∀ z : ℤ, Real.exp (g - 2 * Y1) < |ξ - z / G|) →
      Free p q g ξ Y1 → Free p q g ξ Y2 →
      Y2 - Y1 ≤ (Real.log B / Real.log 2 + 1) * (Real.log p + Real.log q) ∨
        d * (Y2 - Y1) ≤ max 0 (Y2 - 2 * Y1) + c4 := by
    intro d hd0 hd1
    obtain ⟨κ, hκ0, hκ⟩ := hE d hd0 hd1
    -- large heights
    refine ⟨(3 * Real.log B + Real.log c1 - Real.log κ + d * (Real.log (p * q) + Real.log B)) / 2,
      max (g + 1) (Real.log (B + 1) + Real.log p + Real.log q + 1), ?_⟩
    intro ξ Y1 Y2 hY0 h12 hfar hf1 hf2
    have hY1g : g + 1 ≤ Y1 := le_trans (le_max_left _ _) hY0
    have hY1big : Real.log (B + 1) + Real.log p + Real.log q + 1 ≤ Y1 :=
      le_trans (le_max_right _ _) hY0
    have hY2g : g + 1 ≤ Y2 := by linarith
    have hfar2 : ∀ z : ℤ, Real.exp (g - 2 * Y2) < |ξ - z / G| := fun z =>
      lt_of_le_of_lt (Real.exp_le_exp.2 (by linarith)) (hfar z)
    obtain ⟨u1, N1, k1, hu1, hN1, hN1B, h1⟩ := data hp hq hco hg hY1g hfar hf1
    obtain ⟨u2, N2, k2, hu2, hN2, hN2B, h2⟩ := data hp hq hco hg hY2g hfar2 hf2
    set n1 := ⌊Y1 / Real.log p⌋₊ with hn1
    set n2 := ⌊Y2 / Real.log p⌋₊ with hn2
    set m1 := ⌊Y1 / Real.log q⌋₊ with hm1
    set m2 := ⌊Y2 / Real.log q⌋₊ with hm2
    rw [← hG] at hN1B hN2B h1 h2
    rw [← hB] at hN1B hN2B
    have hY1pos : 0 ≤ Y1 := by linarith
    have hY2pos : 0 ≤ Y2 := by linarith
    have hnn : n1 ≤ n2 := Nat.floor_mono (div_le_div_of_nonneg_right h12.le hLp.le)
    have hmm : m1 ≤ m2 := Nat.floor_mono (div_le_div_of_nonneg_right h12.le hLq.le)
    obtain ⟨a, ha⟩ : ∃ a, n2 = n1 + a := ⟨n2 - n1, by omega⟩
    obtain ⟨b, hb⟩ : ∃ b, m2 = m1 + b := ⟨m2 - m1, by omega⟩
    -- sizes of the powers
    have pw : ∀ (l : ℕ), 2 ≤ l → ∀ Y : ℝ, 0 ≤ Y →
        (l : ℝ) ^ ⌊Y / Real.log l⌋₊ ≤ Real.exp Y ∧
        Real.exp Y ≤ (l : ℝ) * (l : ℝ) ^ ⌊Y / Real.log l⌋₊ ∧
        Y < ((⌊Y / Real.log l⌋₊ : ℝ) + 1) * Real.log l ∧
        (⌊Y / Real.log l⌋₊ : ℝ) * Real.log l ≤ Y := by
      intro l hl Y hY
      have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
      have hL : 0 < Real.log l := Real.log_pos (by exact_mod_cast (by omega : 1 < l))
      have f1 := Nat.floor_le (div_nonneg hY hL.le)
      rw [le_div_iff₀ hL] at f1
      have f2 := Nat.lt_floor_add_one (Y / Real.log l)
      rw [div_lt_iff₀ hL] at f2
      have e : ∀ j : ℕ, (l : ℝ) ^ j = Real.exp (j * Real.log l) := by
        intro j; rw [Real.exp_nat_mul, Real.exp_log hl0]
      refine ⟨?_, ?_, f2, f1⟩
      · rw [e]; exact Real.exp_le_exp.2 f1
      · rw [← pow_succ', e]
        apply Real.exp_le_exp.2
        push_cast
        exact f2.le
    obtain ⟨p1a, p1b, p1c, p1d⟩ := pw p hp Y1 hY1pos
    obtain ⟨p2a, p2b, p2c, p2d⟩ := pw p hp Y2 hY2pos
    obtain ⟨q1a, q1b, q1c, q1d⟩ := pw q hq Y1 hY1pos
    obtain ⟨q2a, q2b, q2c, q2d⟩ := pw q hq Y2 hY2pos
    rw [← hn1] at p1a p1b p1c p1d
    rw [← hn2] at p2a p2b p2c p2d
    rw [← hm1] at q1a q1b q1c q1d
    rw [← hm2] at q2a q2b q2c q2d
    set K : ℤ := N1 * (p : ℤ) ^ a * (q : ℤ) ^ b - N2 with hK
    by_cases hK0 : K = 0
    · -- the same point: the heights are close
      left
      have hab : (p : ℤ) ^ a * (q : ℤ) ^ b ∣ N2 := by
        refine ⟨N1, ?_⟩
        have : N1 * (p : ℤ) ^ a * (q : ℤ) ^ b = N2 := by
          have := hK0; rw [hK] at this; omega
        rw [← this]; ring
      have hle : (p : ℝ) ^ a * (q : ℝ) ^ b ≤ B := by
        have h3 := Int.le_of_dvd (abs_pos.2 hN2) ((dvd_abs _ _).2 hab)
        have h4 : ((p : ℝ) ^ a * (q : ℝ) ^ b) ≤ |(N2 : ℝ)| := by exact_mod_cast h3
        exact h4.trans hN2B
      have h2ab : (2 : ℝ) ^ (a + b) ≤ B := by
        refine le_trans ?_ hle
        rw [pow_add]
        exact mul_le_mul (pow_le_pow_left₀ (by norm_num) hp2 a)
          (pow_le_pow_left₀ (by norm_num) hq2 b) (by positivity) (by positivity)
      have hL2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have habB : ((a : ℝ) + b) ≤ Real.log B / Real.log 2 := by
        rw [le_div_iff₀ hL2]
        have := Real.log_le_log (by positivity) h2ab
        rw [Real.log_pow] at this
        exact_mod_cast this
      have hY : Y2 - Y1 ≤ ((a : ℝ) + 1) * Real.log p := by
        have e : (n2 : ℝ) = n1 + a := by exact_mod_cast ha
        rw [e] at p2c
        nlinarith
      have haB : (a : ℝ) + 1 ≤ Real.log B / Real.log 2 + 1 := by
        have : (0 : ℝ) ≤ b := Nat.cast_nonneg b
        linarith
      have hLB : 0 ≤ Real.log B / Real.log 2 + 1 := by
        have : 0 ≤ Real.log B / Real.log 2 := div_nonneg (Real.log_nonneg hB1) hL2.le
        linarith
      calc Y2 - Y1 ≤ ((a : ℝ) + 1) * Real.log p := hY
        _ ≤ (Real.log B / Real.log 2 + 1) * Real.log p :=
            mul_le_mul_of_nonneg_right haB hLp.le
        _ ≤ (Real.log B / Real.log 2 + 1) * (Real.log p + Real.log q) :=
            mul_le_mul_of_nonneg_left (by linarith) hLB
    · -- different points
      right
      have hpn2 : (0 : ℝ) < (p : ℝ) ^ n2 := by positivity
      -- the integer z
      set z : ℤ := N1 * u1 * (p : ℤ) ^ a - N2 * u2 + (k1 - k2) * (p : ℤ) ^ n2 with hz
      have hzR : (z : ℝ) / (p : ℝ) ^ n2
          = ((N1 : ℝ) * u1 / (p : ℝ) ^ n1 + k1) - ((N2 : ℝ) * u2 / (p : ℝ) ^ n2 + k2) := by
        have hpn1 : (p : ℝ) ^ n1 ≠ 0 := pow_ne_zero _ hp0.ne'
        have hpa : (p : ℝ) ^ a ≠ 0 := pow_ne_zero _ hp0.ne'
        rw [hz, ha]
        push_cast
        rw [pow_add]
        field_simp
        ring
      have hzabs : |(z : ℝ)| ≤ (p : ℝ) ^ n2 * (2 * G * Real.exp (g - 2 * Y1)) := by
        have h3 : |(z : ℝ) / (p : ℝ) ^ n2| ≤ 2 * G * Real.exp (g - 2 * Y1) := by
          rw [hzR]
          have h4 := abs_sub_le (((N1 : ℝ) * u1 / (p : ℝ) ^ n1 + k1)) (G * ξ)
            (((N2 : ℝ) * u2 / (p : ℝ) ^ n2 + k2))
          rw [abs_sub_comm (G * ξ)] at h4
          have h5 : G * Real.exp (g - 2 * Y2) ≤ G * Real.exp (g - 2 * Y1) :=
            mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) hG0.le
          linarith
        rw [abs_div, abs_of_pos hpn2, div_le_iff₀ hpn2] at h3
        linarith
      set E : ℝ := max 1 (Real.exp (Y2 - 2 * Y1)) with hE
      have hE1 : 1 ≤ E := le_max_left _ _
      have hzE : |(z : ℝ)| ≤ B * E := by
        have h3 : (p : ℝ) ^ n2 * (2 * G * Real.exp (g - 2 * Y1))
            ≤ Real.exp Y2 * (2 * G * Real.exp (g - 2 * Y1)) :=
          mul_le_mul_of_nonneg_right p2a (by positivity)
        have h4 : Real.exp Y2 * (2 * G * Real.exp (g - 2 * Y1))
            = B * Real.exp (Y2 - 2 * Y1) := by
          have e : Real.exp Y2 * Real.exp (g - 2 * Y1)
              = Real.exp g * Real.exp (Y2 - 2 * Y1) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
          rw [hB]
          linear_combination (2 * G) * e
        exact (hzabs.trans (h3.trans h4.le)).trans
          (mul_le_mul_of_nonneg_left (le_max_right _ _) hB0.le)
      -- the congruence
      have hcong : ((p : ℤ) ^ n2) ∣ z * (q : ℤ) ^ m2 - K := by
        have hu1' : ((p : ℤ) ^ n1) ∣ u1 * (q : ℤ) ^ m1 - 1 := by exact_mod_cast hu1
        have hu2' : ((p : ℤ) ^ n2) ∣ u2 * (q : ℤ) ^ m2 - 1 := by exact_mod_cast hu2
        have h3 : ((p : ℤ) ^ n2) ∣ (p : ℤ) ^ a * (u1 * (q : ℤ) ^ m1 - 1) := by
          have e : (p : ℤ) ^ n2 = (p : ℤ) ^ a * (p : ℤ) ^ n1 := by
            rw [ha, pow_add, mul_comm]
          rw [e]; exact mul_dvd_mul_left _ hu1'
        have e : z * (q : ℤ) ^ m2 - K
            = (N1 * (q : ℤ) ^ b) * ((p : ℤ) ^ a * (u1 * (q : ℤ) ^ m1 - 1))
              + (-N2) * (u2 * (q : ℤ) ^ m2 - 1)
              + ((k1 - k2) * (q : ℤ) ^ m2) * (p : ℤ) ^ n2 := by
          rw [hz, hK, hb, pow_add]; ring
        rw [e]
        exact dvd_add (dvd_add (h3.mul_left _) (hu2'.mul_left _)) (dvd_mul_left _ _)
      obtain ⟨t, ht⟩ := hcong
      -- sizes
      have hpab : (p : ℝ) ^ a * (q : ℝ) ^ b
          = (p : ℝ) ^ n2 * (q : ℝ) ^ m2 / ((p : ℝ) ^ n1 * (q : ℝ) ^ m1) := by
        rw [ha, hb, pow_add, pow_add]
        field_simp
      have hpabup : (p : ℝ) ^ a * (q : ℝ) ^ b / (p : ℝ) ^ n2
          ≤ p * q * Real.exp (Y2 - 2 * Y1) := by
        have e : (p : ℝ) ^ a * (q : ℝ) ^ b / (p : ℝ) ^ n2
            = (q : ℝ) ^ m2 / ((p : ℝ) ^ n1 * (q : ℝ) ^ m1) := by
          rw [hpab]; field_simp
        rw [e, div_le_iff₀ (by positivity)]
        have h3 : Real.exp Y1 * Real.exp Y1
            ≤ ((p : ℝ) * (p : ℝ) ^ n1) * ((q : ℝ) * (q : ℝ) ^ m1) :=
          mul_le_mul p1b q1b (Real.exp_pos _).le (by positivity)
        have h4 : Real.exp (Y2 - 2 * Y1) * (Real.exp Y1 * Real.exp Y1) = Real.exp Y2 := by
          rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
        calc (q : ℝ) ^ m2 ≤ Real.exp Y2 := q2a
          _ = Real.exp (Y2 - 2 * Y1) * (Real.exp Y1 * Real.exp Y1) := h4.symm
          _ ≤ Real.exp (Y2 - 2 * Y1)
              * (((p : ℝ) * (p : ℝ) ^ n1) * ((q : ℝ) * (q : ℝ) ^ m1)) :=
              mul_le_mul_of_nonneg_left h3 (Real.exp_pos _).le
          _ = p * q * Real.exp (Y2 - 2 * Y1) * ((p : ℝ) ^ n1 * (q : ℝ) ^ m1) := by ring
      have hqp : (q : ℝ) ^ m2 / (p : ℝ) ^ n2 ≤ p := by
        rw [div_le_iff₀ hpn2]
        exact q2a.trans p2b
      -- p^n2 and q^m2 are large
      have hbig : ∀ (l : ℕ), 2 ≤ l → ∀ j : ℕ, Real.exp Y2 ≤ (l : ℝ) * (l : ℝ) ^ j →
          Real.log (l : ℝ) ≤ Real.log p + Real.log q → B < (l : ℝ) ^ j := by
        intro l hl j h3 h4
        have hl0 : (0 : ℝ) < l := by exact_mod_cast (by omega : 0 < l)
        have h5 : (B + 1) * (l : ℝ) < Real.exp Y2 := by
          have h6 : Real.log (B + 1) + Real.log l < Y2 := by linarith
          have h7 := Real.exp_lt_exp.2 h6
          rwa [Real.exp_add, Real.exp_log (by linarith), Real.exp_log hl0] at h7
        have h8 : (B + 1) * (l : ℝ) < (l : ℝ) ^ j * l := by
          calc (B + 1) * (l : ℝ) < Real.exp Y2 := h5
            _ ≤ (l : ℝ) * (l : ℝ) ^ j := h3
            _ = (l : ℝ) ^ j * l := mul_comm _ _
        have h9 := lt_of_mul_lt_mul_right h8 hl0.le
        linarith
      have hpbig : B < (p : ℝ) ^ n2 := hbig p hp n2 p2b (by linarith)
      have hqbig : B < (q : ℝ) ^ m2 := hbig q hq m2 q2b (by linarith)
      have htR : (t : ℝ) = ((z : ℝ) * (q : ℝ) ^ m2 - K) / (p : ℝ) ^ n2 := by
        rw [eq_div_iff hpn2.ne']
        have : ((z : ℝ) * (q : ℝ) ^ m2 - K) = (p : ℝ) ^ n2 * t := by exact_mod_cast ht
        linarith
      have htE : |(t : ℝ)| ≤ c1 * E := by
        have hKle : |(K : ℝ)| ≤ B * ((p : ℝ) ^ a * (q : ℝ) ^ b) + B := by
          have e : (K : ℝ) = (N1 : ℝ) * ((p : ℝ) ^ a * (q : ℝ) ^ b) - N2 := by
            rw [hK]; push_cast; ring
          rw [e]
          refine (abs_sub _ _).trans (add_le_add ?_ hN2B)
          rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ) ^ a * (q : ℝ) ^ b)]
          exact mul_le_mul_of_nonneg_right hN1B (by positivity)
        have h3 : |(t : ℝ)| ≤ |(z : ℝ)| * ((q : ℝ) ^ m2 / (p : ℝ) ^ n2)
            + B * ((p : ℝ) ^ a * (q : ℝ) ^ b / (p : ℝ) ^ n2) + B / (p : ℝ) ^ n2 := by
          rw [htR, abs_div, abs_of_pos hpn2]
          have h4 : |(z : ℝ) * (q : ℝ) ^ m2 - K| ≤ |(z : ℝ)| * (q : ℝ) ^ m2
              + (B * ((p : ℝ) ^ a * (q : ℝ) ^ b) + B) := by
            refine (abs_sub _ _).trans (add_le_add (le_of_eq ?_) hKle)
            rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) ^ m2)]
          refine (div_le_div_of_nonneg_right h4 hpn2.le).trans (le_of_eq ?_)
          ring
        have h5 : |(z : ℝ)| * ((q : ℝ) ^ m2 / (p : ℝ) ^ n2) ≤ p * B * E := by
          have := mul_le_mul hzE hqp (by positivity) (mul_nonneg hB0.le (le_trans zero_le_one hE1))
          linarith
        have h6 : B * ((p : ℝ) ^ a * (q : ℝ) ^ b / (p : ℝ) ^ n2) ≤ p * q * B * E := by
          have h7 := mul_le_mul_of_nonneg_left hpabup hB0.le
          have h8 : p * q * B * Real.exp (Y2 - 2 * Y1) ≤ p * q * B * E :=
            mul_le_mul_of_nonneg_left (le_max_right _ _) hpqB
          linarith
        have h9 : B / (p : ℝ) ^ n2 ≤ 1 * E := by
          rw [one_mul]
          refine le_trans ?_ hE1
          rw [div_le_one hpn2]; exact hpbig.le
        have h10 : 0 ≤ B * E := mul_nonneg hB0.le (le_trans zero_le_one hE1)
        have e : c1 * E = p * B * E + p * q * B * E + B * E + 1 * E := by rw [hc1]; ring
        linarith
      -- the four terms
      set w : Fin 4 → ℤ := ![z * (q : ℤ) ^ m2, -(t * (p : ℤ) ^ n2),
        -(N1 * (p : ℤ) ^ a * (q : ℤ) ^ b), N2] with hw
      have hsum : ∑ i, w i = 0 := by
        rw [Fin.sum_univ_four]
        simp only [hw, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons]
        have : z * (q : ℤ) ^ m2 - K = (p : ℤ) ^ n2 * t := ht
        rw [hK] at this
        linear_combination this
      have w0 : w 0 = z * (q : ℤ) ^ m2 := by simp [hw]
      have w1 : w 1 = -(t * (p : ℤ) ^ n2) := by simp [hw]
      have w2 : w 2 = -(N1 * (p : ℤ) ^ a * (q : ℤ) ^ b) := by simp [hw]
      have w3 : w 3 = N2 := by simp [hw]
      have hw2 : w 2 ≠ 0 := by
        rw [w2, neg_ne_zero]
        exact mul_ne_zero (mul_ne_zero hN1 (pow_ne_zero _ (by omega))) (pow_ne_zero _ (by omega))
      -- a smallest vanishing subsum which contains the third term
      set S : Finset (Finset (Fin 4)) :=
        univ.powerset.filter (fun T => (2 : Fin 4) ∈ T ∧ ∑ i ∈ T, w i = 0) with hS
      have hSne : S.Nonempty :=
        ⟨univ, mem_filter.2 ⟨mem_powerset.2 (subset_refl _), mem_univ _, hsum⟩⟩
      obtain ⟨T, hTS, hTmin⟩ := S.exists_min_image Finset.card hSne
      obtain ⟨-, h2T, hTsum⟩ := mem_filter.1 hTS
      have hmin : ∀ T' : Finset (Fin 4), (2 : Fin 4) ∈ T' → ∑ i ∈ T', w i = 0 → T.card ≤ T'.card :=
        fun T' a b => hTmin T' (mem_filter.2 ⟨mem_powerset.2 (subset_univ _), a, b⟩)
      have hproper : ∀ U ⊆ T, U.Nonempty → U ≠ T → ∑ i ∈ U, w i ≠ 0 := by
        intro U hU hUne hUT h0
        have hlt : U.card < T.card := card_lt_card (hU.ssubset_of_ne hUT)
        by_cases h2U : (2 : Fin 4) ∈ U
        · exact absurd (hmin U h2U h0) (not_le.2 hlt)
        · have h3 : ∑ i ∈ T \ U, w i = 0 := by
            have := sum_sdiff (f := w) hU
            rw [h0, hTsum, add_zero] at this
            exact this
          have h4 : (2 : Fin 4) ∈ T \ U := mem_sdiff.2 ⟨h2T, h2U⟩
          have h5 : (T \ U).card < T.card :=
            card_lt_card (sdiff_ssubset hU hUne)
          exact absurd (hmin _ h4 h3) (not_le.2 h5)
      have hqz : ¬ (z * (q : ℤ) ^ m2 + N2 = 0) := by
        intro h0
        have h3 : ((q : ℤ) ^ m2) ∣ N2 := ⟨-z, by linear_combination h0⟩
        have h4 := Int.le_of_dvd (abs_pos.2 hN2) ((dvd_abs _ _).2 h3)
        have h5 : (q : ℝ) ^ m2 ≤ |(N2 : ℝ)| := by exact_mod_cast h4
        linarith
      have hpt : ¬ (-(t * (p : ℤ) ^ n2) + N2 = 0) := by
        intro h0
        have h3 : ((p : ℤ) ^ n2) ∣ N2 := ⟨t, by linear_combination h0⟩
        have h4 := Int.le_of_dvd (abs_pos.2 hN2) ((dvd_abs _ _).2 h3)
        have h5 : (p : ℝ) ^ n2 ≤ |(N2 : ℝ)| := by exact_mod_cast h4
        linarith
      have h3T : (3 : Fin 4) ∈ T := by
        by_contra h3T
        set R : Finset (Fin 4) := univ \ T with hR
        have hRsum : ∑ i ∈ R, w i = 0 := by
          have := sum_sdiff (f := w) (subset_univ T)
          rw [hTsum, hsum, add_zero] at this
          exact this
        have h3R : (3 : Fin 4) ∈ R := mem_sdiff.2 ⟨mem_univ _, h3T⟩
        have h2R : (2 : Fin 4) ∉ R := fun h => (mem_sdiff.1 h).2 h2T
        have hRsub : R ⊆ {0, 1, 3} := by
          intro i hi
          have h2 : i ≠ 2 := fun h => h2R (h ▸ hi)
          have all : ∀ j : Fin 4, j ≠ 2 → j ∈ ({0, 1, 3} : Finset (Fin 4)) := by decide
          exact all i h2
        have key : ∀ V : Finset (Fin 4), V ⊆ {0, 1, 3} → (3 : Fin 4) ∈ V →
            V = {3} ∨ V = {0, 3} ∨ V = {1, 3} ∨ V = {0, 1, 3} := by decide
        rcases key R hRsub h3R with h | h | h | h <;> rw [h] at hRsum
        · rw [sum_singleton, w3] at hRsum; exact hN2 hRsum
        · rw [sum_pair (by decide), w0, w3] at hRsum; exact hqz hRsum
        · rw [sum_pair (by decide), w1, w3] at hRsum; exact hpt hRsum
        · have h4 := hsum
          rw [Fin.sum_univ_four] at h4
          rw [sum_insert (by decide), sum_pair (by decide)] at hRsum
          exact hw2 (by linarith)
      have hT23 : T ≠ {2, 3} := by
        intro h
        rw [h, sum_pair (by decide), w2, w3] at hTsum
        exact hK0 (by rw [hK]; linear_combination -hTsum)
      have hwne : ∀ i ∈ T, w i ≠ 0 := by
        intro i hi h0
        by_cases hi2 : i = 2
        · exact hw2 (hi2 ▸ h0)
        · have h4 : ∑ j ∈ T.erase i, w j = 0 := by
            have := sum_erase_add T w hi
            rw [h0, add_zero, hTsum] at this
            exact this
          have h5 : (2 : Fin 4) ∈ T.erase i := mem_erase.2 ⟨Ne.symm hi2, h2T⟩
          exact absurd (hmin _ h5 h4) (not_le.2 (card_erase_lt_of_mem hi))
      -- divide by the greatest common divisor
      obtain ⟨v, hv, hvgcd⟩ := Finset.extract_gcd w ⟨2, h2T⟩
      set γ : ℤ := T.gcd w with hγ
      have hγ0 : γ ≠ 0 := by
        intro h0
        exact hw2 (by rw [hv 2 h2T, h0, zero_mul])
      have hγB : |(γ : ℝ)| ≤ B := by
        have h3 : γ ∣ N2 := w3 ▸ Finset.gcd_dvd h3T
        have h4 := Int.le_of_dvd (abs_pos.2 hN2) ((abs_dvd_abs _ _).2 h3)
        have h5 : |(γ : ℝ)| ≤ |(N2 : ℝ)| := by exact_mod_cast h4
        exact h5.trans hN2B
      -- apply the theorem to the quotients
      set e : Fin T.card ≃ T := T.equivFin.symm with he
      set w' : Fin T.card → ℤ := fun i => v (e i) with hw'
      have hsum_e : ∀ U : Finset (Fin T.card),
          ∑ i ∈ U, w (e i) = ∑ j ∈ U.map (e.toEmbedding.trans (Function.Embedding.subtype _)), w j := by
        intro U
        rw [sum_map]
        rfl
      have hmap_univ : (univ : Finset (Fin T.card)).map
          (e.toEmbedding.trans (Function.Embedding.subtype _)) = T := by
        ext j
        simp only [mem_map, mem_univ, true_and, Function.Embedding.trans_apply,
          Equiv.coe_toEmbedding, Function.Embedding.coe_subtype]
        constructor
        · rintro ⟨i, rfl⟩; exact (e i).2
        · intro hj; exact ⟨e.symm ⟨j, hj⟩, by simp⟩
      have hwv : ∀ i : Fin T.card, w (e i) = γ * w' i := fun i => hv _ (e i).2
      have hsum' : ∑ i, w' i = 0 := by
        have h4 : ∑ i, w (e i) = 0 := by rw [hsum_e, hmap_univ, hTsum]
        simp only [hwv, ← mul_sum] at h4
        exact (mul_eq_zero.1 h4).resolve_left hγ0
      have hgcd' : univ.gcd w' = 1 := by
        have h4 : univ.gcd w' ∣ T.gcd v := by
          refine Finset.dvd_gcd (fun j hj => ?_)
          have h5 := Finset.gcd_dvd (f := w') (mem_univ (e.symm ⟨j, hj⟩))
          simpa [hw'] using h5
        rw [hvgcd] at h4
        have h6 : IsUnit (univ.gcd w') := isUnit_of_dvd_one h4
        have h7 := Finset.normalize_gcd (s := (univ : Finset (Fin T.card))) (f := w')
        rw [← h7]
        exact normalize_eq_one.2 h6
      have hprop' : ∀ U : Finset (Fin T.card), U.Nonempty → U ≠ univ → ∑ i ∈ U, w' i ≠ 0 := by
        intro U hUne hUuniv h0
        have h4 : ∑ j ∈ U.map (e.toEmbedding.trans (Function.Embedding.subtype _)), w j = 0 := by
          rw [← hsum_e]
          simp only [hwv, ← mul_sum, h0, mul_zero]
        refine hproper _ ?_ (hUne.map) ?_ h4
        · exact (map_subset_map.2 (subset_univ U)).trans hmap_univ.le
        · intro h
          exact hUuniv (map_injective _ (h.trans hmap_univ.symm))
      have hT4 : T.card ≤ 4 := by
        have := card_le_univ T
        simpa using this
      have hev := hκ T.card hT4 w' hsum' hgcd' hprop' (e.symm ⟨2, h2T⟩)
      -- bound the product of the parts prime to pq
      have hcop_pow : ∀ (k l : ℕ), Nat.Coprime k (p * q) → l ∣ p * q → ∀ j : ℕ,
          Nat.Coprime k (l ^ j) := by
        intro k l hk hl j
        exact Nat.Coprime.pow_right _ (Nat.Coprime.coprime_dvd_right hl hk)
      set bound : Fin 4 → ℝ := ![B * E, c1 * E, B, B] with hbound
      have hbound1 : ∀ i, 1 ≤ bound i := by
        have h1 : 1 ≤ B * E := one_le_mul_of_one_le_of_one_le hB1 hE1
        have h2 : 1 ≤ c1 * E := one_le_mul_of_one_le_of_one_le hc11 hE1
        intro i
        fin_cases i <;> simp [hbound, h1, h2, hB1]
      have hpart : ∀ j ∈ T, (primePart (p * q) (w j) : ℝ) ≤ bound j := by
        intro j hj
        have hjne := hwne j hj
        have main_le : ∀ (x y : ℤ) (l n : ℕ), y ≠ 0 → x.natAbs = y.natAbs * l ^ n → l ∣ p * q →
            (primePart (p * q) x : ℝ) ≤ |(y : ℝ)| := by
          intro x y l n hy hx hl
          have h3 : primePart (p * q) x ≤ y.natAbs := by
            refine primePart_le (Int.natAbs_pos.2 hy) (fun k hk hkc => ?_)
            rw [hx] at hk
            exact Nat.Coprime.dvd_of_dvd_mul_right (hcop_pow k l hkc hl n) hk
          have h4 : (primePart (p * q) x : ℝ) ≤ (y.natAbs : ℝ) := by exact_mod_cast h3
          rwa [Nat.cast_natAbs, Int.cast_abs] at h4
        have plain : ∀ y : ℤ, y ≠ 0 → (primePart (p * q) y : ℝ) ≤ |(y : ℝ)| := fun y hy =>
          main_le y y 1 0 hy (by simp) (one_dvd _)
        have all4 : ∀ i : Fin 4, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by decide
        have hj4 := all4 j
        rcases hj4 with rfl | rfl | rfl | rfl
        · have hz0 : z ≠ 0 := fun h => hjne (by rw [w0, h, zero_mul])
          have h3 := main_le (w 0) z q m2 hz0 (by rw [w0, Int.natAbs_mul, Int.natAbs_pow]; rfl)
            (dvd_mul_left q p)
          simpa [hbound] using h3.trans hzE
        · have ht0 : t ≠ 0 := fun h => hjne (by rw [w1, h, zero_mul, neg_zero])
          have h3 := main_le (w 1) t p n2 ht0
            (by rw [w1, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_pow]; rfl) (dvd_mul_right p q)
          simpa [hbound] using h3.trans htE
        · have h3 : primePart (p * q) (w 2) ≤ N1.natAbs := by
            refine primePart_le (Int.natAbs_pos.2 hN1) (fun k hk hkc => ?_)
            rw [w2, Int.natAbs_neg, Int.natAbs_mul, Int.natAbs_mul, Int.natAbs_pow,
              Int.natAbs_pow] at hk
            simp only [Int.natAbs_natCast] at hk
            exact Nat.Coprime.dvd_of_dvd_mul_right (hcop_pow k p hkc (dvd_mul_right p q) a)
              (Nat.Coprime.dvd_of_dvd_mul_right (hcop_pow k q hkc (dvd_mul_left q p) b) hk)
          have h4 : (primePart (p * q) (w 2) : ℝ) ≤ (N1.natAbs : ℝ) := by exact_mod_cast h3
          rw [Nat.cast_natAbs, Int.cast_abs] at h4
          simpa [hbound] using h4.trans hN1B
        · have h3 := plain (w 3) (by rw [w3]; exact hN2)
          rw [w3] at h3 ⊢
          simpa [hbound] using h3.trans hN2B
      have hprod : ∏ i, (primePart (p * q) (w' i) : ℝ) ≤ (B * E) * (c1 * E) * B * B := by
        have h3 : ∀ i, (primePart (p * q) (w' i) : ℝ) ≤ bound (e i) := by
          intro i
          have h4 : primePart (p * q) (w' i) ≤ primePart (p * q) (w (e i)) := by
            apply Finset.sup_mono
            intro k hk
            rw [mem_filter, Nat.mem_divisors] at hk ⊢
            refine ⟨⟨?_, Int.natAbs_ne_zero.2 (hwne _ (e i).2)⟩, hk.2⟩
            rw [hwv i, Int.natAbs_mul]
            exact Dvd.dvd.mul_left hk.1.1 _
          exact le_trans (by exact_mod_cast h4) (hpart _ (e i).2)
        have h5 : ∏ i, (primePart (p * q) (w' i) : ℝ) ≤ ∏ i : Fin T.card, bound (e i) :=
          prod_le_prod₀ (fun i _ => Nat.cast_nonneg _) (fun i _ => h3 i)
        have h6 : ∏ i : Fin T.card, bound (e i) = ∏ j ∈ T, bound j := by
          rw [← prod_coe_sort T bound]
          exact Equiv.prod_comp e (fun j : T => bound j)
        have h7 : ∏ j ∈ T, bound j ≤ ∏ j, bound j := by
          rw [← prod_sdiff (subset_univ T)]
          have h8 : 1 ≤ ∏ j ∈ univ \ T, bound j := by
            have := prod_le_prod₀ (s := univ \ T) (f := fun _ => (1 : ℝ)) (g := bound)
              (fun _ _ => zero_le_one) (fun j _ => hbound1 j)
            simpa using this
          exact le_mul_of_one_le_left
            (prod_nonneg (fun j _ => le_trans zero_le_one (hbound1 j))) h8
        have h9 : ∏ j, bound j = (B * E) * (c1 * E) * B * B := by
          rw [Fin.prod_univ_four]
          simp [hbound]
        linarith
      -- the largest term
      have hlow : Real.exp (2 * (Y2 - Y1)) / (p * q * B) ≤ |(w' (e.symm ⟨2, h2T⟩) : ℝ)| := by
        have h3 : w 2 = γ * w' (e.symm ⟨2, h2T⟩) := by
          have := hwv (e.symm ⟨2, h2T⟩)
          simpa using this
        have h4 : (p : ℝ) ^ a * (q : ℝ) ^ b ≤ |(w 2 : ℝ)| := by
          rw [w2]
          push_cast
          rw [abs_neg, abs_mul, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (p : ℝ) ^ a),
            abs_of_pos (by positivity : (0 : ℝ) < (q : ℝ) ^ b)]
          have h5 : (1 : ℝ) ≤ |(N1 : ℝ)| := by exact_mod_cast Int.one_le_abs hN1
          have := mul_le_mul_of_nonneg_right h5
            (by positivity : (0 : ℝ) ≤ (p : ℝ) ^ a * (q : ℝ) ^ b)
          linarith
        have h6 : |(w 2 : ℝ)| ≤ B * |(w' (e.symm ⟨2, h2T⟩) : ℝ)| := by
          rw [h3]
          push_cast
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_right hγB (abs_nonneg _)
        have h7 : Real.exp (2 * (Y2 - Y1)) ≤ p * q * ((p : ℝ) ^ a * (q : ℝ) ^ b) := by
          rw [hpab, mul_div_assoc', le_div_iff₀ (by positivity)]
          have h8 : Real.exp Y2 * Real.exp Y2
              ≤ ((p : ℝ) * (p : ℝ) ^ n2) * ((q : ℝ) * (q : ℝ) ^ m2) :=
            mul_le_mul p2b q2b (Real.exp_pos _).le (by positivity)
          have h9 : (p : ℝ) ^ n1 * (q : ℝ) ^ m1 ≤ Real.exp Y1 * Real.exp Y1 :=
            mul_le_mul p1a q1a (by positivity) (Real.exp_pos _).le
          have h10 : Real.exp (2 * (Y2 - Y1)) * (Real.exp Y1 * Real.exp Y1)
              = Real.exp Y2 * Real.exp Y2 := by
            rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
          calc Real.exp (2 * (Y2 - Y1)) * ((p : ℝ) ^ n1 * (q : ℝ) ^ m1)
              ≤ Real.exp (2 * (Y2 - Y1)) * (Real.exp Y1 * Real.exp Y1) :=
                mul_le_mul_of_nonneg_left h9 (Real.exp_pos _).le
            _ = Real.exp Y2 * Real.exp Y2 := h10
            _ ≤ ((p : ℝ) * (p : ℝ) ^ n2) * ((q : ℝ) * (q : ℝ) ^ m2) := h8
            _ = p * q * ((p : ℝ) ^ n2 * (q : ℝ) ^ m2) := by ring
        rw [div_le_iff₀ (mul_pos (mul_pos hp0 hq0) hB0)]
        have h11 := mul_le_mul_of_nonneg_left (h4.trans h6) (mul_nonneg hp0.le hq0.le)
        linarith
      -- take logarithms
      have hfin : κ * (Real.exp (2 * (Y2 - Y1)) / (p * q * B)) ^ d
          ≤ (B * E) * (c1 * E) * B * B := by
        have hnn : 0 ≤ Real.exp (2 * (Y2 - Y1)) / (p * q * B) :=
          div_nonneg (Real.exp_pos _).le (mul_nonneg (mul_nonneg hp0.le hq0.le) hB0.le)
        have h3 := Real.rpow_le_rpow hnn hlow hd0.le
        have h4 := mul_le_mul_of_nonneg_left h3 hκ0.le
        have h5 : |(w' (e.symm ⟨2, h2T⟩) : ℝ)| = (|w' (e.symm ⟨2, h2T⟩)| : ℝ) := rfl
        exact h4.trans (hev.trans hprod)
      have hEpos : 0 < E := lt_of_lt_of_le one_pos hE1
      have hc1pos : 0 < c1 := lt_of_lt_of_le one_pos hc11
      have hpqB0 : 0 < (p : ℝ) * q * B := mul_pos (mul_pos hp0 hq0) hB0
      have hlogE : Real.log E = max 0 (Y2 - 2 * Y1) := by
        rcases le_total (Y2 - 2 * Y1) 0 with h | h
        · have : Real.exp (Y2 - 2 * Y1) ≤ 1 := Real.exp_le_one_iff.2 h
          rw [hE, max_eq_left this, max_eq_left h, Real.log_one]
        · have : 1 ≤ Real.exp (Y2 - 2 * Y1) := Real.one_le_exp h
          rw [hE, max_eq_right this, max_eq_right h, Real.log_exp]
      have hlog := Real.log_le_log (mul_pos hκ0 (Real.rpow_pos_of_pos
        (div_pos (Real.exp_pos _) hpqB0) d)) hfin
      rw [Real.log_mul hκ0.ne' (Real.rpow_pos_of_pos (div_pos (Real.exp_pos _) hpqB0) d).ne',
        Real.log_rpow (div_pos (Real.exp_pos _) hpqB0),
        Real.log_div (Real.exp_pos _).ne' hpqB0.ne', Real.log_exp,
        Real.log_mul (mul_ne_zero (mul_ne_zero (mul_pos hB0 hEpos).ne' (mul_pos hc1pos hEpos).ne')
          hB0.ne') hB0.ne',
        Real.log_mul (mul_ne_zero (mul_pos hB0 hEpos).ne' (mul_pos hc1pos hEpos).ne') hB0.ne',
        Real.log_mul (mul_pos hB0 hEpos).ne' (mul_pos hc1pos hEpos).ne',
        Real.log_mul hB0.ne' hEpos.ne', Real.log_mul hc1pos.ne' hEpos.ne', hlogE,
        Real.log_mul (mul_pos hp0 hq0).ne' hB0.ne'] at hlog
      linarith
  -- put the two exponents together
  obtain ⟨c4, Y4, h4⟩ := main (1 / 2) (by norm_num) (by norm_num)
  refine ⟨max ((Real.log B / Real.log 2 + 1) * (Real.log p + Real.log q)) (2 * c4), fun ε hε => ?_⟩
  set d : ℝ := max (1 / 2) (1 - ε) with hd
  have hd0 : 0 < d := lt_of_lt_of_le (by norm_num) (le_max_left _ _)
  have hd1 : d < 1 := max_lt (by norm_num) (by linarith)
  obtain ⟨c5, Y5, h5⟩ := main d hd0 hd1
  refine ⟨max (max Y4 Y5) (max (c5 / (1 - d)) (max (2 * c4) 0)), ?_⟩
  intro ξ Y1 Y2 hY h12 hfar hf1 hf2
  have hY45 : max Y4 Y5 ≤ Y1 := le_trans (le_max_left _ _) hY
  have hrest := le_trans (le_max_right _ _) hY
  have hc5 : c5 / (1 - d) ≤ Y1 := le_trans (le_max_left _ _) hrest
  have hrest2 := le_trans (le_max_right _ _) hrest
  have h2c4 : 2 * c4 ≤ Y1 := le_trans (le_max_left _ _) hrest2
  have hY10 : 0 ≤ Y1 := le_trans (le_max_right _ _) hrest2
  by_cases hcase : Y2 ≤ 2 * Y1
  · rcases h4 ξ Y1 Y2 (le_trans (le_max_left _ _) hY45) h12 hfar hf1 hf2 with h | h
    · exact Or.inl (by linarith [le_max_left ((Real.log B / Real.log 2 + 1)
        * (Real.log p + Real.log q)) (2 * c4)])
    · rw [max_eq_left (by linarith : Y2 - 2 * Y1 ≤ 0), zero_add] at h
      exact Or.inl (by linarith [le_max_right ((Real.log B / Real.log 2 + 1)
        * (Real.log p + Real.log q)) (2 * c4)])
  · push Not at hcase
    rcases h5 ξ Y1 Y2 (le_trans (le_max_right _ _) hY45) h12 hfar hf1 hf2 with h | h
    · exact Or.inl (by linarith [le_max_left ((Real.log B / Real.log 2 + 1)
        * (Real.log p + Real.log q)) (2 * c4)])
    · right
      rw [max_eq_right (by linarith : (0 : ℝ) ≤ Y2 - 2 * Y1)] at h
      have h1d : 0 < 1 - d := by linarith
      rw [div_le_iff₀ h1d] at hc5
      have h6 : Y1 ≤ Y2 * (1 - d) := by nlinarith
      have h7 : 1 - d ≤ ε := by
        have := le_max_right (1 / 2 : ℝ) (1 - ε)
        linarith
      have hY2 : 0 ≤ Y2 := by linarith
      rw [div_le_iff₀ hε]
      exact h6.trans (mul_le_mul_of_nonneg_left h7 hY2)

end TwoPrimesTwoGap
