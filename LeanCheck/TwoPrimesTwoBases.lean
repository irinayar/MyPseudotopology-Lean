import Mathlib

/-!
# TwoPrimes: two bases at the ratio 2

For a base `l` and a real number `ξ` let `digit l ξ k = ⌊l ^ k ξ⌋ - l ⌊l ^ (k-1) ξ⌋` be the digit at
the place `k ≥ 1`, and let the position of that place be `k log l`.  `NoChange l ξ Y` says that the
base `l` has no digit change with position in `(Y, 2Y]`.

* `change_in_window`: let `p < q` be coprime, let `h ≥ 1` be such that `p - 1` divides `h q ^ a` and
  `q - 1` divides `h p ^ b`, and let `h (1 + 1/q) < √p`.  If `⌊Y / log p⌋ ≥ b`, `⌊Y / log q⌋ ≥ a`,
  and `ξ` is at distance at least `exp (-2Y)` from every fraction `z / ((p-1)(q-1))`, then one of the
  two bases has a digit change with position in `(Y, 2Y]`.
* `eventually_change`: hence for every irrational `ξ` this happens for all large `Y`.
* `change_two_three`: the case of the bases 2 and 3.
-/

namespace TwoPrimesTwoBases

/-- The digit of `ξ` at the place `k` in the base `l`. -/
noncomputable def digit (l : ℕ) (ξ : ℝ) (k : ℕ) : ℤ :=
  ⌊(l : ℝ) ^ k * ξ⌋ - (l : ℤ) * ⌊(l : ℝ) ^ (k - 1) * ξ⌋

/-- No digit change in the base `l` at a place with position in `(Y, 2Y]`. -/
def NoChange (l : ℕ) (ξ Y : ℝ) : Prop :=
  ∀ k : ℕ, Y < k * Real.log l → (k : ℝ) * Real.log l ≤ 2 * Y → digit l ξ k = digit l ξ (k + 1)

lemma floor_succ (l : ℕ) (ξ : ℝ) (k : ℕ) :
    ⌊(l : ℝ) ^ (k + 1) * ξ⌋ = (l : ℤ) * ⌊(l : ℝ) ^ k * ξ⌋ + digit l ξ (k + 1) := by
  unfold digit
  rw [Nat.add_sub_cancel]
  ring

lemma digit_bounds {l : ℕ} (hl : 1 ≤ l) (ξ : ℝ) (k : ℕ) :
    0 ≤ digit l ξ (k + 1) ∧ digit l ξ (k + 1) ≤ (l : ℤ) - 1 := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  unfold digit
  rw [Nat.add_sub_cancel]
  set u := (l : ℝ) ^ k * ξ with hu
  have hpow : (l : ℝ) ^ (k + 1) * ξ = (l : ℝ) * u := by rw [hu, pow_succ]; ring
  rw [hpow]
  have h1 : (l : ℤ) * ⌊u⌋ ≤ ⌊(l : ℝ) * u⌋ := by
    rw [Int.le_floor]
    push_cast
    exact mul_le_mul_of_nonneg_left (Int.floor_le u) hl0.le
  have h2 : ⌊(l : ℝ) * u⌋ < (l : ℤ) * ⌊u⌋ + l := by
    rw [Int.floor_lt]
    push_cast
    have := mul_lt_mul_of_pos_left (Int.lt_floor_add_one u) hl0
    linarith
  constructor
  · omega
  · omega

/-- Without a change at the places `n+1, …, M` the number is close to a number whose digits after
the place `n` are all equal. -/
lemma approx {l n M : ℕ} (hl : 2 ≤ l) (hnM : n ≤ M) (ξ : ℝ)
    (hc : ∀ k, n < k → k ≤ M → digit l ξ k = digit l ξ (k + 1)) :
    ∃ A : ℤ, |ξ - A / (((l : ℝ) - 1) * (l : ℝ) ^ n)| ≤ 1 / (l : ℝ) ^ (M + 1) := by
  set d := digit l ξ (n + 1) with hd
  have hsame : ∀ j, j ≤ M - n → digit l ξ (n + j + 1) = d := by
    intro j
    induction j with
    | zero => intro _; simp [hd]
    | succ j ih =>
      intro hj
      have h1 := hc (n + j + 1) (by omega) (by omega)
      have h2 := ih (by omega)
      rw [show n + (j + 1) + 1 = n + j + 1 + 1 by omega, ← h1, h2]
  set A : ℤ := ((l : ℤ) - 1) * ⌊(l : ℝ) ^ n * ξ⌋ + d with hA
  have hF : ∀ j, j ≤ M + 1 - n →
      ((l : ℤ) - 1) * ⌊(l : ℝ) ^ (n + j) * ξ⌋ + d = (l : ℤ) ^ j * A := by
    intro j
    induction j with
    | zero => intro _; simp [hA]
    | succ j ih =>
      intro hj
      have h1 := ih (by omega)
      have h2 : digit l ξ (n + j + 1) = d := hsame j (by omega)
      rw [show n + (j + 1) = n + j + 1 by omega, floor_succ, h2, pow_succ]
      linear_combination (l : ℤ) * h1
  refine ⟨A, ?_⟩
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
  have hα : (A : ℝ) / (((l : ℝ) - 1) * (l : ℝ) ^ n)
      = (F + d / ((l : ℝ) - 1)) / (l : ℝ) ^ (M + 1) := by
    rw [div_eq_div_iff (by positivity) (by positivity), ← hpow]
    have : (F : ℝ) + d / ((l : ℝ) - 1) = (l : ℝ) ^ (M + 1 - n) * A / ((l : ℝ) - 1) := by
      rw [← hJR]
      field_simp
    rw [this]
    field_simp
  rw [hα]
  have hb := digit_bounds (by omega : 1 ≤ l) ξ n
  rw [← hd] at hb
  have hd0 : (0 : ℝ) ≤ d := by exact_mod_cast hb.1
  have hd1 : (d : ℝ) ≤ (l : ℝ) - 1 := by exact_mod_cast hb.2
  have ht0 : (0 : ℝ) ≤ d / ((l : ℝ) - 1) := div_nonneg hd0 hl1.le
  have ht1 : (d : ℝ) / ((l : ℝ) - 1) ≤ 1 := (div_le_one hl1).2 hd1
  have hlo : (F : ℝ) ≤ (l : ℝ) ^ (M + 1) * ξ := Int.floor_le _
  have hhi : (l : ℝ) ^ (M + 1) * ξ < F + 1 := Int.lt_floor_add_one _
  have hQ : (0 : ℝ) < (l : ℝ) ^ (M + 1) := by positivity
  have hrw : ξ - (F + d / ((l : ℝ) - 1)) / (l : ℝ) ^ (M + 1)
      = ((l : ℝ) ^ (M + 1) * ξ - (F + d / ((l : ℝ) - 1))) / (l : ℝ) ^ (M + 1) := by
    field_simp
  rw [hrw, abs_div, abs_of_pos hQ]
  apply div_le_div_of_nonneg_right _ hQ.le
  rw [abs_le]
  constructor <;> linarith

/-- The size of the two powers of the base `l` at the height `Y`. -/
lemma size {l : ℕ} (hl : 2 ≤ l) {Y : ℝ} (hY : 0 ≤ Y) :
    ∃ X : ℝ, 1 / Real.sqrt l ≤ X ∧ X ≤ 1 ∧
      Real.sqrt l * X ≤ Real.exp Y / (l : ℝ) ^ ⌊Y / Real.log l⌋₊ ∧
      Real.exp (2 * Y) / (l : ℝ) ^ (⌊2 * Y / Real.log l⌋₊ + 1) ≤ X ^ 2 := by
  have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hl0 : (0 : ℝ) < l := by linarith
  have hL : 0 < Real.log l := Real.log_pos (by linarith)
  set n := ⌊Y / Real.log l⌋₊ with hn
  set M := ⌊2 * Y / Real.log l⌋₊ with hM
  have hpow : ∀ k : ℕ, (l : ℝ) ^ k = Real.exp (k * Real.log l) := by
    intro k
    rw [Real.exp_nat_mul, Real.exp_log hl0]
  have hn1 : (n : ℝ) * Real.log l ≤ Y := by
    have := Nat.floor_le (div_nonneg hY hL.le)
    rwa [← hn, le_div_iff₀ hL] at this
  have hn2 : Y < ((n : ℝ) + 1) * Real.log l := by
    have := Nat.lt_floor_add_one (Y / Real.log l)
    rwa [← hn, div_lt_iff₀ hL] at this
  set x := Real.exp Y / (l : ℝ) ^ n with hx
  have hln : (0 : ℝ) < (l : ℝ) ^ n := by positivity
  have hx1 : 1 ≤ x := by
    rw [hx, le_div_iff₀ hln, one_mul, hpow n]
    exact Real.exp_le_exp.2 hn1
  have hxl : x ≤ l := by
    rw [hx, div_le_iff₀ hln]
    have h1 : (l : ℝ) * (l : ℝ) ^ n = (l : ℝ) ^ (n + 1) := by rw [pow_succ]; ring
    rw [h1, hpow (n + 1)]
    apply Real.exp_le_exp.2
    push_cast
    exact hn2.le
  have he : Real.exp (2 * Y) = x ^ 2 * (l : ℝ) ^ (2 * n) := by
    have h1 : x * (l : ℝ) ^ n = Real.exp Y := by rw [hx]; field_simp
    have h2 : Real.exp (2 * Y) = Real.exp Y * Real.exp Y := by rw [← Real.exp_add]; ring_nf
    rw [h2, ← h1, two_mul, pow_add]
    ring
  have hs : 0 < Real.sqrt l := Real.sqrt_pos.2 hl0
  have hss : Real.sqrt l * Real.sqrt l = l := Real.mul_self_sqrt hl0.le
  have hs1 : 1 ≤ Real.sqrt l := Real.one_le_sqrt.2 (by linarith)
  have hsl : Real.sqrt l ≤ l := by nlinarith
  have hbound : ∀ k : ℕ, 2 * n + k ≤ M + 1 →
      Real.exp (2 * Y) / (l : ℝ) ^ (M + 1) ≤ x ^ 2 / (l : ℝ) ^ k := by
    intro k hk
    rw [div_le_div_iff₀ (by positivity) (by positivity), he]
    have h1 : (l : ℝ) ^ (2 * n) * (l : ℝ) ^ k ≤ (l : ℝ) ^ (M + 1) := by
      rw [← pow_add]
      exact pow_le_pow_right₀ (by linarith) hk
    have := mul_le_mul_of_nonneg_left h1 (sq_nonneg x)
    linarith [this]
  have hMlow : ∀ k : ℕ, (k : ℝ) * Real.log l ≤ 2 * Y → k ≤ M := by
    intro k hk
    rw [hM]
    apply Nat.le_floor
    rwa [le_div_iff₀ hL]
  have h2n : 2 * n ≤ M := by
    apply hMlow
    push_cast
    nlinarith
  by_cases hcase : x < Real.sqrt l
  · refine ⟨x / Real.sqrt l, ?_, ?_, ?_, ?_⟩
    · exact div_le_div_of_nonneg_right hx1 hs.le
    · exact (div_le_one hs).2 hcase.le
    · exact le_of_eq (by field_simp)
    · have h1 := hbound 1 (by omega)
      have h2 : (x / Real.sqrt l) ^ 2 = x ^ 2 / (l : ℝ) ^ 1 := by
        rw [div_pow, Real.sq_sqrt hl0.le, pow_one]
      rw [h2]
      exact h1
  · push Not at hcase
    have hx2 : (l : ℝ) ≤ x ^ 2 := by nlinarith
    have h2n1 : 2 * n + 1 ≤ M := by
      apply hMlow
      have h1 : (l : ℝ) ^ (2 * n + 1) ≤ Real.exp (2 * Y) := by
        rw [he, pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_right hx2 (by positivity)
      rw [hpow (2 * n + 1)] at h1
      exact Real.exp_le_exp.1 h1
    refine ⟨x / l, ?_, ?_, ?_, ?_⟩
    · rw [div_le_div_iff₀ hs hl0, one_mul]
      nlinarith
    · exact (div_le_one hl0).2 hxl
    · rw [← mul_div_assoc, div_le_iff₀ hl0, mul_comm x]
      exact mul_le_mul_of_nonneg_right hsl (by linarith)
    · have h1 := hbound 2 (by omega)
      rw [div_pow]
      exact h1

/-- The inequality behind the theorem. -/
lemma key {s r h X Z : ℝ} (hs : 0 < s) (hsr : s ≤ r) (hr1 : 1 ≤ r) (hh : 0 ≤ h)
    (hcond : h * (1 + 1 / r ^ 2) < s) (hX0 : 1 / s ≤ X) (hX1 : X ≤ 1) (hZ0 : 1 / r ≤ Z)
    (hZ1 : Z ≤ 1) : h * (X ^ 2 + Z ^ 2) < s * r * X * Z := by
  have hr : 0 < r := by linarith
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hX0
  have hZpos : 0 < Z := lt_of_lt_of_le (by positivity) hZ0
  have h1 : X ≤ r * Z := by
    have := mul_le_mul_of_nonneg_left hZ0 hr.le
    rw [mul_one_div, div_self hr.ne'] at this
    linarith
  have h2 : Z / r ≤ X := by
    have a1 : Z / r ≤ 1 / r := div_le_div_of_nonneg_right hZ1 hr.le
    have a2 : 1 / r ≤ 1 / s := one_div_le_one_div_of_le hs hsr
    linarith
  have h3 : X ^ 2 + Z ^ 2 ≤ (r + 1 / r) * (X * Z) := by
    have hprod : (X - r * Z) * (X - Z / r) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
    have hexp : (X - r * Z) * (X - Z / r) = X ^ 2 + Z ^ 2 - (r + 1 / r) * (X * Z) := by
      field_simp
      ring
    linarith
  have h4 : h * (r + 1 / r) < s * r := by
    have := mul_lt_mul_of_pos_right hcond hr
    have e : h * (1 + 1 / r ^ 2) * r = h * (r + 1 / r) := by field_simp
    linarith
  calc h * (X ^ 2 + Z ^ 2) ≤ h * ((r + 1 / r) * (X * Z)) := mul_le_mul_of_nonneg_left h3 hh
    _ = h * (r + 1 / r) * (X * Z) := by ring
    _ < s * r * (X * Z) := mul_lt_mul_of_pos_right h4 (mul_pos hXpos hZpos)
    _ = s * r * X * Z := by ring

/-- One of the two bases has a digit change with position in `(Y, 2Y]`. -/
theorem change_in_window {p q h a b : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hco : Nat.Coprime p q)
    (hh : 1 ≤ h) (hdp : (p - 1) ∣ h * q ^ a) (hdq : (q - 1) ∣ h * p ^ b)
    (hcond : (h : ℝ) * (1 + 1 / q) < Real.sqrt p) (ξ Y : ℝ) (hY : 0 ≤ Y)
    (hb : b ≤ ⌊Y / Real.log p⌋₊) (ha : a ≤ ⌊Y / Real.log q⌋₊)
    (hfar : ∀ z : ℤ, Real.exp (-(2 * Y)) ≤ |ξ - z / (((p : ℝ) - 1) * ((q : ℝ) - 1))|) :
    ¬ (NoChange p ξ Y ∧ NoChange q ξ Y) := by
  rintro ⟨hcp, hcq⟩
  have hq : 2 ≤ q := by omega
  -- the approximation in one base
  have base : ∀ l : ℕ, 2 ≤ l → NoChange l ξ Y →
      ∃ A : ℤ, |ξ - A / (((l : ℝ) - 1) * (l : ℝ) ^ ⌊Y / Real.log l⌋₊)|
        ≤ 1 / (l : ℝ) ^ (⌊2 * Y / Real.log l⌋₊ + 1) := by
    intro l hl hc
    have hl2 : (2 : ℝ) ≤ l := by exact_mod_cast hl
    have hL : 0 < Real.log l := Real.log_pos (by linarith)
    have h2Y : 0 ≤ 2 * Y / Real.log l := div_nonneg (by linarith) hL.le
    apply approx hl
    · exact Nat.floor_mono (div_le_div_of_nonneg_right (by linarith) hL.le)
    · intro k hk1 hk2
      apply hc k
      · have := (Nat.floor_lt (div_nonneg hY hL.le)).1 hk1
        rwa [div_lt_iff₀ hL] at this
      · have := (Nat.le_floor_iff h2Y).1 hk2
        rwa [le_div_iff₀ hL] at this
  have strict : ∀ l : ℕ, 2 ≤ l →
      1 / (l : ℝ) ^ (⌊2 * Y / Real.log l⌋₊ + 1) < Real.exp (-(2 * Y)) := by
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
    apply inv_strictAnti₀ (Real.exp_pos _)
    apply Real.exp_lt_exp.2
    push_cast
    exact h1
  obtain ⟨Ap, hAp⟩ := base p hp hcp
  obtain ⟨Aq, hAq⟩ := base q hq hcq
  obtain ⟨X, hX0, hX1, hX2, hX3⟩ := size hp hY
  obtain ⟨Z, hZ0, hZ1, hZ2, hZ3⟩ := size hq hY
  set n := ⌊Y / Real.log p⌋₊ with hn
  set m := ⌊Y / Real.log q⌋₊ with hm
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hp0 : (0 : ℝ) < p := by linarith
  have hq0 : (0 : ℝ) < q := by linarith
  have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
  have hq1 : (0 : ℝ) < (q : ℝ) - 1 := by linarith
  have hhR : (0 : ℝ) < h := by exact_mod_cast hh
  set αp : ℝ := Ap / (((p : ℝ) - 1) * (p : ℝ) ^ n) with hαp
  set αq : ℝ := Aq / (((q : ℝ) - 1) * (q : ℝ) ^ m) with hαq
  -- the two denominators
  have hdp' : (p - 1) ∣ h * q ^ m :=
    dvd_trans hdp (mul_dvd_mul_left h (pow_dvd_pow q ha))
  have hdq' : (q - 1) ∣ h * p ^ n :=
    dvd_trans hdq (mul_dvd_mul_left h (pow_dvd_pow p hb))
  obtain ⟨c1, hc1⟩ := hdp'
  obtain ⟨c2, hc2⟩ := hdq'
  have hc1R : (h : ℝ) * (q : ℝ) ^ m = ((p : ℝ) - 1) * c1 := by
    have := congrArg (fun k : ℕ => (k : ℝ)) hc1
    simpa [Nat.cast_sub (by omega : 1 ≤ p)] using this
  have hc2R : (h : ℝ) * (p : ℝ) ^ n = ((q : ℝ) - 1) * c2 := by
    have := congrArg (fun k : ℕ => (k : ℝ)) hc2
    simpa [Nat.cast_sub (by omega : 1 ≤ q)] using this
  set N : ℤ := Ap * c1 - Aq * c2 with hNdef
  have hDpos : (0 : ℝ) < h * (p : ℝ) ^ n * (q : ℝ) ^ m := by positivity
  have hN : (N : ℝ) = (h * (p : ℝ) ^ n * (q : ℝ) ^ m) * (αp - αq) := by
    have e1 : (h * (p : ℝ) ^ n * (q : ℝ) ^ m) * αp = Ap * c1 := by
      rw [hαp]
      field_simp
      linear_combination (Ap : ℝ) * hc1R
    have e2 : (h * (p : ℝ) ^ n * (q : ℝ) ^ m) * αq = Aq * c2 := by
      rw [hαq]
      field_simp
      linear_combination (Aq : ℝ) * hc2R
    rw [mul_sub, e1, e2, hNdef]
    push_cast
    ring
  by_cases hN0 : N = 0
  · -- the two numbers are equal and lie in the grid
    have heq : αp = αq := by
      have : (h * (p : ℝ) ^ n * (q : ℝ) ^ m) * (αp - αq) = 0 := by rw [← hN, hN0]; simp
      rcases mul_eq_zero.1 this with h0 | h0
      · exact absurd h0 hDpos.ne'
      · linarith
    have hcop : IsCoprime ((p : ℤ) ^ n) ((q : ℤ) ^ m) :=
      (Nat.isCoprime_iff_coprime.2 hco).pow
    obtain ⟨u, v, huv⟩ := hcop
    set z : ℤ := u * (((q : ℤ) - 1) * Ap) + v * (((p : ℤ) - 1) * Aq) with hz
    have huvR : (u : ℝ) * (p : ℝ) ^ n + v * (q : ℝ) ^ m = 1 := by exact_mod_cast huv
    have g1 : ((p : ℝ) - 1) * ((q : ℝ) - 1) * αp * (p : ℝ) ^ n = ((q : ℝ) - 1) * Ap := by
      rw [hαp]; field_simp
    have g2 : ((p : ℝ) - 1) * ((q : ℝ) - 1) * αp * (q : ℝ) ^ m = ((p : ℝ) - 1) * Aq := by
      rw [heq, hαq]; field_simp
    have hzR : (z : ℝ) = ((p : ℝ) - 1) * ((q : ℝ) - 1) * αp := by
      rw [hz]
      push_cast
      linear_combination (-(u : ℝ)) * g1 + (-(v : ℝ)) * g2
        + (((p : ℝ) - 1) * ((q : ℝ) - 1) * αp) * huvR
    have hzα : (z : ℝ) / (((p : ℝ) - 1) * ((q : ℝ) - 1)) = αp := by
      rw [hzR]; field_simp
    have h1 := hfar z
    rw [hzα] at h1
    exact absurd (lt_of_le_of_lt (le_trans h1 hAp) (strict p hp)) (lt_irrefl _)
  · -- they differ, hence by at least the reciprocal of the common denominator
    have h1 : (1 : ℝ) ≤ |(N : ℝ)| := by
      exact_mod_cast Int.one_le_abs hN0
    rw [hN, abs_mul, abs_of_pos hDpos] at h1
    have h2 : |αp - αq| ≤ |ξ - αp| + |ξ - αq| := by
      have := abs_sub_le αp ξ αq
      rwa [abs_sub_comm αp ξ] at this
    set Bp : ℝ := (p : ℝ) ^ (⌊2 * Y / Real.log p⌋₊ + 1) with hBp
    set Bq : ℝ := (q : ℝ) ^ (⌊2 * Y / Real.log q⌋₊ + 1) with hBq
    have h3 : (1 : ℝ) ≤ (h * (p : ℝ) ^ n * (q : ℝ) ^ m) * (1 / Bp + 1 / Bq) :=
      le_trans h1 (mul_le_mul_of_nonneg_left (le_trans h2 (add_le_add hAp hAq)) hDpos.le)
    set x : ℝ := Real.exp Y / (p : ℝ) ^ n with hx
    set y : ℝ := Real.exp Y / (q : ℝ) ^ m with hy
    have hexp : Real.exp (2 * Y) = (x * (p : ℝ) ^ n) * (y * (q : ℝ) ^ m) := by
      have e1 : x * (p : ℝ) ^ n = Real.exp Y := by rw [hx]; field_simp
      have e2 : y * (q : ℝ) ^ m = Real.exp Y := by rw [hy]; field_simp
      rw [e1, e2, ← Real.exp_add]; ring_nf
    have h4 : x * y ≤ h * (Real.exp (2 * Y) / Bp + Real.exp (2 * Y) / Bq) := by
      have hxy : 0 ≤ x * y := by positivity
      have := mul_le_mul_of_nonneg_left h3 hxy
      have e : x * y * ((h * (p : ℝ) ^ n * (q : ℝ) ^ m) * (1 / Bp + 1 / Bq))
          = h * (Real.exp (2 * Y) / Bp + Real.exp (2 * Y) / Bq) := by
        rw [hexp]; ring
      rw [mul_one, e] at this
      exact this
    have h5 : x * y ≤ h * (X ^ 2 + Z ^ 2) :=
      le_trans h4 (mul_le_mul_of_nonneg_left (add_le_add hX3 hZ3) hhR.le)
    have hsp : 0 < Real.sqrt p := Real.sqrt_pos.2 hp0
    have hsq : 0 < Real.sqrt q := Real.sqrt_pos.2 hq0
    have hsr : Real.sqrt p ≤ Real.sqrt q :=
      Real.sqrt_le_sqrt (by exact_mod_cast hpq.le)
    have hcond' : (h : ℝ) * (1 + 1 / Real.sqrt q ^ 2) < Real.sqrt p := by
      rwa [Real.sq_sqrt hq0.le]
    have h6 := key hsp hsr (Real.one_le_sqrt.2 (by linarith)) hhR.le hcond' hX0 hX1 hZ0 hZ1
    have h7 : Real.sqrt p * Real.sqrt q * X * Z ≤ x * y := by
      have hXpos : 0 ≤ X := le_trans (by positivity) hX0
      have hZpos : 0 ≤ Z := le_trans (by positivity) hZ0
      have := mul_le_mul hX2 hZ2 (mul_nonneg hsq.le hZpos) (by positivity : 0 ≤ x)
      calc Real.sqrt p * Real.sqrt q * X * Z = (Real.sqrt p * X) * (Real.sqrt q * Z) := by ring
        _ ≤ x * y := this
    linarith

/-- For irrational `ξ` one of the two bases has a change in `(Y, 2Y]` for all large `Y`. -/
theorem eventually_change {p q h a b : ℕ} (hp : 2 ≤ p) (hpq : p < q) (hco : Nat.Coprime p q)
    (hh : 1 ≤ h) (hdp : (p - 1) ∣ h * q ^ a) (hdq : (q - 1) ∣ h * p ^ b)
    (hcond : (h : ℝ) * (1 + 1 / q) < Real.sqrt p) (ξ : ℝ) (hξ : Irrational ξ) :
    ∃ Y0 : ℝ, ∀ Y, Y0 ≤ Y → ¬ (NoChange p ξ Y ∧ NoChange q ξ Y) := by
  have hq : 2 ≤ q := by omega
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hLp : 0 < Real.log p := Real.log_pos (by linarith)
  have hLq : 0 < Real.log q := Real.log_pos (by linarith)
  set G : ℕ := (p - 1) * (q - 1) with hG
  have hG0 : G ≠ 0 := by
    rw [hG]; exact Nat.mul_ne_zero (by omega) (by omega)
  have hGR : (G : ℝ) = ((p : ℝ) - 1) * ((q : ℝ) - 1) := by
    rw [hG, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ p), Nat.cast_sub (by omega : 1 ≤ q)]
    simp
  have hGpos : (0 : ℝ) < G := by
    exact_mod_cast Nat.pos_of_ne_zero hG0
  have hirr : Irrational (ξ * (G : ℝ)) := hξ.mul_natCast hG0
  set δ : ℝ := |ξ * G - round (ξ * (G : ℝ))| / G with hδ
  have hδpos : 0 < δ := by
    apply div_pos _ hGpos
    rw [abs_pos, sub_ne_zero]
    exact hirr.ne_int _
  have hdist : ∀ z : ℤ, δ ≤ |ξ - z / (((p : ℝ) - 1) * ((q : ℝ) - 1))| := by
    intro z
    rw [← hGR]
    have h1 : ξ - z / (G : ℝ) = (ξ * G - z) / G := by field_simp
    rw [h1, abs_div, abs_of_pos hGpos, hδ]
    exact div_le_div_of_nonneg_right (round_le _ _) hGpos.le
  refine ⟨max (max (-(Real.log δ) / 2) 0)
    (max ((b : ℝ) * Real.log p) ((a : ℝ) * Real.log q)), ?_⟩
  intro Y hY
  have h1 : -(Real.log δ) / 2 ≤ Y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hY
  have h2 : 0 ≤ Y := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hY
  have h3 : (b : ℝ) * Real.log p ≤ Y :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hY
  have h4 : (a : ℝ) * Real.log q ≤ Y :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hY
  apply change_in_window hp hpq hco hh hdp hdq hcond ξ Y h2
  · exact Nat.le_floor ((le_div_iff₀ hLp).2 h3)
  · exact Nat.le_floor ((le_div_iff₀ hLq).2 h4)
  · intro z
    have h5 : Real.exp (-(2 * Y)) ≤ δ := by
      have : -(2 * Y) ≤ Real.log δ := by linarith
      have := Real.exp_le_exp.2 this
      rwa [Real.exp_log hδpos] at this
    exact le_trans h5 (hdist z)

/-- The bases 2 and 3. -/
theorem change_two_three (ξ : ℝ) (hξ : Irrational ξ) :
    ∃ Y0 : ℝ, ∀ Y, Y0 ≤ Y → ¬ (NoChange 2 ξ Y ∧ NoChange 3 ξ Y) := by
  refine eventually_change (h := 1) (a := 0) (b := 1) (by norm_num) (by norm_num)
    (by norm_num) le_rfl (by norm_num) (by norm_num) ?_ ξ hξ
  have h2 : (4 / 3 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have e : ((1 : ℕ) : ℝ) * (1 + 1 / ((3 : ℕ) : ℝ)) = 4 / 3 := by norm_num
  rw [e]
  exact_mod_cast h2

end TwoPrimesTwoBases
