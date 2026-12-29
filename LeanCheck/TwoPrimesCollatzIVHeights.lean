import LeanCheck.TwoPrimesCollatzIVWords

/-!
# TwoPrimesCollatzIVHeights: realization of suffix classes, heights of predecessor chains

Claude, Tuesday 2026-12-29 (Phoenix). Seventh Lean module for TwoPrimesCollatzIV.

Steps `2^a y = q x + e` (`e = 1`: `T_q`; `e = -1`: `U_q`; odd `q`), as in the modules
`TwoPrimesCollatzIVCycles` and `TwoPrimesCollatzIVWords`, whose `Reaches`, `C`,
`reaches_formula`, `isCoprime_two_pow`, `range_bound` and `suffix_dvd_two` are reused.

* `const_exponent_iter`, `const_exponent`: on a periodic orbit with one exponent `a ≥ 1` all
  states are equal (Proposition `prop:spacinggcd` (i)).
* `not_two_pow_succ_dvd_sub`: steps with exponents `a < b` from `x`, `x'` to odd `y` give
  `2^(a+1) ∤ x - x'` (the valuation `v_2(g) ≤ m_0` of `prop:spacinggcd` (iii)).
* `odd_dvd_two_pow_sub_one`: an odd divisor of `2^a - 2^b` (`b ≤ a`) divides `2^(a-b) - 1`
  (the step to `2^D - 1` in `prop:spacinggcd` (iv)).
* `suffix_packing`: odd states reached by one word, sorted, are spaced by `2 q^k`.
* `exponent_le`, `height_le`, `u3_class_two`, `t3_class_one`: a step into `y` from a state at
  most `H` has `2^a ≤ q H + e`, and `2^(a_0) y ≤ q H + e` for every `a_0 ≤ a`; for `U_3` a state
  `y ≡ 2 (mod 3)` has `4 y ≤ 3 H - 1`, for `T_3` a state `y ≡ 1 (mod 3)` has `4 y ≤ 3 H + 1`.
* `suffix_realize`: the necessary residue of the suffix class is sufficient: an odd positive
  `y` with `q^k ∣ 2^L y - e C(w)` is reached by the word `w` from an odd positive state.
* `C_nonneg`, `C_le`, `chain_height`, `forward_height`: `0 ≤ C(w) ≤ q^k 2^L` for `q ≥ 2`, so a
  chain of `k` steps of cost `L` from a state at most `H` ends at `y` with
  `2^L y ≤ q^k (H + 2^L)`, and a chain from `y` to a state at most `H` has
  `q^k y ≤ 2^L (H + q^k)`.
* `pred_class_inj`, `pred_class_surj`: for a fixed exponent `a`, the predecessor map
  `ρ ↦ (2^a ρ - e)/q` is a bijection from the classes modulo `q^(d+1)` with
  `q ∣ 2^a ρ - e` onto the classes modulo `q^d` (the averaging step of the capacity bound).

The statements are those of ChatGPT's audits Hourly291220R05 and R06 (29 December 2026),
re-derived and generalized, together with the parts of Proposition `prop:spacinggcd` and of
the capacity bound that were proved by hand. No `sorry`, no new axiom.
-/

open Finset

namespace TwoPrimesCollatzIVHeights

open TwoPrimesCollatzIVCycles TwoPrimesCollatzIVWords

/-! ## Proposition `prop:spacinggcd`: the parts by hand in the sixth module -/

/-- With one exponent `a`, differences of states are multiplied by `q / 2^a` at each step. -/
theorem const_exponent_iter {q e : ℤ} (x : ℕ → ℤ) (a : ℕ)
    (hstep : ∀ i, 2 ^ a * x (i + 1) = q * x i + e) (i j : ℕ) :
    ∀ n, 2 ^ (a * n) * (x (i + n) - x (j + n)) = q ^ n * (x i - x j)
  | 0 => by simp
  | n + 1 => by
    have ih := const_exponent_iter x a hstep i j n
    have h1 := hstep (i + n)
    have h2 := hstep (j + n)
    have e1 : (2 : ℤ) ^ (a * (n + 1)) = 2 ^ (a * n) * 2 ^ a := by
      rw [mul_add, mul_one, pow_add]
    rw [e1, pow_succ, show i + (n + 1) = i + n + 1 by omega,
      show j + (n + 1) = j + n + 1 by omega]
    linear_combination 2 ^ (a * n) * (h1 - h2) + q * ih

/-- (i) A periodic orbit whose steps all have the same exponent `a ≥ 1` is constant. -/
theorem const_exponent {q e : ℤ} (hq : Odd q) (x : ℕ → ℤ) (a A : ℕ) (ha : 1 ≤ a) (hA : 1 ≤ A)
    (hstep : ∀ i, 2 ^ a * x (i + 1) = q * x i + e) (hper : ∀ i, x (i + A) = x i) (i j : ℕ) :
    x i = x j := by
  have h := const_exponent_iter x a hstep i j A
  rw [hper i, hper j] at h
  have hne : (2 : ℤ) ^ (a * A) - q ^ A ≠ 0 := by
    intro h0
    have hev : Even ((2 : ℤ) ^ (a * A)) :=
      Int.even_pow.mpr ⟨even_two, (Nat.mul_pos (by omega) (by omega)).ne'⟩
    have hod : Odd (q ^ A) := hq.pow
    have h2 : (2 : ℤ) ^ (a * A) = q ^ A := by linarith
    rw [h2] at hev
    exact absurd hev (Int.not_even_iff_odd.mpr hod)
  have h3 : ((2 : ℤ) ^ (a * A) - q ^ A) * (x i - x j) = 0 := by linear_combination h
  rcases mul_eq_zero.mp h3 with h4 | h4
  · exact absurd h4 hne
  · linarith

/-- (iii) Steps with exponents `a < b` from `x` and `x'`, the first to an odd state, give
`2^(a+1) ∤ x - x'`; with `a = m_0` this is `v_2(g) ≤ m_0`. -/
theorem not_two_pow_succ_dvd_sub {q e x y x' y' : ℤ} {a b : ℕ} (hab : a < b) (hy : Odd y)
    (h : 2 ^ a * y = q * x + e) (h' : 2 ^ b * y' = q * x' + e) :
    ¬ (2 : ℤ) ^ (a + 1) ∣ x - x' := by
  rintro ⟨t, ht⟩
  obtain ⟨c, rfl⟩ : ∃ c, b = a + 1 + c := ⟨b - a - 1, by omega⟩
  obtain ⟨k, hk⟩ := hy
  have h2a : (2 : ℤ) ^ a ≠ 0 := pow_ne_zero _ two_ne_zero
  have hb : (2 : ℤ) ^ (a + 1 + c) = 2 ^ a * 2 ^ (c + 1) := by
    rw [← pow_add]; congr 1; omega
  rw [hb] at h'
  have hs : (2 : ℤ) ^ (a + 1) = 2 ^ a * 2 := pow_succ 2 a
  rw [hs] at ht
  have key : (2 : ℤ) ^ a * (y - 2 ^ (c + 1) * y' - 2 * q * t) = 0 := by
    linear_combination h - h' + q * ht
  have key2 : y - 2 ^ (c + 1) * y' - 2 * q * t = 0 := by
    rcases mul_eq_zero.mp key with h3 | h3
    · exact absurd h3 h2a
    · exact h3
  have h5 : (2 : ℤ) ∣ 1 := ⟨2 ^ c * y' + q * t - k, by
    rw [pow_succ] at key2; linear_combination key2 - hk⟩
  omega

/-- (iv) An odd divisor of `2^a - 2^b`, `b ≤ a`, divides `2^(a-b) - 1`. -/
theorem odd_dvd_two_pow_sub_one {g : ℤ} {a b : ℕ} (hg : Odd g) (hba : b ≤ a)
    (h : g ∣ 2 ^ a - 2 ^ b) : g ∣ 2 ^ (a - b) - 1 := by
  have e1 : (2 : ℤ) ^ a - 2 ^ b = 2 ^ b * (2 ^ (a - b) - 1) := by
    rw [mul_sub, ← pow_add, Nat.add_sub_of_le hba, mul_one]
  rw [e1] at h
  have hc : IsCoprime g (2 ^ b) := by simpa using (isCoprime_two_pow hg b 1).symm
  exact hc.dvd_of_dvd_mul_left h

/-! ## Lemma `lem:suffixclass`: the packing -/

/-- Odd states `s i` reached by one word `w`, sorted, satisfy `s i ≥ s 0 + i * 2 q^k`. -/
theorem suffix_packing {q e : ℤ} (hq : Odd q) (hqpos : 0 < q) (w : List ℕ) (m : ℕ)
    (t s : ℕ → ℤ) (hr : ∀ i, Reaches q e w (t i) (s i)) (hodd : ∀ i, Odd (s i))
    (hmono : ∀ i, i + 1 < m → s i < s (i + 1)) :
    ∀ i, i < m → s 0 + i * (2 * q ^ w.length) ≤ s i :=
  range_bound (2 * q ^ w.length) (mul_pos two_pos (pow_pos hqpos _)) m s hmono
    (fun i j => suffix_dvd_two hq w (hr i) (hr j) (hodd i) (hodd j))

/-! ## Heights of one step (Lemma `lem:descents`, audit Hourly291220R06) -/

/-- Every exponent of a step into `y ≥ 1` from a state `x ≤ H` has `2^a ≤ q H + e`. -/
theorem exponent_le {q e x y H : ℤ} {a : ℕ} (hq : 0 ≤ q) (hy : 1 ≤ y) (hx : x ≤ H)
    (h : 2 ^ a * y = q * x + e) : (2 : ℤ) ^ a ≤ q * H + e := by
  have h1 : (2 : ℤ) ^ a ≤ 2 ^ a * y := le_mul_of_one_le_right (by positivity) hy
  have h2 : q * x ≤ q * H := mul_le_mul_of_nonneg_left hx hq
  linarith

/-- A step into `y ≥ 0` from `x ≤ H` with exponent `a ≥ a_0` gives `2^(a_0) y ≤ q H + e`. -/
theorem height_le {q e x y H : ℤ} {a a0 : ℕ} (hq : 0 ≤ q) (hy : 0 ≤ y) (hx : x ≤ H)
    (ha : a0 ≤ a) (h : 2 ^ a * y = q * x + e) : (2 : ℤ) ^ a0 * y ≤ q * H + e := by
  have h1 : (2 : ℤ) ^ a0 * y ≤ 2 ^ a * y :=
    mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) ha) hy
  have h2 : q * x ≤ q * H := mul_le_mul_of_nonneg_left hx hq
  linarith

/-- `U_3`: a state `y ≡ 2 (mod 3)` with a predecessor `x ≤ H` has `4 y ≤ 3 H - 1`. -/
theorem u3_class_two {x y H : ℤ} {a : ℕ} (ha : 1 ≤ a) (hy : 0 ≤ y) (hy3 : y % 3 = 2)
    (hx : x ≤ H) (h : 2 ^ a * y = 3 * x - 1) : 4 * y ≤ 3 * H - 1 := by
  have ha2 : 2 ≤ a := by
    by_contra hc
    have h1 : a = 1 := by omega
    subst h1
    rw [pow_one] at h
    omega
  have := height_le (q := 3) (e := -1) (a0 := 2) (by norm_num) hy hx ha2
    (by linear_combination h)
  linarith

/-- `T_3`: a state `y ≡ 1 (mod 3)` with a predecessor `x ≤ H` has `4 y ≤ 3 H + 1`. -/
theorem t3_class_one {x y H : ℤ} {a : ℕ} (ha : 1 ≤ a) (hy : 0 ≤ y) (hy3 : y % 3 = 1)
    (hx : x ≤ H) (h : 2 ^ a * y = 3 * x + 1) : 4 * y ≤ 3 * H + 1 := by
  have ha2 : 2 ≤ a := by
    by_contra hc
    have h1 : a = 1 := by omega
    subst h1
    rw [pow_one] at h
    omega
  have := height_le (q := 3) (e := 1) (a0 := 2) (by norm_num) hy hx ha2 h
  linarith

/-! ## Realization of suffix classes (audit Hourly291220R05) -/

/-- The residue of Lemma `lem:suffixclass` is also sufficient: an odd positive `y` with
`q^k ∣ 2^L y - e C(w)` (`k = |w|`, `L = ∑ w`, all letters at least `1`) is reached by the
word `w` from an odd positive state. -/
theorem suffix_realize {q e : ℤ} (hq : Odd q) (hqpos : 0 < q) (he : Odd e) (he1 : e ≤ 1)
    {y : ℤ} (hy : Odd y) (hy0 : 0 < y) :
    ∀ (w : List ℕ), (∀ c ∈ w, 1 ≤ c) → q ^ w.length ∣ 2 ^ w.sum * y - e * C q w →
      ∃ x, Odd x ∧ 0 < x ∧ Reaches q e w x y
  | [], _, _ => ⟨y, hy, hy0, by simp [Reaches]⟩
  | a :: w, hpos, hdvd => by
    have hposw : ∀ c ∈ w, 1 ≤ c := fun c hc => hpos c (by simp [hc])
    have ha : 1 ≤ a := hpos a (by simp)
    have hq0 : q ≠ 0 := by omega
    have hform : 2 ^ (a :: w).sum * y - e * C q (a :: w)
        = 2 ^ a * (2 ^ w.sum * y - e * C q w) - e * q ^ w.length := by
      simp only [List.sum_cons, C, pow_add]; ring
    have hdvd2 : q ^ w.length * q ∣ 2 ^ a * (2 ^ w.sum * y - e * C q w) - e * q ^ w.length := by
      have hlen : (a :: w).length = w.length + 1 := rfl
      rw [← pow_succ, ← hlen, ← hform]; exact hdvd
    have hX : q ^ w.length ∣ 2 ^ w.sum * y - e * C q w := by
      have h1 : q ^ w.length ∣ 2 ^ a * (2 ^ w.sum * y - e * C q w) := by
        have h2 : q ^ w.length ∣ 2 ^ a * (2 ^ w.sum * y - e * C q w) - e * q ^ w.length :=
          dvd_trans (dvd_mul_right _ _) hdvd2
        have h3 : q ^ w.length ∣ e * q ^ w.length := dvd_mul_left _ _
        simpa using dvd_add h2 h3
      exact (isCoprime_two_pow hq a w.length).symm.dvd_of_dvd_mul_left h1
    obtain ⟨z, hz, hz0, hr⟩ := suffix_realize hq hqpos he he1 hy hy0 w hposw hX
    have hf := reaches_formula w z y hr
    have hdvd3 : q ^ w.length * q ∣ q ^ w.length * (2 ^ a * z - e) := by
      have h4 : 2 ^ a * (2 ^ w.sum * y - e * C q w) - e * q ^ w.length
          = q ^ w.length * (2 ^ a * z - e) := by rw [hf]; ring
      rw [h4] at hdvd2; exact hdvd2
    obtain ⟨x, hx⟩ := (mul_dvd_mul_iff_left (pow_ne_zero _ hq0)).mp hdvd3
    refine ⟨x, ?_, ?_, z, hz, by linarith, hr⟩
    · have hodd : Odd (q * x) := by
        rw [← hx]
        exact ((Int.even_pow.mpr ⟨even_two, by omega⟩).mul_right z).sub_odd he
      exact (Int.odd_mul.mp hodd).2
    · have h2 : (2 : ℤ) ≤ 2 ^ a := by
        calc (2 : ℤ) = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
      have h5 : (2 : ℤ) ≤ 2 ^ a * z := by nlinarith
      have hqx : 0 < q * x := by linarith
      by_contra hc
      have hx0 : x ≤ 0 := not_lt.mp hc
      nlinarith

/-! ## Heights of chains (the capacity bound) -/

theorem C_nonneg {q : ℤ} (hq : 0 ≤ q) : ∀ w : List ℕ, 0 ≤ C q w
  | [] => by simp [C]
  | a :: w => by
    simp only [C]
    exact add_nonneg (pow_nonneg hq _) (mul_nonneg (by positivity) (C_nonneg hq w))

/-- `C(w) ≤ q^k 2^L` for `q ≥ 2`. -/
theorem C_le {q : ℤ} (hq : 2 ≤ q) : ∀ w : List ℕ, C q w ≤ q ^ w.length * 2 ^ w.sum
  | [] => by simp [C]
  | a :: w => by
    simp only [C, List.length_cons, List.sum_cons, pow_succ, pow_add]
    have ih := C_le hq w
    have h1 : (1 : ℤ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
    have h2 : (1 : ℤ) ≤ 2 ^ w.sum := one_le_pow₀ (by norm_num)
    have h3 : (0 : ℤ) ≤ q ^ w.length := pow_nonneg (by linarith) _
    have h4 : 2 ^ a * C q w ≤ 2 ^ a * (q ^ w.length * 2 ^ w.sum) :=
      mul_le_mul_of_nonneg_left ih (by positivity)
    have h6 : (1 : ℤ) ≤ 2 ^ a * 2 ^ w.sum := by nlinarith
    have h5 : 1 + 2 ^ a * 2 ^ w.sum ≤ q * (2 ^ a * 2 ^ w.sum) := by nlinarith
    have h7 : q ^ w.length * (1 + 2 ^ a * 2 ^ w.sum) ≤ q ^ w.length * (q * (2 ^ a * 2 ^ w.sum)) :=
      mul_le_mul_of_nonneg_left h5 h3
    nlinarith

/-- A chain of `k` steps of cost `L` from a state `x ≤ H` ends at `y` with
`2^L y ≤ q^k (H + 2^L)`, i.e. `y ≤ q^k H / 2^L + q^k`. -/
theorem chain_height {q e x y H : ℤ} (hq : 2 ≤ q) (he : e ≤ 1) (w : List ℕ)
    (h : Reaches q e w x y) (hx : x ≤ H) : 2 ^ w.sum * y ≤ q ^ w.length * (H + 2 ^ w.sum) := by
  have hf := reaches_formula w x y h
  have h1 := C_le hq w
  have h0 := C_nonneg (by linarith : (0 : ℤ) ≤ q) w
  have h2 : q ^ w.length * x ≤ q ^ w.length * H :=
    mul_le_mul_of_nonneg_left hx (pow_nonneg (by linarith) _)
  have h3 : e * C q w ≤ C q w := by nlinarith
  rw [hf, mul_add]
  linarith

/-- A chain of `k` steps of cost `L` from `y` to a state `z ≤ H` has `q^k y ≤ 2^L (H + q^k)`. -/
theorem forward_height {q e y z H : ℤ} (hq : 2 ≤ q) (he : -1 ≤ e) (w : List ℕ)
    (h : Reaches q e w y z) (hz : z ≤ H) : q ^ w.length * y ≤ 2 ^ w.sum * (H + q ^ w.length) := by
  have hf := reaches_formula w y z h
  have h1 := C_le hq w
  have h0 := C_nonneg (by linarith : (0 : ℤ) ≤ q) w
  have h2 : 2 ^ w.sum * z ≤ 2 ^ w.sum * H := mul_le_mul_of_nonneg_left hz (by positivity)
  have h3 : -(e * C q w) ≤ C q w := by nlinarith
  rw [mul_add]
  nlinarith

/-- The predecessor map on classes is injective: `q x = 2^a ρ - e`, `q x' = 2^a ρ' - e` and
`x ≡ x' (mod q^d)` give `ρ ≡ ρ' (mod q^(d+1))`. -/
theorem pred_class_inj {q e ρ ρ' x x' : ℤ} {a d : ℕ} (hq : Odd q)
    (h : q * x = 2 ^ a * ρ - e) (h' : q * x' = 2 ^ a * ρ' - e) (hd : q ^ d ∣ x - x') :
    q ^ (d + 1) ∣ ρ - ρ' := by
  have h1 : q ^ (d + 1) ∣ 2 ^ a * (ρ - ρ') := by
    have e1 : 2 ^ a * (ρ - ρ') = q * (x - x') := by linear_combination h' - h
    rw [e1, pow_succ']
    exact mul_dvd_mul_left q hd
  exact (isCoprime_two_pow hq a (d + 1)).symm.dvd_of_dvd_mul_left h1

/-- The predecessor map on classes is surjective: every class `r` modulo `q^d` is
`(2^a ρ - e)/q` for some `ρ`. -/
theorem pred_class_surj {q e : ℤ} (hq : Odd q) (a d : ℕ) (r : ℤ) :
    ∃ ρ x, q * x = 2 ^ a * ρ - e ∧ q ^ d ∣ x - r := by
  obtain ⟨u, v, huv⟩ := isCoprime_two_pow hq a (d + 1)
  rw [pow_succ] at huv
  refine ⟨u * (q * r + e), r - v * q ^ d * (q * r + e), ?_, ?_⟩
  · linear_combination (-(q * r + e)) * huv
  · exact ⟨-(v * (q * r + e)), by ring⟩

end TwoPrimesCollatzIVHeights
