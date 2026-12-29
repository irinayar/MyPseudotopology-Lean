import LeanCheck.TwoPrimesCollatzIVCycles

/-!
# TwoPrimesCollatzIVWords: local constraints on the halving words of cycles of `T_q`, `U_q`

Claude, Tuesday 2026-12-29 (Phoenix). Sixth Lean module for TwoPrimesCollatzIV.

Steps `2^a y = q x + e` (`e = 1`: `T_q`; `e = -1`: `U_q`; odd `q`), as in the module
`TwoPrimesCollatzIVCycles`, whose `Reaches`, `C`, `reaches_formula`, `isCoprime_two_pow`
and `two_pow_succ_dvd_of_even` are reused.

* `suffix_dvd`, `suffix_dvd_two`, `suffix_residue`: two states reached by the same word
  `w` of length `k` and cost `L` are congruent modulo `q^k` (modulo `2 q^k` when odd), and
  `2^L y ≡ e C(w) (mod q^k)`: the last `k` exponents determine the class modulo `q^k`.
* `two_pow_dvd_sub`, `cycle_two_pow_dvd`: if both steps have exponent at least `m`, then
  `2^m ∣ x - x'`; on a cycle all states are congruent modulo `2^(min a_i)`.
* `common_dvd`: a common divisor of `x` and `y = (q x + e)/2^a` divides `e`.
* `dvd_two_pow_sub`, `cycle_dvd_two_pow_sub`: a common divisor `g` of all state differences,
  coprime to the states, divides `2^(a_i) - 2^(a_j)` for every pair of exponents.
* `ascent_lt`, `descent_gt`: between positive states a strict ascent has `2^a < q`, a strict
  descent `q < 2^a`.
* `descent_count`: exponents at least `1`, at most `r` on ascents, at least `r+1` on the `D`
  descents and at most `u` everywhere give `A + r D ≤ L` and `L + r D ≤ r A + u D`.
* `midpoint_identity`: `2^s y = q^r x + e P`, `2^s x = q^r y + e Q` give
  `(2^s + q^r)(y - x) = e (P - Q)`.

The statements are those of ChatGPT's audits Manual290039R05, Hourly290101R19,
Hourly290202R08 and Hourly290308R07--R08 (29 December 2026), re-derived and, for the suffix
classes, extended from two to every number of exponents. No `sorry`, no new axiom.
-/

open Finset

namespace TwoPrimesCollatzIVWords

open TwoPrimesCollatzIVCycles

/-- Suffix classes: two states reached by the same word `w` are congruent modulo
`q ^ |w|`. -/
theorem suffix_dvd {q e : ℤ} (hq : Odd q) (w : List ℕ) {x y x' y' : ℤ}
    (hx : Reaches q e w x x') (hy : Reaches q e w y y') :
    q ^ w.length ∣ x' - y' := by
  have h1 := reaches_formula w x x' hx
  have h2 := reaches_formula w y y' hy
  have h3 : q ^ w.length ∣ 2 ^ w.sum * (x' - y') := by
    have : 2 ^ w.sum * (x' - y') = q ^ w.length * (x - y) := by linear_combination h1 - h2
    rw [this]; exact dvd_mul_right _ _
  exact (isCoprime_two_pow hq w.sum w.length).symm.dvd_of_dvd_mul_left h3

/-- The same, modulo `2 q ^ |w|`, when the two end states are odd. -/
theorem suffix_dvd_two {q e : ℤ} (hq : Odd q) (w : List ℕ) {x y x' y' : ℤ}
    (hx : Reaches q e w x x') (hy : Reaches q e w y y') (hx' : Odd x') (hy' : Odd y') :
    2 * q ^ w.length ∣ x' - y' := by
  have h2 : (2 : ℤ) ∣ x' - y' := even_iff_two_dvd.mp (hx'.sub_odd hy')
  have hc : IsCoprime (2 : ℤ) (q ^ w.length) := by
    simpa using isCoprime_two_pow hq 1 w.length
  exact hc.mul_dvd h2 (suffix_dvd hq w hx hy)

/-- The residue of the end state: `2^L y ≡ e C(w) (mod q^k)`. -/
theorem suffix_residue {q e : ℤ} (w : List ℕ) {x y : ℤ} (h : Reaches q e w x y) :
    q ^ w.length ∣ 2 ^ w.sum * y - e * C q w := by
  have h1 := reaches_formula w x y h
  exact ⟨x, by linear_combination h1⟩

/-- If both steps have exponent at least `m`, then `2^m ∣ x - x'`. -/
theorem two_pow_dvd_sub {q e x y x' y' : ℤ} {a b m : ℕ} (hq : Odd q)
    (h : 2 ^ a * y = q * x + e) (h' : 2 ^ b * y' = q * x' + e) (ha : m ≤ a) (hb : m ≤ b) :
    (2 : ℤ) ^ m ∣ x - x' := by
  have h3 : (2 : ℤ) ^ m ∣ q ^ 1 * (x - x') := by
    have : q ^ 1 * (x - x') = 2 ^ a * y - 2 ^ b * y' := by linear_combination h' - h
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_left (pow_dvd_pow 2 ha) _)
      (dvd_mul_of_dvd_left (pow_dvd_pow 2 hb) _)
  exact (isCoprime_two_pow hq m 1).dvd_of_dvd_mul_left h3

/-- On a cycle (or any orbit) all states are congruent modulo `2^m`, `m` a lower bound for
every exponent. -/
theorem cycle_two_pow_dvd {q e : ℤ} (hq : Odd q) (x : ℕ → ℤ) (a : ℕ → ℕ) (m : ℕ)
    (hstep : ∀ i, 2 ^ a i * x (i + 1) = q * x i + e) (hm : ∀ i, m ≤ a i) (i j : ℕ) :
    (2 : ℤ) ^ m ∣ x i - x j :=
  two_pow_dvd_sub hq (hstep i) (hstep j) (hm i) (hm j)

/-- A common divisor of a state and the next state divides `e`. -/
theorem common_dvd {q e x y d : ℤ} {a : ℕ} (h : 2 ^ a * y = q * x + e) (hx : d ∣ x)
    (hy : d ∣ y) : d ∣ e := by
  have : e = 2 ^ a * y - q * x := by linear_combination -h
  rw [this]
  exact dvd_sub (dvd_mul_of_dvd_right hy _) (dvd_mul_of_dvd_right hx _)

/-- A common divisor `g` of `x - x'` and `y - y'`, coprime to `y`, divides `2^a - 2^b`. -/
theorem dvd_two_pow_sub {q e x y x' y' g : ℤ} {a b : ℕ}
    (h : 2 ^ a * y = q * x + e) (h' : 2 ^ b * y' = q * x' + e)
    (hx : g ∣ x - x') (hy : g ∣ y - y') (hcop : IsCoprime g y) :
    g ∣ 2 ^ a - 2 ^ b := by
  have h3 : g ∣ (2 ^ a - 2 ^ b) * y := by
    have : (2 ^ a - 2 ^ b) * y = q * (x - x') - 2 ^ b * (y - y') := by
      linear_combination h - h'
    rw [this]
    exact dvd_sub (dvd_mul_of_dvd_right hx _) (dvd_mul_of_dvd_right hy _)
  exact hcop.dvd_of_dvd_mul_right h3

/-- On a cycle: if `g` divides every difference of states and is coprime to every state,
then `g ∣ 2^(a_i) - 2^(a_j)` for all `i`, `j`. -/
theorem cycle_dvd_two_pow_sub {q e g : ℤ} (x : ℕ → ℤ) (a : ℕ → ℕ)
    (hstep : ∀ i, 2 ^ a i * x (i + 1) = q * x i + e) (hg : ∀ i j, g ∣ x i - x j)
    (hcop : ∀ i, IsCoprime g (x i)) (i j : ℕ) :
    g ∣ 2 ^ a i - 2 ^ a j :=
  dvd_two_pow_sub (hstep i) (hstep j) (hg i j) (hg (i + 1) (j + 1)) (hcop (i + 1))

/-- A strict ascent `x < y` with `2^a y = q x + e`, `a ≥ 1`, `x ≥ 1`, `e ≤ 1` has
`2^a < q`. -/
theorem ascent_lt {q e x y : ℤ} {a : ℕ} (ha : 1 ≤ a) (hx : 1 ≤ x) (hxy : x < y)
    (he : e ≤ 1) (h : 2 ^ a * y = q * x + e) : (2 : ℤ) ^ a < q := by
  have h2 : (2 : ℤ) ≤ 2 ^ a := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  by_contra hc
  have hc' : q ≤ 2 ^ a := not_lt.mp hc
  have hqx : q * x ≤ 2 ^ a * x := mul_le_mul_of_nonneg_right hc' (by linarith)
  have hy : 2 ^ a * (x + 1) ≤ 2 ^ a * y := mul_le_mul_of_nonneg_left hxy (by linarith)
  linarith

/-- A strict descent `y < x` with `2^a y = q x + e`, `a ≥ 1`, `y ≥ 1`, `e ≥ -1` has
`q < 2^a`. -/
theorem descent_gt {q e x y : ℤ} {a : ℕ} (ha : 1 ≤ a) (hy1 : 1 ≤ y) (hyx : y < x)
    (he : -1 ≤ e) (h : 2 ^ a * y = q * x + e) : q < (2 : ℤ) ^ a := by
  have h2 : (2 : ℤ) ≤ 2 ^ a := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ a := pow_le_pow_right₀ (by norm_num) ha
  by_contra hc
  have hc' : 2 ^ a ≤ q := not_lt.mp hc
  have hqx : 2 ^ a * x ≤ q * x := mul_le_mul_of_nonneg_right hc' (by linarith)
  have hx : 2 ^ a * (y + 1) ≤ 2 ^ a * x := mul_le_mul_of_nonneg_left hyx (by linarith)
  linarith

/-- Counting descents: exponents at least `1`, at most `r` off the descent set, at least
`r + 1` on it, and at most `u` everywhere, give `A + r D ≤ L` and `L + r D ≤ r A + u D`
(`L = ∑ a_i`, `D` the number of descents). -/
theorem descent_count (A r u : ℕ) (a : ℕ → ℕ) (desc : ℕ → Prop) [DecidablePred desc]
    (h1 : ∀ i ∈ range A, 1 ≤ a i) (hd : ∀ i ∈ range A, desc i → r + 1 ≤ a i)
    (hn : ∀ i ∈ range A, ¬ desc i → a i ≤ r) (hu : ∀ i ∈ range A, a i ≤ u) :
    A + r * ((range A).filter desc).card ≤ ∑ i ∈ range A, a i ∧
      ∑ i ∈ range A, a i + r * ((range A).filter desc).card
        ≤ r * A + u * ((range A).filter desc).card := by
  set D := ((range A).filter desc).card
  set N := ((range A).filter (fun i => ¬ desc i)).card
  have hcard : D + N = A := by
    have := card_filter_add_card_filter_not (s := range A) (p := desc)
    simpa [D, N] using this
  have hsplit := (sum_filter_add_sum_filter_not (range A) desc a).symm
  have lD : D * (r + 1) ≤ ∑ i ∈ (range A).filter desc, a i := by
    have := card_nsmul_le_sum ((range A).filter desc) a (r + 1)
      (fun i hi => hd i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
    simpa [D, smul_eq_mul] using this
  have lN : N * 1 ≤ ∑ i ∈ (range A).filter (fun i => ¬ desc i), a i := by
    have := card_nsmul_le_sum ((range A).filter (fun i => ¬ desc i)) a 1
      (fun i hi => h1 i (mem_filter.mp hi).1)
    simpa [N, smul_eq_mul] using this
  have uD : ∑ i ∈ (range A).filter desc, a i ≤ D * u := by
    have := sum_le_card_nsmul ((range A).filter desc) a u
      (fun i hi => hu i (mem_filter.mp hi).1)
    simpa [D, smul_eq_mul] using this
  have uN : ∑ i ∈ (range A).filter (fun i => ¬ desc i), a i ≤ N * r := by
    have := sum_le_card_nsmul ((range A).filter (fun i => ¬ desc i)) a r
      (fun i hi => hn i (mem_filter.mp hi).1 (mem_filter.mp hi).2)
    simpa [N, smul_eq_mul] using this
  constructor
  · rw [hsplit]; nlinarith [hcard, lD, lN]
  · rw [hsplit]; nlinarith [hcard, uD, uN]

/-- The midpoint identity for two halves with the same halving total `s`. -/
theorem midpoint_identity {q e x y P Q : ℤ} {r s : ℕ}
    (h1 : 2 ^ s * y = q ^ r * x + e * P) (h2 : 2 ^ s * x = q ^ r * y + e * Q) :
    (2 ^ s + q ^ r) * (y - x) = e * (P - Q) := by
  linear_combination h1 - h2

/-- Hence, for distinct odd `x`, `y`, the number `e (P - Q)` is a nonzero multiple of
`2 (2^s + q^r)`. -/
theorem midpoint_dvd {q e x y P Q : ℤ} {r s : ℕ}
    (h1 : 2 ^ s * y = q ^ r * x + e * P) (h2 : 2 ^ s * x = q ^ r * y + e * Q)
    (hx : Odd x) (hy : Odd y) :
    2 * (2 ^ s + q ^ r) ∣ e * (P - Q) := by
  rw [← midpoint_identity h1 h2]
  obtain ⟨t, ht⟩ := even_iff_two_dvd.mp (hy.sub_odd hx)
  exact ⟨t, by rw [ht]; ring⟩

end TwoPrimesCollatzIVWords
