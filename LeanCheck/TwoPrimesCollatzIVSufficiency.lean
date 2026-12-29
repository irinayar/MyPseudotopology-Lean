import Mathlib
import LeanCheck.TwoPrimesCollatzIVSmallPeriods

/-!
# TwoPrimesCollatzIVSufficiency: the hand-proved facts of Question 1 of TwoPrimesCollatzIV

Claude, Monday 2026-12-28 (Phoenix). Fourth Lean module for TwoPrimesCollatzIV.

A cycle of `T_q` (`e = 1`) or `U_q` (`e = -1`) is `2^(a_i) x_(i+1) = q x_i + e`.

* `K`, `shift_identity`, `sum_shift`: the constants `C_i` of the word read from position `i`
  (by the recursion of Lemma `lem:wordrun`) satisfy the shift identity
  `2^(a_i) C_(i+1) + q^A = q C_i + 2^L`.
* `sufficiency`: the general sufficiency lemma of Question 2 ("A general sufficiency lemma"):
  for odd `q > 0`, `e = ±1`, a word of positive exponents with period `A`, `D = e (2^L - q^A) > 0`
  and `D ∣ C_0`, the numbers `x_i = C_i / D` are positive odd integers satisfying the cycle
  equations, periodic with period `A`.
* `constant_word`: at `q = 2^m - e` the constant word `a_i = m` has `D = C_0`.
* `two_pow_odd_inj`, `states_determine`, `distinct_of_primitive`: the states determine the word,
  so a primitive word (no shift `0 < t < A` fixes it) gives distinct states.
* `two_cycle_dvd`, `two_cycle_gap`: Question 1, "The divisibility alone already suffices":
  `d ∣ q + 2^a` forces `d ∣ q + 2^b` and `d ∣ 2^(b-a) - 1`.
* `d_mod_eight`, `prime_class`, `class_seven_count`, `class_seven_parity`: Question 1, "Which
  primes can divide `d`": every prime factor of `d` is `1` or `7` modulo `8`, `d ≡ 7` (for `T`)
  or `1` (for `U`) modulo `8`, and so the number of prime factors `≡ 7 (mod 8)`, with
  multiplicity, is odd for `T` and even for `U`.
* `divisible_length_plus`, `divisible_length_minus`, `not_dvd_length_plus`,
  `not_dvd_length_minus`: if `A ∣ L`, the window of Lemma 2.1 of SC pins `q` to `2^(L/A) ∓ 1`,
  so every cycle is the fixed point `1`; a cycle with a state other than `1` has `A ∤ L`.
* `two_pow_residue`, `prime_class_square`: for a prime `l ≠ 2` dividing `2^L - q^A` with
  `gcd(L, A) = 1`, the number `2` is an `A`-th power modulo `l`; for `A = 2` (odd `L`),
  `l ≡ 1` or `7 (mod 8)`. No divisibility hypothesis on the word is needed.

No `sorry`, no new axiom.
-/

open Finset

namespace TwoPrimesCollatzIVSufficiency

/-- `K q s n = ∑_(j<n) q^(n-1-j) 2^(s_0+...+s_(j-1))`, by the recursion of Lemma `lem:wordrun`. -/
def K (q : ℤ) (s : ℕ → ℕ) : ℕ → ℤ
  | 0 => 0
  | n + 1 => q * K q s n + 2 ^ (∑ k ∈ range n, s k)

/-- The shift identity, in additive form. -/
theorem shift_identity (q : ℤ) (s : ℕ → ℕ) (n : ℕ) :
    2 ^ s 0 * K q (fun k => s (k + 1)) n + q ^ n = q * K q s n + 2 ^ (∑ k ∈ range n, s k) := by
  induction n with
  | zero => simp [K]
  | succ n ih =>
    simp only [K]
    rw [sum_range_succ' s n]
    linear_combination q * ih

/-- A word of period `A` has the same sum over every window of length `A`. -/
theorem sum_shift (a : ℕ → ℕ) (A : ℕ) (hper : ∀ i, a (i + A) = a i) (i : ℕ) :
    ∑ k ∈ range A, a (i + k) = ∑ k ∈ range A, a k := by
  induction i with
  | zero => simp
  | succ i ih =>
    have h1 := sum_range_succ (fun k => a (i + k)) A
    have h2 := sum_range_succ' (fun k => a (i + k)) A
    simp only [add_zero] at h1 h2
    rw [hper] at h1
    have h3 : ∑ k ∈ range A, a (i + 1 + k) = ∑ k ∈ range A, a (i + (k + 1)) :=
      sum_congr rfl fun k _ => by rw [Nat.add_right_comm, Nat.add_assoc]
    rw [h3]
    omega

lemma K_odd_pos (q : ℤ) (s : ℕ → ℕ) (hs : ∀ k, 1 ≤ s k) (hq : Odd q) (hq0 : 0 < q) (n : ℕ) :
    Odd (K q s (n + 1)) ∧ 0 < K q s (n + 1) := by
  induction n with
  | zero => simp [K]
  | succ n ih =>
    have hsum : n + 1 ≤ ∑ k ∈ range (n + 1), s k := by
      have := sum_le_sum fun k (_ : k ∈ range (n + 1)) => hs k
      simpa using this
    have hev : Even ((2 : ℤ) ^ (∑ k ∈ range (n + 1), s k)) :=
      (Int.even_pow).mpr ⟨even_two, by omega⟩
    refine ⟨?_, ?_⟩
    · change Odd (q * K q s (n + 1) + 2 ^ (∑ k ∈ range (n + 1), s k))
      exact (hq.mul ih.1).add_even hev
    · change 0 < q * K q s (n + 1) + 2 ^ (∑ k ∈ range (n + 1), s k)
      have := mul_pos hq0 ih.2
      positivity

lemma odd_isCoprime_two_pow {D : ℤ} (hD : Odd D) (n : ℕ) : IsCoprime D (2 ^ n) := by
  apply IsCoprime.pow_right
  obtain ⟨k, rfl⟩ := hD
  exact ⟨1, -k, by ring⟩

/-- The general sufficiency lemma. -/
theorem sufficiency (q e : ℤ) (a : ℕ → ℕ) (A : ℕ) (hA : 0 < A) (hq : Odd q) (hq0 : 0 < q)
    (he : e = 1 ∨ e = -1) (ha : ∀ i, 1 ≤ a i) (hper : ∀ i, a (i + A) = a i)
    (hD : 0 < e * (2 ^ (∑ k ∈ range A, a k) - q ^ A))
    (hdvd : e * (2 ^ (∑ k ∈ range A, a k) - q ^ A) ∣ K q a A) :
    ∃ x : ℕ → ℤ, (∀ i, 0 < x i) ∧ (∀ i, Odd (x i)) ∧ (∀ i, x (i + A) = x i) ∧
      (∀ i, 2 ^ a i * x (i + 1) = q * x i + e) ∧
      (∀ i, e * (2 ^ (∑ k ∈ range A, a k) - q ^ A) * x i = K q (fun k => a (i + k)) A) := by
  set L := ∑ k ∈ range A, a k with hL
  set D := e * (2 ^ L - q ^ A) with hDdef
  set C : ℕ → ℤ := fun i => K q (fun k => a (i + k)) A with hC
  have heD : e * D = 2 ^ L - q ^ A := by
    rcases he with rfl | rfl <;> simp [hDdef]
  -- the shift identity for the word read from position `i`
  have hshift : ∀ i, 2 ^ a i * C (i + 1) = q * C i + e * D := by
    intro i
    have h := shift_identity q (fun k => a (i + k)) A
    have hf : (fun k => a (i + (k + 1))) = fun k => a (i + 1 + k) := by
      funext k; rw [Nat.add_right_comm, Nat.add_assoc]
    simp only [add_zero, hf] at h
    rw [sum_shift a A hper i] at h
    simp only [hC, heD]
    linear_combination h
  -- `D` is odd
  have hLpos : 1 ≤ L := by
    have := sum_le_sum fun k (_ : k ∈ range A) => ha k
    simp at this; omega
  have hDodd : Odd D := by
    have h1 : Even ((2 : ℤ) ^ L) := (Int.even_pow).mpr ⟨even_two, by omega⟩
    have h2 : Odd (q ^ A) := hq.pow
    have h3 : Odd ((2 : ℤ) ^ L - q ^ A) := h1.sub_odd h2
    have h4 : Odd e := by rcases he with rfl | rfl <;> decide
    exact h4.mul h3
  -- divisibility propagates
  have hdiv : ∀ i, D ∣ C i := by
    intro i
    induction i with
    | zero => simpa [hC] using hdvd
    | succ i ih =>
      have h1 : D ∣ 2 ^ a i * C (i + 1) := by
        rw [hshift i]; exact dvd_add (dvd_mul_of_dvd_right ih q) (dvd_mul_left D e)
      exact (odd_isCoprime_two_pow hDodd (a i)).dvd_of_dvd_mul_left h1
  have hD0 : D ≠ 0 := ne_of_gt hD
  refine ⟨fun i => C i / D, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have hx : D * (C i / D) = C i := Int.mul_ediv_cancel' (hdiv i)
    have hCpos : 0 < C i := by
      have := (K_odd_pos q (fun k => a (i + k)) (fun k => ha _) hq hq0 (A - 1)).2
      rwa [show A - 1 + 1 = A by omega] at this
    by_contra hneg
    have hle : C i / D ≤ 0 := not_lt.mp hneg
    nlinarith
  · intro i
    have hx : D * (C i / D) = C i := Int.mul_ediv_cancel' (hdiv i)
    have hCodd : Odd (C i) := by
      have := (K_odd_pos q (fun k => a (i + k)) (fun k => ha _) hq hq0 (A - 1)).1
      rwa [show A - 1 + 1 = A by omega] at this
    rw [← hx] at hCodd
    exact (Int.odd_mul.mp hCodd).2
  · intro i
    change C (i + A) / D = C i / D
    have : C (i + A) = C i := by
      simp only [hC]; congr 1; funext k
      rw [show i + A + k = i + k + A by omega, hper]
    rw [this]
  · intro i
    apply mul_left_cancel₀ hD0
    have hx0 : D * (C i / D) = C i := Int.mul_ediv_cancel' (hdiv i)
    have hx1 : D * (C (i + 1) / D) = C (i + 1) := Int.mul_ediv_cancel' (hdiv (i + 1))
    change D * (2 ^ a i * (C (i + 1) / D)) = D * (q * (C i / D) + e)
    linear_combination (2 : ℤ) ^ a i * hx1 - q * hx0 + hshift i
  · intro i
    exact Int.mul_ediv_cancel' (hdiv i)

/-- The constant word `a_i = m` at `q = 2^m - e`: `D = C_0`, so the word is divisible
(its cycle is the fixed point `1`). -/
theorem constant_word (q e : ℤ) (m A : ℕ) (he : e = 1 ∨ e = -1) (hq : (2 : ℤ) ^ m = q + e) :
    e * (2 ^ (∑ _k ∈ range A, m) - q ^ A) = K q (fun _ => m) A := by
  have h := shift_identity q (fun _ => m) A
  simp only at h
  rw [hq] at h
  rcases he with rfl | rfl
  · linear_combination -h
  · linear_combination h

/-- `2^a y = 2^b z` with `y`, `z` odd forces `a = b` and `y = z`. -/
theorem two_pow_odd_inj {a b : ℕ} {y z : ℤ} (hy : Odd y) (hz : Odd z)
    (h : 2 ^ a * y = 2 ^ b * z) : a = b ∧ y = z := by
  rcases lt_trichotomy a b with hab | rfl | hab
  · exfalso
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have h' : 2 ^ a * y = 2 ^ a * (2 * (2 ^ c * z)) := by rw [h]; ring
    have h2 := mul_left_cancel₀ (pow_ne_zero a (two_ne_zero : (2 : ℤ) ≠ 0)) h'
    exact (Int.not_even_iff_odd.mpr hy) ⟨2 ^ c * z, by rw [h2]; ring⟩
  · exact ⟨rfl, mul_left_cancel₀ (pow_ne_zero a (two_ne_zero : (2 : ℤ) ≠ 0)) h⟩
  · exfalso
    obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_lt hab
    have h' : 2 ^ b * z = 2 ^ b * (2 * (2 ^ c * y)) := by rw [← h]; ring
    have h2 := mul_left_cancel₀ (pow_ne_zero b (two_ne_zero : (2 : ℤ) ≠ 0)) h'
    exact (Int.not_even_iff_odd.mpr hz) ⟨2 ^ c * y, by rw [h2]; ring⟩

/-- Odd states determine the word: equal states have equal futures. -/
theorem states_determine (q e : ℤ) (a : ℕ → ℕ) (x : ℕ → ℤ) (hodd : ∀ i, Odd (x i))
    (hcyc : ∀ i, 2 ^ a i * x (i + 1) = q * x i + e) {i j : ℕ} (hij : x i = x j) :
    ∀ k, x (i + k) = x (j + k) ∧ a (i + k) = a (j + k) := by
  have step : ∀ m n, x m = x n → a m = a n ∧ x (m + 1) = x (n + 1) := by
    intro m n h
    apply two_pow_odd_inj (hodd _) (hodd _)
    rw [hcyc m, hcyc n, h]
  have hx : ∀ k, x (i + k) = x (j + k) := by
    intro k
    induction k with
    | zero => simpa using hij
    | succ k ih => simpa [Nat.add_assoc] using (step _ _ ih).2
  intro k
  exact ⟨hx k, (step _ _ (hx k)).1⟩

/-- A primitive word (no shift `0 < t < A` fixes it) gives distinct states. -/
theorem distinct_of_primitive (q e : ℤ) (a : ℕ → ℕ) (x : ℕ → ℤ) (A : ℕ)
    (hper : ∀ i, a (i + A) = a i) (hodd : ∀ i, Odd (x i))
    (hcyc : ∀ i, 2 ^ a i * x (i + 1) = q * x i + e)
    (hprim : ∀ t, 0 < t → t < A → ∃ k, a (k + t) ≠ a k) :
    ∀ i j, i < j → j < A → x i ≠ x j := by
  intro i j hij hjA hx
  obtain ⟨k, hk⟩ := hprim (j - i) (by omega) (by omega)
  have h := (states_determine q e a x hodd hcyc hx (k + (A - i))).2
  rw [show i + (k + (A - i)) = k + A by omega,
    show j + (k + (A - i)) = (k + (j - i)) + A by omega, hper, hper] at h
  exact hk h.symm

/-- For `A = 2` the constant is `q + 2^(a_0)`. -/
example (q : ℤ) (a : ℕ → ℕ) : K q a 2 = q + 2 ^ a 0 := by simp [K]

/-- Period two: `d ∣ q + 2^a` gives `d ∣ 2^b - 2^a` and `d ∣ q + 2^b`. -/
theorem two_cycle_dvd (q e d : ℤ) (a b : ℕ) (he : e = 1 ∨ e = -1)
    (hd : d = e * (2 ^ (a + b) - q ^ 2)) (hodd : Odd d) (hdvd : d ∣ q + 2 ^ a) :
    d ∣ 2 ^ b - 2 ^ a ∧ d ∣ q + 2 ^ b := by
  have hed : e * d = 2 ^ (a + b) - q ^ 2 := by rcases he with rfl | rfl <;> simp [hd]
  have h1 : d ∣ 2 ^ a * (2 ^ b - 2 ^ a) := by
    have : (2 : ℤ) ^ a * (2 ^ b - 2 ^ a) = e * d + (q - 2 ^ a) * (q + 2 ^ a) := by
      rw [hed]; ring
    rw [this]
    exact dvd_add (dvd_mul_left d e) (dvd_mul_of_dvd_right hdvd _)
  have h2 : d ∣ 2 ^ b - 2 ^ a := (odd_isCoprime_two_pow hodd a).dvd_of_dvd_mul_left h1
  refine ⟨h2, ?_⟩
  have : q + 2 ^ b = (q + 2 ^ a) + (2 ^ b - 2 ^ a) := by ring
  rw [this]; exact dvd_add hdvd h2

/-- Period two, with `b = a + g`: `d ∣ 2^g - 1`. -/
theorem two_cycle_gap (q e d : ℤ) (a g : ℕ) (he : e = 1 ∨ e = -1)
    (hd : d = e * (2 ^ (a + (a + g)) - q ^ 2)) (hodd : Odd d) (hdvd : d ∣ q + 2 ^ a) :
    d ∣ 2 ^ g - 1 := by
  have h := (two_cycle_dvd q e d a (a + g) he hd hodd hdvd).1
  have : (2 : ℤ) ^ (a + g) - 2 ^ a = 2 ^ a * (2 ^ g - 1) := by ring
  rw [this] at h
  exact (odd_isCoprime_two_pow hodd a).dvd_of_dvd_mul_left h

/-- `d ≡ 7 (mod 8)` for `T` and `d ≡ 1 (mod 8)` for `U`, when `a + b ≥ 3` and `q` is odd. -/
theorem d_mod_eight (q : ℤ) (a b : ℕ) (hq : Odd q) (hab : 3 ≤ a + b) :
    (2 ^ (a + b) - q ^ 2) % 8 = 7 ∧ (q ^ 2 - 2 ^ (a + b)) % 8 = 1 := by
  obtain ⟨m, hm⟩ : ∃ m, a + b = m + 3 := ⟨a + b - 3, by omega⟩
  rw [hm]
  obtain ⟨r, rfl⟩ := hq
  rcases Int.even_or_odd r with ⟨s, rfl⟩ | ⟨s, rfl⟩
  · have h1 : (2 : ℤ) ^ (m + 3) - (2 * (s + s) + 1) ^ 2
        = 8 * (2 ^ m - 2 * s ^ 2 - s - 1) + 7 := by ring
    have h2 : (2 * (s + s) + 1) ^ 2 - (2 : ℤ) ^ (m + 3)
        = 8 * (2 * s ^ 2 + s - 2 ^ m) + 1 := by ring
    rw [h1, h2]; omega
  · have h1 : (2 : ℤ) ^ (m + 3) - (2 * (2 * s + 1) + 1) ^ 2
        = 8 * (2 ^ m - 2 * s ^ 2 - 3 * s - 2) + 7 := by ring
    have h2 : (2 * (2 * s + 1) + 1) ^ 2 - (2 : ℤ) ^ (m + 3)
        = 8 * (2 * s ^ 2 + 3 * s + 1 - 2 ^ m) + 1 := by ring
    rw [h1, h2]; omega

/-- A prime dividing `2^g - 1` with `g` odd is `1` or `7` modulo `8`
(then `2` is a square modulo the prime). -/
theorem prime_class (l : ℕ) [hl : Fact l.Prime] (h2 : l ≠ 2) (g : ℕ) (hg : Odd g)
    (hdvd : (l : ℤ) ∣ 2 ^ g - 1) : l % 8 = 1 ∨ l % 8 = 7 := by
  have hz : ((2 : ZMod l)) ^ g = 1 := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 ^ g - 1) l).mpr hdvd
    push_cast at this
    exact sub_eq_zero.mp this
  obtain ⟨m, rfl⟩ := hg
  have hsq : IsSquare (2 : ZMod l) := ⟨2 ^ (m + 1), by
    calc (2 : ZMod l) = 2 * 2 ^ (2 * m + 1) := by rw [hz, mul_one]
      _ = 2 ^ (m + 1) * 2 ^ (m + 1) := by ring⟩
  exact (ZMod.exists_sq_eq_two_iff h2).mp hsq

/-- If every prime factor of `d` is `1` or `7` modulo `8`, then `d ≡ 7^N (mod 8)`, where `N` is
the number of prime factors `≡ 7 (mod 8)` counted with multiplicity. -/
theorem class_seven_count (d : ℕ) (hd : d ≠ 0)
    (hcls : ∀ p ∈ d.primeFactors, p % 8 = 1 ∨ p % 8 = 7) :
    (d : ZMod 8) = 7 ^ (∑ p ∈ d.primeFactors.filter (fun p => p % 8 = 7), d.factorization p) := by
  conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hd]
  rw [Nat.prod_factorization_eq_prod_primeFactors, Nat.cast_prod, ← prod_pow_eq_pow_sum,
    prod_filter]
  refine prod_congr rfl fun p hp => ?_
  have hp8 : ((p : ℕ) : ZMod 8) = ((p % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod p 8).symm
  rcases hcls p hp with h | h
  · rw [ite_eq_right (by omega), Nat.cast_pow, hp8, h]; simp
  · rw [ite_eq_left h, Nat.cast_pow, hp8, h]; rfl

/-- The parity of the number of class-7 prime factors: odd when `d ≡ 7`, even when `d ≡ 1`. -/
theorem class_seven_parity (d : ℕ) (hd : d ≠ 0)
    (hcls : ∀ p ∈ d.primeFactors, p % 8 = 1 ∨ p % 8 = 7) :
    (d % 8 = 7 → Odd (∑ p ∈ d.primeFactors.filter (fun p => p % 8 = 7), d.factorization p)) ∧
    (d % 8 = 1 → Even (∑ p ∈ d.primeFactors.filter (fun p => p % 8 = 7), d.factorization p)) := by
  have h := class_seven_count d hd hcls
  set N := ∑ p ∈ d.primeFactors.filter (fun p => p % 8 = 7), d.factorization p
  have hd8 : (d : ZMod 8) = ((d % 8 : ℕ) : ZMod 8) := (ZMod.natCast_mod d 8).symm
  have h49 : (7 : ZMod 8) ^ 2 = 1 := by decide
  constructor
  · intro h7
    rcases Nat.even_or_odd N with ⟨k, hk⟩ | hodd
    · exfalso
      rw [hk, ← two_mul, pow_mul, h49, one_pow, hd8, h7] at h
      exact absurd h (by decide)
    · exact hodd
  · intro h1
    rcases Nat.even_or_odd N with heven | ⟨k, hk⟩
    · exact heven
    · exfalso
      rw [hk, pow_succ, pow_mul, h49, one_pow, one_mul, hd8, h1] at h
      exact absurd h (by decide)

section DivisibleLength

open TwoPrimesCollatzIVSmallPeriods

variable {q A : ℕ} {x a : ℕ → ℕ}

/-- `T_q`: if `A ∣ L`, the window forces `2^(L/A) = q + 1`, so every state is `1`. -/
theorem divisible_length_plus (hA : 0 < A) (hq : 1 ≤ q) (hx : ∀ i < A, 1 ≤ x i)
    (hper : x A = x 0) (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) = q * x i + 1)
    (hdvd : A ∣ ∑ i ∈ range A, a i) : ∀ i < A, x i = 1 := by
  obtain ⟨m, hm⟩ := hdvd
  have hw := window_plus hA hq hx hper hcyc
  rw [hm, pow_mul'] at hw
  have h1 : q < 2 ^ m := (Nat.pow_lt_pow_iff_left (by omega)).mp hw.1
  have h2 : 2 ^ m ≤ q + 1 := (Nat.pow_le_pow_iff_left (by omega)).mp hw.2
  apply endpoint_plus hx hper hcyc
  rw [hm, pow_mul', show 2 ^ m = q + 1 by omega]

/-- `U_q` with `q = p + 1`: if `A ∣ L`, the window forces `2^(L/A) = p = q - 1`. -/
theorem divisible_length_minus {p : ℕ} (hA : 0 < A) (hp : 1 ≤ p) (hx : ∀ i < A, 1 ≤ x i)
    (hper : x A = x 0) (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) + 1 = (p + 1) * x i)
    (hdvd : A ∣ ∑ i ∈ range A, a i) : ∀ i < A, x i = 1 := by
  obtain ⟨m, hm⟩ := hdvd
  have hw := window_minus hA hp hx hper hcyc
  rw [hm, pow_mul'] at hw
  have h1 : p ≤ 2 ^ m := (Nat.pow_le_pow_iff_left (by omega)).mp hw.1
  have h2 : 2 ^ m < p + 1 := (Nat.pow_lt_pow_iff_left (by omega)).mp hw.2
  apply endpoint_minus hx hper hcyc hp
  rw [hm, pow_mul', show 2 ^ m = p by omega]

/-- A cycle of `T_q` with a state other than `1` has `A ∤ L`. -/
theorem not_dvd_length_plus (hA : 0 < A) (hq : 1 ≤ q) (hx : ∀ i < A, 1 ≤ x i)
    (hper : x A = x 0) (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) = q * x i + 1)
    (hne : ∃ i < A, x i ≠ 1) : ¬ A ∣ ∑ i ∈ range A, a i := fun hdvd => by
  obtain ⟨i, hi, hxi⟩ := hne
  exact hxi (divisible_length_plus hA hq hx hper hcyc hdvd i hi)

/-- A cycle of `U_q` (`q = p + 1`) with a state other than `1` has `A ∤ L`. -/
theorem not_dvd_length_minus {p : ℕ} (hA : 0 < A) (hp : 1 ≤ p) (hx : ∀ i < A, 1 ≤ x i)
    (hper : x A = x 0) (hcyc : ∀ i < A, 2 ^ a i * x (i + 1) + 1 = (p + 1) * x i)
    (hne : ∃ i < A, x i ≠ 1) : ¬ A ∣ ∑ i ∈ range A, a i := fun hdvd => by
  obtain ⟨i, hi, hxi⟩ := hne
  exact hxi (divisible_length_minus hA hp hx hper hcyc hdvd i hi)

end DivisibleLength

/-- If a prime `l ≠ 2` divides `2^L - q^A` and `gcd(L, A) = 1`, then `2` is an `A`-th power
modulo `l`. -/
theorem two_pow_residue (l : ℕ) [Fact l.Prime] (hl2 : l ≠ 2) (q : ℤ) (L A : ℕ)
    (hcop : Nat.Coprime L A) (hdvd : (l : ℤ) ∣ 2 ^ L - q ^ A) :
    ∃ y : ZMod l, y ^ A = 2 := by
  have h2 : (2 : ZMod l) ≠ 0 := by
    intro h
    have h' : ((2 : ℕ) : ZMod l) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at h'
    exact hl2 ((Nat.prime_dvd_prime_iff_eq (Fact.out) Nat.prime_two).mp h')
  have hL : (2 : ZMod l) ^ L = (q : ZMod l) ^ A := by
    have := (ZMod.intCast_zmod_eq_zero_iff_dvd (2 ^ L - q ^ A) l).mpr hdvd
    push_cast at this
    exact sub_eq_zero.mp this
  have hb : (L : ℤ) * Nat.gcdA L A + A * Nat.gcdB L A = 1 := by
    have := Nat.gcd_eq_gcd_ab L A
    rw [Nat.Coprime.gcd_eq_one hcop] at this
    push_cast at this
    linarith
  set s := Nat.gcdA L A
  set t := Nat.gcdB L A
  refine ⟨(q : ZMod l) ^ s * 2 ^ t, ?_⟩
  rw [← zpow_natCast]
  calc ((q : ZMod l) ^ s * 2 ^ t) ^ (A : ℤ) = (q : ZMod l) ^ ((A : ℤ) * s) * 2 ^ ((A : ℤ) * t) := by
        rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm s, mul_comm t]
    _ = ((q : ZMod l) ^ (A : ℤ)) ^ s * 2 ^ ((A : ℤ) * t) := by rw [zpow_mul]
    _ = ((2 : ZMod l) ^ (L : ℤ)) ^ s * 2 ^ ((A : ℤ) * t) := by
        rw [zpow_natCast, zpow_natCast, hL]
    _ = 2 ^ ((L : ℤ) * s + (A : ℤ) * t) := by rw [← zpow_mul, zpow_add₀ h2]
    _ = 2 := by rw [hb, zpow_one]

/-- `A = 2`: every prime factor `l ≠ 2` of `2^L - q^2` with `L` odd is `1` or `7` modulo `8`,
for every integer `q` (no cycle hypothesis). -/
theorem prime_class_square (l : ℕ) [Fact l.Prime] (hl2 : l ≠ 2) (q : ℤ) (L : ℕ) (hL : Odd L)
    (hdvd : (l : ℤ) ∣ 2 ^ L - q ^ 2) : l % 8 = 1 ∨ l % 8 = 7 := by
  have hcop : Nat.Coprime L 2 := by
    rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
    have := Nat.odd_iff.mp hL
    omega
  obtain ⟨y, hy⟩ := two_pow_residue l hl2 q L 2 hcop hdvd
  exact (ZMod.exists_sq_eq_two_iff hl2).mp ⟨y, by rw [← hy, sq]⟩

end TwoPrimesCollatzIVSufficiency
