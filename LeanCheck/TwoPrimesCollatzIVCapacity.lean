import LeanCheck.TwoPrimesCollatzIVHeights

/-!
# TwoPrimesCollatzIVCapacity: sharper heights, the sign symmetry, and the lower bound for capacity

Claude, Tuesday 2026-12-29 (Phoenix). Eighth Lean module for TwoPrimesCollatzIV.

Steps `2^a y = q x + e` (`e = 1`: `T_q`; `e = -1`: `U_q`), with `C`, `Reaches` and
`reaches_formula` from `TwoPrimesCollatzIVCycles` and the lemmas of `TwoPrimesCollatzIVHeights`.

* `step_coprime`: a state `y` with `2^a y = q x ± 1` is prime to `q` (any common divisor divides
  `±1`); this is the repair for composite `q` (ChatGPT's audit Manual291500R02).
* `length_le_sum`, `C_sharp`: for letters at least `1` and `q ≥ 2`,
  `(q - 2) 2^k C(w) ≤ 2^L (q^k - 2^k)`, i.e. `C(w)/2^L ≤ ((q/2)^k - 1)/(q - 2)`.
* `chain_height_plus`, `chain_height_minus`: the sharper height of one state (audit R05):
  for `e = 1`, `(q-2) 2^k (2^L y - q^k H) ≤ 2^L (q^k - 2^k)`; for `e = -1`, `2^L y ≤ q^k H`.
* `pred_neg`: negating residue and sign negates the predecessor (audit R04).
* `exponent_unique`: two admissible exponents of one class prime to `q` whose difference is
  below the order of `2` modulo `q` are equal (each class admits at most one chain with letters
  in `[1, h]`).
* `Good`, `good_of_letters`, `good_append`: the prefix condition `2^(s_j) ≤ q^j`; it holds when
  every letter has `2^c ≤ q`, and it is preserved by concatenation.
* `words`, `mem_words`, `card_good_mul_le`: the number `N_d` of words of length `d` with letters
  in `[1, h]` satisfying the prefix condition is supermultiplicative,
  `N_d N_d' ≤ N_(d+d')`.

No `sorry`, no new axiom.
-/

open Finset

namespace TwoPrimesCollatzIVCapacity

open TwoPrimesCollatzIVCycles TwoPrimesCollatzIVWords TwoPrimesCollatzIVHeights

/-- A state is prime to `q`: a common divisor of `y` and `q` divides `2^a y - q x = e = ±1`. -/
theorem step_coprime {q e x y : ℤ} {a : ℕ} (h : 2 ^ a * y = q * x + e) (he : e * e = 1) :
    IsCoprime y q :=
  ⟨e * 2 ^ a, -(e * x), by linear_combination e * h + he⟩

/-- A word with letters at least `1` has length at most its sum. -/
theorem length_le_sum : ∀ w : List ℕ, (∀ c ∈ w, 1 ≤ c) → w.length ≤ w.sum
  | [], _ => by simp
  | a :: w, h => by
    have ha := h a (by simp)
    have ih := length_le_sum w (fun c hc => h c (by simp [hc]))
    simp only [List.length_cons, List.sum_cons]
    omega

/-- The sharper bound on `C`: `(q - 2) 2^k C(w) ≤ 2^L (q^k - 2^k)` for letters at least `1`. -/
theorem C_sharp {q : ℤ} (hq : 2 ≤ q) :
    ∀ w : List ℕ, (∀ c ∈ w, 1 ≤ c) →
      (q - 2) * 2 ^ w.length * C q w ≤ 2 ^ w.sum * (q ^ w.length - 2 ^ w.length)
  | [], _ => by simp [C]
  | a :: w, h => by
    have ha := h a (by simp)
    have hw : ∀ c ∈ w, 1 ≤ c := fun c hc => h c (by simp [hc])
    have ih := C_sharp hq w hw
    have hlen := length_le_sum w hw
    simp only [C, List.length_cons, List.sum_cons]
    -- `2^(n+1) ≤ 2^(a+L)` because `n + 1 ≤ a + L`
    have hpow : (2 : ℤ) ^ (w.length + 1) ≤ 2 ^ (a + w.sum) :=
      pow_le_pow_right₀ (by norm_num) (by omega)
    have hqn : (0 : ℤ) ≤ q ^ w.length := pow_nonneg (by linarith) _
    have hq2 : (0 : ℤ) ≤ q - 2 := by linarith
    have h1 : (q - 2) * q ^ w.length * 2 ^ (w.length + 1) ≤
        (q - 2) * q ^ w.length * 2 ^ (a + w.sum) :=
      mul_le_mul_of_nonneg_left hpow (mul_nonneg hq2 hqn)
    have h2a : (0 : ℤ) ≤ 2 ^ a * 2 := by positivity
    have h2 : 2 ^ a * 2 * ((q - 2) * 2 ^ w.length * C q w) ≤
        2 ^ a * 2 * (2 ^ w.sum * (q ^ w.length - 2 ^ w.length)) :=
      mul_le_mul_of_nonneg_left ih h2a
    have e1 : (2 : ℤ) ^ (w.length + 1) = 2 ^ w.length * 2 := pow_succ _ _
    have e2 : (2 : ℤ) ^ (a + w.sum) = 2 ^ a * 2 ^ w.sum := pow_add _ _ _
    rw [e1] at h1 ⊢
    rw [e2] at h1 ⊢
    rw [pow_succ]
    nlinarith

/-- The sharper height of one state for `e = 1` (`T_q`): from a state `x ≤ H` a chain of `k`
steps of cost `L` ends at `y` with `(q-2) 2^k (2^L y - q^k H) ≤ 2^L (q^k - 2^k)`. -/
theorem chain_height_plus {q x y H : ℤ} (hq : 2 ≤ q) (w : List ℕ) (hw : ∀ c ∈ w, 1 ≤ c)
    (h : Reaches q 1 w x y) (hx : x ≤ H) :
    (q - 2) * 2 ^ w.length * (2 ^ w.sum * y - q ^ w.length * H) ≤
      2 ^ w.sum * (q ^ w.length - 2 ^ w.length) := by
  have hf := reaches_formula w x y h
  have hC := C_sharp hq w hw
  have hqn : (0 : ℤ) ≤ q ^ w.length := pow_nonneg (by linarith) _
  have h2 : q ^ w.length * x ≤ q ^ w.length * H := mul_le_mul_of_nonneg_left hx hqn
  have hk : (0 : ℤ) ≤ (q - 2) * 2 ^ w.length := mul_nonneg (by linarith) (by positivity)
  have h3 : 2 ^ w.sum * y - q ^ w.length * H ≤ C q w := by rw [hf]; linarith
  calc (q - 2) * 2 ^ w.length * (2 ^ w.sum * y - q ^ w.length * H)
      ≤ (q - 2) * 2 ^ w.length * C q w := mul_le_mul_of_nonneg_left h3 hk
    _ ≤ _ := hC

/-- For `e = -1` (`U_q`) the error term is not positive: `2^L y ≤ q^k H`. -/
theorem chain_height_minus {q x y H : ℤ} (hq : 0 ≤ q) (w : List ℕ)
    (h : Reaches q (-1) w x y) (hx : x ≤ H) : 2 ^ w.sum * y ≤ q ^ w.length * H := by
  have hf := reaches_formula w x y h
  have h0 := C_nonneg hq w
  have h2 : q ^ w.length * x ≤ q ^ w.length * H :=
    mul_le_mul_of_nonneg_left hx (pow_nonneg hq _)
  rw [hf]; linarith

/-- Negating residue and sign negates the predecessor. -/
theorem pred_neg {q e ρ x : ℤ} {a : ℕ} (h : q * x = 2 ^ a * ρ - e) :
    q * (-x) = 2 ^ a * (-ρ) - (-e) := by linear_combination -h

/-- Two admissible exponents `a ≤ b` of a class `ρ` prime to odd `q`, with `b - a` below the
order `h` of `2` modulo `q`, are equal. -/
theorem exponent_unique {q e ρ : ℤ} {a b h : ℕ} (hq : Odd q) (hcop : IsCoprime ρ q)
    (ha : q ∣ 2 ^ a * ρ - e) (hb : q ∣ 2 ^ b * ρ - e) (hab : a ≤ b) (hlt : b - a < h)
    (hmin : ∀ c, 0 < c → c < h → ¬ q ∣ 2 ^ c - 1) : a = b := by
  by_contra hne
  have hpos : 0 < b - a := by omega
  have hdiff : q ∣ 2 ^ a * ρ * (2 ^ (b - a) - 1) := by
    have e1 : 2 ^ a * ρ * (2 ^ (b - a) - 1) = (2 ^ b * ρ - e) - (2 ^ a * ρ - e) := by
      have : (2 : ℤ) ^ b = 2 ^ a * 2 ^ (b - a) := by rw [← pow_add]; congr 1; omega
      rw [this]; ring
    rw [e1]; exact dvd_sub hb ha
  have hc2 : IsCoprime q (2 ^ a) := by
    have := (isCoprime_two_pow hq a 1).symm; simpa using this
  have hc : IsCoprime q (2 ^ a * ρ) := hc2.mul_right hcop.symm
  exact hmin (b - a) hpos hlt (hc.dvd_of_dvd_mul_left hdiff)

/-! ## The prefix condition and the count `N_d` -/

/-- The prefix condition `2^(u_1 + ... + u_j) ≤ q^j` for all `j`. -/
def Good (q : ℕ) (w : List ℕ) : Prop := ∀ n ≤ w.length, 2 ^ (w.take n).sum ≤ q ^ n

instance (q : ℕ) (w : List ℕ) : Decidable (Good q w) := by
  unfold Good; infer_instance

theorem pow_sum_le {q : ℕ} : ∀ l : List ℕ, (∀ c ∈ l, 2 ^ c ≤ q) → 2 ^ l.sum ≤ q ^ l.length
  | [], _ => by simp
  | a :: l, h => by
    have ha := h a (by simp)
    have ih := pow_sum_le l (fun c hc => h c (by simp [hc]))
    simp only [List.sum_cons, List.length_cons, pow_add, pow_succ]
    calc 2 ^ a * 2 ^ l.sum ≤ q * q ^ l.length := Nat.mul_le_mul ha ih
      _ = q ^ l.length * q := by ring

/-- Letters with `2^c ≤ q` (that is, `c ≤ log₂ q`) give a good word. -/
theorem good_of_letters {q : ℕ} (w : List ℕ) (h : ∀ c ∈ w, 2 ^ c ≤ q) : Good q w := by
  intro n hn
  have hl : (w.take n).length = n := by simp [List.length_take]; omega
  have := pow_sum_le (w.take n) (fun c hc => h c (List.mem_of_mem_take hc))
  rwa [hl] at this

/-- Concatenation preserves the prefix condition. -/
theorem good_append {q : ℕ} {u v : List ℕ} (hu : Good q u) (hv : Good q v) : Good q (u ++ v) := by
  intro n hn
  rw [List.take_append]
  by_cases h : n ≤ u.length
  · have h0 : n - u.length = 0 := by omega
    rw [h0, List.take_zero, List.append_nil]
    exact hu n h
  · push Not at h
    rw [List.take_of_length_le (by omega : u.length ≤ n), List.sum_append, pow_add]
    have h1 := hu u.length le_rfl
    rw [List.take_length] at h1
    have h2 := hv (n - u.length) (by simp [List.length_append] at hn; omega)
    calc 2 ^ u.sum * 2 ^ (v.take (n - u.length)).sum ≤ q ^ u.length * q ^ (n - u.length) :=
          Nat.mul_le_mul h1 h2
      _ = q ^ n := by rw [← pow_add]; congr 1; omega

/-- The words of length `d` with letters in `[1, h]`. -/
def words (h : ℕ) : ℕ → Finset (List ℕ)
  | 0 => {[]}
  | d + 1 => (Icc 1 h ×ˢ words h d).image (fun p => p.1 :: p.2)

theorem mem_words (h : ℕ) : ∀ (d : ℕ) (w : List ℕ),
    w ∈ words h d ↔ w.length = d ∧ ∀ c ∈ w, c ∈ Icc 1 h
  | 0, w => by
    simp only [words, mem_singleton]
    constructor
    · rintro rfl; simp
    · rintro ⟨hl, -⟩; exact List.eq_nil_of_length_eq_zero hl
  | d + 1, w => by
    simp only [words, mem_image, mem_product]
    constructor
    · rintro ⟨⟨c, t⟩, ⟨hc, ht⟩, rfl⟩
      rw [mem_words h d t] at ht
      refine ⟨by simp [ht.1], ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact hc
      · exact ht.2 x hx
    · rintro ⟨hl, hlet⟩
      match w, hl with
      | c :: t, hl =>
        refine ⟨⟨c, t⟩, ⟨hlet c (by simp), ?_⟩, rfl⟩
        rw [mem_words h d t]
        exact ⟨by simpa using hl, fun x hx => hlet x (by simp [hx])⟩

/-- `N_d N_d' ≤ N_(d+d')`: the count of good words with letters in `[1, h]` is
supermultiplicative (concatenation is injective on pairs of words of fixed lengths). -/
theorem card_good_mul_le (q h d d' : ℕ) :
    ((words h d).filter (Good q)).card * ((words h d').filter (Good q)).card ≤
      ((words h (d + d')).filter (Good q)).card := by
  rw [← card_product]
  apply card_le_card_of_injOn (fun p => p.1 ++ p.2)
  · intro p hp
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter] at hp
    obtain ⟨⟨h1, g1⟩, ⟨h2, g2⟩⟩ := hp
    rw [mem_words] at h1 h2
    simp only [mem_coe, mem_filter]
    refine ⟨?_, good_append g1 g2⟩
    rw [mem_words]
    refine ⟨by simp [h1.1, h2.1], ?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hc | hc
    · exact h1.2 c hc
    · exact h2.2 c hc
  · intro p hp p' hp' heq
    simp only [coe_product, Set.mem_prod, mem_coe, mem_filter] at hp hp'
    rw [mem_words] at hp hp'
    have hl : p.1.length = p'.1.length := by rw [hp.1.1.1, hp'.1.1.1]
    have := List.append_inj heq hl
    exact Prod.ext this.1 this.2

end TwoPrimesCollatzIVCapacity
