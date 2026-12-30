import LeanCheck.TwoPrimesCollatzIVCapacity

/-!
# TwoPrimesCollatzIVEntropy: the decoding number of a word and the cycle lemma

Claude, Tuesday 2026-12-29 (Phoenix). Ninth Lean module for TwoPrimesCollatzIV.

The integer steps of the entropy lower bound for the capacity constants `c_d(q)`.

* `Nr`: the decoding number of a word, written last letter first: `Nr [a] = 1`,
  `Nr (a :: l) = q^(length l) + 2^a * Nr l`. For the word `u_1 … u_d` (list `[u_d, …, u_1]`) it is
  `N = Σ_i q^(i-1) 2^(u_(i+1) + … + u_d)`.
* `Nr_odd`: for odd `q` the decoding number of a nonempty word with letters at least `1` is odd.
* `pow_two_mul_odd_inj`: `2^a x = 2^b y` with `x`, `y` odd forces `a = b` and `x = y`.
* `Nr_inj`: two nonempty words with letters at least `1`, of the same length and the same sum,
  with the same decoding number, are equal.
* `card_residue_le`: at most `X / M + 1` numbers `n ≤ X` lie in one class modulo `M > 0`.
* `cycle_lemma`: every list of naturals of length `m` and sum `t` has a rotation whose prefix sums
  satisfy `m * s_r ≤ r * t` for all `r ≤ m`.

No `sorry`, no new axiom.
-/

open Finset

namespace TwoPrimesCollatzIVEntropy

/-- The decoding number, last letter first. -/
def Nr (q : ℕ) : List ℕ → ℕ
  | [] => 0
  | [_] => 1
  | a :: b :: l => q ^ (l.length + 1) + 2 ^ a * Nr q (b :: l)

theorem Nr_cons_cons (q a b : ℕ) (l : List ℕ) :
    Nr q (a :: b :: l) = q ^ (l.length + 1) + 2 ^ a * Nr q (b :: l) := rfl

/-- For odd `q` the decoding number of a nonempty word with letters at least `1` is odd. -/
theorem Nr_odd {q : ℕ} (hq : Odd q) : ∀ (a : ℕ) (l : List ℕ), (∀ c ∈ a :: l, 1 ≤ c) →
    Odd (Nr q (a :: l))
  | _, [], _ => by simp [Nr]
  | a, b :: l, h => by
    rw [Nr_cons_cons]
    have ha : 1 ≤ a := h a (by simp)
    have hev : Even (2 ^ a * Nr q (b :: l)) :=
      Even.mul_right (Nat.even_pow.mpr ⟨even_two, by omega⟩) _
    exact hq.pow.add_even hev

theorem pow_two_mul_odd_le {a b x y : ℕ} (hx : Odd x) (h : 2 ^ a * x = 2 ^ b * y) (hab : a ≤ b) :
    a = b := by
  by_contra hne
  obtain ⟨k, rfl⟩ : ∃ k, b = a + (k + 1) := ⟨b - a - 1, by omega⟩
  have h2 : x = 2 ^ (k + 1) * y := by
    have : 2 ^ a * x = 2 ^ a * (2 ^ (k + 1) * y) := by rw [h, pow_add, mul_assoc]
    exact Nat.eq_of_mul_eq_mul_left (by positivity) this
  have hev : Even x := by
    rw [h2]; exact Even.mul_right (Nat.even_pow.mpr ⟨even_two, by omega⟩) _
  exact (Nat.not_even_iff_odd.mpr hx) hev

/-- `2^a x = 2^b y` with `x`, `y` odd forces `a = b` and `x = y`. -/
theorem pow_two_mul_odd_inj {a b x y : ℕ} (hx : Odd x) (hy : Odd y)
    (h : 2 ^ a * x = 2 ^ b * y) : a = b ∧ x = y := by
  have hab : a = b := by
    rcases le_total a b with hle | hle
    · exact pow_two_mul_odd_le hx h hle
    · exact (pow_two_mul_odd_le hy h.symm hle).symm
  subst hab
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (by positivity) h⟩

/-- Decoding: two nonempty words with letters at least `1`, of equal length and equal sum,
with equal decoding numbers, are equal. -/
theorem Nr_inj {q : ℕ} (hq : Odd q) : ∀ (l l' : List ℕ), l ≠ [] → l.length = l'.length →
    l.sum = l'.sum → (∀ c ∈ l, 1 ≤ c) → (∀ c ∈ l', 1 ≤ c) → Nr q l = Nr q l' → l = l'
  | [], _, h, _, _, _, _, _ => absurd rfl h
  | [a], [a'], _, _, hs, _, _, _ => by
    simp only [List.sum_cons, List.sum_nil, add_zero] at hs; rw [hs]
  | [_], [], _, hl, _, _, _, _ => by simp at hl
  | [_], _ :: _ :: _, _, hl, _, _, _, _ => by simp at hl
  | _ :: _ :: _, [], _, hl, _, _, _, _ => by simp at hl
  | _ :: _ :: _, [_], _, hl, _, _, _, _ => by simp at hl
  | a :: b :: l, a' :: b' :: l', _, hl, hs, h1, h2, hN => by
    have hl' : l.length = l'.length := by simp at hl; omega
    rw [Nr_cons_cons, Nr_cons_cons, hl'] at hN
    have hN2 : 2 ^ a * Nr q (b :: l) = 2 ^ a' * Nr q (b' :: l') := Nat.add_left_cancel hN
    have o1 := Nr_odd hq b l (fun c hc => h1 c (List.mem_cons_of_mem _ hc))
    have o2 := Nr_odd hq b' l' (fun c hc => h2 c (List.mem_cons_of_mem _ hc))
    obtain ⟨rfl, hN3⟩ := pow_two_mul_odd_inj o1 o2 hN2
    have hs' : (b :: l).sum = (b' :: l').sum := by
      simp only [List.sum_cons] at hs ⊢; omega
    have ih := Nr_inj hq (b :: l) (b' :: l') (by simp) (by simp; omega) hs'
      (fun c hc => h1 c (List.mem_cons_of_mem _ hc))
      (fun c hc => h2 c (List.mem_cons_of_mem _ hc)) hN3
    rw [ih]

/-- At most `X / M + 1` numbers `n ≤ X` lie in one class modulo `M > 0`. -/
theorem card_residue_le (X M r : ℕ) (_hM : 0 < M) :
    ((Finset.range (X + 1)).filter (fun n => n % M = r)).card ≤ X / M + 1 := by
  have h := Finset.card_le_card_of_injOn (fun n => n / M)
    (s := (Finset.range (X + 1)).filter (fun n => n % M = r)) (t := Finset.range (X / M + 1))
    (by
      intro n hn
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn
      simp only [Finset.coe_range, Set.mem_Iio]
      exact Nat.lt_succ_of_le (Nat.div_le_div_right (by omega)))
    (by
      intro n hn n' hn' heq
      simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hn hn'
      have e1 := Nat.div_add_mod n M
      have e2 := Nat.div_add_mod n' M
      simp only at heq
      rw [heq, hn.2] at e1
      rw [hn'.2] at e2
      omega)
  simpa using h

/-- The cycle lemma: some rotation of a list of length `m` and sum `t` has all prefix sums
`s_r` with `m * s_r ≤ r * t`. -/
theorem cycle_lemma (l : List ℕ) : ∃ j, ∀ r ≤ l.length,
    l.length * ((l.rotate j).take r).sum ≤ r * l.sum := by
  rcases Nat.eq_zero_or_pos l.length with h0 | hpos
  · refine ⟨0, fun r hr => ?_⟩
    have : r = 0 := by omega
    subst this; simp
  · let f : ℕ → ℤ := fun i => (l.length : ℤ) * ((l.take i).sum : ℤ) - (i : ℤ) * (l.sum : ℤ)
    obtain ⟨j, hj, hmax⟩ := Finset.exists_max_image (Finset.range l.length) f
      ⟨0, by simp; omega⟩
    rw [Finset.mem_range] at hj
    refine ⟨j, fun r hr => ?_⟩
    have hf0 : f 0 = 0 := by simp [f]
    have hfm : f l.length = 0 := by
      simp only [f]; rw [List.take_of_length_le le_rfl]; ring
    have hfj : 0 ≤ f j := hf0 ▸ hmax 0 (by simp; omega)
    rw [List.rotate_eq_drop_append_take (by omega : j ≤ l.length), List.take_append]
    have hdl : (l.drop j).length = l.length - j := by simp
    rw [hdl]
    by_cases hc : r ≤ l.length - j
    · have h1 : r - (l.length - j) = 0 := by omega
      rw [h1, List.take_zero, List.append_nil]
      have hs : (l.take (j + r)).sum = (l.take j).sum + ((l.drop j).take r).sum := by
        rw [List.take_add, List.sum_append]
      have hle : f (j + r) ≤ f j := by
        rcases lt_or_eq_of_le (show j + r ≤ l.length by omega) with hlt | heq
        · exact hmax _ (by simp; omega)
        · rw [heq, hfm]; exact hfj
      simp only [f] at hle
      rw [hs] at hle
      simp only [Nat.cast_add] at hle
      have : ((l.length : ℤ) * (((l.drop j).take r).sum : ℤ)) ≤ (r : ℤ) * (l.sum : ℤ) := by
        linarith
      exact_mod_cast this
    · push Not at hc
      have hij : r - (l.length - j) ≤ j := by omega
      rw [List.take_of_length_le (by rw [hdl]; exact hc.le : (l.drop j).length ≤ r),
        List.take_take, List.sum_append]
      have hmin : min (r - (l.length - j)) j = r - (l.length - j) := by omega
      rw [hmin]
      have htot : (l.take j).sum + (l.drop j).sum = l.sum := List.sum_take_add_sum_drop l j
      have hle : f (r - (l.length - j)) ≤ f j := hmax _ (by simp; omega)
      simp only [f] at hle
      have hr : ((r - (l.length - j) : ℕ) : ℤ) = (r : ℤ) - l.length + j := by omega
      rw [hr] at hle
      have htot' : ((l.take j).sum : ℤ) + ((l.drop j).sum : ℤ) = l.sum := by exact_mod_cast htot
      have : (l.length : ℤ) * (((l.drop j).sum : ℤ) + ((l.take (r - (l.length - j))).sum : ℤ))
          ≤ (r : ℤ) * (l.sum : ℤ) := by
        have e : (l.length : ℤ) * (((l.take j).sum : ℤ) + ((l.drop j).sum : ℤ)) =
            (l.length : ℤ) * l.sum := by rw [htot']
        linarith
      exact_mod_cast this

end TwoPrimesCollatzIVEntropy
