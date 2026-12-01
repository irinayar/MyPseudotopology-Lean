import Mathlib

/-!
# TwoPrimes: a block of solvable heights gives a short relation

Let `p i`, `i < s`, `s ≥ 2`, be pairwise coprime bases, `2 ≤ p i ≤ Pm`, and `P_i(Y) = p_i ^ ⌊Y / log p_i⌋`.
Let `D ≠ 0`, `0 < A`, `0 ≤ L` with `L * Pm < 1`.  Suppose that for every `Y` in `[A, s/(s-1) * A]` there are
integers `t i` with `∑ t i * P_i(Y) = D` and `|t i| ≤ L * exp (Y/(s-1))`.  Then for every `ε > 0` there are
`Y` in the same block and integers `r ≠ 0` with `∑ r i * P_i(Y) = 0` and
`|r i| ≤ ((1 + Pm) * L + ε) * exp (Y/(s-1))`.

This is the proposition `prop:block` of TwoPrimesIV, which says
`inf H(Y) e^(-Y/(s-1)) ≤ (1 + P) L` over the block.
-/

namespace TwoPrimesBlockRelation

lemma floor_div_log {b : ℕ} (Y : ℝ) (hY : 0 ≤ Y) :
    ⌊Y / Real.log b⌋₊ = Nat.log b ⌊Real.exp Y⌋₊ := by
  have h1 : (1 : ℝ) ≤ Real.exp Y := Real.one_le_exp hY
  have h2 : Real.logb b (Real.exp Y) = Y / Real.log b := by
    rw [Real.logb, Real.log_exp]
  have h3 : ⌊Real.logb b (Real.exp Y)⌋ = (Nat.log b ⌊Real.exp Y⌋₊ : ℤ) := by
    rw [Real.floor_logb_natCast (Real.exp_pos Y).le, Int.log_of_one_le_right _ h1]
  rw [← h2, ← Int.floor_toNat, h3, Int.toNat_natCast]

lemma log_step {b N : ℕ} (hb : 2 ≤ b) (hN : N ≠ 0) :
    Nat.log b (N + 1) = Nat.log b N ∨
      (N + 1 = b ^ (Nat.log b N + 1) ∧ Nat.log b (N + 1) = Nat.log b N + 1) := by
  have h1 : b ^ Nat.log b N ≤ N := Nat.pow_log_le_self b hN
  have h2 : N < b ^ (Nat.log b N + 1) := Nat.lt_pow_succ_log_self (by omega) N
  rcases Nat.lt_or_ge (N + 1) (b ^ (Nat.log b N + 1)) with h | h
  · left
    exact Nat.log_eq_of_pow_le_of_lt_pow (by omega) h
  · right
    have e : N + 1 = b ^ (Nat.log b N + 1) := by omega
    refine ⟨e, ?_⟩
    conv_lhs => rw [e]
    exact Nat.log_pow (by omega) _

theorem short_relation_in_block {s : ℕ} (hs : 2 ≤ s) (p : Fin s → ℕ) (hp : ∀ i, 2 ≤ p i)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) {Pm : ℕ} (hP : ∀ i, p i ≤ Pm)
    (D : ℤ) (hD : D ≠ 0) (A L : ℝ) (hA : 0 < A) (hL : 0 ≤ L) (hLP : L * Pm < 1)
    (h : ∀ Y : ℝ, A ≤ Y → Y ≤ (s : ℝ) / ((s : ℝ) - 1) * A → ∃ t : Fin s → ℤ,
      (∑ i, t i * (p i : ℤ) ^ ⌊Y / Real.log (p i)⌋₊) = D ∧
      ∀ i, |(t i : ℝ)| ≤ L * Real.exp (Y / ((s : ℝ) - 1)))
    (ε : ℝ) (hε : 0 < ε) :
    ∃ Y : ℝ, A ≤ Y ∧ Y ≤ (s : ℝ) / ((s : ℝ) - 1) * A ∧ ∃ r : Fin s → ℤ, r ≠ 0 ∧
      (∑ i, r i * (p i : ℤ) ^ ⌊Y / Real.log (p i)⌋₊) = 0 ∧
      ∀ i, |(r i : ℝ)| ≤ ((1 + (Pm : ℝ)) * L + ε) * Real.exp (Y / ((s : ℝ) - 1)) := by
  have hs1 : (0 : ℝ) < (s : ℝ) - 1 := by
    have : (2 : ℝ) ≤ s := by exact_mod_cast hs
    linarith
  set B : ℝ := (s : ℝ) / ((s : ℝ) - 1) * A with hBdef
  have hBA : B - A = A / ((s : ℝ) - 1) := by
    rw [hBdef]; field_simp; ring
  have hAB : A ≤ B := by
    have : 0 ≤ A / ((s : ℝ) - 1) := by positivity
    linarith
  have hB0 : 0 ≤ B := le_trans hA.le hAB
  set NA : ℕ := ⌊Real.exp A⌋₊ with hNAdef
  set NB : ℕ := ⌊Real.exp B⌋₊ with hNBdef
  have hNA1 : 1 ≤ NA := by
    rw [hNAdef]; exact Nat.le_floor (by simpa using Real.one_le_exp hA.le)
  have hNAB : NA ≤ NB := Nat.floor_le_floor (Real.exp_le_exp.mpr hAB)
  have hNAle : (NA : ℝ) ≤ Real.exp A := Nat.floor_le (Real.exp_pos A).le
  have hNBle : (NB : ℝ) ≤ Real.exp B := Nat.floor_le (Real.exp_pos B).le
  -- the exponents at the integer height `N`
  let n : ℕ → Fin s → ℕ := fun N i => Nat.log (p i) N
  -- the height at which the vector for the exponents `e` is taken
  let hgt : (Fin s → ℕ) → ℝ := fun e => max A (Real.log (Finset.univ.sup fun i => p i ^ e i : ℕ))
  have pick : ∀ e : Fin s → ℕ, ∃ t : Fin s → ℤ, hgt e ≤ B →
      (∑ i, t i * (p i : ℤ) ^ ⌊hgt e / Real.log (p i)⌋₊) = D ∧
      ∀ i, |(t i : ℝ)| ≤ L * Real.exp (hgt e / ((s : ℝ) - 1)) := by
    intro e
    by_cases he : hgt e ≤ B
    · obtain ⟨t, ht1, ht2⟩ := h (hgt e) (le_max_left _ _) he
      exact ⟨t, fun _ => ⟨ht1, ht2⟩⟩
    · exact ⟨0, fun h' => absurd h' he⟩
  choose T hT using pick
  have i0 : Fin s := ⟨0, by omega⟩
  -- facts on the largest power
  have hm_le : ∀ N, 1 ≤ N → (Finset.univ.sup fun i => p i ^ n N i) ≤ N := fun N hN =>
    Finset.sup_le fun i _ => Nat.pow_log_le_self _ (by omega)
  have hm_pos : ∀ e : Fin s → ℕ, 0 < (Finset.univ.sup fun i => p i ^ e i) := by
    intro e
    have h1 : 0 < p i0 ^ e i0 := pow_pos (by have := hp i0; omega) _
    exact lt_of_lt_of_le h1 (Finset.le_sup (f := fun i => p i ^ e i) (Finset.mem_univ i0))
  have hgt_le : ∀ N, 1 ≤ N → hgt (n N) ≤ max A (Real.log N) := by
    intro N hN
    refine max_le_max le_rfl (Real.log_le_log (by exact_mod_cast hm_pos (n N)) ?_)
    exact_mod_cast hm_le N hN
  have hgt_B : ∀ N, 1 ≤ N → N ≤ NB → hgt (n N) ≤ B := by
    intro N hN hNB
    refine le_trans (hgt_le N hN) (max_le hAB ?_)
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN
    rw [Real.log_le_iff_le_exp hNpos]
    exact le_trans (by exact_mod_cast hNB) hNBle
  -- the exponents at that height are those of `N`
  have hgt_n : ∀ N, NA ≤ N → ∀ i, ⌊hgt (n N) / Real.log (p i)⌋₊ = n N i := by
    intro N hN i
    have hN1 : 1 ≤ N := le_trans hNA1 hN
    have hg0 : 0 ≤ hgt (n N) := le_trans hA.le (le_max_left _ _)
    rw [floor_div_log _ hg0]
    set m := Finset.univ.sup fun i => p i ^ n N i with hm
    have hmpos : (0 : ℝ) < m := by exact_mod_cast hm_pos (n N)
    have hexp : Real.exp (hgt (n N)) = max (Real.exp A) m := by
      show Real.exp (max A (Real.log m)) = _
      rw [Real.exp_monotone.map_max, Real.exp_log hmpos]
    have hfl : ⌊Real.exp (hgt (n N))⌋₊ = max NA m := by
      rw [hexp, Nat.floor_mono.map_max, Nat.floor_natCast]
    rw [hfl]
    have hup : max NA m ≤ N := max_le hN (hm_le N hN1)
    have hlow : p i ^ n N i ≤ max NA m :=
      le_trans (Finset.le_sup (f := fun i => p i ^ n N i) (Finset.mem_univ i)) (le_max_right _ _)
    apply le_antisymm
    · exact Nat.log_mono_right hup
    · exact Nat.le_log_of_pow_le (by have := hp i; omega) hlow
  have rel : ∀ N, NA ≤ N → N ≤ NB →
      (∑ i, T (n N) i * (p i : ℤ) ^ n N i) = D ∧
      ∀ i, |(T (n N) i : ℝ)| ≤ L * Real.exp (hgt (n N) / ((s : ℝ) - 1)) := by
    intro N hN hNB
    obtain ⟨h1, h2⟩ := hT (n N) (hgt_B N (le_trans hNA1 hN) hNB)
    refine ⟨?_, h2⟩
    rw [← h1]
    exact Finset.sum_congr rfl fun i _ => by rw [hgt_n N hN i]
  by_contra hcon
  push Not at hcon
  let w : ℕ → Fin s → ℤ := fun N i => T (n N) i * (p i : ℤ) ^ n N i
  have step : ∀ N, NA ≤ N → N < NB → w (N + 1) = w N := by
    intro N hN hNB
    have hN1 : 1 ≤ N := le_trans hNA1 hN
    have hNne : N ≠ 0 := by omega
    by_cases hk : ∃ k, n (N + 1) k ≠ n N k
    swap
    · push Not at hk
      have e : n (N + 1) = n N := funext hk
      show (fun i => T (n (N + 1)) i * (p i : ℤ) ^ n (N + 1) i) = w N
      rw [e]
    obtain ⟨k, hk⟩ := hk
    have hk' : N + 1 = p k ^ (n N k + 1) ∧ n (N + 1) k = n N k + 1 :=
      (log_step (hp k) hNne).resolve_left hk
    have hothers : ∀ i, i ≠ k → n (N + 1) i = n N i := by
      intro i hik
      rcases log_step (hp i) hNne with h1 | ⟨h1, _⟩
      · exact h1
      exfalso
      have hc : Nat.Coprime (p i ^ (n N i + 1)) (p k ^ (n N k + 1)) := (hco i k hik).pow _ _
      have e1 : p i ^ (n N i + 1) = N + 1 := h1.symm
      rw [e1, ← hk'.1, Nat.coprime_self] at hc
      omega
    set t' : Fin s → ℤ := fun i => if i = k then (p k : ℤ) * T (n (N + 1)) i else T (n (N + 1)) i
      with ht'
    have hw' : ∀ i, t' i * (p i : ℤ) ^ n N i = w (N + 1) i := by
      intro i
      show _ = T (n (N + 1)) i * (p i : ℤ) ^ n (N + 1) i
      by_cases hik : i = k
      · subst hik
        simp only [ht', ↓reduceIte]
        rw [hk'.2, pow_succ]; ring
      · simp only [ht', hik, ↓reduceIte]
        rw [hothers i hik]
    have hrelN := rel N hN hNB.le
    have hrelS := rel (N + 1) (by omega) hNB
    set r : Fin s → ℤ := fun i => t' i - T (n N) i with hr
    have hrsum : (∑ i, r i * (p i : ℤ) ^ n N i) = 0 := by
      have e : ∀ i, r i * (p i : ℤ) ^ n N i = w (N + 1) i - T (n N) i * (p i : ℤ) ^ n N i := by
        intro i
        rw [← hw' i, hr]; ring
      rw [Finset.sum_congr rfl fun i _ => e i, Finset.sum_sub_distrib, hrelN.1]
      show (∑ i, T (n (N + 1)) i * (p i : ℤ) ^ n (N + 1) i) - D = 0
      rw [hrelS.1, sub_self]
    by_cases hr0 : r = 0
    · funext i
      rw [← hw' i]
      have : t' i = T (n N) i := by
        have := congrFun hr0 i
        simp only [hr, Pi.zero_apply] at this
        omega
      rw [this]
    exfalso
    -- a nonzero `r` gives the relation looked for, just below the jump
    set x : ℝ := Real.log ((N + 1 : ℕ) : ℝ) with hx
    have hSpos : (0 : ℝ) < ((N + 1 : ℕ) : ℝ) := by positivity
    have hexpx : Real.exp x = ((N + 1 : ℕ) : ℝ) := by rw [hx, Real.exp_log hSpos]
    have hAx : A < x := by
      rw [hx, Real.lt_log_iff_exp_lt hSpos]
      have h1 : Real.exp A < (NA : ℝ) + 1 := by rw [hNAdef]; exact Nat.lt_floor_add_one _
      have h2 : (NA : ℝ) + 1 ≤ ((N + 1 : ℕ) : ℝ) := by
        push_cast
        have : (NA : ℝ) ≤ N := by exact_mod_cast hN
        linarith
      linarith
    have hxB : x ≤ B := by
      rw [hx, Real.log_le_iff_le_exp hSpos]
      exact le_trans (by exact_mod_cast hNB) hNBle
    have hgtS : hgt (n (N + 1)) ≤ x := by
      refine le_trans (hgt_le (N + 1) (by omega)) (max_le hAx.le le_rfl)
    have hgtN : hgt (n N) ≤ x := by
      refine le_trans (hgt_le N hN1) (max_le hAx.le ?_)
      rw [hx]
      exact Real.log_le_log (by exact_mod_cast hN1) (by exact_mod_cast Nat.le_succ N)
    set C : ℝ := (1 + (Pm : ℝ)) * L with hC
    have hC0 : 0 ≤ C := by positivity
    have hexpmono : ∀ y, y ≤ x → Real.exp (y / ((s : ℝ) - 1)) ≤ Real.exp (x / ((s : ℝ) - 1)) :=
      fun y hy => Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hy hs1.le)
    have hrb : ∀ i, |(r i : ℝ)| ≤ C * Real.exp (x / ((s : ℝ) - 1)) := by
      intro i
      set E := Real.exp (x / ((s : ℝ) - 1)) with hE
      have hE0 : 0 ≤ E := (Real.exp_pos _).le
      have h1 : |(T (n N) i : ℝ)| ≤ L * E :=
        le_trans (hrelN.2 i) (mul_le_mul_of_nonneg_left (hexpmono _ hgtN) hL)
      have h2 : |(T (n (N + 1)) i : ℝ)| ≤ L * E :=
        le_trans (hrelS.2 i) (mul_le_mul_of_nonneg_left (hexpmono _ hgtS) hL)
      have hPm1 : (1 : ℝ) ≤ Pm := by
        exact_mod_cast (show 1 ≤ Pm by have := hP i; have := hp i; omega)
      have h3 : |(t' i : ℝ)| ≤ Pm * (L * E) := by
        simp only [ht']
        split_ifs
        · push_cast
          rw [abs_mul, Nat.abs_cast]
          exact mul_le_mul (by exact_mod_cast hP k) h2 (abs_nonneg _) (by positivity)
        · exact le_trans h2 (le_mul_of_one_le_left (mul_nonneg hL hE0) hPm1)
      have h4 : (r i : ℝ) = (t' i : ℝ) - (T (n N) i : ℝ) := by
        rw [hr]; push_cast; ring
      rw [h4]
      refine le_trans (abs_sub _ _) ?_
      rw [hC]
      nlinarith
    set δ : ℝ := ((s : ℝ) - 1) * Real.log (1 + ε / (C + 1)) with hδ
    have hfrac : 0 < ε / (C + 1) := by positivity
    have hδ0 : 0 < δ := mul_pos hs1 (Real.log_pos (by linarith))
    set Y : ℝ := max (max A (Real.log N)) (x - δ) with hY
    have hNpos : (0 : ℝ) < N := by exact_mod_cast hN1
    have hlogN : Real.log N < x := by
      rw [hx]; exact Real.log_lt_log hNpos (by exact_mod_cast Nat.lt_succ_self N)
    have hYx : Y < x := max_lt (max_lt hAx hlogN) (by linarith)
    have hAY : A ≤ Y := le_trans (le_max_left _ _) (le_max_left _ _)
    have hYB : Y ≤ B := le_trans hYx.le hxB
    have hfloor : ⌊Real.exp Y⌋₊ = N := by
      rw [Nat.floor_eq_iff (Real.exp_pos _).le]
      constructor
      · have : Real.log N ≤ Y := le_trans (le_max_right _ _) (le_max_left _ _)
        rw [← Real.exp_log hNpos]
        exact Real.exp_le_exp.mpr this
      · have := Real.exp_lt_exp.mpr hYx
        rw [hexpx] at this
        push_cast at this ⊢
        linarith
    have hexps : ∀ i, ⌊Y / Real.log (p i)⌋₊ = n N i := fun i => by
      rw [floor_div_log _ (le_trans hA.le hAY), hfloor]
    have hsumY : (∑ i, r i * (p i : ℤ) ^ ⌊Y / Real.log (p i)⌋₊) = 0 := by
      rw [← hrsum]
      exact Finset.sum_congr rfl fun i _ => by rw [hexps i]
    obtain ⟨i, hi⟩ := hcon Y hAY hYB r hr0 hsumY
    have hxY : x / ((s : ℝ) - 1) ≤ Y / ((s : ℝ) - 1) + Real.log (1 + ε / (C + 1)) := by
      have h1 : x - δ ≤ Y := le_max_right _ _
      have h2 : δ / ((s : ℝ) - 1) = Real.log (1 + ε / (C + 1)) := by
        rw [hδ]; field_simp
      have h3 : x / ((s : ℝ) - 1) ≤ (Y + δ) / ((s : ℝ) - 1) :=
        div_le_div_of_nonneg_right (by linarith) hs1.le
      rw [add_div, h2] at h3
      exact h3
    have hE : Real.exp (x / ((s : ℝ) - 1))
        ≤ Real.exp (Y / ((s : ℝ) - 1)) * (1 + ε / (C + 1)) := by
      have := Real.exp_le_exp.mpr hxY
      rwa [Real.exp_add, Real.exp_log (by linarith : (0 : ℝ) < 1 + ε / (C + 1))] at this
    have hfin : C * (1 + ε / (C + 1)) ≤ C + ε := by
      have : C * (ε / (C + 1)) ≤ ε := by
        rw [mul_div_assoc', div_le_iff₀ (by linarith)]
        nlinarith
      nlinarith
    have : |(r i : ℝ)| ≤ (C + ε) * Real.exp (Y / ((s : ℝ) - 1)) := by
      refine le_trans (hrb i) (le_trans (mul_le_mul_of_nonneg_left hE hC0) ?_)
      have hEY : 0 ≤ Real.exp (Y / ((s : ℝ) - 1)) := (Real.exp_pos _).le
      calc C * (Real.exp (Y / ((s : ℝ) - 1)) * (1 + ε / (C + 1)))
          = (C * (1 + ε / (C + 1))) * Real.exp (Y / ((s : ℝ) - 1)) := by ring
        _ ≤ (C + ε) * Real.exp (Y / ((s : ℝ) - 1)) := mul_le_mul_of_nonneg_right hfin hEY
    exact absurd hi (not_lt.mpr this)
  have inv : ∀ N, NA ≤ N → N ≤ NB → w N = w NA := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base => intro _; rfl
    | succ N hN ih =>
      intro hNB
      rw [step N hN (by omega), ih (by omega)]
  have hwAB : w NB = w NA := inv NB hNAB le_rfl
  have hzero : ∀ i, T (n NA) i = 0 := by
    intro i
    have hpi : 2 ≤ p i := hp i
    have hpiR : (0 : ℝ) < p i := by exact_mod_cast (show 0 < p i by omega)
    set a := n NA i with ha
    set b := n NB i with hb
    have hab : a ≤ b := Nat.log_mono_right hNAB
    have e : T (n NB) i * (p i : ℤ) ^ b = T (n NA) i * (p i : ℤ) ^ a := congrFun hwAB i
    have e2 : T (n NA) i = T (n NB) i * (p i : ℤ) ^ (b - a) := by
      have h1 : (p i : ℤ) ^ b = (p i : ℤ) ^ (b - a) * (p i : ℤ) ^ a := by
        rw [← pow_add, Nat.sub_add_cancel hab]
      rw [h1, ← mul_assoc] at e
      have hne : (p i : ℤ) ^ a ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show p i ≠ 0 by omega))
      exact (mul_right_cancel₀ hne e).symm
    by_contra hne
    have hTB : T (n NB) i ≠ 0 := by
      intro h0
      exact hne (by rw [e2, h0, zero_mul])
    have hge : (p i : ℤ) ^ (b - a) ≤ |T (n NA) i| := by
      rw [e2, abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (p i : ℤ) ^ (b - a))]
      exact le_mul_of_one_le_left (by positivity) (Int.one_le_abs hTB)
    have hgeR : (p i : ℝ) ^ (b - a) ≤ |(T (n NA) i : ℝ)| := by exact_mod_cast hge
    have hgtA : hgt (n NA) ≤ A := by
      refine le_trans (hgt_le NA hNA1) (max_le le_rfl ?_)
      have : (0 : ℝ) < NA := by exact_mod_cast hNA1
      rw [Real.log_le_iff_le_exp this]
      exact hNAle
    have hTA : |(T (n NA) i : ℝ)| ≤ L * Real.exp (A / ((s : ℝ) - 1)) :=
      le_trans ((rel NA le_rfl hNAB).2 i) (mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right hgtA hs1.le)) hL)
    -- `p ^ (b - a)` is larger than `e^(A/(s-1)) / p`
    have hup : Real.exp B < (p i : ℝ) ^ (b + 1) := by
      have h1 : NB < p i ^ (b + 1) := Nat.lt_pow_succ_log_self (by omega) NB
      have h2 : Real.exp B < (NB : ℝ) + 1 := by rw [hNBdef]; exact Nat.lt_floor_add_one _
      have h3 : (NB : ℝ) + 1 ≤ (p i : ℝ) ^ (b + 1) := by exact_mod_cast h1
      linarith
    have hlo : (p i : ℝ) ^ a ≤ Real.exp A := by
      have h1 : p i ^ a ≤ NA := Nat.pow_log_le_self _ (by omega)
      exact le_trans (by exact_mod_cast h1) hNAle
    have hkey : Real.exp (A / ((s : ℝ) - 1)) < (p i : ℝ) ^ (b - a) * p i := by
      have h1 : (p i : ℝ) ^ (b + 1) = (p i : ℝ) ^ (b - a) * p i * (p i : ℝ) ^ a := by
        rw [← pow_succ, ← pow_add]; congr 1; omega
      have h2 : Real.exp B = Real.exp (A / ((s : ℝ) - 1)) * Real.exp A := by
        rw [← Real.exp_add, ← hBA]; congr 1; ring
      have h3 : Real.exp (A / ((s : ℝ) - 1)) * Real.exp A
          < ((p i : ℝ) ^ (b - a) * p i) * Real.exp A := by
        rw [← h2]
        refine lt_of_lt_of_le hup ?_
        rw [h1]
        exact mul_le_mul_of_nonneg_left hlo (by positivity)
      exact lt_of_mul_lt_mul_right h3 (Real.exp_pos A).le
    have hsmall : |(T (n NA) i : ℝ)| * p i < Real.exp (A / ((s : ℝ) - 1)) := by
      have hE := Real.exp_pos (A / ((s : ℝ) - 1))
      have h1 : |(T (n NA) i : ℝ)| * p i ≤ (L * Real.exp (A / ((s : ℝ) - 1))) * Pm :=
        mul_le_mul hTA (by exact_mod_cast hP i) hpiR.le (mul_nonneg hL hE.le)
      have h2 : (L * Real.exp (A / ((s : ℝ) - 1))) * Pm
          = (L * Pm) * Real.exp (A / ((s : ℝ) - 1)) := by ring
      have h3 := mul_lt_mul_of_pos_right hLP hE
      rw [one_mul] at h3
      linarith
    have : |(T (n NA) i : ℝ)| * p i < (p i : ℝ) ^ (b - a) * p i := lt_trans hsmall hkey
    have := lt_of_mul_lt_mul_right this hpiR.le
    linarith
  have hfinal := (rel NA le_rfl hNAB).1
  have : (∑ i, T (n NA) i * (p i : ℤ) ^ n NA i) = 0 :=
    Finset.sum_eq_zero fun i _ => by rw [hzero i, zero_mul]
  exact hD (hfinal.symm.trans this)

end TwoPrimesBlockRelation
