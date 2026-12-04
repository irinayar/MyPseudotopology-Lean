import LeanCheck.TwoPrimesManyEstimate

/-!
# TwoPrimes: above the critical ratio a late window holds many changes

`more_marks`, `more_changes`, `more_nonzero`: Theorem 6.17 of the article — above the critical
ratio, at most `K` changes (or non-zero digits) of all the bases in a late window `(Y, R Y]` force
the number to be within `P e^(-β Y)` of the common grid at the height `R Y`.  For bases with no
common prime this is Theorem 6.13.  `many_changes_of_exponent`, `many_nonzero_of_exponent`: the
first statement of Corollary 6.18.

The subspace theorem is the **hypothesis** `SubspaceThm`.
-/

namespace TwoPrimesFlag

open Finset Real Filter TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

variable {s : ℕ}

/-- Above the critical ratio there is room: a number `T`, with `1 ≤ T ≤ 2` and `T < R`, which
bounds all the quotients. -/
lemma above_gap {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s) {R : ℝ} (hR : 1 < R)
    (h : Above l R) :
    ∃ T : ℝ, 1 ≤ T ∧ T ≤ 2 ∧ T < R ∧ ∀ (k : ℕ), 2 ≤ k → ∀ f : Fin s → Fin k,
      Function.Surjective f → (∑ t, lamB l f t) - lamAll l ≤ ((k : ℝ) - 1) * T := by
  classical
  have hs0 : 0 < s := by omega
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  have hlc : lamAll l = lam l univ hne := dif_pos hne
  have hlc0 : 0 ≤ lamAll l := by rw [hlc]; exact lam_nonneg l univ hne
  have hlc1 : lamAll l ≤ 1 := by rw [hlc]; exact lam_le_one hl univ hne
  set q : (Σ k : Fin (s + 1), Fin s → Fin k) → ℝ := fun p =>
    ((∑ t, lamB l p.2 t) - lamAll l) / ((p.1 : ℝ) - 1) with hq
  set Q : Finset (Σ k : Fin (s + 1), Fin s → Fin k) :=
    univ.filter fun p => 2 ≤ (p.1 : ℕ) ∧ Function.Surjective p.2 with hQ
  have hlamB1 : ∀ {k : ℕ} (f : Fin s → Fin k) (t : Fin k), lamB l f t ≤ 1 := by
    intro k f t
    unfold lamB
    split_ifs with h0
    · exact lam_le_one hl _ h0
    · exact zero_le_one
  have hq2 : ∀ p ∈ Q, q p ≤ 2 := by
    intro p hp
    have hk : 2 ≤ (p.1 : ℕ) := (mem_filter.1 hp).2.1
    have hkR : (2 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast hk
    have h1 : ∑ t, lamB l p.2 t ≤ ((p.1 : ℕ) : ℝ) := by
      refine (sum_le_sum fun t _ => hlamB1 p.2 t).trans (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [hq]
    dsimp only
    rw [div_le_iff₀ (by linarith)]
    linarith
  have hqR : ∀ p ∈ Q, q p < R := by
    intro p hp
    have hk : 2 ≤ (p.1 : ℕ) := (mem_filter.1 hp).2.1
    have hkR : (2 : ℝ) ≤ (p.1 : ℕ) := by exact_mod_cast hk
    rw [hq]
    dsimp only
    rw [div_lt_iff₀ (by linarith)]
    have := h _ hk p.2 (mem_filter.1 hp).2.2
    linarith
  -- the largest quotient
  set V : Finset ℝ := insert 1 (Q.image q) with hV
  have hVne : V.Nonempty := insert_nonempty _ _
  set T := V.max' hVne with hT
  have hmem : T ∈ V := V.max'_mem hVne
  have hcases : T = 1 ∨ ∃ p ∈ Q, q p = T := by
    rcases mem_insert.1 hmem with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (mem_image.1 h1)
  refine ⟨T, V.le_max' 1 (mem_insert_self _ _), ?_, ?_, ?_⟩
  · rcases hcases with h1 | ⟨p, hp, h1⟩
    · rw [h1]; norm_num
    · rw [← h1]; exact hq2 p hp
  · rcases hcases with h1 | ⟨p, hp, h1⟩
    · rw [h1]; exact hR
    · rw [← h1]; exact hqR p hp
  · intro k hk f hf
    have hks : k ≤ s := by
      have := Fintype.card_le_of_surjective f hf
      simpa only [Fintype.card_fin] using this
    set p : Σ k : Fin (s + 1), Fin s → Fin k := ⟨⟨k, by omega⟩, f⟩ with hp
    have hpQ : p ∈ Q := mem_filter.2 ⟨mem_univ _, hk, hf⟩
    have h1 : q p ≤ T := V.le_max' _ (mem_insert_of_mem (mem_image_of_mem q hpQ))
    have hkR : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have h2 : q p = ((∑ t, lamB l f t) - lamAll l) / ((k : ℝ) - 1) := rfl
    rw [h2, div_le_iff₀ (by linarith)] at h1
    linarith

/-- One of `K + 1` disjoint pieces of a window holds none of `K` given positions. -/
lemma free_piece {K : ℕ} (F : Finset (Fin s × ℕ)) (hF : F.card ≤ K) (pos : Fin s × ℕ → ℝ)
    (a w : ℝ) (hw : 0 < w) :
    ∃ q : ℕ, q ≤ K ∧ ∀ x ∈ F, ¬(a + q * w < pos x ∧ pos x ≤ a + q * w + w) := by
  classical
  by_contra hcon
  push Not at hcon
  have : ∀ q : Fin (K + 1), ∃ x ∈ F, a + (q : ℕ) * w < pos x ∧ pos x ≤ a + (q : ℕ) * w + w :=
    fun q => hcon q (Nat.le_of_lt_succ q.isLt)
  choose g hgF hg using this
  have hinj : Function.Injective g := by
    intro q q' h
    by_contra hne
    have h1 := hg q
    have h2 := hg q'
    rw [h] at h1
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
    · have : ((q : ℕ) : ℝ) + 1 ≤ ((q' : ℕ) : ℝ) := by exact_mod_cast hlt
      have h3 := mul_le_mul_of_nonneg_right this hw.le
      rw [add_mul, one_mul] at h3
      linarith [h1.2, h2.1]
    · have : ((q' : ℕ) : ℝ) + 1 ≤ ((q : ℕ) : ℝ) := by exact_mod_cast hlt
      have h3 := mul_le_mul_of_nonneg_right this hw.le
      rw [add_mul, one_mul] at h3
      linarith [h2.2, h1.1]
  have h1 : (univ.image g).card = K + 1 := by
    rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]
  have h2 : univ.image g ⊆ F := image_subset_iff.2 fun q _ => hgF q
  have := card_le_card h2
  omega

lemma gAll_dvd_mono {l : Fin s → ℕ} (hl : ∀ t, 2 ≤ l t) {a b : ℝ} (hab : a ≤ b) :
    gAll l a ∣ gAll l b := by
  show _ ∣ (univ : Finset (Fin s)).gcd fun i => l i ^ ⌊b / log (l i)⌋₊
  refine Finset.dvd_gcd fun i hi => ?_
  refine (gcdA_dvd l univ a hi).trans (pow_dvd_pow _ (Nat.floor_le_floor ?_))
  exact div_le_div_of_nonneg_right hab
    (log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))).le

set_option maxHeartbeats 2000000 in
/-- **Theorem 6.17** for any systems of approximations with the properties of the numbers
`α_l(n)`. -/
theorem more_marks (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs : 2 ≤ s)
    (hST : SubspaceThm (primes l)) (L : ℕ) (hL : L ≠ 0) (R : ℝ) (hR : 1 < R) (habove : Above l R)
    (K : ℕ) (β : ℝ) (hβR : β < R) (P : ℝ) (hP : ∀ i, (l i : ℝ) ≤ P) :
    ∃ Y0 : ℝ, ∀ Y : ℝ, Y0 ≤ Y → ∀ ξ : ℝ, ∀ α : Fin s → ℕ → ℚ,
      (∀ i, Approx (l i) ξ (α i)) → (∀ i n, InLat (L * l i ^ n) (α i n)) →
      ∀ F : Finset (Fin s × ℕ), F.card ≤ K →
        (∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) → (j : ℝ) * log (l i) ≤ R * Y →
          α i j - α i (j - 1) ≠ 0 → (i, j) ∈ F) →
        ∃ z : ℤ, |ξ - (z : ℝ) / ((L : ℝ) * gAll l (R * Y))| ≤ P * exp (-(β * Y)) := by
  classical
  have hs0 : 0 < s := by omega
  have hne : (univ : Finset (Fin s)).Nonempty := ⟨⟨0, hs0⟩, mem_univ _⟩
  set i0 : Fin s := ⟨0, hs0⟩ with hi0
  have hP0 : 0 ≤ P := le_trans (Nat.cast_nonneg _) (hP i0)
  obtain ⟨T, hT1, hT2, hTR, hTb⟩ := above_gap hl hs hR habove
  by_contra hcon
  push Not at hcon
  have hlog : ∀ i, 0 < log (l i) := fun i =>
    log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have hl0 : ∀ i, l i ≠ 0 := fun i => by have := hl i; omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero hL
  set δ0 : ℝ := min ((R - T) / 4) (min (R - β) ((R - 1) / 4)) with hδ0
  have hδ0pos : 0 < δ0 := lt_min (by linarith) (lt_min (by linarith) (by linarith))
  have hδ1 : δ0 ≤ (R - T) / 4 := min_le_left _ _
  have hδ2 : δ0 ≤ R - β := le_trans (min_le_right _ _) (min_le_left _ _)
  have hδ3 : δ0 ≤ (R - 1) / 4 := le_trans (min_le_right _ _) (min_le_right _ _)
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  set ρ : ℝ := δ0 / ((K : ℝ) + 1) with hρ
  have hρ0 : 0 < ρ := div_pos hδ0pos hK1
  -- the bad heights, large enough
  have hbig : ∀ n : ℕ, ∃ Y : ℝ, (n : ℝ) ≤ Y ∧ (∀ i, 2 * log (l i) ≤ ρ * Y) ∧
      ∃ ξ : ℝ, ∃ α : Fin s → ℕ → ℚ, (∀ i, Approx (l i) ξ (α i)) ∧
        (∀ i m, InLat (L * l i ^ m) (α i m)) ∧ ∃ F : Finset (Fin s × ℕ), F.card ≤ K ∧
        (∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) → (j : ℝ) * log (l i) ≤ R * Y →
          α i j - α i (j - 1) ≠ 0 → (i, j) ∈ F) ∧
        ∀ z : ℤ, P * exp (-(β * Y)) < |ξ - (z : ℝ) / ((L : ℝ) * gAll l (R * Y))| := by
    intro n
    set B : ℝ := ∑ i, 2 * log (l i) / ρ with hB
    obtain ⟨Y, hY, hrest⟩ := hcon (max (n : ℝ) B)
    refine ⟨Y, le_trans (le_max_left _ _) hY, fun i => ?_, hrest⟩
    have h1 : 2 * log (l i) / ρ ≤ B :=
      single_le_sum (f := fun i => 2 * log (l i) / ρ)
        (fun i _ => div_nonneg (by have := hlog i; linarith) hρ0.le) (mem_univ i)
    have h2 := (div_le_iff₀ hρ0).1 (h1.trans (le_trans (le_max_right _ _) hY))
    linarith
  choose Y hY hlarge ξ α hApp hLat F hF hFm hfar using hbig
  have hYt : Tendsto Y atTop atTop := tendsto_atTop_mono hY tendsto_natCast_atTop_atTop
  have hY0 : ∀ n, 0 ≤ Y n := fun n => le_trans (Nat.cast_nonneg n) (hY n)
  set w : ℕ → ℝ := fun n => ρ * Y n with hw
  have hw0 : ∀ n, 0 ≤ w n := fun n => mul_nonneg hρ0.le (hY0 n)
  have hwpos : ∀ n, 0 < w n := fun n => by
    have h1 := hlarge n i0
    have h2 := hlog i0
    simp only [hw]; linarith
  -- the two free pieces
  have hpiece : ∀ (n : ℕ) (a : ℝ), ∃ c : ℝ, a ≤ c ∧ c + w n ≤ a + δ0 * Y n ∧
      ∀ x ∈ F n, ¬(c < (x.2 : ℝ) * log (l x.1) ∧ (x.2 : ℝ) * log (l x.1) ≤ c + w n) := by
    intro n a
    obtain ⟨q, hq, hfree⟩ := free_piece (F n) (hF n) (fun x => (x.2 : ℝ) * log (l x.1)) a (w n)
      (hwpos n)
    refine ⟨a + q * w n, le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) (hw0 n)), ?_, hfree⟩
    have h1 : ((q : ℝ) + 1) * w n ≤ ((K : ℝ) + 1) * w n := by
      refine mul_le_mul_of_nonneg_right ?_ (hw0 n)
      have : (q : ℝ) ≤ K := by exact_mod_cast hq
      linarith
    have h2 : ((K : ℝ) + 1) * w n = δ0 * Y n := by
      simp only [hw, hρ]; field_simp
    have h3 : a + (q : ℝ) * w n + w n = a + ((q : ℝ) + 1) * w n := by ring
    rw [h3]
    linarith
  choose c0 hc0a hc0b hc0f using fun n => hpiece n (Y n)
  choose c1 hc1a hc1b hc1f using fun n => hpiece n ((R - δ0) * Y n)
  -- the order of the heights
  have hYc0 : ∀ n, Y n ≤ c0 n := hc0a
  have hc0u : ∀ n, c0 n + w n ≤ (1 + δ0) * Y n := fun n => by
    refine (hc0b n).trans (le_of_eq ?_); ring
  have hc1l : ∀ n, (R - δ0) * Y n ≤ c1 n := hc1a
  have hc1u : ∀ n, c1 n + w n ≤ R * Y n := fun n => by
    refine (hc1b n).trans (le_of_eq ?_); ring
  have hsep : ∀ n, c0 n + w n ≤ c1 n := fun n => by
    refine (hc0u n).trans (le_trans ?_ (hc1l n))
    exact mul_le_mul_of_nonneg_right (by linarith) (hY0 n)
  have hc00 : ∀ n, 0 ≤ c0 n := fun n => le_trans (hY0 n) (hYc0 n)
  have hc10 : ∀ n, 0 ≤ c1 n := fun n => le_trans (hc00 n) (le_trans (le_add_of_nonneg_right (hw0 n)) (hsep n))
  set m0 : ℕ → Fin s → ℕ := fun n i => ⌊c0 n / log (l i)⌋₊ with hm0
  set m1 : ℕ → Fin s → ℕ := fun n i => ⌊c1 n / log (l i)⌋₊ with hm1
  have hm01 : ∀ n i, m0 n i ≤ m1 n i := fun n i => Nat.floor_le_floor
    (div_le_div_of_nonneg_right (le_trans (le_add_of_nonneg_right (hw0 n)) (hsep n)) (hlog i).le)
  -- positions of places
  have hposlo : ∀ (i : Fin s) (x : ℝ), 0 ≤ x → ∀ j : ℕ, ⌊x / log (l i)⌋₊ < j → x < (j : ℝ) * log (l i) := by
    intro i x _ j hj
    have h3 : x / log (l i) < (j : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast Nat.succ_le_of_lt hj)
    exact (div_lt_iff₀ (hlog i)).1 h3
  have hposhi : ∀ (i : Fin s) (x : ℝ), 0 ≤ x → ∀ j : ℕ, j ≤ ⌊x / log (l i)⌋₊ → (j : ℝ) * log (l i) ≤ x := by
    intro i x hx j hj
    have h5 : (j : ℝ) ≤ x / log (l i) :=
      le_trans (by exact_mod_cast hj) (Nat.floor_le (div_nonneg hx (hlog i).le))
    exact (le_div_iff₀ (hlog i)).1 h5
  -- the approximations at the starts of the free pieces
  have hfreeclose : ∀ (n : ℕ) (c : ℝ), 0 ≤ c → Y n ≤ c → c + w n ≤ R * Y n →
      (∀ x ∈ F n, ¬(c < (x.2 : ℝ) * log (l x.1) ∧ (x.2 : ℝ) * log (l x.1) ≤ c + w n)) →
      ∀ i, |ξ n - (α n i ⌊c / log (l i)⌋₊ : ℝ)| ≤ P * exp (-(c + w n)) := by
    intro n c hc hYc hcR hfree i
    have hcw : 0 ≤ c + w n := add_nonneg hc (hw0 n)
    set a := ⌊c / log (l i)⌋₊ with ha
    set b := ⌊(c + w n) / log (l i)⌋₊ with hb
    have hab : a ≤ b := Nat.floor_le_floor
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right (hw0 n)) (hlog i).le)
    have hconst : α n i a = α n i b := by
      refine alpha_const hab fun j hj hjb => ?_
      by_contra h0
      have h1 : c < (j : ℝ) * log (l i) := hposlo i c hc j hj
      have h2 : (j : ℝ) * log (l i) ≤ c + w n := hposhi i _ hcw j hjb
      have hmem := hFm n i j (lt_of_le_of_lt hYc h1) (h2.trans hcR) h0
      exact hfree _ hmem ⟨h1, h2⟩
    have h6 := (hApp n i).close b
    rw [← hconst] at h6
    refine h6.trans ((pow_floor_bound (hl i) hcw).trans ?_)
    exact mul_le_mul_of_nonneg_right (hP i) (exp_pos _).le
  set η : ℕ → Fin s → ℚ := fun n i => α n i (m0 n i) with hη
  set Tv : ℕ → Fin s → ℚ := fun n i => α n i (m1 n i) with hTv
  have hηc : ∀ n i, |ξ n - (η n i : ℝ)| ≤ P * exp (-(c0 n + w n)) := fun n i =>
    hfreeclose n (c0 n) (hc00 n) (hYc0 n) (le_trans (hsep n) (le_trans (le_add_of_nonneg_right (hw0 n)) (hc1u n)))
      (hc0f n) i
  have hTc : ∀ n i, |ξ n - (Tv n i : ℝ)| ≤ P * exp (-(c1 n + w n)) := fun n i =>
    hfreeclose n (c1 n) (hc10 n) (le_trans (hYc0 n) (le_trans (le_add_of_nonneg_right (hw0 n)) (hsep n)))
      (hc1u n) (hc1f n) i
  -- the marks between the two pieces, and a fixed pattern for them
  set U : ℕ → Finset (Fin s × ℕ) := fun n =>
    (F n).filter fun x => m0 n x.1 < x.2 ∧ x.2 ≤ m1 n x.1 ∧ α n x.1 x.2 - α n x.1 (x.2 - 1) ≠ 0
    with hU
  have hUcard : ∀ n, (U n).card < K + 1 := fun n =>
    Nat.lt_succ_of_le (le_trans (card_filter_le _ _) (hF n))
  have hstep : ∀ (n : ℕ) (i : Fin s) (j : ℕ), 1 ≤ j → ∃ e : ℤ, |(e : ℝ)| ≤ ((l i : ℝ) - 1) ^ 2 ∧
      α n i j - α n i (j - 1) = e / (((l i : ℚ) - 1) * (l i : ℚ) ^ j) := fun n i j hj =>
    (hApp n i).step j hj
  set E : ℤ := ∑ i, ((l i : ℤ) - 1) ^ 2 with hE
  have hUe : ∀ (n : ℕ), ∀ x ∈ U n, ∃ e : ℤ, e ∈ Finset.Icc (-E) E ∧
      α n x.1 x.2 - α n x.1 (x.2 - 1) = e / (((l x.1 : ℚ) - 1) * (l x.1 : ℚ) ^ x.2) := by
    intro n x hx
    have hx1 : 1 ≤ x.2 := by
      have := (mem_filter.1 hx).2.1
      omega
    obtain ⟨e, he, heq⟩ := hstep n x.1 x.2 hx1
    refine ⟨e, ?_, heq⟩
    have h1 : |e| ≤ ((l x.1 : ℤ) - 1) ^ 2 := by exact_mod_cast he
    have h2 : ((l x.1 : ℤ) - 1) ^ 2 ≤ E :=
      single_le_sum (f := fun i => ((l i : ℤ) - 1) ^ 2) (fun _ _ => sq_nonneg _) (mem_univ x.1)
    exact Finset.mem_Icc.2 (abs_le.1 (h1.trans h2))
  choose! ee heeI heeq using hUe
  -- list the marks
  have hlist : ∀ n, ∃ h : Fin (K + 1), ∃ g : Fin (h : ℕ) → Fin s × ℕ, Function.Injective g ∧
      univ.image g = U n := by
    intro n
    refine ⟨⟨(U n).card, hUcard n⟩, fun t => ((U n).equivFin.symm t).1, ?_, ?_⟩
    · intro a b hab
      exact (U n).equivFin.symm.injective (Subtype.ext hab)
    · refine Finset.Subset.antisymm (image_subset_iff.2 fun t _ => ((U n).equivFin.symm t).2)
        fun x hx => mem_image.2 ⟨(U n).equivFin ⟨x, hx⟩, mem_univ _, ?_⟩
      simp only [Equiv.symm_apply_apply]
  choose hh g hginj hgim using hlist
  set Pat := Σ h : Fin (K + 1), (Fin (h : ℕ) → Fin s × (Finset.Icc (-E) E)) with hPat
  have heeI' : ∀ (n : ℕ) (t : Fin (hh n : ℕ)), ee n (g n t) ∈ Finset.Icc (-E) E := by
    intro n t
    refine heeI n _ ?_
    rw [← hgim n]
    exact mem_image_of_mem _ (mem_univ t)
  set pat : ℕ → Pat := fun n => ⟨hh n, fun t => ((g n t).1, ⟨ee n (g n t), heeI' n t⟩)⟩ with hpat
  have hpig : ∃ p : Pat, {n | pat n = p}.Infinite := by
    by_contra hcon2
    push Not at hcon2
    have : (Set.univ : Set ℕ) ⊆ ⋃ p : Pat, {n | pat n = p} := fun n _ =>
      Set.mem_iUnion.2 ⟨pat n, rfl⟩
    exact Set.infinite_univ ((Set.finite_iUnion fun p => hcon2 p).subset this)
  obtain ⟨⟨h, pd⟩, hA0⟩ := hpig
  set A0 : Set ℕ := {n | pat n = ⟨h, pd⟩} with hA0def
  set bs : Fin (h : ℕ) → Fin s := fun t => (pd t).1 with hbs
  set θ : Fin (h : ℕ) → ℚ := fun t => ((pd t).2.1 : ℚ) / ((l (bs t) : ℚ) - 1) with hθ
  -- the places of the marks on `A0`
  have hmarks : ∀ n ∈ A0, ∃ m : Fin (h : ℕ) → ℕ,
      (∀ t, m0 n (bs t) < m t ∧ m t ≤ m1 n (bs t) ∧ c0 n + w n < (m t : ℝ) * log (l (bs t))) ∧
      ∀ i, Tv n i = η n i + ∑ t ∈ univ.filter (fun t => bs t = i), θ t / (l i : ℚ) ^ m t := by
    intro n hn
    have hn' : pat n = ⟨h, pd⟩ := hn
    rw [hpat] at hn'
    obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 hn'
    subst h1
    have h3 := eq_of_heq h2
    have hb : ∀ t, (g n t).1 = bs t := fun t => by
      simp only [hbs, ← h3]
    have he : ∀ t, ee n (g n t) = (pd t).2.1 := fun t => by
      rw [← h3]
    have hgU : ∀ t, g n t ∈ U n := fun t => by
      rw [← hgim n]; exact mem_image_of_mem _ (mem_univ t)
    refine ⟨fun t => (g n t).2, fun t => ?_, fun i => ?_⟩
    · have h4 := (mem_filter.1 (hgU t)).2
      rw [← hb t]
      refine ⟨h4.1, h4.2.1, ?_⟩
      have h5 : c0 n < ((g n t).2 : ℝ) * log (l (g n t).1) := hposlo _ _ (hc00 n) _ h4.1
      refine not_le.1 fun hle => hc0f n (g n t) (mem_filter.1 (hgU t)).1 ⟨h5, hle⟩
    · have htel : Tv n i = η n i
          + ∑ j ∈ Finset.Ioc (m0 n i) (m1 n i), (α n i j - α n i (j - 1)) := by
        have : ∀ b, m0 n i ≤ b → α n i b = α n i (m0 n i)
            + ∑ j ∈ Finset.Ioc (m0 n i) b, (α n i j - α n i (j - 1)) := by
          intro b hb0
          induction b, hb0 using Nat.le_induction with
          | base => rw [Finset.Ioc_self, sum_empty, add_zero]
          | succ b hb0 ih =>
            rw [Finset.sum_Ioc_succ_top hb0, ← add_assoc, ← ih, Nat.add_sub_cancel]
            ring
        exact this _ (hm01 n i)
      rw [htel]
      congr 1
      have hsupp : ∑ j ∈ Finset.Ioc (m0 n i) (m1 n i), (α n i j - α n i (j - 1))
          = ∑ x ∈ (U n).filter (fun x => x.1 = i), (α n x.1 x.2 - α n x.1 (x.2 - 1)) := by
        rw [← Finset.sum_filter_ne_zero]
        refine sum_bij (fun j _ => (i, j)) (fun j hj => ?_) (fun a _ b _ hab => ?_)
          (fun x hx => ?_) (fun j _ => rfl)
        · obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
          obtain ⟨hj3, hj4⟩ := Finset.mem_Ioc.1 hj1
          have hposj1 : c0 n < (j : ℝ) * log (l i) := hposlo _ _ (hc00 n) _ hj3
          have hposj2 : (j : ℝ) * log (l i) ≤ c1 n := hposhi _ _ (hc10 n) _ hj4
          have hmem := hFm n i j (lt_of_le_of_lt (hYc0 n) hposj1)
            (hposj2.trans (le_trans (le_add_of_nonneg_right (hw0 n)) (hc1u n))) hj2
          refine mem_filter.2 ⟨mem_filter.2 ⟨hmem, hj3, hj4, hj2⟩, rfl⟩
        · exact (Prod.mk.inj hab).2
        · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
          obtain ⟨_, hx3, hx4, hx5⟩ := mem_filter.1 hx1
          subst hx2
          exact ⟨x.2, mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hx3, hx4⟩, hx5⟩, rfl⟩
      rw [hsupp]
      symm
      refine sum_bij (fun t _ => g n t) (fun t ht => ?_) (fun a _ b _ hab => hginj n hab)
        (fun x hx => ?_) (fun t ht => ?_)
      · refine mem_filter.2 ⟨hgU t, ?_⟩
        rw [hb t]; exact (mem_filter.1 ht).2
      · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
        rw [← hgim n] at hx1
        obtain ⟨t, _, ht⟩ := mem_image.1 hx1
        refine ⟨t, mem_filter.2 ⟨mem_univ _, ?_⟩, ht⟩
        rw [← hb t, ht]; exact hx2
      · have hti : bs t = i := (mem_filter.1 ht).2
        rw [heeq n _ (hgU t), he t, hθ]
        dsimp only
        rw [hb t, hti, div_div]
  choose! mm hmm htau using hmarks
  -- the common grid at the start of the first piece, and the vectors
  set gc : ℕ → ℕ := fun n => gAll l (c0 n) with hgc
  have hgc0 : ∀ n, 0 < gc n := fun n => gcdA_pos hl univ hne (c0 n)
  set b0 : ℕ → ℚ := fun n => (round (η n i0 * ((L * gc n : ℕ) : ℚ)) : ℚ) / ((L * gc n : ℕ) : ℚ)
    with hb0
  have hLg : ∀ n, ((L * gc n : ℕ) : ℚ) ≠ 0 := fun n => by
    exact_mod_cast mul_ne_zero hL (hgc0 n).ne'
  have hblat : ∀ n, InLat (L * gc n) (b0 n) := fun n =>
    ⟨round (η n i0 * ((L * gc n : ℕ) : ℚ)), by
      simp only [hb0]; rw [div_mul_cancel₀ _ (hLg n)]⟩
  set γ : ℕ → Fin s → ℚ := fun n i => η n i - b0 n with hγ
  have hγlat : ∀ n i, InLat (L * l i ^ m0 n i) (γ n i) := fun n i =>
    (hLat n i (m0 n i)).sub
      ((hblat n).mono (mul_dvd_mul_left L (gcdA_dvd l univ (c0 n) (mem_univ i))))
  set D : ℕ → ℕ := fun n => ∏ i, l i ^ m1 n i with hD
  have hD0 : ∀ n, D n ≠ 0 := fun n => prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hl0 i)
  have hdvd1 : ∀ n i, l i ^ m1 n i ∣ D n := fun n i =>
    dvd_prod_of_mem (fun i => l i ^ m1 n i) (mem_univ i)
  have hdvd0 : ∀ n i, l i ^ m0 n i ∣ D n := fun n i =>
    (pow_dvd_pow _ (hm01 n i)).trans (hdvd1 n i)
  choose zg hzg using hγlat
  set x : ℕ → Fin s → ℤ := fun n i => ((D n / l i ^ m0 n i : ℕ) : ℤ) * zg n i with hx
  have hxq : ∀ n i, (x n i : ℚ) = (D n : ℚ) * (L : ℚ) * γ n i := by
    intro n i
    have h1 : ((l i ^ m0 n i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero (m0 n i) (hl0 i)
    have h2 : ((D n / l i ^ m0 n i : ℕ) : ℚ) = (D n : ℚ) / ((l i ^ m0 n i : ℕ) : ℚ) :=
      Nat.cast_div (hdvd0 n i) h1
    have h3 : (zg n i : ℚ) = γ n i * ((L : ℚ) * ((l i ^ m0 n i : ℕ) : ℚ)) := by
      rw [← hzg n i, Nat.cast_mul]
    simp only [hx, Int.cast_mul, Int.cast_natCast]
    rw [h2, h3]
    field_simp
  set qu : ℕ → Fin (h : ℕ) → ℕ := fun n t =>
    if n ∈ A0 then D n / l (bs t) ^ mm n t else 1 with hqu
  set y : ℕ → Fin (h : ℕ) → ℤ := fun n t => ((L * qu n t : ℕ) : ℤ) with hy
  have hqval : ∀ n ∈ A0, ∀ t, qu n t = D n / l (bs t) ^ mm n t := fun n hn t => by
    simp only [hqu, if_pos hn]
  have hudvd : ∀ n ∈ A0, ∀ t, l (bs t) ^ mm n t ∣ D n := fun n hn t =>
    (pow_dvd_pow _ (hmm n hn t).2.1).trans (hdvd1 n _)
  have hqu0 : ∀ n t, qu n t ≠ 0 := by
    intro n t
    by_cases hn : n ∈ A0
    · rw [hqval n hn, Nat.div_ne_zero_iff]
      exact ⟨pow_ne_zero _ (hl0 _), Nat.le_of_dvd (Nat.pos_of_ne_zero (hD0 n)) (hudvd n hn t)⟩
    · simp only [hqu, if_neg hn]; exact one_ne_zero
  have hqudvd : ∀ n t, qu n t ∣ D n := by
    intro n t
    by_cases hn : n ∈ A0
    · rw [hqval n hn]; exact Nat.div_dvd_of_dvd (hudvd n hn t)
    · simp only [hqu, if_neg hn]; exact one_dvd _
  have hDsupp : ∀ n, (D n).primeFactors ⊆ primes l := by
    intro n r hr
    rw [Nat.mem_primeFactors] at hr
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hr.1.prime _).1 hr.2.1
    exact prime_mem_primes hl hr.1 (hr.1.dvd_of_dvd_pow hi)
  have hqusupp : ∀ n t, (qu n t).primeFactors ⊆ primes l := fun n t =>
    (Nat.primeFactors_mono (hqudvd n t) (hD0 n)).trans (hDsupp n)
  have hyq : ∀ n ∈ A0, ∀ t, (y n t : ℚ) = (D n : ℚ) * (L : ℚ) * (1 / (l (bs t) : ℚ) ^ mm n t) := by
    intro n hn t
    have h1 : ((l (bs t) ^ mm n t : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero (mm n t) (hl0 _)
    have h2 : ((D n / l (bs t) ^ mm n t : ℕ) : ℚ) = (D n : ℚ) / ((l (bs t) ^ mm n t : ℕ) : ℚ) :=
      Nat.cast_div (hudvd n hn t) h1
    have e : (y n t : ℚ) = (L : ℚ) * ((D n / l (bs t) ^ mm n t : ℕ) : ℚ) := by
      rw [show y n t = ((L * qu n t : ℕ) : ℤ) from rfl, Int.cast_natCast, Nat.cast_mul,
        hqval n hn t]
    rw [e, h2, Nat.cast_pow]
    ring
  have hDL : ∀ n, (D n : ℚ) * (L : ℚ) ≠ 0 := fun n =>
    mul_ne_zero (by exact_mod_cast hD0 n) (by exact_mod_cast hL)
  -- the differences of the later approximations
  have hTdiff : ∀ n ∈ A0, ∀ i j, Tv n i - Tv n j = γ n i - γ n j
      + (∑ t ∈ univ.filter (fun t => bs t = i), θ t * (1 / (l (bs t) : ℚ) ^ mm n t))
      - ∑ t ∈ univ.filter (fun t => bs t = j), θ t * (1 / (l (bs t) : ℚ) ^ mm n t) := by
    intro n hn i j
    have hsum : ∀ i, ∑ t ∈ univ.filter (fun t => bs t = i), θ t / (l i : ℚ) ^ mm n t
        = ∑ t ∈ univ.filter (fun t => bs t = i), θ t * (1 / (l (bs t) : ℚ) ^ mm n t) := by
      intro i
      refine sum_congr rfl fun t ht => ?_
      rw [(mem_filter.1 ht).2, mul_one_div]
    rw [htau n hn i, htau n hn j, hsum i, hsum j]
    simp only [hγ]
    ring
  have hTclose : ∀ n i j, |(Tv n i : ℝ) - Tv n j| ≤ 2 * P * exp (-(c1 n + w n)) := by
    intro n i j
    have e : (Tv n i : ℝ) - Tv n j = (ξ n - Tv n j) - (ξ n - Tv n i) := by ring
    rw [e]
    refine (abs_sub _ _).trans (le_trans (add_le_add (hTc n j) (hTc n i)) (le_of_eq ?_))
    ring
  -- not all the later approximations are equal
  have hTne : ∀ n, ∃ i, Tv n i ≠ Tv n i0 := by
    intro n
    by_contra hall
    push Not at hall
    have h1 : InLat (L * gAll l (c1 n)) (Tv n i0) :=
      common_inLat hs0 L (c1 n) fun i => by
        rw [← hall i]; exact hLat n i (m1 n i)
    have hc1R : c1 n ≤ R * Y n := le_trans (le_add_of_nonneg_right (hw0 n)) (hc1u n)
    have h2 : InLat (L * gAll l (R * Y n)) (Tv n i0) :=
      h1.mono (mul_dvd_mul_left L (gAll_dvd_mono hl hc1R))
    obtain ⟨z, hz⟩ := h2
    have hden : (L : ℝ) * gAll l (R * Y n) ≠ 0 :=
      mul_ne_zero hLR.ne' (by exact_mod_cast (gcdA_pos hl univ hne (R * Y n)).ne')
    have e : (z : ℝ) / ((L : ℝ) * gAll l (R * Y n)) = (Tv n i0 : ℝ) := by
      rw [div_eq_iff hden]
      have := congrArg (fun q : ℚ => (q : ℝ)) hz
      push_cast at this
      exact this.symm
    have h3 := hfar n z
    rw [e] at h3
    have h4 : |ξ n - (Tv n i0 : ℝ)| ≤ P * exp (-(β * Y n)) := by
      refine (hTc n i0).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hP0)
      have h5 : β * Y n ≤ (R - δ0) * Y n := mul_le_mul_of_nonneg_right (by linarith) (hY0 n)
      have h6 := hc1l n
      have h7 := hw0 n
      linarith
    exact absurd h3 (not_lt.2 h4)
  -- two cases for the vectors `γ`
  set Z : Set ℕ := {n | ∀ i, γ n i = 0} with hZ
  have hsplit : (A0 ∩ Z).Infinite ∨ (A0 \ Z).Infinite := by
    by_contra hcon2
    push Not at hcon2
    exact hA0 ((hcon2.1.union hcon2.2).subset fun n hn => by
      by_cases h0 : n ∈ Z
      · exact Or.inl ⟨hn, h0⟩
      · exact Or.inr ⟨hn, h0⟩)
  have hA1 : ∃ A1 : Set ℕ, A1 ⊆ A0 ∧ A1.Infinite ∧ ((∀ n ∈ A1, ∀ i, γ n i = 0) ∨
      (∀ n ∈ A1, ∃ i, γ n i ≠ 0)) := by
    rcases hsplit with hc | hc
    · exact ⟨_, Set.inter_subset_left, hc, Or.inl fun n hn => hn.2⟩
    · refine ⟨_, Set.diff_subset, hc, Or.inr fun n hn => ?_⟩
      have h1 : ¬ ∀ i, γ n i = 0 := hn.2
      exact not_forall.1 h1
  obtain ⟨A1, hA10, hA1i, hcase⟩ := hA1
  -- the vectors
  set v : ℕ → Fin (s + h) → ℤ := fun n => Fin.append (x n) (y n) with hv
  obtain ⟨M, hMA, hMi, hgen⟩ := generic_span v A1 hA1i
  have hMA0 : ∀ n ∈ M, n ∈ A0 := fun n hn => hA10 (hMA hn)
  set W := spanW v M with hW
  have hvx : ∀ n i, v n (Fin.castAdd h i) = x n i := fun n i => by
    simp only [hv, Fin.append_left]
  have hvy : ∀ n t, v n (Fin.natAdd s t) = y n t := fun n t => by
    simp only [hv, Fin.append_right]
  set pf : Fin s → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := fun i => pfF s h i with hpf
  set pg : Fin (h : ℕ) → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := fun t => pgF s h t with hpg
  set Fl : Fin s → Fin s → (Fin (s + h) → ℚ) →ₗ[ℚ] ℚ := fun i j => FlF bs θ i j with hFl
  set vq : ℕ → Fin (s + h) → ℚ := fun n j => (v n j : ℚ) with hvq
  have hpfv : ∀ n i, pf i (vq n) = (D n : ℚ) * L * γ n i := fun n i => by
    simp only [hpf, pfF, LinearMap.proj_apply, hvq, hvx, hxq]
  have hpgv : ∀ n ∈ A0, ∀ t, pg t (vq n) = (D n : ℚ) * L * (1 / (l (bs t) : ℚ) ^ mm n t) :=
    fun n hn t => by
      simp only [hpg, pgF, LinearMap.proj_apply, hvq, hvy, hyq n hn]
  have hFv : ∀ n ∈ A0, ∀ i j, Fl i j (vq n) = (D n : ℚ) * L * (Tv n i - Tv n j) := by
    intro n hn i j
    have hθv : ∀ i, pthF bs θ i (vq n) = (D n : ℚ) * L
        * ∑ t ∈ univ.filter (fun t => bs t = i), θ t * (1 / (l (bs t) : ℚ) ^ mm n t) := by
      intro i
      simp only [pthF, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      have h1 : pgF s h t (vq n) = (D n : ℚ) * L * (1 / (l (bs t) : ℚ) ^ mm n t) := hpgv n hn t
      rw [h1]; ring
    have h2 : Fl i j (vq n) = pf i (vq n) - pf j (vq n) + pthF bs θ i (vq n)
        - pthF bs θ j (vq n) := by
      simp only [hFl, FlF, hpf, LinearMap.sub_apply, LinearMap.add_apply]
    rw [h2, hpfv, hpfv, hθv, hθv, hTdiff n hn i j]
    ring
  set gW : Fin (h : ℕ) → Module.Dual ℚ W := fun t => (pg t).comp W.subtype with hgW
  set H : Submodule ℚ (Module.Dual ℚ W) := Submodule.span ℚ (Set.range gW) with hH
  set fW : Fin s → Module.Dual ℚ W := fun i => (pf i).comp W.subtype with hfW
  -- the case in which a difference of the later approximations lies in the span of the `g`
  have hcaseA : ∀ i : Fin s, (Fl i i0).comp W.subtype ≠ 0 → (Fl i i0).comp W.subtype ∈ H → False := by
    intro i hF0 hFH
    obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hFH
    have hav : ∀ n ∈ M, ∑ t, a t * (y n t : ℚ) = (D n : ℚ) * L * (Tv n i - Tv n i0) := by
      intro n hn
      have h1 := LinearMap.congr_fun ha ⟨_, mem_spanW v hn⟩
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, hgW, LinearMap.comp_apply,
        Submodule.coe_subtype, smul_eq_mul] at h1
      rw [← hFv n (hMA0 n hn) i i0]
      refine Eq.trans (sum_congr rfl fun t _ => ?_) h1
      simp only [hpg, pgF, LinearMap.proj_apply, hvy]
    -- only finitely many members give zero
    set Zr : Set ℕ := {n | n ∈ M ∧ Tv n i = Tv n i0} with hZr
    have hZfin : Zr.Finite := by
      by_contra hinf
      refine hF0 (LinearMap.ext fun z => ?_)
      have hrel : ∀ n ∈ Zr, ∑ j, coeffs (Fl i i0) j * (v n j : ℚ) = 0 := by
        intro n hn
        have h1 : pair (coeffs (Fl i i0)) (vq n) = 0 := by
          rw [pair_coeffs, hFv n (hMA0 n hn.1), hn.2, sub_self, mul_zero]
        exact h1
      have h2 := hgen Zr (fun n hn => hn.1) hinf (coeffs (Fl i i0)) hrel z z.2
      rw [LinearMap.zero_apply, LinearMap.comp_apply, Submodule.coe_subtype, ← pair_coeffs]
      exact h2
    set A2 : Set ℕ := M \ Zr with hA2
    have hA2i : A2.Infinite := hMi.diff hZfin
    refine unit_sum (primes l) (primes_prime l) hST (fun _ => L) D L (fun _ => rfl) hL qu hqu0
      hqusupp y (fun n t => rfl) Y hYt ((s : ℝ) * R) (mul_nonneg (Nat.cast_nonneg _) (by linarith))
      ?_ a (2 * P) ρ (by linarith) hρ0 A2 hA2i ?_ (fun _ => 0) (fun _ => le_rfl)
      (fun n => (D n : ℚ) * L * (Tv n i - Tv n i0)) (fun n hn => hav n hn.1) ?_ ?_
    · intro n t
      have h1 : (qu n t : ℝ) ≤ (D n : ℝ) := by
        exact_mod_cast Nat.le_of_dvd (Nat.pos_of_ne_zero (hD0 n)) (hqudvd n t)
      have h2 : (D n : ℝ) ≤ exp ((s : ℝ) * R * Y n) := by
        have h3 : ∀ i, ((l i ^ m1 n i : ℕ) : ℝ) ≤ exp (R * Y n) := by
          intro i
          have hli : (0 : ℝ) < l i := by exact_mod_cast Nat.pos_of_ne_zero (hl0 i)
          have h9 : (m1 n i : ℝ) * log (l i) ≤ R * Y n :=
            (hposhi i _ (hc10 n) _ le_rfl).trans (le_trans (le_add_of_nonneg_right (hw0 n)) (hc1u n))
          rw [Nat.cast_pow, ← exp_log (pow_pos hli (m1 n i)), log_pow, exp_le_exp]
          exact h9
        have h4 : (D n : ℝ) ≤ ∏ _i : Fin s, exp (R * Y n) := by
          rw [hD, Nat.cast_prod]
          exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => h3 i
        rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul, ← mul_assoc] at h4
        exact h4
      exact h1.trans h2
    · intro n hn h0
      have h1 : ∑ t, a t * ((D n : ℚ) * (y n t : ℚ)) = (D n : ℚ) * ∑ t, a t * (y n t : ℚ) := by
        rw [mul_sum]; exact sum_congr rfl fun t _ => by ring
      rw [h1, hav n hn.1] at h0
      have h2 : Tv n i - Tv n i0 ≠ 0 := sub_ne_zero.2 fun he => hn.2 ⟨hn.1, he⟩
      exact mul_ne_zero (by exact_mod_cast hD0 n) (mul_ne_zero (hDL n) h2) h0
    · intro n hn
      exact mul_ne_zero (hDL n) (sub_ne_zero.2 fun he => hn.2 ⟨hn.1, he⟩)
    · intro n hn t
      have hn0 := hMA0 n hn.1
      have hyR : (y n t : ℝ) = (D n : ℝ) * L * (1 / (l (bs t) : ℝ) ^ mm n t) := by
        have := congrArg (fun q : ℚ => (q : ℝ)) (hyq n hn0 t)
        simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_one,
          Rat.cast_pow] using this
      have hDLR : (0 : ℝ) ≤ (D n : ℝ) * L := mul_nonneg (Nat.cast_nonneg _) hLR.le
      have hu : exp (-(c1 n)) ≤ 1 / (l (bs t) : ℝ) ^ mm n t := by
        have hli : (0 : ℝ) < l (bs t) := by exact_mod_cast Nat.pos_of_ne_zero (hl0 _)
        have h9 : (mm n t : ℝ) * log (l (bs t)) ≤ c1 n := hposhi _ _ (hc10 n) _ (hmm n hn0 t).2.1
        rw [one_div, exp_neg]
        refine inv_anti₀ (pow_pos hli _) ?_
        rw [← exp_log (pow_pos hli (mm n t)), log_pow, exp_le_exp]
        exact h9
      have h1 : |(((D n : ℚ) * L * (Tv n i - Tv n i0) : ℚ) : ℝ)|
          ≤ (D n : ℝ) * L * (2 * P * exp (-(c1 n + w n))) := by
        push_cast
        rw [abs_mul, abs_of_nonneg hDLR]
        exact mul_le_mul_of_nonneg_left (hTclose n i i0) hDLR
      refine h1.trans ?_
      rw [hyR]
      have e : exp (-(c1 n + w n)) = exp (-(ρ * Y n)) * exp (-(c1 n)) := by
        rw [← exp_add]; congr 1; simp only [hw]; ring
      rw [e]
      have h2 := mul_le_mul_of_nonneg_left hu
        (mul_nonneg (mul_nonneg hDLR (by linarith : (0 : ℝ) ≤ 2 * P)) (exp_pos (-(ρ * Y n))).le)
      refine le_trans (le_of_eq (by ring)) (h2.trans (le_of_eq (by ring)))
  -- some difference does not vanish on `W`
  have hexF : ∃ i : Fin s, (Fl i i0).comp W.subtype ≠ 0 := by
    by_contra hcon2
    push Not at hcon2
    obtain ⟨n, hn⟩ := hMi.nonempty
    obtain ⟨i, hi⟩ := hTne n
    have h1 := LinearMap.congr_fun (hcon2 i) ⟨_, mem_spanW v hn⟩
    rw [LinearMap.zero_apply, LinearMap.comp_apply, Submodule.coe_subtype] at h1
    have h2 : Fl i i0 (vq n) = 0 := h1
    rw [hFv n (hMA0 n hn)] at h2
    exact mul_ne_zero (hDL n) (sub_ne_zero.2 hi) h2
  obtain ⟨is, his⟩ := hexF
  have hFmod0 : ∀ i j, (∀ q, fW q = 0) → (Fl i j).comp W.subtype ∈ H := by
    intro i j h0
    have hθH : ∀ i, (pthF bs θ i).comp W.subtype ∈ H := by
      intro i
      have e : (pthF bs θ i).comp W.subtype = ∑ t ∈ univ.filter (fun t => bs t = i), θ t • gW t := by
        refine LinearMap.ext fun z => ?_
        simp only [pthF, hgW, hpg, LinearMap.comp_apply, Submodule.coe_subtype, LinearMap.sum_apply,
          LinearMap.smul_apply]
      rw [e]
      exact Submodule.sum_mem _ fun t _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self t))
    have e : (Fl i j).comp W.subtype
        = (fW i - fW j) + ((pthF bs θ i).comp W.subtype - (pthF bs θ j).comp W.subtype) := by
      refine LinearMap.ext fun z => ?_
      simp only [hFl, FlF, hfW, hpf, LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.add_apply]
      ring
    rw [e, h0, h0, sub_zero, zero_add]
    exact H.sub_mem (hθH i) (hθH j)
  rcases hcase with hzero | hnz
  · -- all the `γ` vanish
    have hf0 : ∀ i, fW i = 0 := by
      intro i
      refine LinearMap.ext fun z => ?_
      have hrel : ∀ n ∈ M, ∑ j, coeffs (pf i) j * (v n j : ℚ) = 0 := by
        intro n hn
        have h1 : pair (coeffs (pf i)) (vq n) = 0 := by
          rw [pair_coeffs, hpfv, hzero n (hMA hn) i, mul_zero]
        exact h1
      have h2 := hgen M subset_rfl hMi (coeffs (pf i)) hrel z z.2
      rw [LinearMap.zero_apply]
      simp only [hfW, LinearMap.comp_apply, Submodule.coe_subtype]
      rw [← pair_coeffs]
      exact h2
    exact hcaseA is his (hFmod0 is i0 hf0)
  -- the relations when some `γ` is not zero
  have hγclose : ∀ n i j, |(γ n i : ℝ) - γ n j| ≤ 2 * P * exp (-(c0 n + w n)) := by
    intro n i j
    have e : (γ n i : ℝ) - γ n j = (ξ n - η n j) - (ξ n - η n i) := by
      simp only [hγ, Rat.cast_sub]; ring
    rw [e]
    refine (abs_sub _ _).trans (le_trans (add_le_add (hηc n j) (hηc n i)) (le_of_eq ?_))
    ring
  have huc : ∀ n ∈ A0, ∀ t, |((1 / (l (bs t) : ℚ) ^ mm n t : ℚ) : ℝ)| ≤ exp (-(c0 n + w n)) := by
    intro n hn t
    have hli : (0 : ℝ) < l (bs t) := by exact_mod_cast Nat.pos_of_ne_zero (hl0 _)
    push_cast
    rw [abs_of_nonneg (div_nonneg zero_le_one (pow_nonneg hli.le _)), one_div, exp_neg]
    refine inv_anti₀ (exp_pos _) ?_
    rw [← exp_log (pow_pos hli (mm n t)), log_pow, exp_le_exp]
    exact (hmm n hn t).2.2.le
  obtain ⟨C0, hC0⟩ := log_gcdA hl (univ : Finset (Fin s)) hne
  set lc := lam l univ hne with hlc
  have hlc0 : 0 ≤ lc := lam_nonneg l univ hne
  have hlc1 : lc ≤ 1 := lam_le_one hl univ hne
  have hlcAll : lamAll l = lc := dif_pos hne
  set C2 : ℝ := exp C0 + 2 * P with hC2
  have hC20 : 0 < C2 := by have := exp_pos C0; rw [hC2]; linarith
  have hγb : ∀ n i, |(γ n i : ℝ)| ≤ C2 * exp (-(lc * c0 n)) := by
    intro n i
    have hexpR : exp (-(c0 n + w n)) ≤ exp (-(lc * c0 n)) := by
      rw [exp_le_exp]
      have h1 := mul_le_mul_of_nonneg_right hlc1 (hc00 n)
      have h2 := hw0 n
      linarith
    have hgap : 1 / (gc n : ℝ) ≤ exp C0 * exp (-(lc * c0 n)) := by
      have h1 := (hC0 (c0 n) (hc00 n)).1
      have hgR : (0 : ℝ) < gc n := by exact_mod_cast hgc0 n
      have h2 : exp (lc * c0 n - C0) ≤ (gc n : ℝ) := by
        rw [← exp_log hgR, exp_le_exp]; exact h1
      have e : exp C0 * exp (-(lc * c0 n)) = (exp (lc * c0 n - C0))⁻¹ := by
        rw [← exp_add, ← exp_neg]; congr 1; ring
      rw [e, one_div]
      exact inv_anti₀ (exp_pos _) h2
    have h1 : |(γ n i0 : ℝ)| ≤ exp C0 * exp (-(lc * c0 n)) := by
      have hgR : (0 : ℝ) < gc n := by exact_mod_cast hgc0 n
      have h2 : |η n i0 - b0 n| ≤ 1 / ((L * gc n : ℕ) : ℚ) := by
        have h3 := abs_sub_round (η n i0 * ((L * gc n : ℕ) : ℚ))
        have e : η n i0 - b0 n = (η n i0 * ((L * gc n : ℕ) : ℚ)
            - round (η n i0 * ((L * gc n : ℕ) : ℚ))) / ((L * gc n : ℕ) : ℚ) := by
          simp only [hb0]
          rw [sub_div, mul_div_cancel_right₀ _ (hLg n)]
        have hpos : (0 : ℚ) < ((L * gc n : ℕ) : ℚ) :=
          lt_of_le_of_ne (Nat.cast_nonneg _) (hLg n).symm
        rw [e, abs_div, abs_of_pos hpos]
        exact div_le_div_of_nonneg_right (le_trans h3 (by norm_num)) hpos.le
      have h4 : |(γ n i0 : ℝ)| ≤ 1 / ((L : ℝ) * gc n) := by
        have := (Rat.cast_le (K := ℝ)).2 h2
        simpa only [hγ, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
          Nat.cast_mul, Rat.cast_mul] using this
      exact h4.trans (le_trans (one_div_le_one_div_of_le hgR
        (le_mul_of_one_le_left hgR.le hL1)) hgap)
    have h5 : |(γ n i : ℝ)| ≤ |(γ n i0 : ℝ)| + 2 * P * exp (-(c0 n + w n)) := by
      have h6 := hγclose n i i0
      have h7 := abs_sub_abs_le_abs_sub (γ n i : ℝ) (γ n i0)
      linarith
    have h8 : 2 * P * exp (-(c0 n + w n)) ≤ 2 * P * exp (-(lc * c0 n)) :=
      mul_le_mul_of_nonneg_left hexpR (by linarith)
    have e : C2 * exp (-(lc * c0 n))
        = exp C0 * exp (-(lc * c0 n)) + 2 * P * exp (-(lc * c0 n)) := by
      rw [hC2]; ring
    linarith
  have hMA1 : ∀ n ∈ M, ∀ i, InLat (L * l i ^ ⌊c0 n / log (l i)⌋₊) (γ n i) := fun n _ i =>
    ⟨zg n i, hzg n i⟩
  have hwt : Tendsto w atTop atTop := hYt.const_mul_atTop hρ0
  have hones := ones_mem (s := s) (h := h) l hl hs0 L hL P hP0 D hD0 γ
    (fun n t => 1 / (l (bs t) : ℚ) ^ mm n t) x y M hMi hxq (fun n hn t => hyq n (hMA0 n hn) t)
    c0 w hc00 hwt hγclose (fun n hn t => huc n (hMA0 n hn) t) (fun n i => ⟨zg n i, hzg n i⟩)
    (fun n hn => hnz n (hMA hn))
  exact relations_case l hl hs hST L hL P hP0 R T δ0 hR hT1 hT2 hTR hTb hδ0pos hδ1 Y c0 c1 w hYt
    hY0 hw0 hc00 hc10 hc0u hc1l hc1u m0 m1
    (fun n i => Nat.floor_le (div_nonneg (hc00 n) (hlog i).le))
    (fun n i => hposhi i _ (hc10 n) _ le_rfl) hm01 γ C2 lc hC20 hlc0 hlcAll hγb Tv hTclose bs θ D
    (fun n => rfl) qu hqu0 hqudvd x y zg (fun n i => rfl) (fun n t => rfl) hxq M hMi hgen i0
    (fun n hn i j => hFv n (hMA0 n hn) i j) (fun n hn => hnz n (hMA hn)) hones hcaseA ⟨is, his⟩

end TwoPrimesFlag
