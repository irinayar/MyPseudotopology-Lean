import LeanCheck.TwoPrimesCountSizes

/-!
# TwoPrimes: the data at one height
-/

namespace TwoPrimesFlag

open Finset Real TwoPrimesDigits TwoPrimesNoCommonPrime TwoPrimesExactRatio

set_option maxHeartbeats 4000000 in
-- the data of one height at which the conclusion fails
lemma mkPoint {s : ℕ} (l : Fin s → ℕ) (hl : ∀ t, 2 ≤ l t) (hs0 : 0 < s) (L : ℕ) (hL : L ≠ 0)
    (R β P : ℝ) (hP : ∀ i, (l i : ℝ) ≤ P) (hP0 : 0 ≤ P) (δ0 ρ C0 lc C2 C9 Kc : ℝ)
    (hδ0pos : 0 < δ0) (hδ2 : δ0 ≤ R - β) (hδ3 : δ0 ≤ (R - 1) / 4) (hR : 1 < R)
    (K En : ℕ) (hEn : En = ∑ i, (l i - 1) ^ 2) (hρ : ρ = δ0 / ((K : ℝ) + 1))
    (hne : (univ : Finset (Fin s)).Nonempty) (hlc : lc = lam l univ hne)
    (hC0 : ∀ Y : ℝ, 0 ≤ Y → lam l univ hne * Y - C0 ≤ log (gcdA l univ Y) ∧
      log (gcdA l univ Y) ≤ lam l univ hne * Y)
    (hC2 : C2 = exp C0 + 2 * P) (hC9def : C9 = (s : ℝ) * R + R + 1)
    (hKc : Kc = (L : ℝ) * (C2 + 2 * P + 2)) (hKc1 : 1 ≤ Kc)
    (i0 : Fin s) (Y : ℝ) (hY0 : 0 < Y) (hYKc : log Kc ≤ Y)
    (ξ : ℝ) (α : Fin s → ℕ → ℚ) (hApp : ∀ i, Approx (l i) ξ (α i))
    (hLat : ∀ i n, InLat (L * l i ^ n) (α i n)) (F : Finset (Fin s × ℕ)) (hF : F.card ≤ K)
    (hFm : ∀ (i : Fin s) (j : ℕ), Y < (j : ℝ) * log (l i) → (j : ℝ) * log (l i) ≤ R * Y →
      α i j - α i (j - 1) ≠ 0 → (i, j) ∈ F)
    (hfar : ∀ z : ℤ, P * exp (-(β * Y)) < |ξ - (z : ℝ) / ((L : ℝ) * gAll l (R * Y))|) :
    ∃ (hh : Fin (K + 1)) (g : Fin (hh : ℕ) → Fin s × (Finset.Icc (-(En : ℤ)) En))
      (pt : Point l L P C2 lc R δ0 ρ (fun t => (g t).1)
        (fun t => (((g t).2.1 : ℤ) : ℚ) / ((l (g t).1 : ℚ) - 1)) i0 Y),
      (∀ q, ∃ z : ℤ, qform (fun t => (g t).1)
          (fun t => (((g t).2.1 : ℤ) : ℚ) / ((l (g t).1 : ℚ) - 1)) q (fun j => (pt.v j : ℚ)) = (z : ℚ)) ∧
      (∀ q, |((qform (fun t => (g t).1)
          (fun t => (((g t).2.1 : ℤ) : ℚ) / ((l (g t).1 : ℚ) - 1)) q
          (fun j => (pt.v j : ℚ)) : ℚ) : ℝ)| ≤ exp (C9 * Y)) := by
  classical
  have hi0u : i0 ∈ (univ : Finset (Fin s)) := mem_univ _
  have hlog : ∀ i, 0 < log (l i) := fun i =>
    log_pos (by exact_mod_cast (show 1 < l i by have := hl i; omega))
  have hl0 : ∀ i, l i ≠ 0 := fun i => by have := hl i; omega
  have hLR : (0 : ℝ) < L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast Nat.pos_of_ne_zero hL
  have hKR : (0 : ℝ) ≤ K := Nat.cast_nonneg _
  have hK1 : (0 : ℝ) < (K : ℝ) + 1 := by linarith
  have hρ0 : 0 < ρ := by rw [hρ]; exact div_pos hδ0pos hK1
  have hlc0 : 0 ≤ lc := by rw [hlc]; exact lam_nonneg l univ hne
  have hlc1 : lc ≤ 1 := by rw [hlc]; exact lam_le_one hl univ hne
  have hC20 : 0 < C2 := by have := exp_pos C0; rw [hC2]; linarith
  have hC90 : 0 ≤ C9 := by
    have : 0 ≤ (s : ℝ) * R := mul_nonneg (Nat.cast_nonneg _) (by linarith)
    rw [hC9def]; linarith
  set S := primes l with hSdef
  -- the two free pieces
  set w : ℝ := ρ * Y with hw
  have hw0 : 0 < w := mul_pos hρ0 hY0
  have hpiece : ∀ a : ℝ, ∃ c : ℝ, a ≤ c ∧ c + w ≤ a + δ0 * Y ∧
      ∀ x ∈ F, ¬(c < (x.2 : ℝ) * log (l x.1) ∧ (x.2 : ℝ) * log (l x.1) ≤ c + w) := by
    intro a
    obtain ⟨q, hq, hfree⟩ := free_piece F hF (fun x => (x.2 : ℝ) * log (l x.1)) a w hw0
    refine ⟨a + q * w, le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg _) hw0.le), ?_, hfree⟩
    have h1 : ((q : ℝ) + 1) * w ≤ ((K : ℝ) + 1) * w := by
      refine mul_le_mul_of_nonneg_right ?_ hw0.le
      have : (q : ℝ) ≤ K := by exact_mod_cast hq
      linarith
    have h2 : ((K : ℝ) + 1) * w = δ0 * Y := by
      rw [hw, hρ]; field_simp
    have h3 : a + (q : ℝ) * w + w = a + ((q : ℝ) + 1) * w := by ring
    rw [h3]
    linarith
  obtain ⟨c0, hc0a, hc0b, hc0f⟩ := hpiece Y
  obtain ⟨c1, hc1a, hc1b, hc1f⟩ := hpiece ((R - δ0) * Y)
  have hc0u : c0 + w ≤ (1 + δ0) * Y := hc0b.trans (le_of_eq (by ring))
  have hc1u : c1 + w ≤ R * Y := hc1b.trans (le_of_eq (by ring))
  have hsep : c0 + w ≤ c1 := by
    refine hc0u.trans (le_trans ?_ hc1a)
    exact mul_le_mul_of_nonneg_right (by linarith) hY0.le
  have hc00 : 0 ≤ c0 := le_trans hY0.le hc0a
  have hc10 : 0 ≤ c1 := le_trans hc00 (le_trans (le_add_of_nonneg_right hw0.le) hsep)
  set m0 : Fin s → ℕ := fun i => ⌊c0 / log (l i)⌋₊ with hm0
  set m1 : Fin s → ℕ := fun i => ⌊c1 / log (l i)⌋₊ with hm1
  have hm01 : ∀ i, m0 i ≤ m1 i := fun i => Nat.floor_le_floor
    (div_le_div_of_nonneg_right (le_trans (le_add_of_nonneg_right hw0.le) hsep) (hlog i).le)
  have hposlo : ∀ (i : Fin s) (x : ℝ) (j : ℕ), ⌊x / log (l i)⌋₊ < j → x < (j : ℝ) * log (l i) := by
    intro i x j hj
    have h3 : x / log (l i) < (j : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast Nat.succ_le_of_lt hj)
    exact (div_lt_iff₀ (hlog i)).1 h3
  have hposhi : ∀ (i : Fin s) (x : ℝ), 0 ≤ x → ∀ j : ℕ, j ≤ ⌊x / log (l i)⌋₊ →
      (j : ℝ) * log (l i) ≤ x := by
    intro i x hx j hj
    have h5 : (j : ℝ) ≤ x / log (l i) :=
      le_trans (by exact_mod_cast hj) (Nat.floor_le (div_nonneg hx (hlog i).le))
    exact (le_div_iff₀ (hlog i)).1 h5
  have hfreeclose : ∀ c : ℝ, 0 ≤ c → Y ≤ c → c + w ≤ R * Y →
      (∀ x ∈ F, ¬(c < (x.2 : ℝ) * log (l x.1) ∧ (x.2 : ℝ) * log (l x.1) ≤ c + w)) →
      ∀ i, |ξ - (α i ⌊c / log (l i)⌋₊ : ℝ)| ≤ P * exp (-(c + w)) := by
    intro c hc hYc hcR hfree i
    have hcw : 0 ≤ c + w := add_nonneg hc hw0.le
    set a := ⌊c / log (l i)⌋₊ with ha
    set b := ⌊(c + w) / log (l i)⌋₊ with hb
    have hab : a ≤ b := Nat.floor_le_floor
      (div_le_div_of_nonneg_right (le_add_of_nonneg_right hw0.le) (hlog i).le)
    have hconst : α i a = α i b := by
      refine alpha_const hab fun j hj hjb => ?_
      by_contra h0
      have h1 : c < (j : ℝ) * log (l i) := hposlo i c j hj
      have h2 : (j : ℝ) * log (l i) ≤ c + w := hposhi i _ hcw j hjb
      have hmem := hFm i j (lt_of_le_of_lt hYc h1) (h2.trans hcR) h0
      exact hfree _ hmem ⟨h1, h2⟩
    have h6 := (hApp i).close b
    rw [← hconst] at h6
    refine h6.trans ((pow_floor_bound (hl i) hcw).trans ?_)
    exact mul_le_mul_of_nonneg_right (hP i) (exp_pos _).le
  set η : Fin s → ℚ := fun i => α i (m0 i) with hη
  set Tv : Fin s → ℚ := fun i => α i (m1 i) with hTv
  have hηc : ∀ i, |ξ - (η i : ℝ)| ≤ P * exp (-(c0 + w)) := fun i =>
    hfreeclose c0 hc00 hc0a (le_trans hsep (le_trans (le_add_of_nonneg_right hw0.le) hc1u))
      hc0f i
  have hTc : ∀ i, |ξ - (Tv i : ℝ)| ≤ P * exp (-(c1 + w)) := fun i =>
    hfreeclose c1 hc10 (le_trans hc0a (le_trans (le_add_of_nonneg_right hw0.le) hsep))
      hc1u hc1f i
  -- the marks between the two pieces
  set U : Finset (Fin s × ℕ) :=
    F.filter fun x => m0 x.1 < x.2 ∧ x.2 ≤ m1 x.1 ∧ α x.1 x.2 - α x.1 (x.2 - 1) ≠ 0 with hU
  have hUcard : U.card < K + 1 := Nat.lt_succ_of_le (le_trans (card_filter_le _ _) hF)
  have hUe : ∀ x ∈ U, ∃ e : ℤ, e ∈ Finset.Icc (-(En : ℤ)) En ∧
      α x.1 x.2 - α x.1 (x.2 - 1) = e / (((l x.1 : ℚ) - 1) * (l x.1 : ℚ) ^ x.2) := by
    intro x hx
    have hx1 : 1 ≤ x.2 := by
      have := (mem_filter.1 hx).2.1
      omega
    obtain ⟨e, he, heq⟩ := (hApp x.1).step x.2 hx1
    refine ⟨e, ?_, heq⟩
    have h1 : |e| ≤ ((l x.1 : ℤ) - 1) ^ 2 := by exact_mod_cast he
    have h2 : ((l x.1 : ℤ) - 1) ^ 2 ≤ (En : ℤ) := by
      have h3 : (l x.1 - 1) ^ 2 ≤ En := hEn ▸
        single_le_sum (f := fun i => (l i - 1) ^ 2) (fun _ _ => Nat.zero_le _) (mem_univ x.1)
      have h4 : ((l x.1 - 1 : ℕ) : ℤ) = (l x.1 : ℤ) - 1 := by
        have := hl x.1; omega
      rw [← h4]
      exact_mod_cast h3
    exact Finset.mem_Icc.2 (abs_le.1 (h1.trans h2))
  choose! ee heeI heeq using hUe
  obtain ⟨hh, g, hginj, hgim⟩ : ∃ hh : Fin (K + 1), ∃ g : Fin (hh : ℕ) → Fin s × ℕ,
      Function.Injective g ∧ univ.image g = U := by
    refine ⟨⟨U.card, hUcard⟩, fun t => (U.equivFin.symm t).1, ?_, ?_⟩
    · intro a b hab
      exact U.equivFin.symm.injective (Subtype.ext hab)
    · refine Finset.Subset.antisymm (image_subset_iff.2 fun t _ => (U.equivFin.symm t).2)
        fun x hx => mem_image.2 ⟨U.equivFin ⟨x, hx⟩, mem_univ _, ?_⟩
      simp only [Equiv.symm_apply_apply]
  have hgU : ∀ t, g t ∈ U := fun t => by
    rw [← hgim]; exact mem_image_of_mem _ (mem_univ t)
  set g' : Fin (hh : ℕ) → Fin s × (Finset.Icc (-(En : ℤ)) En) :=
    fun t => ((g t).1, ⟨ee (g t), heeI _ (hgU t)⟩) with hg'
  set bs : Fin (hh : ℕ) → Fin s := fun t => (g t).1 with hbs
  set θ : Fin (hh : ℕ) → ℚ := fun t => (ee (g t) : ℚ) / ((l (bs t) : ℚ) - 1) with hθ
  set mm : Fin (hh : ℕ) → ℕ := fun t => (g t).2 with hmm
  have hmmb : ∀ t, m0 (bs t) < mm t ∧ mm t ≤ m1 (bs t) ∧ c0 + w < (mm t : ℝ) * log (l (bs t)) := by
    intro t
    have h4 := (mem_filter.1 (hgU t)).2
    refine ⟨h4.1, h4.2.1, ?_⟩
    have h5 : c0 < ((g t).2 : ℝ) * log (l (g t).1) := hposlo _ _ _ h4.1
    exact not_le.1 fun hle => hc0f (g t) (mem_filter.1 (hgU t)).1 ⟨h5, hle⟩
  have htau : ∀ i, Tv i = η i + ∑ t ∈ univ.filter (fun t => bs t = i), θ t / (l i : ℚ) ^ mm t := by
    intro i
    have htel : Tv i = η i + ∑ j ∈ Finset.Ioc (m0 i) (m1 i), (α i j - α i (j - 1)) := by
      have : ∀ b, m0 i ≤ b → α i b = α i (m0 i)
          + ∑ j ∈ Finset.Ioc (m0 i) b, (α i j - α i (j - 1)) := by
        intro b hb0
        induction b, hb0 using Nat.le_induction with
        | base => rw [Finset.Ioc_self, sum_empty, add_zero]
        | succ b hb0 ih =>
          rw [Finset.sum_Ioc_succ_top hb0, ← add_assoc, ← ih, Nat.add_sub_cancel]
          ring
      exact this _ (hm01 i)
    rw [htel]
    congr 1
    have hsupp : ∑ j ∈ Finset.Ioc (m0 i) (m1 i), (α i j - α i (j - 1))
        = ∑ x ∈ U.filter (fun x => x.1 = i), (α x.1 x.2 - α x.1 (x.2 - 1)) := by
      rw [← Finset.sum_filter_ne_zero]
      refine sum_bij (fun j _ => (i, j)) (fun j hj => ?_) (fun a _ b _ hab => ?_)
        (fun x hx => ?_) (fun j _ => rfl)
      · obtain ⟨hj1, hj2⟩ := mem_filter.1 hj
        obtain ⟨hj3, hj4⟩ := Finset.mem_Ioc.1 hj1
        have hposj1 : c0 < (j : ℝ) * log (l i) := hposlo _ _ _ hj3
        have hposj2 : (j : ℝ) * log (l i) ≤ c1 := hposhi _ _ hc10 _ hj4
        have hmem := hFm i j (lt_of_le_of_lt hc0a hposj1)
          (hposj2.trans (le_trans (le_add_of_nonneg_right hw0.le) hc1u)) hj2
        refine mem_filter.2 ⟨mem_filter.2 ⟨hmem, hj3, hj4, hj2⟩, rfl⟩
      · exact (Prod.mk.inj hab).2
      · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
        obtain ⟨_, hx3, hx4, hx5⟩ := mem_filter.1 hx1
        subst hx2
        exact ⟨x.2, mem_filter.2 ⟨Finset.mem_Ioc.2 ⟨hx3, hx4⟩, hx5⟩, rfl⟩
    rw [hsupp]
    symm
    refine sum_bij (fun t _ => g t) (fun t ht => ?_) (fun a _ b _ hab => hginj hab)
      (fun x hx => ?_) (fun t ht => ?_)
    · exact mem_filter.2 ⟨hgU t, (mem_filter.1 ht).2⟩
    · obtain ⟨hx1, hx2⟩ := mem_filter.1 hx
      rw [← hgim] at hx1
      obtain ⟨t, _, ht⟩ := mem_image.1 hx1
      refine ⟨t, mem_filter.2 ⟨mem_univ _, ?_⟩, ht⟩
      change (g t).1 = i
      rw [ht]; exact hx2
    · have hti : bs t = i := (mem_filter.1 ht).2
      rw [heeq _ (hgU t)]
      simp only [hθ, hmm]
      rw [← hti, div_div]
  -- the common grid and the vectors
  set gc : ℕ := gAll l c0 with hgc
  have hgc0 : 0 < gc := gcdA_pos hl univ hne c0
  set b0 : ℚ := (round (η i0 * ((L * gc : ℕ) : ℚ)) : ℚ) / ((L * gc : ℕ) : ℚ) with hb0
  have hLg : ((L * gc : ℕ) : ℚ) ≠ 0 := by exact_mod_cast mul_ne_zero hL hgc0.ne'
  have hblat : InLat (L * gc) b0 :=
    ⟨round (η i0 * ((L * gc : ℕ) : ℚ)), by simp only [hb0]; rw [div_mul_cancel₀ _ hLg]⟩
  set γ : Fin s → ℚ := fun i => η i - b0 with hγ
  have hγlat : ∀ i, InLat (L * l i ^ m0 i) (γ i) := fun i =>
    (hLat i (m0 i)).sub (hblat.mono (mul_dvd_mul_left L (gcdA_dvd l univ c0 (mem_univ i))))
  set D : ℕ := ∏ i, l i ^ m1 i with hD
  have hD0 : D ≠ 0 := prod_ne_zero_iff.2 fun i _ => pow_ne_zero _ (hl0 i)
  have hdvd1 : ∀ i, l i ^ m1 i ∣ D := fun i =>
    dvd_prod_of_mem (fun i => l i ^ m1 i) (mem_univ i)
  have hdvd0 : ∀ i, l i ^ m0 i ∣ D := fun i => (pow_dvd_pow _ (hm01 i)).trans (hdvd1 i)
  choose zg hzg using hγlat
  set x : Fin s → ℤ := fun i => ((D / l i ^ m0 i : ℕ) : ℤ) * zg i with hx
  have hxq : ∀ i, (x i : ℚ) = (D : ℚ) * (L : ℚ) * γ i := by
    intro i
    have h1 : ((l i ^ m0 i : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero (m0 i) (hl0 i)
    have h2 : ((D / l i ^ m0 i : ℕ) : ℚ) = (D : ℚ) / ((l i ^ m0 i : ℕ) : ℚ) :=
      Nat.cast_div (hdvd0 i) h1
    have h3 : (zg i : ℚ) = γ i * ((L : ℚ) * ((l i ^ m0 i : ℕ) : ℚ)) := by
      rw [← hzg i, Nat.cast_mul]
    simp only [hx, Int.cast_mul, Int.cast_natCast]
    rw [h2, h3]
    field_simp
  set qu : Fin (hh : ℕ) → ℕ := fun t => D / l (bs t) ^ mm t with hqu
  have hudvd : ∀ t, l (bs t) ^ mm t ∣ D := fun t =>
    (pow_dvd_pow _ (hmmb t).2.1).trans (hdvd1 _)
  have hqu0 : ∀ t, qu t ≠ 0 := by
    intro t
    simp only [hqu]
    rw [Nat.div_ne_zero_iff]
    exact ⟨pow_ne_zero _ (hl0 _), Nat.le_of_dvd (Nat.pos_of_ne_zero hD0) (hudvd t)⟩
  have hqudvd : ∀ t, qu t ∣ D := fun t => Nat.div_dvd_of_dvd (hudvd t)
  have hDsupp : D.primeFactors ⊆ primes l := by
    intro r hr
    rw [Nat.mem_primeFactors] at hr
    obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hr.1.prime _).1 hr.2.1
    exact prime_mem_primes hl hr.1 (hr.1.dvd_of_dvd_pow hi)
  have hqusupp : ∀ t, (qu t).primeFactors ⊆ primes l := fun t =>
    (Nat.primeFactors_mono (hqudvd t) hD0).trans hDsupp
  set y : Fin (hh : ℕ) → ℤ := fun t => ((L * qu t : ℕ) : ℤ) with hy
  have hyq : ∀ t, (y t : ℚ) = (D : ℚ) * (L : ℚ) * (1 / (l (bs t) : ℚ) ^ mm t) := by
    intro t
    have h1 : ((l (bs t) ^ mm t : ℕ) : ℚ) ≠ 0 := by exact_mod_cast pow_ne_zero (mm t) (hl0 _)
    have h2 : ((D / l (bs t) ^ mm t : ℕ) : ℚ) = (D : ℚ) / ((l (bs t) ^ mm t : ℕ) : ℚ) :=
      Nat.cast_div (hudvd t) h1
    have e1 : (y t : ℚ) = (L : ℚ) * ((D / l (bs t) ^ mm t : ℕ) : ℚ) := by
      simp only [hy, hqu, Int.cast_natCast, Nat.cast_mul, Int.cast_mul]
    rw [e1, h2, Nat.cast_pow]
    ring
  have hTdiff : ∀ i j, Tv i - Tv j = γ i - γ j
      + (∑ t ∈ univ.filter (fun t => bs t = i), θ t * (1 / (l (bs t) : ℚ) ^ mm t))
      - ∑ t ∈ univ.filter (fun t => bs t = j), θ t * (1 / (l (bs t) : ℚ) ^ mm t) := by
    intro i j
    have hsum : ∀ i, ∑ t ∈ univ.filter (fun t => bs t = i), θ t / (l i : ℚ) ^ mm t
        = ∑ t ∈ univ.filter (fun t => bs t = i), θ t * (1 / (l (bs t) : ℚ) ^ mm t) := by
      intro i
      refine sum_congr rfl fun t ht => ?_
      rw [(mem_filter.1 ht).2, mul_one_div]
    rw [htau i, htau j, hsum i, hsum j]
    simp only [hγ]
    ring
  have hTclose : ∀ i j, |(Tv i : ℝ) - Tv j| ≤ 2 * P * exp (-(c1 + w)) := by
    intro i j
    have e1 : (Tv i : ℝ) - Tv j = (ξ - Tv j) - (ξ - Tv i) := by ring
    rw [e1]
    refine (abs_sub _ _).trans (le_trans (add_le_add (hTc j) (hTc i)) (le_of_eq ?_))
    ring
  have hTne : ∃ i, Tv i ≠ Tv i0 := by
    by_contra hall
    push Not at hall
    have h1 : InLat (L * gAll l c1) (Tv i0) :=
      common_inLat hs0 L c1 fun i => by
        rw [← hall i]; exact hLat i (m1 i)
    have hc1R : c1 ≤ R * Y := le_trans (le_add_of_nonneg_right hw0.le) hc1u
    have h2 : InLat (L * gAll l (R * Y)) (Tv i0) :=
      h1.mono (mul_dvd_mul_left L (gAll_dvd_mono hl hc1R))
    obtain ⟨z, hz⟩ := h2
    have hden : (L : ℝ) * gAll l (R * Y) ≠ 0 :=
      mul_ne_zero hLR.ne' (by exact_mod_cast (gcdA_pos hl univ hne (R * Y)).ne')
    have e1 : (z : ℝ) / ((L : ℝ) * gAll l (R * Y)) = (Tv i0 : ℝ) := by
      rw [div_eq_iff hden]
      have := congrArg (fun q : ℚ => (q : ℝ)) hz
      push_cast at this
      exact this.symm
    have h3 := hfar z
    rw [e1] at h3
    have h4 : |ξ - (Tv i0 : ℝ)| ≤ P * exp (-(β * Y)) := by
      refine (hTc i0).trans (mul_le_mul_of_nonneg_left (exp_le_exp.2 ?_) hP0)
      have h5 : β * Y ≤ (R - δ0) * Y := mul_le_mul_of_nonneg_right (by linarith) hY0.le
      linarith
    exact absurd h3 (not_lt.2 h4)
  set v : Fin (s + (hh : ℕ)) → ℤ := Fin.append x y with hv
  have hvx : ∀ i, v (Fin.castAdd (hh : ℕ) i) = x i := fun i => by
    simp only [hv, Fin.append_left]
  have hvy : ∀ t, v (Fin.natAdd s t) = y t := fun t => by
    simp only [hv, Fin.append_right]
  set vq : Fin (s + (hh : ℕ)) → ℚ := fun j => (v j : ℚ) with hvq
  have hpfv : ∀ i, pfF s hh i vq = (D : ℚ) * L * γ i := fun i => by
    simp only [pf_apply, hvq, hvx, hxq]
  have hpgv : ∀ t, pgF s hh t vq = (D : ℚ) * L * (1 / (l (bs t) : ℚ) ^ mm t) := fun t => by
    simp only [pg_apply, hvq, hvy, hyq]
  have hFv : ∀ i j, FlF bs θ i j vq = (D : ℚ) * L * (Tv i - Tv j) := by
    intro i j
    have hθv : ∀ i, pthF bs θ i vq = (D : ℚ) * L
        * ∑ t ∈ univ.filter (fun t => bs t = i), θ t * (1 / (l (bs t) : ℚ) ^ mm t) := by
      intro i
      simp only [pthF, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      rw [mul_sum]
      refine sum_congr rfl fun t _ => ?_
      rw [hpgv]; ring
    have h2 : FlF bs θ i j vq = pfF s hh i vq - pfF s hh j vq + pthF bs θ i vq
        - pthF bs θ j vq := by
      simp only [FlF, LinearMap.sub_apply, LinearMap.add_apply]
    rw [h2, hpfv, hpfv, hθv, hθv, hTdiff i j]
    ring
  have hγclose : ∀ i j, |(γ i : ℝ) - γ j| ≤ 2 * P * exp (-(c0 + w)) := by
    intro i j
    have e1 : (γ i : ℝ) - γ j = (ξ - η j) - (ξ - η i) := by
      simp only [hγ, Rat.cast_sub]; ring
    rw [e1]
    refine (abs_sub _ _).trans (le_trans (add_le_add (hηc j) (hηc i)) (le_of_eq ?_))
    ring
  have hL1' : (1 : ℝ) ≤ L := hL1
  have hγb : ∀ i, |(γ i : ℝ)| ≤ C2 * exp (-(lc * c0)) := by
    intro i
    have hexpR : exp (-(c0 + w)) ≤ exp (-(lc * c0)) := by
      rw [exp_le_exp]
      have h1 := mul_le_mul_of_nonneg_right hlc1 hc00
      linarith
    have hgap : 1 / (gc : ℝ) ≤ exp C0 * exp (-(lc * c0)) := by
      have h1 : lc * c0 - C0 ≤ log (gc : ℝ) := by rw [hlc]; exact (hC0 c0 hc00).1
      have hgR : (0 : ℝ) < gc := by exact_mod_cast hgc0
      have h2 : exp (lc * c0 - C0) ≤ (gc : ℝ) := by
        rw [← exp_log hgR, exp_le_exp]; exact h1
      have e1 : exp C0 * exp (-(lc * c0)) = (exp (lc * c0 - C0))⁻¹ := by
        rw [← exp_add, ← exp_neg]; congr 1; ring
      rw [e1, one_div]
      exact inv_anti₀ (exp_pos _) h2
    have h1 : |(γ i0 : ℝ)| ≤ exp C0 * exp (-(lc * c0)) := by
      have hgR : (0 : ℝ) < gc := by exact_mod_cast hgc0
      have h2 : |η i0 - b0| ≤ 1 / ((L * gc : ℕ) : ℚ) := by
        have h3 := abs_sub_round (η i0 * ((L * gc : ℕ) : ℚ))
        have e1 : η i0 - b0 = (η i0 * ((L * gc : ℕ) : ℚ)
            - round (η i0 * ((L * gc : ℕ) : ℚ))) / ((L * gc : ℕ) : ℚ) := by
          simp only [hb0]
          rw [sub_div, mul_div_cancel_right₀ _ hLg]
        have hpos : (0 : ℚ) < ((L * gc : ℕ) : ℚ) := lt_of_le_of_ne (Nat.cast_nonneg _) hLg.symm
        rw [e1, abs_div, abs_of_pos hpos]
        exact div_le_div_of_nonneg_right (le_trans h3 (by norm_num)) hpos.le
      have h4 : |(γ i0 : ℝ)| ≤ 1 / ((L : ℝ) * gc) := by
        have := (Rat.cast_le (K := ℝ)).2 h2
        simpa only [hγ, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_one, Rat.cast_natCast,
          Nat.cast_mul, Rat.cast_mul] using this
      exact h4.trans (le_trans (one_div_le_one_div_of_le hgR
        (le_mul_of_one_le_left hgR.le hL1')) hgap)
    have h5 : |(γ i : ℝ)| ≤ |(γ i0 : ℝ)| + 2 * P * exp (-(c0 + w)) := by
      have h6 := hγclose i i0
      have h7 := abs_sub_abs_le_abs_sub (γ i : ℝ) (γ i0)
      linarith
    have h8 : 2 * P * exp (-(c0 + w)) ≤ 2 * P * exp (-(lc * c0)) :=
      mul_le_mul_of_nonneg_left hexpR (by linarith)
    have e1 : C2 * exp (-(lc * c0))
        = exp C0 * exp (-(lc * c0)) + 2 * P * exp (-(lc * c0)) := by
      rw [hC2]; ring
    linarith
  have hDR : (0 : ℝ) < D := by exact_mod_cast Nat.pos_of_ne_zero hD0
  have hDL0 : (0 : ℝ) ≤ (D : ℝ) * L := mul_nonneg hDR.le hLR.le
  have hupos : ∀ t, (0 : ℝ) < 1 / (l (bs t) : ℝ) ^ mm t := fun t => by
    have hli : (0 : ℝ) < l (bs t) := by exact_mod_cast Nat.pos_of_ne_zero (hl0 _)
    exact div_pos one_pos (pow_pos hli _)
  have hyR : ∀ t, (y t : ℝ) = (D : ℝ) * L * (1 / (l (bs t) : ℝ) ^ mm t) := by
    intro t
    have := congrArg (fun q : ℚ => (q : ℝ)) (hyq t)
    simpa only [Rat.cast_intCast, Rat.cast_mul, Rat.cast_natCast, Rat.cast_div, Rat.cast_one,
      Rat.cast_pow] using this
  have huhi : ∀ t, (y t : ℝ) ≤ (D : ℝ) * L * exp (-(c0 + w)) := by
    intro t
    rw [hyR]
    refine mul_le_mul_of_nonneg_left ?_ hDL0
    have hli : (0 : ℝ) < l (bs t) := by exact_mod_cast Nat.pos_of_ne_zero (hl0 _)
    rw [one_div, exp_neg]
    refine inv_anti₀ (exp_pos _) ?_
    rw [← exp_log (pow_pos hli (mm t)), log_pow, exp_le_exp]
    exact (hmmb t).2.2.le
  have hulo : ∀ t, (D : ℝ) * L * exp (-c1) ≤ (y t : ℝ) := by
    intro t
    rw [hyR]
    refine mul_le_mul_of_nonneg_left ?_ hDL0
    have hli : (0 : ℝ) < l (bs t) := by exact_mod_cast Nat.pos_of_ne_zero (hl0 _)
    have h9 : (mm t : ℝ) * log (l (bs t)) ≤ c1 := hposhi _ _ hc10 _ (hmmb t).2.1
    rw [one_div, exp_neg]
    refine inv_anti₀ (pow_pos hli _) ?_
    rw [← exp_log (pow_pos hli (mm t)), log_pow, exp_le_exp]
    exact h9
  have hFbound : ∀ i j, |((FlF bs θ i j vq : ℚ) : ℝ)|
      ≤ (D : ℝ) * L * (2 * P * exp (-(c1 + w))) := by
    intro i j
    rw [hFv]
    push_cast
    rw [abs_mul, abs_of_nonneg hDL0]
    exact mul_le_mul_of_nonneg_left (hTclose i j) hDL0
  have hne' : ∃ i, FlF bs θ i i0 vq ≠ 0 := by
    obtain ⟨i, hi⟩ := hTne
    refine ⟨i, ?_⟩
    rw [hFv]
    exact mul_ne_zero (mul_ne_zero (by exact_mod_cast hD0) (by exact_mod_cast hL))
      (sub_ne_zero.2 hi)
  -- the values are integers of bounded size
  have hint : ∀ q : Idx s (hh : ℕ), ∃ z : ℤ, qform bs θ q vq = (z : ℚ) := by
    intro q
    rcases q with (i | t) | ⟨i, j⟩
    · exact ⟨x i, by change pfF s hh i vq = _; rw [hpfv, hxq]⟩
    · exact ⟨y t, by change pgF s hh t vq = _; rw [hpgv, hyq]⟩
    · have hT : ∀ i, ∃ z : ℤ, (D : ℚ) * L * Tv i = (z : ℚ) := by
        intro i
        obtain ⟨z, hz⟩ := hLat i (m1 i)
        obtain ⟨c, hc⟩ := hdvd1 i
        refine ⟨z * c, ?_⟩
        have e1 : (D : ℚ) = (l i : ℚ) ^ m1 i * c := by
          rw [hc]; push_cast; rfl
        have e2 : Tv i * ((L : ℚ) * (l i : ℚ) ^ m1 i) = (z : ℚ) := by
          have := hz
          push_cast at this
          exact this
        rw [Int.cast_mul, Int.cast_natCast, ← e2, e1]
        ring
      obtain ⟨zi, hzi⟩ := hT i
      obtain ⟨zj, hzj⟩ := hT j
      refine ⟨zi - zj, ?_⟩
      change FlF bs θ i j vq = _
      rw [hFv, mul_sub, hzi, hzj, Int.cast_sub]
  have hDexp : (D : ℝ) ≤ exp ((s : ℝ) * R * Y) := by
    have h3 : ∀ i, ((l i ^ m1 i : ℕ) : ℝ) ≤ exp (R * Y) := by
      intro i
      have hli : (0 : ℝ) < l i := by exact_mod_cast Nat.pos_of_ne_zero (hl0 i)
      have h9 : (m1 i : ℝ) * log (l i) ≤ R * Y :=
        (hposhi i _ hc10 _ le_rfl).trans (le_trans (le_add_of_nonneg_right hw0.le) hc1u)
      rw [Nat.cast_pow, ← exp_log (pow_pos hli (m1 i)), log_pow, exp_le_exp]
      exact h9
    have h4 : (D : ℝ) ≤ ∏ _i : Fin s, exp (R * Y) := by
      rw [hD, Nat.cast_prod]
      exact Finset.prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) fun i _ => h3 i
    rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul, ← mul_assoc] at h4
    exact h4
  have hsize : ∀ q : Idx s (hh : ℕ), |((qform bs θ q vq : ℚ) : ℝ)| ≤ exp (C9 * Y) := by
    intro q
    have hKD : Kc * (D : ℝ) ≤ exp (C9 * Y) := by
      have h1 : Kc ≤ exp Y := by
        rw [← exp_log (lt_of_lt_of_le one_pos hKc1)]
        exact exp_le_exp.2 hYKc
      refine (mul_le_mul h1 hDexp hDR.le (exp_pos _).le).trans ?_
      rw [← exp_add, exp_le_exp]
      have h2 : 0 ≤ R * Y := mul_nonneg (by linarith) hY0.le
      have e1 : C9 * Y = Y + (s : ℝ) * R * Y + R * Y := by rw [hC9def]; ring
      rw [e1]; linarith
    refine le_trans ?_ hKD
    have hKcD : ∀ c : ℝ, c ≤ C2 + 2 * P + 2 → (D : ℝ) * L * c ≤ Kc * D := by
      intro c hc
      have h1 := mul_le_mul_of_nonneg_left hc hDL0
      refine h1.trans (le_of_eq ?_)
      rw [hKc]; ring
    have hexp1 : ∀ a : ℝ, 0 ≤ a → exp (-a) ≤ 1 := fun a ha => exp_le_one_iff.2 (by linarith)
    rcases q with (i | t) | ⟨i, j⟩
    · have e1 : qform bs θ (Sum.inl (Sum.inl i)) vq = (D : ℚ) * L * γ i := hpfv i
      rw [e1]
      push_cast
      rw [abs_mul, abs_of_nonneg hDL0]
      refine le_trans (mul_le_mul_of_nonneg_left ((hγb i).trans
        (mul_le_mul_of_nonneg_left (hexp1 _ (mul_nonneg hlc0 hc00)) hC20.le)) hDL0) ?_
      exact hKcD _ (by linarith)
    · have e1 : qform bs θ (Sum.inl (Sum.inr t)) vq = (y t : ℚ) := by
        change pgF s hh t vq = _
        rw [hpgv, hyq]
      rw [e1, Rat.cast_intCast]
      have h0 : (0 : ℝ) ≤ y t := by
        rw [hyR]; exact mul_nonneg hDL0 (hupos t).le
      rw [abs_of_nonneg h0]
      have h1 : exp (-(c0 + w)) ≤ 1 := hexp1 _ (add_nonneg hc00 hw0.le)
      refine le_trans (le_trans (huhi t) (mul_le_mul_of_nonneg_left h1 hDL0)) ?_
      exact hKcD 1 (by linarith)
    · have h1 : exp (-(c1 + w)) ≤ 1 := hexp1 _ (add_nonneg hc10 hw0.le)
      refine (hFbound i j).trans ?_
      refine le_trans (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 2 * P)) hDL0) ?_
      exact hKcD _ (by linarith)
  set pt : Point l L P C2 lc R δ0 ρ bs θ i0 Y :=
    { v := v, c0 := c0, c1 := c1, m0 := m0, D := D, γ := γ, zg := zg, qu := qu,
      hc00 := hc00, hc0u := hc0u, hc1l := hc1a, hD0 := hD0, hDsupp := hDsupp, hdvd0 := hdvd0,
      hm0 := fun i => Nat.floor_le (div_nonneg hc00 (hlog i).le),
      hx := fun i => by rw [hvx],
      hxq := fun i => by rw [hvx]; exact hxq i,
      hγb := hγb, hγclose := hγclose, hγlat := fun i => ⟨zg i, hzg i⟩,
      hqu0 := hqu0, hqusupp := hqusupp,
      hy := fun t => by rw [hvy],
      huhi := fun t => by rw [hvy]; exact huhi t,
      hulo := fun t => by rw [hvy]; exact hulo t,
      hF := hFbound, hne := hne' } with hpt
  exact ⟨hh, g', pt, hint, hsize⟩

end TwoPrimesFlag
