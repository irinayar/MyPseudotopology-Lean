import LeanCheck.ThreePrimesDensityM13

/-!
# ThreePrimesResidueM37: a witness with a prescribed remainder from a sparse set of shifts

`m + 1` prime-square chains with pairwise coprime bases, as in `ThreePrimesDensityM13`, and a
modulus `q` coprime to all the bases.

* `witness_residue_M37`: under the hypotheses of `witness_of_density_M13`, with
  `V = ⌊12 D² log (5·17^m·K·q)⌋` and `log q ≤ A₀`, every small target `t` has, for every integer `c`,
  a witness `k ≡ c (mod q)` with `|k| ≤ 8X` and the same errors `< 4 (r + 1/D)`.

The radius is not divided by `q`.  The proof is that of M13 with one more variable, a character
`h/q`: for `h ≠ 0` the exponential sum is small everywhere, because an approximation of all
arguments would give `h/q` a denominator coprime to `q`.

This is the statement `dd:thm:residue` of the article, for any number of chains.
-/

namespace ThreePrimesResidueM37

open Finset Real TwoPrimesEffective ThreePrimesDensityM13

/-! ## Sums with an extra character -/

lemma norm_sq_f {ι : Type*} (J : Finset ι) (f : ι → ℝ) :
    (((‖∑ i ∈ J, e (f i)‖ ^ 2 : ℝ)) : ℂ) = ∑ p ∈ J ×ˢ J, e (f p.1 - f p.2) := by
  rw [Complex.ofReal_pow, ← Complex.mul_conj', map_sum, sum_mul_sum, sum_product]
  refine sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => ?_))
  rw [e_conj, ← e_add]; congr 1

lemma norm_four_f {ι : Type*} (J : Finset ι) (f : ι → ℝ) :
    (((‖∑ i ∈ J, e (f i)‖ ^ 4 : ℝ)) : ℂ)
      = ∑ p ∈ (J ×ˢ J) ×ˢ (J ×ˢ J), e ((f p.1.1 - f p.1.2) + (f p.2.1 - f p.2.2)) := by
  have h : (‖∑ i ∈ J, e (f i)‖ ^ 4 : ℝ)
      = ‖∑ i ∈ J, e (f i)‖ ^ 2 * ‖∑ i ∈ J, e (f i)‖ ^ 2 := by ring
  rw [h, Complex.ofReal_mul, norm_sq_f, sum_mul_sum]
  conv_rhs => rw [sum_product]
  refine sum_congr rfl (fun a _ => sum_congr rfl (fun b _ => ?_))
  rw [← e_add]

/-- Orthogonality modulo `q`, for every integer frequency. -/
lemma sum_e_res {q : ℕ} (hq : 0 < q) (m : ℤ) :
    ∑ h ∈ Finset.range q, e (m * ((h : ℝ) / q)) = if (q : ℤ) ∣ m then (q : ℂ) else 0 := by
  have hq' : (q : ℝ) ≠ 0 := by positivity
  have hred : ∀ h : ℕ, e (m * ((h : ℝ) / q)) = e (((m % q : ℤ) : ℝ) * ((h : ℝ) / q)) := by
    intro h
    have hm : (m : ℝ) = ((m % q : ℤ) : ℝ) + (q : ℝ) * ((m / q : ℤ) : ℝ) := by
      have := Int.emod_add_mul_ediv m q
      exact_mod_cast this.symm
    have e1 : (m : ℝ) * ((h : ℝ) / q)
        = ((m % q : ℤ) : ℝ) * ((h : ℝ) / q) + (((m / q) * h : ℤ) : ℝ) := by
      rw [hm]; push_cast; field_simp
    rw [e1, e_add, e_int, mul_one]
  rw [sum_congr rfl (fun h _ => hred h)]
  have hlt : |m % (q : ℤ)| < q := by
    have h1 := Int.emod_nonneg m (show (q : ℤ) ≠ 0 by omega)
    have h2 := Int.emod_lt_of_pos m (show (0 : ℤ) < q by omega)
    rw [abs_of_nonneg h1]; exact h2
  rw [sum_e_eq hq _ hlt]
  simp only [Int.dvd_iff_emod_eq_zero]

variable {ι : Type*} (I' : Finset ι) (g a : ι → ℤ)

/-- The exponential sum with the character `h / q` of the second coordinate. -/
noncomputable def Sq (q h : ℕ) (θ : ℝ) : ℂ :=
  ∑ i ∈ I', e (g i * θ + a i * ((h : ℝ) / q))

lemma Sq_zero (q : ℕ) (θ : ℝ) : Sq I' g a q 0 θ = TwoPrimesEffective.S I' g θ := by
  unfold Sq TwoPrimesEffective.S
  refine sum_congr rfl (fun i _ => ?_)
  congr 1
  simp

/-- The zero coefficient of the fourth moment is large when the differences take few values. -/
lemma energy_lower (L : ℕ) (hsupp : ((I' ×ˢ I').image (fun p => g p.1 - g p.2)).card ≤ L) :
    ((I'.card : ℝ) ^ 2) ^ 2 ≤ L * ((((I' ×ˢ I') ×ˢ (I' ×ˢ I')).filter
      (fun p => (g p.1.1 - g p.1.2) + (g p.2.1 - g p.2.2) = 0)).card : ℝ) := by
  classical
  set J := (I' ×ˢ I') ×ˢ (I' ×ˢ I') with hJ
  set h4 : (ι × ι) × (ι × ι) → ℤ := fun p => (g p.1.1 - g p.1.2) + (g p.2.1 - g p.2.2) with hh4
  set C0 := (J.filter (fun x => h4 x = 0)).card with hC0
  set d : ι × ι → ℤ := fun p => g p.1 - g p.2 with hd
  set T := (I' ×ˢ I').image d with hT
  set rep : ℤ → ℕ := fun x => ((I' ×ˢ I').filter (fun p => d p = x)).card with hrep
  have htot : ∑ x ∈ T, rep x = (I'.card) ^ 2 := by
    rw [sq, ← card_product]
    exact (card_eq_sum_card_image d (I' ×ˢ I')).symm
  have hneg : ∀ x, ((I' ×ˢ I').filter (fun p => d p = -x)).card = rep x := by
    intro x
    refine card_bij' (fun p _ => p.swap) (fun p _ => p.swap) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [mem_filter, mem_product, hd, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
    · intro p hp
      simp only [mem_filter, mem_product, hd, Prod.fst_swap, Prod.snd_swap] at hp ⊢
      exact ⟨⟨hp.1.2, hp.1.1⟩, by omega⟩
    · intro p _; simp
    · intro p _; simp
  have hC0eq : ∑ x ∈ T, rep x ^ 2 = C0 := by
    have hmaps : ∀ p ∈ J.filter (fun x => h4 x = 0), p.1 ∈ I' ×ˢ I' := by
      intro p hp
      rw [mem_filter, hJ, mem_product] at hp
      exact hp.1.1
    have h1 : C0 = ∑ b ∈ I' ×ˢ I', rep (d b) := by
      rw [hC0, card_eq_sum_card_fiberwise (f := fun p => p.1) (t := I' ×ˢ I')
        (fun p hp => hmaps p hp)]
      refine sum_congr rfl (fun b hb => ?_)
      rw [← hneg (d b)]
      refine card_bij' (fun p _ => p.2) (fun c _ => (b, c)) ?_ ?_ ?_ ?_
      · intro p hp
        rw [mem_filter, mem_filter, hJ, mem_product] at hp
        obtain ⟨⟨⟨_, hp2⟩, hz⟩, hpa⟩ := hp
        rw [mem_filter]
        refine ⟨hp2, ?_⟩
        simp only [hh4] at hz
        simp only [hd, ← hpa]
        omega
      · intro c hc
        rw [mem_filter] at hc
        rw [mem_filter, mem_filter, hJ, mem_product]
        refine ⟨⟨⟨hb, hc.1⟩, ?_⟩, rfl⟩
        have := hc.2
        simp only [hd] at this
        simp only [hh4]; omega
      · intro p hp
        rw [mem_filter] at hp
        exact Prod.ext hp.2.symm rfl
      · intro c _; rfl
    rw [h1, ← sum_fiberwise_of_maps_to (g := d) (t := T)
      (fun b hb => mem_image_of_mem d hb) (fun b => rep (d b))]
    refine sum_congr rfl (fun x _ => ?_)
    have : ∑ b ∈ (I' ×ˢ I').filter (fun b => d b = x), rep (d b)
        = ∑ _b ∈ (I' ×ˢ I').filter (fun b => d b = x), rep x :=
      sum_congr rfl (fun b hb => by rw [(mem_filter.mp hb).2])
    rw [this, sum_const, smul_eq_mul, sq]
  have h1 := sq_sum_le_card_mul_sum_sq (s := T) (f := fun x => (rep x : ℝ))
  have h2 : ∑ x ∈ T, (rep x : ℝ) = (I'.card : ℝ) ^ 2 := by exact_mod_cast htot
  have h3 : ∑ x ∈ T, (rep x : ℝ) ^ 2 = (C0 : ℝ) := by exact_mod_cast hC0eq
  rw [h2, h3] at h1
  refine le_trans h1 (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
  exact_mod_cast hsupp

/-- **Positivity with a prescribed remainder.** -/
theorem exists_four_res (t c : ℤ) {q : ℕ} (hq : 0 < q) (R L : ℕ) (η E0 : ℝ) (hI : I'.Nonempty)
    (hR : ∀ i ∈ I', |g i| ≤ R)
    (hcoll : (((I' ×ˢ I').filter (fun p => g p.1 - g p.2 = 0)).card : ℝ)
      ≤ E0 * (I'.card : ℝ) ^ 2)
    (hsupp : ((I' ×ˢ I').image (fun p => g p.1 - g p.2)).card ≤ L)
    (hspec : ∀ θ : ℝ, η * I'.card ≤ ‖TwoPrimesEffective.S I' g θ‖
      → 4 / 5 ≤ Real.cos (2 * π * (t * θ)))
    (hsmall : ∀ h : ℕ, 0 < h → h < q → ∀ θ : ℝ, ‖Sq I' g a q h θ‖ ≤ η * I'.card)
    (hnum : ((q : ℝ) + 1) * η ^ 2 * E0 < (4 / 5) / L) :
    ∃ i1 ∈ I', ∃ i2 ∈ I', ∃ i3 ∈ I', ∃ i4 ∈ I', (g i1 - g i2) + (g i3 - g i4) = t
      ∧ (q : ℤ) ∣ ((a i1 - a i2) + (a i3 - a i4)) - c := by
  classical
  set J := (I' ×ˢ I') ×ˢ (I' ×ˢ I') with hJ
  set h4 : (ι × ι) × (ι × ι) → ℤ := fun p => (g p.1.1 - g p.1.2) + (g p.2.1 - g p.2.2) with hh4
  set a4 : (ι × ι) × (ι × ι) → ℤ := fun p => (a p.1.1 - a p.1.2) + (a p.2.1 - a p.2.2) with ha4
  set N : ℕ := 4 * R + t.natAbs + 1 with hNdef
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hb4 : ∀ x ∈ J, |h4 x| ≤ 4 * (R : ℤ) := by
    intro x hx
    rw [hJ, mem_product, mem_product, mem_product] at hx
    have h1 := hR _ hx.1.1
    have h2 := hR _ hx.1.2
    have h3 := hR _ hx.2.1
    have h5 := hR _ hx.2.2
    rw [abs_le] at h1 h2 h3 h5
    rw [abs_le]; simp only [hh4]; omega
  have hbt : ∀ x ∈ J, |h4 x - t| < N := by
    intro x hx
    have := hb4 x hx
    rw [abs_le] at this
    rw [abs_lt]; omega
  have hb0 : ∀ x ∈ J, |h4 x - 0| < N := by
    intro x hx
    have := hb4 x hx
    rw [abs_le] at this
    rw [abs_lt]; omega
  set F : ℕ → ℕ → ℝ := fun h r => ‖Sq I' g a q h ((r : ℝ) / N)‖ with hF
  set Ct := (J.filter (fun x => h4 x = t ∧ (q : ℤ) ∣ a4 x - c)).card with hCt
  set C0 := (J.filter (fun x => h4 x = 0)).card with hC0
  set C2 := ((I' ×ˢ I').filter (fun p => g p.1 - g p.2 = 0)).card with hC2
  -- the count with the prescribed remainder
  have idt : ∑ h ∈ Finset.range q, ∑ r ∈ Finset.range N,
        F h r ^ 4 * Real.cos (2 * π * (t * ((r : ℝ) / N) + c * ((h : ℝ) / q)))
      = (N : ℝ) * q * Ct := by
    have hterm : ∀ h r : ℕ,
        (((F h r ^ 4 : ℝ)) : ℂ) * e (-(t * ((r : ℝ) / N) + c * ((h : ℝ) / q)))
        = ∑ x ∈ J, e (((h4 x - t : ℤ) : ℝ) * ((r : ℝ) / N))
            * e (((a4 x - c : ℤ) : ℝ) * ((h : ℝ) / q)) := by
      intro h r
      simp only [hF, Sq]
      rw [norm_four_f, sum_mul]
      refine sum_congr rfl (fun x _ => ?_)
      rw [← e_add, ← e_add]; congr 1; simp only [hh4, ha4]; push_cast; ring
    have htot : ∑ h ∈ Finset.range q, ∑ r ∈ Finset.range N,
          (((F h r ^ 4 : ℝ)) : ℂ) * e (-(t * ((r : ℝ) / N) + c * ((h : ℝ) / q)))
        = (N : ℂ) * q * Ct := by
      simp_rw [hterm]
      rw [sum_congr rfl (fun h _ => sum_comm), sum_comm]
      have hx : ∀ x ∈ J, ∑ h ∈ Finset.range q, ∑ r ∈ Finset.range N,
            e (((h4 x - t : ℤ) : ℝ) * ((r : ℝ) / N)) * e (((a4 x - c : ℤ) : ℝ) * ((h : ℝ) / q))
          = if h4 x = t ∧ (q : ℤ) ∣ a4 x - c then (N : ℂ) * q else 0 := by
        intro x hx
        rw [sum_comm, ← sum_mul_sum, sum_e_eq hN _ (hbt x hx), sum_e_res hq]
        by_cases h1 : h4 x = t
        · by_cases h2 : (q : ℤ) ∣ a4 x - c
          · simp [h1, h2]
          · simp [h1, h2]
        · have h1' : h4 x - t ≠ 0 := sub_ne_zero.mpr h1
          simp [h1, h1']
      rw [sum_congr rfl hx, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, ← hCt]
      ring
    have := congrArg Complex.re htot
    simp only [Complex.re_sum, Complex.re_ofReal_mul, e_re] at this
    have e2 : ((N : ℂ) * q * Ct).re = (N : ℝ) * q * Ct := by
      rw [← Complex.ofReal_natCast N, ← Complex.ofReal_natCast q, ← Complex.ofReal_natCast Ct,
        ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [e2] at this
    rw [← this]
    refine sum_congr rfl (fun h _ => sum_congr rfl (fun r _ => ?_))
    rw [mul_neg, Real.cos_neg]
  have id0 : ∑ r ∈ Finset.range N, F 0 r ^ 4 = N * C0 := by
    have hc := count_eq J h4 0 hN hb0
    have : ∀ r : ℕ, ∑ x ∈ J, e (((h4 x - 0 : ℤ) : ℝ) * ((r : ℝ) / N))
        = (((F 0 r ^ 4 : ℝ)) : ℂ) := by
      intro r
      simp only [hF, sub_zero, Sq_zero]
      rw [norm_four_S]
    simp_rw [this] at hc
    rw [← hC0] at hc
    exact_mod_cast hc
  have id2 : ∀ h : ℕ, ∑ r ∈ Finset.range N, F h r ^ 2 ≤ N * C2 := by
    intro h
    have hb2 : ∀ x ∈ I' ×ˢ I', |g x.1 - g x.2| < N := by
      intro x hx
      rw [mem_product] at hx
      have h1 := hR _ hx.1
      have h2 := hR _ hx.2
      rw [abs_le] at h1 h2
      rw [abs_lt]; omega
    have htot : ∑ r ∈ Finset.range N, (((F h r ^ 2 : ℝ)) : ℂ)
        = ∑ p ∈ (I' ×ˢ I').filter (fun p => g p.1 - g p.2 = 0),
            (N : ℂ) * e (((a p.1 - a p.2 : ℤ) : ℝ) * ((h : ℝ) / q)) := by
      have hr : ∀ r : ℕ, (((F h r ^ 2 : ℝ)) : ℂ)
          = ∑ p ∈ I' ×ˢ I', e (((g p.1 - g p.2 : ℤ) : ℝ) * ((r : ℝ) / N))
              * e (((a p.1 - a p.2 : ℤ) : ℝ) * ((h : ℝ) / q)) := by
        intro r
        simp only [hF, Sq]
        rw [norm_sq_f]
        refine sum_congr rfl (fun p _ => ?_)
        rw [← e_add]; congr 1; push_cast; ring
      simp_rw [hr]
      rw [sum_comm, sum_filter]
      refine sum_congr rfl (fun p hp => ?_)
      rw [← sum_mul, sum_e_eq hN _ (hb2 p hp)]
      split_ifs with h0
      · rfl
      · rw [zero_mul]
    have := congrArg Complex.re htot
    simp only [Complex.re_sum, Complex.ofReal_re] at this
    rw [this]
    have hle : ∀ p ∈ (I' ×ˢ I').filter (fun p => g p.1 - g p.2 = 0),
        ((N : ℂ) * e (((a p.1 - a p.2 : ℤ) : ℝ) * ((h : ℝ) / q))).re ≤ (N : ℝ) := by
      intro p _
      rw [← Complex.ofReal_natCast, Complex.re_ofReal_mul, e_re]
      have := mul_le_mul_of_nonneg_left
        (Real.cos_le_one (2 * π * (((a p.1 - a p.2 : ℤ) : ℝ) * ((h : ℝ) / q)))) hNr.le
      simpa using this
    refine le_trans (sum_le_sum hle) (le_of_eq ?_)
    rw [sum_const, nsmul_eq_mul, ← hC2, mul_comm]
  -- the character zero
  have h0 : 4 / 5 * ((N : ℝ) * C0) - 2 * η ^ 2 * (I'.card : ℝ) ^ 2 * (N * C2)
      ≤ ∑ r ∈ Finset.range N, F 0 r ^ 4
          * Real.cos (2 * π * (t * ((r : ℝ) / N) + c * (((0 : ℕ) : ℝ) / q))) := by
    have hpt : ∀ r ∈ Finset.range N,
        4 / 5 * F 0 r ^ 4 - 2 * η ^ 2 * (I'.card : ℝ) ^ 2 * F 0 r ^ 2
          ≤ F 0 r ^ 4
              * Real.cos (2 * π * (t * ((r : ℝ) / N) + c * (((0 : ℕ) : ℝ) / q))) := by
      intro r _
      have e0 : (t : ℝ) * ((r : ℝ) / N) + c * (((0 : ℕ) : ℝ) / q) = t * ((r : ℝ) / N) := by
        simp
      rw [e0]
      have hF0 : 0 ≤ F 0 r := norm_nonneg _
      by_cases h : η * I'.card ≤ F 0 r
      · have h' : η * I'.card ≤ ‖TwoPrimesEffective.S I' g ((r : ℝ) / N)‖ := by
          simpa only [hF, Sq_zero] using h
        have hc := hspec _ h'
        have h1 := mul_le_mul_of_nonneg_left hc (pow_nonneg hF0 4)
        have h2 : 0 ≤ 2 * η ^ 2 * (I'.card : ℝ) ^ 2 * F 0 r ^ 2 := by positivity
        linarith
      · have h' : F 0 r < η * I'.card := not_le.mp h
        have h1 : F 0 r ^ 2 ≤ (η * I'.card) ^ 2 := pow_le_pow_left₀ hF0 h'.le 2
        have h2 := Real.neg_one_le_cos (2 * π * (t * ((r : ℝ) / N)))
        have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hF0 4)
        have h4' := mul_le_mul_of_nonneg_right h1 (sq_nonneg (F 0 r))
        have e1 : F 0 r ^ 2 * F 0 r ^ 2 = F 0 r ^ 4 := by ring
        have e2 : (η * (I'.card : ℝ)) ^ 2 * F 0 r ^ 2
            = η ^ 2 * (I'.card : ℝ) ^ 2 * F 0 r ^ 2 := by ring
        have h5 : 0 ≤ F 0 r ^ 4 := pow_nonneg hF0 4
        nlinarith
    have hsum := sum_le_sum hpt
    rw [sum_sub_distrib, ← mul_sum, ← mul_sum, id0] at hsum
    have h2 := mul_le_mul_of_nonneg_left (id2 0)
      (show (0 : ℝ) ≤ 2 * η ^ 2 * (I'.card : ℝ) ^ 2 by positivity)
    linarith
  -- the other characters
  have h1 : ∀ h : ℕ, 0 < h → h < q →
      -(η ^ 2 * (I'.card : ℝ) ^ 2 * (N * C2))
        ≤ ∑ r ∈ Finset.range N, F h r ^ 4
            * Real.cos (2 * π * (t * ((r : ℝ) / N) + c * ((h : ℝ) / q))) := by
    intro h hh hhq
    have hpt : ∀ r ∈ Finset.range N,
        -(η ^ 2 * (I'.card : ℝ) ^ 2 * F h r ^ 2)
          ≤ F h r ^ 4 * Real.cos (2 * π * (t * ((r : ℝ) / N) + c * ((h : ℝ) / q))) := by
      intro r _
      have hF0 : 0 ≤ F h r := norm_nonneg _
      have hs : F h r ≤ η * I'.card := hsmall h hh hhq _
      have h1 : F h r ^ 2 ≤ (η * I'.card) ^ 2 := pow_le_pow_left₀ hF0 hs 2
      have h2 := Real.neg_one_le_cos (2 * π * (t * ((r : ℝ) / N) + c * ((h : ℝ) / q)))
      have h3 := mul_le_mul_of_nonneg_left h2 (pow_nonneg hF0 4)
      have h4' := mul_le_mul_of_nonneg_right h1 (sq_nonneg (F h r))
      have e1 : F h r ^ 2 * F h r ^ 2 = F h r ^ 4 := by ring
      have e2 : (η * (I'.card : ℝ)) ^ 2 * F h r ^ 2
          = η ^ 2 * (I'.card : ℝ) ^ 2 * F h r ^ 2 := by ring
      nlinarith
    have hsum := sum_le_sum hpt
    rw [sum_neg_distrib, ← mul_sum] at hsum
    have h2 := mul_le_mul_of_nonneg_left (id2 h)
      (show (0 : ℝ) ≤ η ^ 2 * (I'.card : ℝ) ^ 2 by positivity)
    linarith
  -- all characters together
  obtain ⟨q', hq'⟩ : ∃ q' : ℕ, q = q' + 1 := ⟨q - 1, by omega⟩
  have hall : 4 / 5 * ((N : ℝ) * C0) - ((q : ℝ) + 1) * (η ^ 2 * (I'.card : ℝ) ^ 2 * (N * C2))
      ≤ (N : ℝ) * q * Ct := by
    rw [← idt]
    have hsplit := sum_range_succ' (fun h => ∑ r ∈ Finset.range N,
        F h r ^ 4 * Real.cos (2 * π * (t * ((r : ℝ) / N) + c * ((h : ℝ) / q)))) q'
    rw [← hq'] at hsplit
    rw [hsplit]
    have hrest : ∑ _k ∈ Finset.range q', -(η ^ 2 * (I'.card : ℝ) ^ 2 * (N * C2))
        ≤ ∑ k ∈ Finset.range q', ∑ r ∈ Finset.range N,
            F (k + 1) r ^ 4 * Real.cos (2 * π * (t * ((r : ℝ) / N)
              + c * (((k + 1 : ℕ) : ℝ) / q))) := by
      refine sum_le_sum (fun k hk => h1 (k + 1) (by omega) ?_)
      rw [Finset.mem_range] at hk; omega
    rw [sum_const, Finset.card_range, nsmul_eq_mul] at hrest
    have eq' : (q : ℝ) + 1 = (q' : ℝ) + 2 := by rw [hq']; push_cast; ring
    rw [eq']
    linarith
  have hIpos : (0 : ℝ) < I'.card := by exact_mod_cast card_pos.mpr hI
  have hLpos : (0 : ℝ) < L := by
    have : 0 < ((I' ×ˢ I').image (fun p => g p.1 - g p.2)).card :=
      card_pos.mpr ((hI.product hI).image _)
    exact_mod_cast lt_of_lt_of_le this hsupp
  have hCS : ((I'.card : ℝ) ^ 2) ^ 2 ≤ L * C0 := energy_lower I' g L hsupp
  have hpos : (0 : ℝ) < Ct := by
    have hqr : (0 : ℝ) < q := by exact_mod_cast hq
    have b1 : ((I'.card : ℝ) ^ 2) ^ 2 / L ≤ C0 := by
      rw [div_le_iff₀ hLpos]; linarith
    have b2 : ((q : ℝ) + 1) * η ^ 2 * (I'.card : ℝ) ^ 2 * C2
        ≤ ((q : ℝ) + 1) * η ^ 2 * (I'.card : ℝ) ^ 2 * (E0 * (I'.card : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hcoll (by positivity)
    have b3 : 0 < ((I'.card : ℝ) ^ 2) ^ 2 * ((4 / 5) / L - ((q : ℝ) + 1) * η ^ 2 * E0) :=
      mul_pos (by positivity) (by linarith)
    have eb : ((I'.card : ℝ) ^ 2) ^ 2 * ((4 / 5) / L - ((q : ℝ) + 1) * η ^ 2 * E0)
        = 4 / 5 * (((I'.card : ℝ) ^ 2) ^ 2 / L)
          - ((q : ℝ) + 1) * η ^ 2 * (I'.card : ℝ) ^ 2 * (E0 * (I'.card : ℝ) ^ 2) := by ring
    rw [eb] at b3
    have b4 : 0 < 4 / 5 * (C0 : ℝ) - ((q : ℝ) + 1) * η ^ 2 * (I'.card : ℝ) ^ 2 * C2 := by
      linarith
    have b5 := mul_pos hNr b4
    have b6 : 0 < (N : ℝ) * q * Ct := by
      have : (N : ℝ) * (4 / 5 * (C0 : ℝ) - ((q : ℝ) + 1) * η ^ 2 * (I'.card : ℝ) ^ 2 * C2)
          = 4 / 5 * ((N : ℝ) * C0)
            - ((q : ℝ) + 1) * (η ^ 2 * (I'.card : ℝ) ^ 2 * (N * C2)) := by ring
      linarith
    exact pos_of_mul_pos_right b6 (by positivity)
  have hpos' : 0 < Ct := by exact_mod_cast hpos
  obtain ⟨x, hx⟩ := card_pos.mp hpos'
  rw [mem_filter, hJ, mem_product, mem_product, mem_product] at hx
  exact ⟨x.1.1, hx.1.1.1, x.1.2, hx.1.1.2, x.2.1, hx.1.2.1, x.2.2, hx.1.2.2, hx.2.1, hx.2.2⟩

/-! ## Simultaneous approximation of all arguments -/

/-- If the product of the digit products is at least `η`, all arguments have approximations in one
window, with denominators that are powers of the bases.  No relation between the arguments. -/
lemma approx_M37 {m D V : ℕ} (hm : 1 ≤ m) (p N : Fin (m + 1) → ℕ) (hp : ∀ j, 2 ≤ p j)
    (hD : 1 ≤ D) {η A0 : ℝ} (θ : Fin (m + 1) → ℝ) (hη : 0 < η)
    (hV : 24 * (D : ℝ) ^ 2 * (-log η) < V + 1)
    (hA : ∀ j, 100 * log (p j) ≤ A0) (hDA : ∀ j, log (2 * D) ^ 2 ≤ 4 * log (p j) * A0)
    (hN : ∀ j, hiM (m + 1) (p j) A0 V ≤ N j)
    (h : η ≤ ∏ j, |prodDigit (p j) D (N j) (θ j)|) :
    ∃ A : ℝ, A0 ≤ A ∧ 60 ≤ A ∧ ∃ P : Fin (m + 1) → ℕ, (∀ j, ∃ n : ℕ, P j = p j ^ n)
      ∧ (∏ j, (P j : ℝ)) ≤ exp (((m + 1 : ℕ) : ℝ) * (121 / 100 * A))
      ∧ ∀ j, ∃ z : ℤ, |θ j - z / (P j : ℝ)|
          ≤ exp (-((((m + 1 : ℕ) : ℝ) - 1 / 10) ^ 2) * A) / 2 := by
  classical
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℕ, ρ = m + 1 := ⟨_, rfl⟩
  have hcast : (((m + 1 : ℕ)) : ℝ) = (ρ : ℝ) := by rw [hρdef]
  rw [hcast]
  have hN' : ∀ j : Fin (m + 1), hiM ρ (p j) A0 V ≤ N j := by
    intro j; rw [hρdef]; exact hN j
  have hρ : 2 ≤ ρ := by omega
  have hρ' : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have hA0 : 0 ≤ A0 := le_trans (mul_nonneg (by norm_num) (log_pos' (hp 0)).le) (hA 0)
  set Mk : Fin (m + 1) → Finset ℕ := fun j => marked (p j) D (N j) (θ j) with hMk
  have htot : (∑ j, (Mk j).card) ≤ V := by
    have h1 := lt_of_le_of_lt (card_marked_joint p N θ hD hη h) hV
    have : (∑ j, (Mk j).card) < V + 1 := by exact_mod_cast h1
    omega
  set bad : Fin (m + 1) → Finset ℕ := fun j => (Finset.range (V + 1)).filter
    (fun k => ∃ n ∈ Mk j, loM ρ (p j) A0 k ≤ n ∧ n < hiM ρ (p j) A0 k) with hbad
  have hfree : ∃ k ∈ Finset.range (V + 1), ∀ j,
      ¬ ∃ n ∈ Mk j, loM ρ (p j) A0 k ≤ n ∧ n < hiM ρ (p j) A0 k := by
    by_contra hcon
    have hsub : Finset.range (V + 1) ⊆ univ.biUnion bad := by
      intro k hk
      by_contra hk'
      refine hcon ⟨k, hk, fun j hj => hk' ?_⟩
      rw [mem_biUnion]
      exact ⟨j, mem_univ j, mem_filter.mpr ⟨hk, hj⟩⟩
    have h3 := le_trans (card_le_card hsub) card_biUnion_le
    have h4 : ∑ j, (bad j).card ≤ ∑ j, (Mk j).card :=
      sum_le_sum (fun j _ => card_badM13 hρ (hp j) (hA j) (Mk j) (V + 1))
    rw [Finset.card_range] at h3
    omega
  obtain ⟨k, hk, hf⟩ := hfree
  have hk' : k ≤ V := by rw [Finset.mem_range] at hk; omega
  have chain : ∀ j, ∃ z : ℤ, |θ j - z / (p j : ℝ) ^ ((loM ρ (p j) A0 k) ^ 2)|
      ≤ 1 / (2 * (p j : ℝ) ^ ((hiM ρ (p j) A0 k) ^ 2)) := by
    intro j
    have hhiN : hiM ρ (p j) A0 k ≤ N j := by
      refine le_trans ?_ (hN' j)
      exact Nat.floor_le_floor (mul_le_mul_of_nonneg_right
        (pow_le_pow_right₀ (by linarith) (by omega)) (sqrt_nonneg _))
    refine run hD (windowM13 hρ (hp j) (hA j) k).1
      (fun n hn _ => range_posM13 hρ (hp j) hD (hA j) (hDA j) hn)
      (fun n hn hlt => ?_) (by have := hp j; omega)
    by_contra hcon
    refine hf j ⟨n, ?_, hn, hlt⟩
    simp only [hMk, marked, mem_filter, Finset.mem_range]
    exact ⟨lt_of_lt_of_le hlt hhiN, range_posM13 hρ (hp j) hD (hA j) (hDA j) hn,
      not_lt.mp hcon⟩
  choose z hz using chain
  set A : ℝ := (ρ : ℝ) ^ (2 * k) * A0 with hAdef
  have hAA0 : A0 ≤ A := le_mul_of_one_le_left hA0 (one_le_pow₀ (by linarith))
  have hA60 : 60 ≤ A := by
    have h1 : log 2 ≤ log (p 0 : ℝ) := log_le_log (by norm_num) (by exact_mod_cast hp 0)
    have h2 : (0.69 : ℝ) < log 2 := lt_trans (by norm_num) log_two_gt_d9
    have := hA 0
    linarith
  set P : Fin (m + 1) → ℕ := fun j => p j ^ ((loM ρ (p j) A0 k) ^ 2) with hP
  have hPr : ∀ j, (p j : ℝ) ^ ((loM ρ (p j) A0 k) ^ 2) = (P j : ℝ) := by
    intro j; simp only [hP]; push_cast; rfl
  have hPpos : ∀ j, (0 : ℝ) < P j := by
    intro j
    rw [← hPr j]
    exact pow_pos (by exact_mod_cast (show 0 < p j by have := hp j; omega)) _
  have hPle : ∀ j, (P j : ℝ) ≤ exp (121 / 100 * A) := by
    intro j
    rw [← hPr j, pow_eq_exp (hp j)]
    apply exp_le_exp.mpr
    push_cast
    exact (windowM13 hρ (hp j) (hA j) k).2.2.1
  refine ⟨A, hAA0, hA60, P, fun j => ⟨_, rfl⟩, ?_, fun j => ⟨z j, ?_⟩⟩
  · have h1 : (∏ j, (P j : ℝ)) ≤ ∏ _j : Fin (m + 1), exp (121 / 100 * A) :=
      prod_le_prod₀ (fun j _ => (hPpos j).le) (fun j _ => hPle j)
    rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul, hcast] at h1
    exact h1
  · have h1 : exp (((ρ : ℝ) - 1 / 10) ^ 2 * A) ≤ (p j : ℝ) ^ ((hiM ρ (p j) A0 k) ^ 2) := by
      rw [pow_eq_exp (hp j)]
      apply exp_le_exp.mpr
      push_cast
      exact (windowM13 hρ (hp j) (hA j) k).2.2.2.1
    have e : exp (-(((ρ : ℝ) - 1 / 10) ^ 2) * A) / 2
        = 1 / (2 * exp (((ρ : ℝ) - 1 / 10) ^ 2 * A)) := by
      rw [neg_mul, exp_neg]; field_simp
    rw [← hPr j, e]
    exact le_trans (hz j) (one_div_le_one_div_of_le (by positivity) (by linarith))

/-- **A character `h/q` with `0 < h < q` has no large values.** -/
lemma no_character_M37 {m D V q h : ℕ} (hm : 1 ≤ m) (p N : Fin (m + 1) → ℕ) (hp : ∀ j, 2 ≤ p j)
    (hD : 1 ≤ D) (hh : 0 < h) (hhq : h < q) (hqco : ∀ j, Nat.Coprime q (p j))
    {η A0 : ℝ} (θ : Fin (m + 1) → ℝ)
    (hθ : θ 0 = (∑ i : Fin m, θ i.succ) + (h : ℝ) / q) (hη : 0 < η)
    (hV : 24 * (D : ℝ) ^ 2 * (-log η) < V + 1)
    (hA : ∀ j, 100 * log (p j) ≤ A0) (hDA : ∀ j, log (2 * D) ^ 2 ≤ 4 * log (p j) * A0)
    (hAq : log q ≤ A0) (hN : ∀ j, hiM (m + 1) (p j) A0 V ≤ N j)
    (hbig : η ≤ ∏ j, |prodDigit (p j) D (N j) (θ j)|) : False := by
  classical
  obtain ⟨A, hAA0, hA60, P, hPpow, hPle, happ⟩ :=
    approx_M37 hm p N hp hD θ hη hV hA hDA hN hbig
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℕ, ρ = m + 1 := ⟨_, rfl⟩
  have hcast : (((m + 1 : ℕ)) : ℝ) = (ρ : ℝ) := by rw [hρdef]
  rw [hcast] at hPle happ
  have hρ : 2 ≤ ρ := by omega
  have hρ' : (2 : ℝ) ≤ ρ := by exact_mod_cast hρ
  choose z hz using happ
  have hqpos : 0 < q := by omega
  have hqr : (0 : ℝ) < q := by exact_mod_cast hqpos
  have hPposN : ∀ j, 0 < P j := by
    intro j
    obtain ⟨n, hn⟩ := hPpow j
    rw [hn]; exact pow_pos (by have := hp j; omega) _
  have hPpos : ∀ j, (0 : ℝ) < P j := fun j => by exact_mod_cast hPposN j
  set c : ℝ := ((ρ : ℝ) - 1 / 10) ^ 2 with hc
  set Pall : ℝ := ∏ j, (P j : ℝ) with hPall
  have hPallpos : 0 < Pall := prod_pos (fun j _ => hPpos j)
  set Z : ℤ := z 0 * (∏ i' : Fin m, (P i'.succ : ℤ))
    - ∑ i' : Fin m, z i'.succ * ∏ l ∈ univ.erase i'.succ, (P l : ℤ) with hZ
  have hZr : (Z : ℝ) = Pall * ((z 0 : ℝ) / P 0 - ∑ i' : Fin m, (z i'.succ : ℝ) / P i'.succ) := by
    rw [hZ]
    push_cast
    rw [mul_sub, mul_sum]
    congr 1
    · have e : Pall = (P 0 : ℝ) * ∏ i' : Fin m, (P i'.succ : ℝ) := Fin.prod_univ_succ _
      rw [e]
      have := (hPpos 0).ne'
      field_simp
    · refine sum_congr rfl (fun i' _ => ?_)
      have e : Pall = (P i'.succ : ℝ) * ∏ l ∈ univ.erase i'.succ, (P l : ℝ) :=
        (mul_prod_erase univ (fun l => (P l : ℝ)) (mem_univ i'.succ)).symm
      rw [e]
      have := (hPpos i'.succ).ne'
      field_simp
  have hcomb : |(h : ℝ) / q - ((z 0 : ℝ) / P 0 - ∑ i' : Fin m, (z i'.succ : ℝ) / P i'.succ)|
      ≤ (ρ : ℝ) * (exp (-c * A) / 2) := by
    have e : (h : ℝ) / q - ((z 0 : ℝ) / P 0 - ∑ i' : Fin m, (z i'.succ : ℝ) / P i'.succ)
        = (θ 0 - z 0 / P 0) + ∑ i' : Fin m, -(θ i'.succ - z i'.succ / P i'.succ) := by
      rw [sum_neg_distrib, sum_sub_distrib, hθ]; ring
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    have h1 : |∑ i' : Fin m, -(θ i'.succ - z i'.succ / P i'.succ)|
        ≤ (m : ℝ) * (exp (-c * A) / 2) := by
      refine le_trans (abs_sum_le_sum_abs _ _) ?_
      refine le_trans (sum_le_sum (fun i' _ => ?_)) (le_of_eq
        (show ∑ _i' : Fin m, exp (-c * A) / 2 = (m : ℝ) * (exp (-c * A) / 2) by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]))
      rw [abs_neg]
      exact hz i'.succ
    have e2 : (ρ : ℝ) * (exp (-c * A) / 2) = exp (-c * A) / 2 + (m : ℝ) * (exp (-c * A) / 2) := by
      rw [hρdef]; push_cast; ring
    rw [e2]
    exact add_le_add (hz 0) h1
  -- the rational number `h/q - Z/Pall` is not zero
  have hqP : Nat.Coprime q (∏ j, P j) := by
    refine Nat.Coprime.prod_right (fun j _ => ?_)
    obtain ⟨n, hn⟩ := hPpow j
    rw [hn]; exact Nat.Coprime.pow_right _ (hqco j)
  have hne : (h : ℤ) * (∏ j, (P j : ℤ)) - q * Z ≠ 0 := by
    intro h0
    have hdvd : (q : ℤ) ∣ (h : ℤ) * (∏ j, (P j : ℤ)) := ⟨Z, by omega⟩
    have hcop : IsCoprime (q : ℤ) (∏ j, (P j : ℤ)) := by
      have h2 := Nat.Coprime.isCoprime hqP
      push_cast at h2
      exact h2
    have h3 : (q : ℤ) ∣ (h : ℤ) := hcop.dvd_of_dvd_mul_right hdvd
    have h4 : q ∣ h := by exact_mod_cast h3
    have := Nat.le_of_dvd hh h4
    omega
  have hlow : 1 / ((q : ℝ) * Pall)
      ≤ |(h : ℝ) / q - ((z 0 : ℝ) / P 0 - ∑ i' : Fin m, (z i'.succ : ℝ) / P i'.succ)| := by
    have h1 : (1 : ℝ) ≤ |(h : ℝ) * Pall - q * Z| := by
      have h2 : (1 : ℤ) ≤ |(h : ℤ) * (∏ j, (P j : ℤ)) - q * Z| := Int.one_le_abs hne
      have h3 : ((1 : ℤ) : ℝ) ≤ ((|(h : ℤ) * (∏ j, (P j : ℤ)) - q * Z| : ℤ) : ℝ) := by
        exact_mod_cast h2
      push_cast at h3
      exact h3
    have e : (h : ℝ) / q - ((z 0 : ℝ) / P 0 - ∑ i' : Fin m, (z i'.succ : ℝ) / P i'.succ)
        = ((h : ℝ) * Pall - q * Z) / ((q : ℝ) * Pall) := by
      rw [hZr]
      have := hqr.ne'
      have := hPallpos.ne'
      field_simp
    rw [e, abs_div, abs_of_pos (mul_pos hqr hPallpos)]
    exact div_le_div_of_nonneg_right h1 (mul_pos hqr hPallpos).le
  -- but the approximation is too good
  have hqA : (q : ℝ) ≤ exp A := by
    rw [← exp_log hqr]
    exact exp_le_exp.mpr (le_trans hAq hAA0)
  have hup : (q : ℝ) * Pall * ((ρ : ℝ) * (exp (-c * A) / 2)) < 1 := by
    have h1 : (q : ℝ) * Pall ≤ exp A * exp ((ρ : ℝ) * (121 / 100 * A)) :=
      mul_le_mul hqA hPle hPallpos.le (exp_pos _).le
    have h2 := mul_le_mul_of_nonneg_right h1
      (show (0 : ℝ) ≤ (ρ : ℝ) * (exp (-c * A) / 2) by positivity)
    refine lt_of_le_of_lt h2 ?_
    have e : exp A * exp ((ρ : ℝ) * (121 / 100 * A)) * ((ρ : ℝ) * (exp (-c * A) / 2))
        = (ρ : ℝ) / 2 * exp (A + (ρ : ℝ) * (121 / 100 * A) + -c * A) := by
      rw [exp_add, exp_add]; ring
    rw [e]
    have h3 : A + (ρ : ℝ) * (121 / 100 * A) + -c * A ≤ -(ρ : ℝ) := by
      have h4 : 1 + (ρ : ℝ) * (121 / 100) - c ≤ -(ρ : ℝ) / 20 := by
        rw [hc]; nlinarith
      have h5 := mul_le_mul_of_nonneg_right h4 (show (0 : ℝ) ≤ A by linarith)
      have h6 : (ρ : ℝ) * 60 ≤ (ρ : ℝ) * A := mul_le_mul_of_nonneg_left hA60 (by linarith)
      nlinarith
    have h7 : (ρ : ℝ) / 2 * exp (A + (ρ : ℝ) * (121 / 100 * A) + -c * A)
        ≤ (ρ : ℝ) / 2 * exp (-(ρ : ℝ)) :=
      mul_le_mul_of_nonneg_left (exp_le_exp.mpr h3) (by positivity)
    refine lt_of_le_of_lt h7 ?_
    rw [exp_neg, ← div_eq_mul_inv, div_lt_one (exp_pos _)]
    have := add_one_le_exp (ρ : ℝ)
    linarith
  have hfin := le_trans hlow hcomb
  rw [div_le_iff₀ (mul_pos hqr hPallpos)] at hfin
  have e : (ρ : ℝ) * (exp (-c * A) / 2) * ((q : ℝ) * Pall)
      = (q : ℝ) * Pall * ((ρ : ℝ) * (exp (-c * A) / 2)) := by ring
  rw [e] at hfin
  linarith

/-! ## The theorem -/

/-- **Witnesses with a prescribed remainder from a sparse set of shifts**, for `m + 1` chains. -/
theorem witness_residue_M37 {m D q : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → ℕ) (hp : ∀ j, 2 ≤ p j)
    (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j)) (hD : 1 ≤ D) (hq : 1 ≤ q)
    (hqco : ∀ j, Nat.Coprime q (p j)) {K A0 r : ℝ} (hK : 1 ≤ K)
    (hA : ∀ j, 100 * log (p j) ≤ A0) (hDA : ∀ j, log (2 * D) ^ 2 ≤ 4 * log (p j) * A0)
    (hAq : log q ≤ A0)
    {V : ℕ} (hV : V = ⌊12 * (D : ℝ) ^ 2 * log (5 * 17 ^ m * K * q)⌋₊)
    {X : ℕ} (hX : exp (((m + 1 : ℕ) : ℝ) ^ (2 * (V + 1)) * A0) ≤ X)
    (W : Finset (Fin m → ℤ)) (hW : (X : ℝ) ^ m ≤ K * W.card)
    (hbox : ∀ w ∈ W, ∀ i, |w i| ≤ 2 * (X : ℤ))
    (u : (Fin m → ℤ) → ℤ) (huX : ∀ w ∈ W, |u w| ≤ (X : ℤ))
    (h0 : ∀ w ∈ W, Small (p 0) r (u w)) (h1 : ∀ w ∈ W, ∀ i : Fin m, Small (p i.succ) r (u w - w i))
    (t : Fin m → ℤ) (ht : ∑ i, |(t i : ℝ)| ≤ exp (3 * A0)) (c : ℤ) :
    ∃ k : ℤ, |k| ≤ 8 * (X : ℤ) ∧ (q : ℤ) ∣ k - c ∧ Small (p 0) (4 * (r + 1 / D)) k
      ∧ ∀ i : Fin m, Small (p i.succ) (4 * (r + 1 / D)) (k - t i) := by
  classical
  have hA0 : 0 ≤ A0 := le_trans (mul_nonneg (by norm_num) (log_pos' (hp 0)).le) (hA 0)
  have hKpos : (0 : ℝ) < K := by linarith
  have hqpos : 0 < q := by omega
  have hqr : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hqr0 : (0 : ℝ) < q := by linarith
  have hXpos : (0 : ℝ) < X := lt_of_lt_of_le (exp_pos _) hX
  have hX1 : 1 ≤ X := by
    have : 0 < X := by exact_mod_cast hXpos
    omega
  have hWpos : (0 : ℝ) < W.card := by
    by_contra hcon
    have h00 : (W.card : ℝ) = 0 := le_antisymm (not_lt.mp hcon) (Nat.cast_nonneg _)
    rw [h00, mul_zero] at hW
    exact absurd hW (not_le.mpr (pow_pos hXpos m))
  have hρ : 2 ≤ m + 1 := by omega
  set N : Fin (m + 1) → ℕ := fun j => hiM (m + 1) (p j) A0 V with hNdef
  have hfit : ∀ j, (p j : ℝ) ^ ((N j) ^ 2) ≤ X := by
    intro j
    refine le_trans ?_ hX
    rw [pow_eq_exp (hp j)]
    apply exp_le_exp.mpr
    push_cast
    have := (windowM13 hρ (hp j) (hA j) V).2.2.2.2
    push_cast at this
    exact this
  set Y := Fintype.piFinset (fun j : Fin (m + 1) => vectors (p j) D (N j)) with hY
  set I' := W ×ˢ Y with hI'
  set g : (Fin m → ℤ) × ((j : Fin (m + 1)) → Fin (N j) → ℤ) → (Fin m → ℤ) :=
    fun x l => x.1 l + value (p 0) (x.2 0) - value (p l.succ) (x.2 l.succ) with hg
  set M : ℤ := 16 * (X : ℤ) + 1 + ∑ l : Fin m, |t l| with hM
  have htsum : 0 ≤ ∑ l : Fin m, |t l| := sum_nonneg (fun _ _ => abs_nonneg _)
  have htle : ∀ l, |t l| ≤ ∑ l : Fin m, |t l| :=
    fun l => single_le_sum (f := fun l => |t l|) (fun _ _ => abs_nonneg _) (mem_univ l)
  set G : (Fin m → ℤ) × ((j : Fin (m + 1)) → Fin (N j) → ℤ) → ℤ := fun x => enc M (g x) with hG
  set Pf : (Fin m → ℤ) × ((j : Fin (m + 1)) → Fin (N j) → ℤ) → ℤ :=
    fun x => u x.1 + value (p 0) (x.2 0) with hPf
  have hYne : Y.Nonempty := by
    rw [hY, Fintype.piFinset_nonempty]
    exact fun j => vectors_nonempty _ _ _
  have hWne : W.Nonempty := card_pos.mp (by exact_mod_cast hWpos)
  have hIne : I'.Nonempty := hWne.product hYne
  have hcard : (I'.card : ℝ) = W.card * Y.card := by rw [hI', card_product]; push_cast; ring
  have hmem : ∀ x ∈ I', x.1 ∈ W ∧ ∀ j, x.2 j ∈ vectors (p j) D (N j) := by
    intro x hx
    rw [hI', mem_product, hY, Fintype.mem_piFinset] at hx
    exact hx
  have hv : ∀ j, ∀ y ∈ vectors (p j) D (N j), |value (p j) y| ≤ (X : ℤ) := by
    intro j y hy
    have := le_trans (abs_value_le (hp j) hD hy) (hfit j)
    exact_mod_cast this
  have hgbox : ∀ x ∈ I', ∀ l, |g x l| ≤ 4 * (X : ℤ) := by
    intro x hx l
    obtain ⟨hw, hy⟩ := hmem x hx
    have a1 := hbox _ hw l
    have a2 := hv 0 _ (hy 0)
    have a3 := hv l.succ _ (hy l.succ)
    rw [abs_le] at a1 a2 a3
    rw [abs_le]; simp only [hg]; omega
  have hdiffbox : ∀ x ∈ I', ∀ y ∈ I', ∀ l, |(g x - g y) l| ≤ 8 * (X : ℤ) := by
    intro x hx y hy l
    have a := hgbox x hx l
    have b := hgbox y hy l
    rw [abs_le] at a b
    rw [abs_le, Pi.sub_apply]; omega
  set R : ℕ := ∑ l : Fin m, 4 * X * M.natAbs ^ (l : ℕ) with hRdef
  have hR : ∀ x ∈ I', |G x| ≤ (R : ℤ) := by
    intro x hx
    simp only [hG, enc]
    refine le_trans (abs_sum_le_sum_abs _ _) ?_
    rw [hRdef]
    push_cast
    refine sum_le_sum (fun l _ => ?_)
    rw [abs_mul, abs_pow]
    exact mul_le_mul (hgbox x hx l) le_rfl (by positivity) (by positivity)
  -- collisions
  have hcoll : (((I' ×ˢ I').filter (fun x => G x.1 - G x.2 = 0)).card : ℝ)
      ≤ (1 / W.card) * (I'.card : ℝ) ^ 2 := by
    have c1 : ((I' ×ˢ I').filter (fun x => G x.1 - G x.2 = 0)).card ≤ (I' ×ˢ Y).card := by
      refine card_le_card_of_injOn (fun x => (x.1, x.2.2)) ?_ ?_
      · intro x hx
        rw [mem_coe, mem_filter, mem_product] at hx
        rw [mem_coe, mem_product]
        refine ⟨hx.1.1, ?_⟩
        have := hx.1.2
        rw [hI', mem_product] at this
        exact this.2
      · intro x hx y hy hxy
        rw [mem_coe, mem_filter, mem_product] at hx hy
        simp only [Prod.mk.injEq] at hxy
        obtain ⟨e1, e2⟩ := hxy
        have geq : ∀ z : ((Fin m → ℤ) × ((j : Fin (m + 1)) → Fin (N j) → ℤ))
              × ((Fin m → ℤ) × ((j : Fin (m + 1)) → Fin (N j) → ℤ)),
            z.1 ∈ I' → z.2 ∈ I' → G z.1 - G z.2 = 0 → g z.1 = g z.2 := by
          intro z hz1 hz2 hz
          have h2 : enc M (g z.1 - g z.2) = 0 := by rw [enc_sub]; exact hz
          have h3 := enc_eq_zero (g z.1 - g z.2) (fun l => by
            have := hdiffbox _ hz1 _ hz2 l
            omega) h2
          exact sub_eq_zero.mp h3
        have gx := geq x hx.1.1 hx.1.2 hx.2
        have gy := geq y hy.1.1 hy.1.2 hy.2
        have e4 : g x.2 = g y.2 := by rw [← gx, ← gy, e1]
        have e3 : x.2.1 = y.2.1 := by
          funext l
          have := congrFun e4 l
          simp only [hg, e2] at this
          omega
        exact Prod.ext e1 (Prod.ext e3 e2)
    have c2 : (((I' ×ˢ I').filter (fun x => G x.1 - G x.2 = 0)).card : ℝ)
        ≤ (I'.card : ℝ) * Y.card := by
      rw [card_product I' Y] at c1
      exact_mod_cast c1
    refine le_trans c2 (le_of_eq ?_)
    rw [hcard]; field_simp
  have hsupp : ((I' ×ˢ I').image (fun x => G x.1 - G x.2)).card ≤ (16 * X + 1) ^ m := by
    set Box : Finset (Fin m → ℤ) :=
      Fintype.piFinset (fun _ : Fin m => Icc (-(8 * (X : ℤ))) (8 * (X : ℤ))) with hBox
    have hsub : (I' ×ˢ I').image (fun x => G x.1 - G x.2) ⊆ Box.image (enc M) := by
      intro y hy
      rw [mem_image] at hy
      obtain ⟨x, hx, rfl⟩ := hy
      rw [mem_product] at hx
      rw [mem_image]
      refine ⟨g x.1 - g x.2, ?_, enc_sub _ _ _⟩
      rw [hBox, Fintype.mem_piFinset]
      intro l
      have := hdiffbox _ hx.1 _ hx.2 l
      rw [abs_le] at this
      exact mem_Icc.mpr this
    refine le_trans (card_le_card hsub) (le_trans card_image_le (le_of_eq ?_))
    have hc : (Icc (-(8 * (X : ℤ))) (8 * (X : ℤ))).card = 16 * X + 1 := by
      rw [Int.card_Icc]; omega
    rw [hBox, Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, hc]
  -- the threshold
  set η : ℝ := sqrt (1 / (5 * 17 ^ m * K * q)) with hη
  have hbase : (0 : ℝ) < 5 * 17 ^ m * K * q := by positivity
  have hηpos : 0 < η := sqrt_pos.mpr (by positivity)
  have hη2 : η ^ 2 = 1 / (5 * 17 ^ m * K * q) := sq_sqrt (by positivity)
  have hlogη : -log η = log (5 * 17 ^ m * K * q) / 2 := by
    rw [hη, log_sqrt (by positivity), one_div, log_inv]; ring
  have hVlt : 24 * (D : ℝ) ^ 2 * (-log η) < V + 1 := by
    have h := Nat.lt_floor_add_one (12 * (D : ℝ) ^ 2 * log (5 * 17 ^ m * K * q))
    rw [← hV] at h
    rw [hlogη]
    linarith
  have hexp : ∀ (n : ℕ) (f : Fin n → ℝ), ∏ j, e (f j) = e (∑ j, f j) := by
    intro n f
    unfold e
    rw [← Complex.exp_sum]
    congr 1
    push_cast
    rw [mul_sum, sum_mul]
  -- factorisation, with an arbitrary character
  set Θ : ℝ → ℝ → Fin (m + 1) → ℝ := fun τ θ =>
    Fin.cons ((∑ l : Fin m, (M : ℝ) ^ (l : ℕ) * θ) + τ) (fun l : Fin m => (M : ℝ) ^ (l : ℕ) * θ)
    with hΘ
  set φ : ℝ → ℝ → Fin (m + 1) → ℝ := fun τ θ =>
    Fin.cons ((∑ l : Fin m, (M : ℝ) ^ (l : ℕ) * θ) + τ) (fun l : Fin m => -((M : ℝ) ^ (l : ℕ) * θ))
    with hφ
  have hfactor : ∀ τ θ : ℝ, (∑ x ∈ I', e ((G x : ℝ) * θ + (Pf x : ℝ) * τ))
      = (∑ w ∈ W, e ((enc M w : ℝ) * θ + (u w : ℝ) * τ))
        * ∏ j : Fin (m + 1), ∑ y ∈ vectors (p j) D (N j), e ((value (p j) y : ℝ) * φ τ θ j) := by
    intro τ θ
    rw [hI', sum_product, sum_mul]
    refine sum_congr rfl (fun w _ => ?_)
    rw [prod_univ_sum, ← hY, mul_sum]
    refine sum_congr rfl (fun y _ => ?_)
    rw [hexp, ← e_add]
    congr 1
    rw [Fin.sum_univ_succ]
    simp only [hφ, Fin.cons_zero, Fin.cons_succ, hG, hg, hPf, enc]
    push_cast
    simp only [sub_mul, add_mul, mul_add, sum_mul, mul_sum, sum_add_distrib, sum_sub_distrib,
      mul_neg, sum_neg_distrib]
    have e1 : ∑ l : Fin m, (value (p 0) (y 0) : ℝ) * (M : ℝ) ^ (l : ℕ) * θ
        = ∑ l : Fin m, (value (p 0) (y 0) : ℝ) * ((M : ℝ) ^ (l : ℕ) * θ) :=
      sum_congr rfl (fun l _ => by ring)
    have e2 : ∑ l : Fin m, (value (p l.succ) (y l.succ) : ℝ) * (M : ℝ) ^ (l : ℕ) * θ
        = ∑ l : Fin m, (value (p l.succ) (y l.succ) : ℝ) * ((M : ℝ) ^ (l : ℕ) * θ) :=
      sum_congr rfl (fun l _ => by ring)
    have e3 : ∑ l : Fin m, (value (p 0) (y 0) : ℝ) * (M : ℝ) ^ (l : ℕ) * θ
        = ∑ l : Fin m, (value (p 0) (y 0) : ℝ) * (M : ℝ) ^ (l : ℕ) * θ := rfl
    have e4 : ∑ l : Fin m, (w l : ℝ) * (M : ℝ) ^ (l : ℕ) * θ
        = ∑ l : Fin m, (w l : ℝ) * (M : ℝ) ^ (l : ℕ) * θ := rfl
    rw [e1, e2]
    ring
  have heven : ∀ (τ θ : ℝ) (j : Fin (m + 1)),
      |prodDigit (p j) D (N j) (φ τ θ j)| = |prodDigit (p j) D (N j) (Θ τ θ j)| := by
    intro τ θ j
    refine Fin.cases ?_ (fun l => ?_) j
    · simp only [hφ, hΘ, Fin.cons_zero]
    · simp only [hφ, hΘ, Fin.cons_succ]
      have : prodDigit (p l.succ) D (N l.succ) (-((M : ℝ) ^ (l : ℕ) * θ))
          = prodDigit (p l.succ) D (N l.succ) ((M : ℝ) ^ (l : ℕ) * θ) := by
        unfold prodDigit
        exact prod_congr rfl (fun n _ => by rw [mul_neg, digit_neg])
      rw [this]
  have hlarge : ∀ τ θ : ℝ, η * I'.card ≤ ‖∑ x ∈ I', e ((G x : ℝ) * θ + (Pf x : ℝ) * τ)‖
      → η ≤ ∏ j, |prodDigit (p j) D (N j) (Θ τ θ j)| := by
    intro τ θ hθ
    have hIpos : (0 : ℝ) < I'.card := by exact_mod_cast card_pos.mpr hIne
    have hWs : ‖∑ w ∈ W, e ((enc M w : ℝ) * θ + (u w : ℝ) * τ)‖ ≤ (W.card : ℝ) := by
      refine le_trans (norm_sum_le _ _) ?_
      have : ∀ w ∈ W, ‖e ((enc M w : ℝ) * θ + (u w : ℝ) * τ)‖ = 1 := by
        intro w _
        unfold e
        exact Complex.norm_exp_ofReal_mul_I _
      rw [sum_congr rfl this]; simp
    have hprodn : ‖∏ j : Fin (m + 1),
          ∑ y ∈ vectors (p j) D (N j), e ((value (p j) y : ℝ) * φ τ θ j)‖
        = (Y.card : ℝ) * ∏ j, |prodDigit (p j) D (N j) (Θ τ θ j)| := by
      rw [norm_prod, hY, Fintype.card_piFinset, Nat.cast_prod, ← prod_mul_distrib]
      refine prod_congr rfl (fun j _ => ?_)
      rw [sum_vectors, Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_cast, heven]
    have hnorm : ‖∑ x ∈ I', e ((G x : ℝ) * θ + (Pf x : ℝ) * τ)‖
        ≤ (I'.card : ℝ) * ∏ j, |prodDigit (p j) D (N j) (Θ τ θ j)| := by
      rw [hfactor, norm_mul, hprodn, hcard, mul_assoc]
      exact mul_le_mul_of_nonneg_right hWs (by positivity)
    have := le_trans hθ hnorm
    rw [mul_comm η] at this
    exact le_of_mul_le_mul_left this hIpos
  have hsmall : ∀ h : ℕ, 0 < h → h < q → ∀ θ : ℝ, ‖Sq I' G Pf q h θ‖ ≤ η * I'.card := by
    intro h hh hhq θ
    by_contra hcon
    have hbig := hlarge ((h : ℝ) / q) θ (le_of_lt (not_le.mp hcon))
    have hΘ0 : Θ ((h : ℝ) / q) θ 0
        = (∑ i : Fin m, Θ ((h : ℝ) / q) θ i.succ) + (h : ℝ) / q := by
      simp only [hΘ, Fin.cons_zero, Fin.cons_succ]
    exact no_character_M37 hm p N hp hD hh hhq hqco (Θ ((h : ℝ) / q) θ) hΘ0 hηpos hVlt hA hDA
      hAq (fun j => le_rfl) hbig
  have hspec : ∀ θ : ℝ, η * I'.card ≤ ‖TwoPrimesEffective.S I' G θ‖
      → 4 / 5 ≤ Real.cos (2 * π * ((enc M t : ℤ) * θ)) := by
    intro θ hθ
    have hS : TwoPrimesEffective.S I' G θ
        = ∑ x ∈ I', e ((G x : ℝ) * θ + (Pf x : ℝ) * 0) := by
      unfold TwoPrimesEffective.S
      refine sum_congr rfl (fun x _ => ?_)
      rw [mul_zero, add_zero]
    rw [hS] at hθ
    have hbig := hlarge 0 θ hθ
    have hΘ0 : Θ 0 θ 0 = ∑ i : Fin m, Θ 0 θ i.succ := by
      simp only [hΘ, Fin.cons_zero, Fin.cons_succ, add_zero]
    have hrig : ∀ l : Fin m, ∃ z : ℤ, |(M : ℝ) ^ (l : ℕ) * θ - z|
        ≤ exp (-(36 / 10) * A0) / 2 := by
      intro l
      have := rigidity_M13 hm p N hp hco hD (Θ 0 θ) hΘ0 hηpos hVlt hA hDA (fun j => le_rfl) hbig l
      simpa only [hΘ, Fin.cons_succ] using this
    choose z hz using hrig
    set y : ℝ := ∑ l : Fin m, (t l : ℝ) * ((M : ℝ) ^ (l : ℕ) * θ - z l) with hy
    have hyabs : |y| ≤ 1 / 10 := by
      have h2 : |y| ≤ (∑ l : Fin m, |(t l : ℝ)|) * (exp (-(36 / 10) * A0) / 2) := by
        rw [hy, sum_mul]
        refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum (fun l _ => ?_))
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (hz l) (abs_nonneg _)
      have h3 := le_trans h2 (mul_le_mul_of_nonneg_right ht (by positivity))
      refine le_trans h3 ?_
      have e1 : exp (3 * A0) * (exp (-(36 / 10) * A0) / 2) = exp (-(6 / 10) * A0) / 2 := by
        rw [mul_div_assoc', ← exp_add]; congr 2; ring
      rw [e1]
      have h4 : exp (-(6 / 10) * A0) ≤ 1 / 5 := by
        have hl2 : (0.69 : ℝ) < log 2 := lt_trans (by norm_num) log_two_gt_d9
        have hA60 : 60 ≤ A0 := by
          have : log 2 ≤ log (p 0 : ℝ) := log_le_log (by norm_num) (by exact_mod_cast hp 0)
          have := hA 0
          linarith
        rw [neg_mul, exp_neg]
        have h5 : (5 : ℝ) ≤ exp (6 / 10 * A0) :=
          le_trans (by linarith) (add_one_le_exp _)
        rw [one_div]
        exact inv_anti₀ (by norm_num) h5
      linarith
    have hcos : Real.cos (2 * π * ((enc M t : ℤ) * θ)) = Real.cos (2 * π * y) := by
      have e1 : ((enc M t : ℤ) : ℝ) * θ = y + ((∑ l : Fin m, t l * z l : ℤ) : ℝ) := by
        rw [hy, enc]
        push_cast
        rw [sum_mul, ← sum_add_distrib]
        exact sum_congr rfl (fun l _ => by ring)
      have : 2 * π * (((enc M t : ℤ) : ℝ) * θ)
          = 2 * π * y + ((∑ l : Fin m, t l * z l : ℤ) : ℝ) * (2 * π) := by
        rw [e1]; ring
      rw [this, Real.cos_add_int_mul_two_pi]
    rw [hcos]
    refine le_trans ?_ (Real.one_sub_sq_div_two_le_cos)
    have h6 : |2 * π * y| ≤ 0.63 := by
      rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)]
      have := mul_le_mul_of_nonneg_left hyabs (show (0 : ℝ) ≤ 2 * π by positivity)
      have hpi : π < 3.15 := pi_lt_d2
      linarith
    have h7 : (2 * π * y) ^ 2 ≤ 0.63 ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) h6 2
    linarith [show (0.63 : ℝ) ^ 2 ≤ 0.4 by norm_num]
  have hnum : ((q : ℝ) + 1) * η ^ 2 * (1 / (W.card : ℝ))
      < (4 / 5) / (((16 * X + 1) ^ m : ℕ) : ℝ) := by
    rw [hη2]
    have hXm : (0 : ℝ) < (X : ℝ) ^ m := pow_pos hXpos m
    have e1 : 1 / (W.card : ℝ) ≤ K / (X : ℝ) ^ m := by
      rw [div_le_div_iff₀ hWpos hXm, one_mul]; exact hW
    have e2 := mul_le_mul_of_nonneg_left e1
      (show (0 : ℝ) ≤ ((q : ℝ) + 1) * (1 / (5 * 17 ^ m * K * q)) by positivity)
    have e3 : ((q : ℝ) + 1) * (1 / (5 * 17 ^ m * K * q)) * (K / (X : ℝ) ^ m)
        = (((q : ℝ) + 1) / (5 * q)) / (17 * (X : ℝ)) ^ m := by
      rw [mul_pow]; field_simp
    have e3' : (((q : ℝ) + 1) / (5 * q)) / (17 * (X : ℝ)) ^ m
        ≤ (2 / 5) / (17 * (X : ℝ)) ^ m := by
      refine div_le_div_of_nonneg_right ?_ (by positivity)
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    refine lt_of_le_of_lt (le_trans e2 (le_trans (le_of_eq e3) e3')) ?_
    have e4 : (((16 * X + 1) ^ m : ℕ) : ℝ) ≤ (17 * (X : ℝ)) ^ m := by
      push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have : (1 : ℝ) ≤ X := by exact_mod_cast hX1
      linarith
    have e5 : (0 : ℝ) < (((16 * X + 1) ^ m : ℕ) : ℝ) := by positivity
    have e6 : (0 : ℝ) < (17 * (X : ℝ)) ^ m := by positivity
    rw [div_lt_div_iff₀ e6 e5]
    linarith
  obtain ⟨i1, m1, i2, m2, i3, m3, i4, m4, hsum, hres⟩ :=
    exists_four_res I' G Pf (enc M t) c hqpos R ((16 * X + 1) ^ m) η (1 / W.card) hIne hR hcoll
      hsupp hspec hsmall hnum
  have hvec : ∀ l, (g i1 l - g i2 l) + (g i3 l - g i4 l) = t l := by
    have h2 : enc M (((g i1 - g i2) + (g i3 - g i4)) - t) = 0 := by
      rw [enc_sub, enc_add, enc_sub, enc_sub]
      simp only [hG] at hsum
      omega
    have h3 := enc_eq_zero _ (fun l => by
      have a := hdiffbox _ m1 _ m2 l
      have b := hdiffbox _ m3 _ m4 l
      have c' := htle l
      rw [Pi.sub_apply] at a b
      rw [abs_le] at a b
      have c'' := abs_le.mp c'
      have d' := abs_le.mp (le_refl |t l|)
      rw [abs_lt]
      simp only [Pi.sub_apply, Pi.add_apply]
      rcases abs_cases (t l) with ⟨e, _⟩ | ⟨e, _⟩ <;> omega) h2
    intro l
    have := congrFun h3 l
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at this
    omega
  set Qf : Fin m → (Fin m → ℤ) × ((j : Fin (m + 1)) → Fin (N j) → ℤ) → ℤ :=
    fun l x => u x.1 - x.1 l + value (p l.succ) (x.2 l.succ) with hQf
  have hPQ : ∀ x l, g x l = Pf x - Qf l x := by
    intro x l
    simp only [hg, hPf, hQf]; ring
  have sP : ∀ x ∈ I', Small (p 0) (r + 1 / D) (Pf x) := fun x hx =>
    (h0 _ (hmem x hx).1).add (small_value (hp 0) hD ((hmem x hx).2 0))
  have sQ : ∀ l, ∀ x ∈ I', Small (p l.succ) (r + 1 / D) (Qf l x) := fun l x hx =>
    (h1 _ (hmem x hx).1 l).add (small_value (hp l.succ) hD ((hmem x hx).2 l.succ))
  have e4 : 4 * (r + 1 / (D : ℝ))
      = ((r + 1 / D) + (r + 1 / D)) + ((r + 1 / D) + (r + 1 / D)) := by ring
  refine ⟨(Pf i1 - Pf i2) + (Pf i3 - Pf i4), ?_, hres, ?_, ?_⟩
  · have bound : ∀ x ∈ I', |Pf x| ≤ 2 * (X : ℤ) := by
      intro x hx
      have a1 := huX _ (hmem x hx).1
      have a2 := hv 0 _ ((hmem x hx).2 0)
      have := abs_add_le (u x.1) (value (p 0) (x.2 0))
      simp only [hPf]; omega
    have b1 := bound _ m1
    have b2 := bound _ m2
    have b3 := bound _ m3
    have b4 := bound _ m4
    rw [abs_le] at b1 b2 b3 b4
    rw [abs_le]; omega
  · rw [e4]
    exact ((sP _ m1).sub (sP _ m2)).add ((sP _ m3).sub (sP _ m4))
  · intro l
    have hk : (Pf i1 - Pf i2) + (Pf i3 - Pf i4) - t l
        = (Qf l i1 - Qf l i2) + (Qf l i3 - Qf l i4) := by
      have h2 := hvec l
      rw [hPQ i1, hPQ i2, hPQ i3, hPQ i4] at h2
      omega
    rw [e4, hk]
    exact ((sQ l _ m1).sub (sQ l _ m2)).add ((sQ l _ m3).sub (sQ l _ m4))

end ThreePrimesResidueM37
