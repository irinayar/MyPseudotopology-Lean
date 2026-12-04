import LeanCheck.PVGFourQuotients

/-!
# PVGfour: Bogolyubov's theorem for finite colourings of the integers

`PVGFourSplitting` took the statement `Bogolyubov` as a hypothesis. Here it is proved
(it is a classical theorem of Bogolyubov, not a new one):

* `finite_bogolyubov`: in `ZMod N`, for a set `A` of density `δ` there are `K` (any integer `K ≥ 2 / δ²`)
  frequencies such that every `x` on whose products with them the character has nonnegative real
  part lies in `A + A - A - A`.
* `bogolyubov`: the statement `Bogolyubov`, by passing to the integers with an ultrafilter.
* `splits_unconditional`, `common_unconditional`, `geometric_splits_unconditional`: the earlier
  results without the hypothesis.

The statements on ideals and pseudotopologies are not formalized.
-/

namespace PVGFour

open Filter Topology ZMod
open scoped ComplexConjugate

/-- Bogolyubov's theorem in a finite cyclic group. -/
theorem finite_bogolyubov (N : ℕ) [NeZero N] (A : Finset (ZMod N)) (hA : A.Nonempty) (K : ℕ)
    (hK : 2 * N ^ 2 ≤ K * A.card ^ 2) :
    ∃ g : Fin K → ZMod N, ∀ x : ZMod N, (∀ j, 0 ≤ (stdAddChar (g j * x)).re) →
      ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A, a₁ + a₂ - a₃ - a₄ = x := by
  classical
  set ψ : AddChar (ZMod N) ℂ := stdAddChar with hψ
  set F : ZMod N → ℂ := fun ξ => ∑ a ∈ A, ψ (a * ξ) with hF
  set c : ℝ := (A.card : ℝ) with hc
  have hc0 : 0 < c := by rw [hc]; exact_mod_cast hA.card_pos
  have hN0 : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_neZero N
  have hcN : c ≤ N := by
    have : A.card ≤ N := by
      have h := A.card_le_univ
      rwa [ZMod.card] at h
    rw [hc]; exact_mod_cast this
  have horth : ∀ b : ZMod N, ∑ ξ : ZMod N, ψ (ξ * b) = if b = 0 then (N : ℂ) else 0 := by
    intro b
    rw [AddChar.sum_mulShift b (isPrimitive_stdAddChar N), ZMod.card]
    split_ifs <;> simp
  have hconj : ∀ ξ, conj (F ξ) = ∑ a ∈ A, ψ (-(a * ξ)) := by
    intro ξ
    simp only [hF, map_sum]
    exact Finset.sum_congr rfl fun a _ => (AddChar.map_neg_eq_conj ψ _).symm
  -- Parseval
  have hPars : ∑ ξ, Complex.normSq (F ξ) = N * c := by
    have h1 : ∑ ξ, (F ξ * conj (F ξ)) = (N : ℂ) * (A.card : ℂ) := by
      have h2 : ∀ ξ, F ξ * conj (F ξ) = ∑ a ∈ A, ∑ b ∈ A, ψ (ξ * (a - b)) := by
        intro ξ
        rw [hconj, hF, Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [← AddChar.map_add_eq_mul]
        congr 1
        ring
      simp only [h2]
      rw [Finset.sum_comm]
      have h3 : ∀ a ∈ A, ∑ ξ, ∑ b ∈ A, ψ (ξ * (a - b)) = (N : ℂ) := by
        intro a ha
        rw [Finset.sum_comm]
        simp only [horth, sub_eq_zero]
        rw [Finset.sum_ite_eq A a, if_pos ha]
      rw [Finset.sum_congr rfl h3, Finset.sum_const, nsmul_eq_mul, mul_comm]
    simp only [Complex.mul_conj] at h1
    rw [hc]
    exact_mod_cast h1
  set τ : ℝ := c ^ 3 / (2 * N) with hτ
  have hτ0 : 0 < τ := by rw [hτ]; positivity
  set Γ : Finset (ZMod N) := Finset.univ.filter fun ξ => τ ≤ Complex.normSq (F ξ) with hΓ
  have hΓK : Γ.card ≤ K := by
    have h1 : (Γ.card : ℝ) * τ ≤ N * c := by
      have h2 : ∑ _ξ ∈ Γ, τ ≤ ∑ ξ ∈ Γ, Complex.normSq (F ξ) :=
        Finset.sum_le_sum fun ξ hξ => (Finset.mem_filter.1 hξ).2
      have h3 : ∑ ξ ∈ Γ, Complex.normSq (F ξ) ≤ ∑ ξ, Complex.normSq (F ξ) :=
        Finset.sum_le_univ_sum_of_nonneg fun ξ => Complex.normSq_nonneg _
      rw [Finset.sum_const, nsmul_eq_mul] at h2
      rw [hPars] at h3
      exact le_trans h2 h3
    have h4 : (Γ.card : ℝ) * c ^ 2 ≤ 2 * N ^ 2 := by
      have h5 : (Γ.card : ℝ) * τ * (2 * N) = (Γ.card : ℝ) * c ^ 2 * c := by
        rw [hτ]; field_simp
      have h6 : (Γ.card : ℝ) * τ * (2 * N) ≤ N * c * (2 * N) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have h7 : (Γ.card : ℝ) * c ^ 2 * c ≤ 2 * N ^ 2 * c := by
        rw [← h5]; linarith only [h6, show (N : ℝ) * c * (2 * N) = 2 * N ^ 2 * c by ring]
      exact le_of_mul_le_mul_right h7 hc0
    have h8 : (2 : ℝ) * N ^ 2 ≤ K * c ^ 2 := by rw [hc]; exact_mod_cast hK
    have h9 : (Γ.card : ℝ) ≤ K := le_of_mul_le_mul_right (le_trans h4 h8) (pow_pos hc0 2)
    exact_mod_cast h9
  refine ⟨fun j => Γ.toList.getD j 0, fun x hx => ?_⟩
  by_contra hcon
  -- the number of representations vanishes
  have hzero : ∑ ξ, F ξ * F ξ * (conj (F ξ) * conj (F ξ)) * ψ (-(x * ξ)) = 0 := by
    have h1 : ∀ ξ, F ξ * F ξ * (conj (F ξ) * conj (F ξ)) * ψ (-(x * ξ))
        = ∑ a ∈ A, ∑ b ∈ A, ∑ d ∈ A, ∑ f ∈ A, ψ (ξ * (a + b - d - f - x)) := by
      intro ξ
      have h2 : F ξ * F ξ = ∑ a ∈ A, ∑ b ∈ A, ψ (a * ξ) * ψ (b * ξ) := by
        rw [hF, Finset.sum_mul_sum]
      have h3 : conj (F ξ) * conj (F ξ)
          = ∑ d ∈ A, ∑ f ∈ A, ψ (-(d * ξ)) * ψ (-(f * ξ)) := by
        rw [hconj, Finset.sum_mul_sum]
      rw [h2, h3, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun f _ => ?_
      rw [← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul, ← AddChar.map_add_eq_mul,
        ← AddChar.map_add_eq_mul]
      congr 1
      ring
    simp only [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun a ha => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun d hd => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun f hf => ?_
    rw [horth, if_neg]
    intro h
    exact hcon ⟨a, ha, b, hb, d, hd, f, hf, sub_eq_zero.1 h⟩
  have hreal : ∑ ξ, Complex.normSq (F ξ) ^ 2 * (ψ (-(x * ξ))).re = 0 := by
    have h1 : ∀ ξ, (F ξ * F ξ * (conj (F ξ) * conj (F ξ)) * ψ (-(x * ξ))).re
        = Complex.normSq (F ξ) ^ 2 * (ψ (-(x * ξ))).re := by
      intro ξ
      have h2 : F ξ * F ξ * (conj (F ξ) * conj (F ξ))
          = ((Complex.normSq (F ξ) ^ 2 : ℝ) : ℂ) := by
        push_cast
        rw [← Complex.mul_conj]
        ring
      rw [h2, Complex.re_ofReal_mul]
    have h3 := congrArg Complex.re hzero
    rw [Complex.re_sum, Complex.zero_re] at h3
    rw [← h3]
    exact Finset.sum_congr rfl fun ξ _ => (h1 ξ).symm
  -- but it is positive
  have hre : ∀ ξ, -1 ≤ (ψ (-(x * ξ))).re := by
    intro ξ
    have h1 : ‖ψ (-(x * ξ))‖ = 1 := AddChar.norm_apply _ _
    have h2 := Complex.abs_re_le_norm (ψ (-(x * ξ)))
    rw [h1] at h2
    exact (abs_le.1 h2).1
  have hF0 : Complex.normSq (F 0) = c ^ 2 := by
    have : F 0 = (A.card : ℂ) := by simp [hF]
    rw [this, Complex.normSq_natCast, hc]; ring
  have hlow : ∀ ξ, (if ξ = 0 then c ^ 4 else 0) - τ * Complex.normSq (F ξ)
      ≤ Complex.normSq (F ξ) ^ 2 * (ψ (-(x * ξ))).re := by
    intro ξ
    have hn := Complex.normSq_nonneg (F ξ)
    have hτn : 0 ≤ τ * Complex.normSq (F ξ) := mul_nonneg hτ0.le hn
    by_cases h0 : ξ = 0
    · rw [if_pos h0, h0, mul_zero, neg_zero, AddChar.map_zero_eq_one, Complex.one_re, hF0]
      have : 0 ≤ τ * c ^ 2 := mul_nonneg hτ0.le (sq_nonneg _)
      nlinarith only [this]
    rw [if_neg h0, zero_sub]
    by_cases hξ : ξ ∈ Γ
    · have hpos : 0 ≤ (ψ (-(x * ξ))).re := by
        have hl : ξ ∈ Γ.toList := Finset.mem_toList.2 hξ
        obtain ⟨k, hk, hkξ⟩ := List.getElem_of_mem hl
        have hkK : k < K := lt_of_lt_of_le (by rwa [Finset.length_toList] at hk) hΓK
        have h1 : 0 ≤ (ψ (Γ.toList.getD k 0 * x)).re := hx ⟨k, hkK⟩
        have h2 : Γ.toList.getD k 0 = ξ := by
          rw [List.getD_eq_getElem _ _ hk, hkξ]
        rw [h2] at h1
        rw [AddChar.map_neg_eq_conj, Complex.conj_re, mul_comm]
        exact h1
      have := mul_nonneg (sq_nonneg (Complex.normSq (F ξ))) hpos
      linarith only [this, hτn]
    · have hlt : Complex.normSq (F ξ) < τ := by
        by_contra h
        exact hξ (Finset.mem_filter.2 ⟨Finset.mem_univ _, not_lt.1 h⟩)
      have h1 : Complex.normSq (F ξ) ^ 2 * (-1)
          ≤ Complex.normSq (F ξ) ^ 2 * (ψ (-(x * ξ))).re :=
        mul_le_mul_of_nonneg_left (hre ξ) (sq_nonneg _)
      have h2 : Complex.normSq (F ξ) ^ 2 ≤ τ * Complex.normSq (F ξ) := by
        rw [sq]; exact mul_le_mul_of_nonneg_right hlt.le hn
      linarith only [h1, h2]
  have hsum := Finset.sum_le_sum fun ξ (_ : ξ ∈ Finset.univ) => hlow ξ
  rw [hreal, Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ (0 : ZMod N),
    if_pos (Finset.mem_univ _), ← Finset.mul_sum, hPars] at hsum
  have h1 : τ * (N * c) = c ^ 4 / 2 := by rw [hτ]; field_simp
  rw [h1] at hsum
  have h2 : 0 < c ^ 4 := pow_pos hc0 4
  linarith only [hsum, h2]

/-- A character value has nonnegative real part near `0`. -/
lemma re_stdAddChar_nonneg (N : ℕ) [NeZero N] (z : ℤ)
    (h : ‖(((z : ℝ) / N : ℝ) : AddCircle (1 : ℝ))‖ < 1 / 4) :
    0 ≤ (stdAddChar (N := N) (z : ZMod N)).re := by
  set t : ℝ := (z : ℝ) / N with ht
  have h1 : |t - round t| < 1 / 4 := by
    rw [AddCircle.norm_eq] at h
    simpa using h
  have h2 : (stdAddChar (N := N) (z : ZMod N)).re = Real.cos (2 * Real.pi * t) := by
    rw [stdAddChar_coe]
    have : (2 * (Real.pi : ℂ) * Complex.I * (z : ℂ) / (N : ℂ))
        = ((2 * Real.pi * t : ℝ) : ℂ) * Complex.I := by
      rw [ht]; push_cast; ring
    rw [this, Complex.exp_ofReal_mul_I_re]
  rw [h2]
  have h3 : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * (t - round t)) := by
    rw [mul_sub, mul_comm (2 * Real.pi) ((round t : ℤ) : ℝ), Real.cos_sub_int_mul_two_pi]
  rw [h3]
  refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
  · have := (abs_lt.1 h1).1
    nlinarith [Real.pi_pos]
  · have := (abs_lt.1 h1).2
    nlinarith [Real.pi_pos]

/-- Bogolyubov's theorem for finite colourings of the integers. -/
theorem bogolyubov : Bogolyubov := by
  classical
  intro κ _ c
  cases nonempty_fintype κ
  have hκ : Nonempty κ := ⟨c 0⟩
  set k : ℕ := Fintype.card κ with hk
  set S : ℕ → κ → Finset ℕ := fun M i => (Finset.range M).filter fun a => c (a : ℤ) = i with hS
  have hpig : ∀ M : ℕ, ∃ i : κ, M + 1 ≤ k * (S (M + 1) i).card := by
    intro M
    have h1 : ∑ i : κ, (S (M + 1) i).card = M + 1 := by
      have := Finset.card_eq_sum_card_fiberwise (s := Finset.range (M + 1)) (t := Finset.univ)
        (f := fun a : ℕ => c (a : ℤ)) (fun a _ => Finset.mem_univ _)
      rw [Finset.card_range] at this
      exact this.symm
    have h2 : ∑ _i : κ, (M + 1) ≤ ∑ i : κ, k * (S (M + 1) i).card := by
      rw [← Finset.mul_sum, h1, Finset.sum_const, Finset.card_univ, smul_eq_mul, ← hk]
    obtain ⟨i, _, hi⟩ := Finset.exists_le_of_sum_le Finset.univ_nonempty h2
    exact ⟨i, hi⟩
  choose col hcol using hpig
  set U : Ultrafilter ℕ := Ultrafilter.of atTop with hU
  have hUtop : (U : Filter ℕ) ≤ atTop := Ultrafilter.of_le _
  obtain ⟨i, hi⟩ : ∃ i : κ, ∀ᶠ M in (U : Filter ℕ), col M = i := by
    by_contra h
    have h1 : ∀ i : κ, ∀ᶠ M in (U : Filter ℕ), col M ≠ i := fun i =>
      Ultrafilter.eventually_not.2 fun h2 => h ⟨i, h2⟩
    have h3 : ∀ᶠ M in (U : Filter ℕ), ∀ i : κ, col M ≠ i := eventually_all.2 h1
    obtain ⟨M, hM⟩ := h3.exists
    exact hM (col M) rfl
  set K : ℕ := 50 * k ^ 2 with hKdef
  -- frequencies for each length
  have hfreq : ∀ M : ℕ, ∃ g : Fin K → ZMod (5 * (M + 1)), ∀ x : ZMod (5 * (M + 1)),
      (∀ j, 0 ≤ (stdAddChar (g j * x)).re) →
      ∃ a₁ ∈ (S (M + 1) (col M)).image (fun a : ℕ => (a : ZMod (5 * (M + 1)))),
      ∃ a₂ ∈ (S (M + 1) (col M)).image (fun a : ℕ => (a : ZMod (5 * (M + 1)))),
      ∃ a₃ ∈ (S (M + 1) (col M)).image (fun a : ℕ => (a : ZMod (5 * (M + 1)))),
      ∃ a₄ ∈ (S (M + 1) (col M)).image (fun a : ℕ => (a : ZMod (5 * (M + 1)))),
        a₁ + a₂ - a₃ - a₄ = x := by
    intro M
    have hne : NeZero (5 * (M + 1)) := ⟨by omega⟩
    have hcard : ((S (M + 1) (col M)).image (fun a : ℕ => (a : ZMod (5 * (M + 1))))).card
        = (S (M + 1) (col M)).card := by
      refine Finset.card_image_of_injOn fun a ha b hb hab => ?_
      have ha' : a < M + 1 := Finset.mem_range.1 (Finset.mem_filter.1 ha).1
      have hb' : b < M + 1 := Finset.mem_range.1 (Finset.mem_filter.1 hb).1
      have h1 := congrArg ZMod.val hab
      rwa [ZMod.val_natCast_of_lt (by omega), ZMod.val_natCast_of_lt (by omega)] at h1
    have hpos : 0 < (S (M + 1) (col M)).card := by
      by_contra h
      have h0 : (S (M + 1) (col M)).card = 0 := by omega
      have := hcol M
      rw [h0, mul_zero] at this
      omega
    refine finite_bogolyubov (5 * (M + 1)) _ (Finset.card_pos.1 (by rw [hcard]; exact hpos)) K ?_
    rw [hcard]
    have h1 := Nat.pow_le_pow_left (hcol M) 2
    calc 2 * (5 * (M + 1)) ^ 2 = 50 * (M + 1) ^ 2 := by ring
      _ ≤ 50 * (k * (S (M + 1) (col M)).card) ^ 2 := Nat.mul_le_mul_left _ h1
      _ = K * (S (M + 1) (col M)).card ^ 2 := by rw [hKdef]; ring
  choose g hg using hfreq
  set β : ℕ → Fin K → AddCircle (1 : ℝ) :=
    fun M j => ((((g M j).val : ℝ) / (5 * (M + 1) : ℕ) : ℝ) : AddCircle (1 : ℝ)) with hβ
  have hlim : ∀ j : Fin K, ∃ w : AddCircle (1 : ℝ), Tendsto (fun M => β M j) U (𝓝 w) := by
    intro j
    obtain ⟨w, -, hw⟩ := isCompact_univ.ultrafilter_le_nhds (U.map fun M => β M j) (by simp)
    exact ⟨w, hw⟩
  choose w hw using hlim
  choose b hb using fun j : Fin K => QuotientAddGroup.mk_surjective (w j)
  refine ⟨i, Finset.univ.image b, 1 / 8, by norm_num, fun m hm => ?_⟩
  have h1 : ∀ᶠ M in (U : Filter ℕ), ∀ j : Fin K, ‖m • β M j‖ < 1 / 4 := by
    refine eventually_all.2 fun j => ?_
    have h2 : Tendsto (fun M => m • β M j) U (𝓝 (m • w j)) := (hw j).const_smul m
    have h3 : ‖m • w j‖ < 1 / 4 := by
      have h4 := hm (b j) (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      have h5 : m • w j = ((b j * m : ℝ) : AddCircle (1 : ℝ)) := by
        rw [← hb j]
        show ((m • b j : ℝ) : AddCircle (1 : ℝ)) = _
        rw [zsmul_eq_mul, mul_comm]
      rw [h5]
      linarith only [h4]
    exact h2.norm.eventually_lt_const h3
  have h2 : ∀ᶠ M in (U : Filter ℕ), m.natAbs ≤ M := hUtop (eventually_ge_atTop m.natAbs)
  obtain ⟨M, hM1, hM2, hM3⟩ := (h1.and (h2.and hi)).exists
  have hne : NeZero (5 * (M + 1)) := ⟨by omega⟩
  have hx : ∀ j, 0 ≤ (stdAddChar (g M j * (m : ZMod (5 * (M + 1))))).re := by
    intro j
    set z : ℤ := ((g M j).val : ℤ) * m with hz
    have h3 : g M j * (m : ZMod (5 * (M + 1))) = (z : ZMod (5 * (M + 1))) := by
      rw [hz]; push_cast; rw [ZMod.natCast_zmod_val]
    rw [h3]
    refine re_stdAddChar_nonneg _ z ?_
    have h4 : m • β M j = ((((z : ℝ)) / (5 * (M + 1) : ℕ) : ℝ) : AddCircle (1 : ℝ)) := by
      show ((m • (((g M j).val : ℝ) / (5 * (M + 1) : ℕ)) : ℝ) : AddCircle (1 : ℝ)) = _
      congr 1
      rw [zsmul_eq_mul, hz]; push_cast; ring
    rw [← h4]
    exact hM1 j
  obtain ⟨a₁, h₁, a₂, h₂, a₃, h₃, a₄, h₄, hsum⟩ := hg M (m : ZMod (5 * (M + 1))) hx
  obtain ⟨n₁, hn₁, rfl⟩ := Finset.mem_image.1 h₁
  obtain ⟨n₂, hn₂, rfl⟩ := Finset.mem_image.1 h₂
  obtain ⟨n₃, hn₃, rfl⟩ := Finset.mem_image.1 h₃
  obtain ⟨n₄, hn₄, rfl⟩ := Finset.mem_image.1 h₄
  have hmem : ∀ n ∈ S (M + 1) (col M), n < M + 1 ∧ c (n : ℤ) = i := fun n hn =>
    ⟨Finset.mem_range.1 (Finset.mem_filter.1 hn).1, (Finset.mem_filter.1 hn).2.trans hM3⟩
  have hdvd : ((5 * (M + 1) : ℕ) : ℤ) ∣ ((n₁ : ℤ) + n₂ - n₃ - n₄ - m) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast at hsum ⊢
    rw [hsum, sub_self]
  have hzero : (n₁ : ℤ) + n₂ - n₃ - n₄ - m = 0 := by
    refine Int.eq_zero_of_abs_lt_dvd hdvd ?_
    have := (hmem _ hn₁).1
    have := (hmem _ hn₂).1
    have := (hmem _ hn₃).1
    have := (hmem _ hn₄).1
    rw [abs_lt]
    push_cast
    omega
  refine ⟨![(n₁ : ℤ), n₂, n₃, n₄], fun j => ?_, ?_⟩
  · fin_cases j
    · exact (hmem _ hn₁).2
    · exact (hmem _ hn₂).2
    · exact (hmem _ hn₃).2
    · exact (hmem _ hn₄).2
  · show m = (n₁ : ℤ) + n₂ - n₃ - n₄
    omega

/-- Every ultrafilter that tends to `0` splits (no hypothesis). -/
theorem splits_unconditional (A B : Set ℝ)
    (hAB : ∀ m : ℤ, ∃ a ∈ A, ∃ b ∈ B, a + b = (m : ℝ))
    (U : Ultrafilter ℝ) (hU : Tendsto e U (𝓝 0)) :
    ∃ P Q : Ultrafilter ℝ, Tendsto e P (𝓝 0) ∧ Tendsto e Q (𝓝 0) ∧
      {s | ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A, ∃ ρ : ℝ, |ρ| ≤ 1 ∧
        s = a₁ + a₂ - a₃ - a₄ + ρ} ∈ P ∧
      {h | ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, ∃ b₄ ∈ B, h = b₁ + b₂ - b₃ - b₄} ∈ Q ∧
      ∀ S ∈ P, ∀ T ∈ Q, {x | ∃ s ∈ S, ∃ h ∈ T, x = s + h} ∈ U :=
  splits bogolyubov A B hAB U hU

/-- Common points of the two closures (no hypothesis). -/
theorem common_unconditional (A B C D : Set ℝ)
    (hAB : ∀ m : ℤ, ∃ a ∈ A, ∃ b ∈ B, a + b = (m : ℝ))
    (z : K) (hC : z ∈ closure (e '' C)) (hD : z ∈ closure (e '' D)) :
    z ∈ closure (e '' {x |
      (∃ c ∈ C, ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A, x = c + a₁ + a₂ - a₃ - a₄) ∧
      (∃ d ∈ D, ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, ∃ b₄ ∈ B, ∃ ρ : ℝ, |ρ| ≤ 1 ∧
        x = d + b₁ + b₂ - b₃ - b₄ + ρ)}) :=
  common bogolyubov A B C D hAB z hC hD

/-- Splitting for two geometric sequences (no hypothesis). -/
theorem geometric_splits_unconditional {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (hθ : Irrational (Real.log p / Real.log q)) :
    ∃ r : ℝ, 0 < r ∧ ∀ U : Ultrafilter ℝ, Tendsto e U (𝓝 0) →
      ∃ P Q : Ultrafilter ℝ, Tendsto e P (𝓝 0) ∧ Tendsto e Q (𝓝 0) ∧
        (let A : Set ℝ := {a | ∃ n : ℕ, ∃ ρ : ℝ, |ρ| ≤ 1 ∧ a = ρ - r * p ^ n}
         let B : Set ℝ := Set.range fun m : ℕ => q ^ m
         {x | ∃ a₁ ∈ A, ∃ a₂ ∈ A, ∃ a₃ ∈ A, ∃ a₄ ∈ A, ∃ ρ : ℝ, |ρ| ≤ 1 ∧
             x = a₁ + a₂ - a₃ - a₄ + ρ} ∈ P ∧
         {y | ∃ b₁ ∈ B, ∃ b₂ ∈ B, ∃ b₃ ∈ B, ∃ b₄ ∈ B, y = b₁ + b₂ - b₃ - b₄} ∈ Q) ∧
        ∀ S ∈ P, ∀ T ∈ Q, {x | ∃ s ∈ S, ∃ h ∈ T, x = s + h} ∈ U :=
  geometric_splits bogolyubov hp hq hθ

end PVGFour

#print axioms PVGFour.bogolyubov
#print axioms PVGFour.geometric_splits_unconditional
