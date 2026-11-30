import LeanCheck.ThreePrimesDensityM13

/-!
# ThreePrimesNondivM39: a witness not divisible by a coprime modulus

From a set of shifts of density `1/K` reached at height `X`, as in `ThreePrimesDensityM13` but with
`V = ⌊12 D² log (2·17^m·K)⌋`, an integer `k` of modulus at most `8X` which is within
`4 (s + 1/D)` of `0` in every chain and is **not divisible by `r`**, for any `r ≥ 2` coprime to the
bases with `log r ≤ A0`.  The bases need not be coprime to each other.  Only the character `1/r` is
used, so the height does not grow with `r` beyond `log r ≤ A0`.

This is the statement `dd:thm:nondiv` of the article.
-/

namespace ThreePrimesNondivM39

open Finset Real TwoPrimesEffective ThreePrimesDensityM13

/-- Rigidity with a shift of the anchor argument by `j / r`: a large product forces `r ∣ j`. -/
theorem rigidity_M39 {m D V : ℕ} (hm : 1 ≤ m) (p N : Fin (m + 1) → ℕ) (hp : ∀ j, 2 ≤ p j)
    (hD : 1 ≤ D) {η A0 : ℝ}
    (r : ℕ) (hr : 1 ≤ r) (hrco : ∀ j, Nat.Coprime r (p j)) (hrA : log r ≤ A0) (j : ℤ)
    (θ : Fin (m + 1) → ℝ) (hθ : θ 0 = (∑ i : Fin m, θ i.succ) + j / r) (hη : 0 < η)
    (hV : 24 * (D : ℝ) ^ 2 * (-log η) < V + 1)
    (hA : ∀ j, 100 * log (p j) ≤ A0) (hDA : ∀ j, log (2 * D) ^ 2 ≤ 4 * log (p j) * A0)
    (hN : ∀ j, hiM (m + 1) (p j) A0 V ≤ N j)
    (h : η ≤ ∏ j, |prodDigit (p j) D (N j) (θ j)|) :
    (r : ℤ) ∣ j := by
  classical
  obtain ⟨ρ, hρdef⟩ : ∃ ρ : ℕ, ρ = m + 1 := ⟨_, rfl⟩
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
  have chain : ∀ j, ∃ a : ℤ, |θ j - a / (p j : ℝ) ^ ((loM ρ (p j) A0 k) ^ 2)|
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
  choose a ha using chain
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
  set c : ℝ := ((ρ : ℝ) - 1 / 10) ^ 2 with hc
  have herr : ∀ j, |θ j - a j / (P j : ℝ)| ≤ exp (-c * A) / 2 := by
    intro j
    have h1 : exp (c * A) ≤ (p j : ℝ) ^ ((hiM ρ (p j) A0 k) ^ 2) := by
      rw [pow_eq_exp (hp j)]
      apply exp_le_exp.mpr
      push_cast
      exact (windowM13 hρ (hp j) (hA j) k).2.2.2.1
    have e : exp (-c * A) / 2 = 1 / (2 * exp (c * A)) := by
      rw [neg_mul, exp_neg]; field_simp
    rw [← hPr j, e]
    exact le_trans (ha j) (one_div_le_one_div_of_le (by positivity) (by linarith))
  set Pall : ℝ := ∏ j, (P j : ℝ) with hPall
  have hPallpos : 0 < Pall := prod_pos (fun j _ => hPpos j)
  have hPallle : Pall ≤ exp ((ρ : ℝ) * (121 / 100 * A)) := by
    have h1 : Pall ≤ ∏ _j : Fin (m + 1), exp (121 / 100 * A) :=
      prod_le_prod₀ (fun j _ => (hPpos j).le) (fun j _ => hPle j)
    rw [prod_const, card_univ, Fintype.card_fin, ← exp_nat_mul, ← hρdef] at h1
    exact h1
  set Z : ℤ := a 0 * (∏ i' : Fin m, (P i'.succ : ℤ))
    - ∑ i' : Fin m, a i'.succ * ∏ l ∈ univ.erase i'.succ, (P l : ℤ) with hZ
  have hZr : (Z : ℝ) = Pall * ((a 0 : ℝ) / P 0 - ∑ i' : Fin m, (a i'.succ : ℝ) / P i'.succ) := by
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
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr
  have hrle : (r : ℝ) ≤ exp A := by
    rw [← exp_log hrpos]
    exact exp_le_exp.mpr (le_trans hrA hAA0)
  have hcomb : |(a 0 : ℝ) / P 0 - (∑ i' : Fin m, (a i'.succ : ℝ) / P i'.succ) - j / r|
      ≤ (ρ : ℝ) * (exp (-c * A) / 2) := by
    have e : (a 0 : ℝ) / P 0 - (∑ i' : Fin m, (a i'.succ : ℝ) / P i'.succ) - j / r
        = -(θ 0 - a 0 / P 0) + ∑ i' : Fin m, (θ i'.succ - a i'.succ / P i'.succ) := by
      rw [sum_sub_distrib, hθ]; ring
    rw [e]
    refine le_trans (abs_add_le _ _) ?_
    rw [abs_neg]
    have h1 : |∑ i' : Fin m, (θ i'.succ - a i'.succ / P i'.succ)|
        ≤ (m : ℝ) * (exp (-c * A) / 2) := by
      refine le_trans (abs_sum_le_sum_abs _ _) ?_
      refine le_trans (sum_le_sum (fun i' _ => herr i'.succ)) (le_of_eq ?_)
      rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    have e2 : (ρ : ℝ) * (exp (-c * A) / 2) = exp (-c * A) / 2 + (m : ℝ) * (exp (-c * A) / 2) := by
      rw [hρdef]; push_cast; ring
    rw [e2]
    exact add_le_add (herr 0) h1
  set Z' : ℤ := (r : ℤ) * Z - j * ∏ l, (P l : ℤ) with hZ'
  have hZ'r : (Z' : ℝ) = (r : ℝ) * Pall
      * ((a 0 : ℝ) / P 0 - (∑ i' : Fin m, (a i'.succ : ℝ) / P i'.succ) - j / r) := by
    have e1 : (Z' : ℝ) = (r : ℝ) * (Z : ℝ) - (j : ℝ) * Pall := by
      rw [hZ']; push_cast; rw [hPall]
    rw [e1, hZr]
    have := hrpos.ne'
    field_simp
  have hZ0 : Z' = 0 := by
    have h1 : |(Z' : ℝ)| < 1 := by
      rw [hZ'r, abs_mul, abs_mul, abs_of_pos hrpos, abs_of_pos hPallpos]
      have h2 := mul_le_mul (mul_le_mul hrle hPallle hPallpos.le (exp_pos _).le) hcomb
        (abs_nonneg _) (by positivity)
      refine lt_of_le_of_lt h2 ?_
      have e : exp A * exp ((ρ : ℝ) * (121 / 100 * A)) * ((ρ : ℝ) * (exp (-c * A) / 2))
          = (ρ : ℝ) / 2 * exp (A + (ρ : ℝ) * (121 / 100 * A) + -c * A) := by
        rw [exp_add, exp_add]; ring
      rw [e]
      have h3 : A + (ρ : ℝ) * (121 / 100 * A) + -c * A ≤ -(ρ : ℝ) := by
        have h4 : (ρ : ℝ) / 60 ≤ c - (ρ : ℝ) * (121 / 100) - 1 := by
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
    have h8 : |Z'| < 1 := by exact_mod_cast h1
    exact Int.abs_lt_one_iff.mp h8
  have hdvd : (r : ℤ) ∣ j * ∏ l, (P l : ℤ) := by
    refine ⟨Z, ?_⟩
    have := hZ0; rw [hZ'] at this; omega
  have hcop : IsCoprime (r : ℤ) (∏ l, (P l : ℤ)) := by
    have h1 : Nat.Coprime r (∏ l, P l) := by
      refine Nat.Coprime.prod_right (fun l _ => ?_)
      exact Nat.Coprime.pow_right _ (hrco l)
    have h2 := Nat.Coprime.isCoprime h1
    push_cast at h2
    exact h2
  exact hcop.dvd_of_dvd_mul_right hdvd

/-- If the exponential sum twisted by `1/r` is small everywhere and collisions of `G` are few, then
some `G`-quadruple has a `P`-combination not divisible by `r`. -/
theorem nondiv_four {ι : Type*} (I' : Finset ι) (G P : ι → ℤ) (r : ℕ) (hr : 0 < r)
    (R L : ℕ) (η E0 : ℝ) (hI : I'.Nonempty) (hR : ∀ i ∈ I', |G i| ≤ R)
    (hcoll : (((I' ×ˢ I').filter (fun x => G x.1 - G x.2 = 0)).card : ℝ)
      ≤ E0 * (I'.card : ℝ) ^ 2)
    (hsupp : ((I' ×ˢ I').image (fun x => G x.1 - G x.2)).card ≤ L)
    (hspec : ∀ θ : ℝ, ‖∑ i ∈ I', e ((G i : ℝ) * θ + (P i : ℝ) / r)‖ ≤ η * I'.card)
    (hnum : η ^ 2 * E0 < 1 / L) :
    ∃ i1 ∈ I', ∃ i2 ∈ I', ∃ i3 ∈ I', ∃ i4 ∈ I',
      (G i1 - G i2) + (G i3 - G i4) = 0 ∧ ¬ (r : ℤ) ∣ (P i1 - P i2) + (P i3 - P i4) := by
  classical
  by_contra hcon
  set J := (I' ×ˢ I') ×ˢ (I' ×ˢ I') with hJ
  set h4 : (ι × ι) × (ι × ι) → ℤ := fun x => (G x.1.1 - G x.1.2) + (G x.2.1 - G x.2.2) with hh4
  set P4 : (ι × ι) × (ι × ι) → ℤ := fun x => (P x.1.1 - P x.1.2) + (P x.2.1 - P x.2.2) with hP4
  set N : ℕ := 4 * R + 1 with hNdef
  have hN : 0 < N := by omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hb4 : ∀ x ∈ J, |h4 x| < N := by
    intro x hx
    rw [hJ, mem_product, mem_product, mem_product] at hx
    have a := hR _ hx.1.1
    have b := hR _ hx.1.2
    have c := hR _ hx.2.1
    have d := hR _ hx.2.2
    rw [abs_le] at a b c d
    rw [abs_lt]; simp only [hh4]; omega
  have hb2 : ∀ x ∈ I' ×ˢ I', |G x.1 - G x.2| < N := by
    intro x hx
    rw [mem_product] at hx
    have a := hR _ hx.1
    have b := hR _ hx.2
    rw [abs_le] at a b
    rw [abs_lt]; omega
  set F : ℕ → ℝ := fun n => ‖∑ i ∈ I', e ((G i : ℝ) * ((n : ℝ) / N) + (P i : ℝ) / r)‖ with hF
  have hS : ∀ n : ℕ, (∑ i ∈ I', e ((G i : ℝ) * ((n : ℝ) / N) + (P i : ℝ) / r))
      = TwoPrimesEffective.S I' (fun i => G i * n * r + P i * N) (1 / ((N : ℝ) * r)) := by
    intro n
    unfold TwoPrimesEffective.S
    refine sum_congr rfl (fun i _ => ?_)
    congr 1
    have h1 := hNr.ne'
    have h2 := hrR.ne'
    push_cast
    field_simp
  set C0 := (J.filter (fun x => h4 x = 0)).card with hC0
  set C2 := ((I' ×ˢ I').filter (fun x => G x.1 - G x.2 = 0)).card with hC2
  have id4 : ∑ n ∈ Finset.range N, F n ^ 4 = N * C0 := by
    have hn : ∀ n : ℕ, (((F n ^ 4 : ℝ)) : ℂ)
        = ∑ x ∈ J, e ((h4 x : ℝ) * ((n : ℝ) / N)) * e ((P4 x : ℝ) / r) := by
      intro n
      simp only [hF]
      rw [hS n, norm_four_S]
      refine sum_congr rfl (fun x _ => ?_)
      rw [← e_add]
      congr 1
      have h1 := hNr.ne'
      have h2 := hrR.ne'
      simp only [hh4, hP4]
      push_cast
      field_simp
      ring
    have hc : (((∑ n ∈ Finset.range N, F n ^ 4 : ℝ)) : ℂ) = (N : ℂ) * (C0 : ℂ) := by
      rw [Complex.ofReal_sum]
      simp_rw [hn]
      rw [sum_comm]
      have hx : ∀ x ∈ J, ∑ n ∈ Finset.range N,
            e ((h4 x : ℝ) * ((n : ℝ) / N)) * e ((P4 x : ℝ) / r)
          = if h4 x = 0 then (N : ℂ) else 0 := by
        intro x hx
        rw [← sum_mul, sum_e_eq hN _ (hb4 x hx)]
        split_ifs with h0
        · have hd : (r : ℤ) ∣ P4 x := by
            by_contra hnd
            rw [hJ, mem_product, mem_product, mem_product] at hx
            exact hcon ⟨x.1.1, hx.1.1, x.1.2, hx.1.2, x.2.1, hx.2.1, x.2.2, hx.2.2, h0, hnd⟩
          obtain ⟨z, hz⟩ := hd
          have : (P4 x : ℝ) / r = (z : ℝ) := by
            rw [hz]; push_cast; have := hrR.ne'; field_simp
          rw [this, e_int, mul_one]
        · rw [zero_mul]
      rw [sum_congr rfl hx, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
        mul_comm]
    exact_mod_cast hc
  have id2 : ∑ n ∈ Finset.range N, F n ^ 2 ≤ N * C2 := by
    have hn : ∀ n : ℕ, (((F n ^ 2 : ℝ)) : ℂ)
        = ∑ x ∈ I' ×ˢ I', e (((G x.1 - G x.2 : ℤ) : ℝ) * ((n : ℝ) / N))
            * e (((P x.1 - P x.2 : ℤ) : ℝ) / r) := by
      intro n
      simp only [hF]
      rw [hS n, norm_sq_S]
      refine sum_congr rfl (fun x _ => ?_)
      rw [← e_add]
      congr 1
      have h1 := hNr.ne'
      have h2 := hrR.ne'
      push_cast
      field_simp
      ring
    have hc : (((∑ n ∈ Finset.range N, F n ^ 2 : ℝ)) : ℂ)
        = ∑ x ∈ I' ×ˢ I', (if G x.1 - G x.2 = 0 then (N : ℂ) else 0)
            * e (((P x.1 - P x.2 : ℤ) : ℝ) / r) := by
      rw [Complex.ofReal_sum]
      simp_rw [hn]
      rw [sum_comm]
      refine sum_congr rfl (fun x hx => ?_)
      rw [← sum_mul, sum_e_eq hN _ (hb2 x hx)]
    have hnn : 0 ≤ ∑ n ∈ Finset.range N, F n ^ 2 := sum_nonneg (fun _ _ => sq_nonneg _)
    have h1 : ‖(((∑ n ∈ Finset.range N, F n ^ 2 : ℝ)) : ℂ)‖ ≤ (N : ℝ) * C2 := by
      rw [hc]
      refine le_trans (norm_sum_le _ _) ?_
      have h2 : ∀ x ∈ I' ×ˢ I', ‖(if G x.1 - G x.2 = 0 then (N : ℂ) else 0)
          * e (((P x.1 - P x.2 : ℤ) : ℝ) / r)‖ = if G x.1 - G x.2 = 0 then (N : ℝ) else 0 := by
        intro x _
        have he : ‖e (((P x.1 - P x.2 : ℤ) : ℝ) / r)‖ = 1 := by
          unfold e
          exact Complex.norm_exp_ofReal_mul_I _
        rw [norm_mul, he, mul_one]
        split_ifs
        · exact Complex.norm_natCast N
        · exact norm_zero
      rw [sum_congr rfl h2, sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul,
        mul_comm]
    rwa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at h1
  have hpt : ∑ n ∈ Finset.range N, F n ^ 4
      ≤ (η * I'.card) ^ 2 * ∑ n ∈ Finset.range N, F n ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum (fun n _ => ?_)
    have hF0 : 0 ≤ F n := norm_nonneg _
    have h1 : F n ^ 2 ≤ (η * I'.card) ^ 2 := pow_le_pow_left₀ hF0 (hspec _) 2
    have h2 := mul_le_mul_of_nonneg_right h1 (sq_nonneg (F n))
    have e1 : F n ^ 2 * F n ^ 2 = F n ^ 4 := by ring
    linarith
  have hC0le : (C0 : ℝ) ≤ (η * I'.card) ^ 2 * C2 := by
    have h1 := le_trans hpt (mul_le_mul_of_nonneg_left id2 (sq_nonneg _))
    rw [id4] at h1
    have h2 : (N : ℝ) * C0 ≤ N * ((η * I'.card) ^ 2 * C2) := by
      refine le_trans h1 (le_of_eq ?_); ring
    exact le_of_mul_le_mul_left h2 hNr
  -- Cauchy-Schwarz for the zero count
  set d : ι × ι → ℤ := fun x => G x.1 - G x.2 with hd
  set T := (I' ×ˢ I').image d with hT
  set rep : ℤ → ℕ := fun y => ((I' ×ˢ I').filter (fun x => d x = y)).card with hrep
  have htot : ∑ y ∈ T, rep y = (I'.card) ^ 2 := by
    rw [sq, ← card_product]
    exact (card_eq_sum_card_image d (I' ×ˢ I')).symm
  have hneg : ∀ y, ((I' ×ˢ I').filter (fun x => d x = -y)).card = rep y := by
    intro y
    refine card_bij' (fun x _ => x.swap) (fun x _ => x.swap) ?_ ?_ ?_ ?_
    · intro x hx
      simp only [mem_filter, mem_product, hd, Prod.fst_swap, Prod.snd_swap] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, by omega⟩
    · intro x hx
      simp only [mem_filter, mem_product, hd, Prod.fst_swap, Prod.snd_swap] at hx ⊢
      exact ⟨⟨hx.1.2, hx.1.1⟩, by omega⟩
    · intro x _; simp
    · intro x _; simp
  have hC0eq : ∑ y ∈ T, rep y ^ 2 = C0 := by
    have hmaps : ∀ x ∈ J.filter (fun x => h4 x = 0), x.1 ∈ I' ×ˢ I' := by
      intro x hx
      rw [mem_filter, hJ, mem_product] at hx
      exact hx.1.1
    have h1 : C0 = ∑ a ∈ I' ×ˢ I', rep (d a) := by
      rw [hC0, card_eq_sum_card_fiberwise (f := fun x => x.1) (t := I' ×ˢ I')
        (fun x hx => hmaps x hx)]
      refine sum_congr rfl (fun a ha => ?_)
      rw [← hneg (d a)]
      refine card_bij' (fun x _ => x.2) (fun b _ => (a, b)) ?_ ?_ ?_ ?_
      · intro x hx
        rw [mem_filter, mem_filter, hJ, mem_product] at hx
        obtain ⟨⟨⟨_, hx2⟩, hz⟩, hxa⟩ := hx
        rw [mem_filter]
        refine ⟨hx2, ?_⟩
        simp only [hh4] at hz
        simp only [hd, ← hxa]
        omega
      · intro b hb
        rw [mem_filter] at hb
        rw [mem_filter, mem_filter, hJ, mem_product]
        refine ⟨⟨⟨ha, hb.1⟩, ?_⟩, rfl⟩
        have := hb.2
        simp only [hd] at this
        simp only [hh4]; omega
      · intro x hx
        rw [mem_filter] at hx
        exact Prod.ext hx.2.symm rfl
      · intro b _; rfl
    rw [h1, ← sum_fiberwise_of_maps_to (g := d) (t := T)
      (fun a ha => mem_image_of_mem d ha) (fun a => rep (d a))]
    refine sum_congr rfl (fun y _ => ?_)
    have : ∑ a ∈ (I' ×ˢ I').filter (fun a => d a = y), rep (d a)
        = ∑ _a ∈ (I' ×ˢ I').filter (fun a => d a = y), rep y :=
      sum_congr rfl (fun a ha => by rw [(mem_filter.mp ha).2])
    rw [this, sum_const, smul_eq_mul, sq]
  have hCS : ((I'.card : ℝ) ^ 2) ^ 2 ≤ L * C0 := by
    have h1 := sq_sum_le_card_mul_sum_sq (s := T) (f := fun y => (rep y : ℝ))
    have h2 : ∑ y ∈ T, (rep y : ℝ) = (I'.card : ℝ) ^ 2 := by exact_mod_cast htot
    have h3 : ∑ y ∈ T, (rep y : ℝ) ^ 2 = (C0 : ℝ) := by exact_mod_cast hC0eq
    rw [h2, h3] at h1
    refine le_trans h1 (mul_le_mul_of_nonneg_right ?_ (Nat.cast_nonneg _))
    exact_mod_cast hsupp
  have hIpos : (0 : ℝ) < I'.card := by exact_mod_cast card_pos.mpr hI
  have hLpos : (0 : ℝ) < L := by
    have : 0 < T.card := by
      rw [hT]; exact card_pos.mpr ((hI.product hI).image d)
    exact_mod_cast lt_of_lt_of_le this hsupp
  have h5 : (C0 : ℝ) ≤ η ^ 2 * E0 * ((I'.card : ℝ) ^ 2) ^ 2 := by
    refine le_trans hC0le ?_
    have := mul_le_mul_of_nonneg_left hcoll (sq_nonneg (η * (I'.card : ℝ)))
    refine le_trans this (le_of_eq ?_)
    ring
  have h6 : ((I'.card : ℝ) ^ 2) ^ 2 ≤ L * (η ^ 2 * E0 * ((I'.card : ℝ) ^ 2) ^ 2) :=
    le_trans hCS (mul_le_mul_of_nonneg_left h5 hLpos.le)
  have h7 : (L : ℝ) * (η ^ 2 * E0) < 1 := by
    have := mul_lt_mul_of_pos_left hnum hLpos
    rwa [mul_one_div_cancel hLpos.ne'] at this
  have h8 : 0 < ((I'.card : ℝ) ^ 2) ^ 2 := by positivity
  have h9 := mul_lt_mul_of_pos_right h7 h8
  have e9 : (L : ℝ) * (η ^ 2 * E0) * ((I'.card : ℝ) ^ 2) ^ 2
      = L * (η ^ 2 * E0 * ((I'.card : ℝ) ^ 2) ^ 2) := by ring
  rw [e9, one_mul] at h9
  linarith

/-- **A small integer not divisible by `r`**, from a set of shifts of density `1/K`. -/
theorem nondiv_witness_M39 {m D : ℕ} (hm : 1 ≤ m) (p : Fin (m + 1) → ℕ) (hp : ∀ j, 2 ≤ p j)
    (hD : 1 ≤ D) {K A0 s : ℝ} (hK : 1 ≤ K)
    (hA : ∀ j, 100 * log (p j) ≤ A0) (hDA : ∀ j, log (2 * D) ^ 2 ≤ 4 * log (p j) * A0)
    (r : ℕ) (hr : 2 ≤ r) (hrco : ∀ j, Nat.Coprime r (p j)) (hrA : log r ≤ A0)
    {V : ℕ} (hV : V = ⌊12 * (D : ℝ) ^ 2 * log (2 * 17 ^ m * K)⌋₊)
    {X : ℕ} (hX : exp (((m + 1 : ℕ) : ℝ) ^ (2 * (V + 1)) * A0) ≤ X)
    (W : Finset (Fin m → ℤ)) (hW : (X : ℝ) ^ m ≤ K * W.card)
    (hbox : ∀ w ∈ W, ∀ i, |w i| ≤ 2 * (X : ℤ))
    (u : (Fin m → ℤ) → ℤ) (huX : ∀ w ∈ W, |u w| ≤ (X : ℤ))
    (h0 : ∀ w ∈ W, Small (p 0) s (u w)) (h1 : ∀ w ∈ W, ∀ i : Fin m, Small (p i.succ) s (u w - w i)) :
    ∃ k : ℤ, |k| ≤ 8 * (X : ℤ) ∧ ¬ (r : ℤ) ∣ k ∧ Small (p 0) (4 * (s + 1 / D)) k
      ∧ ∀ i : Fin m, Small (p i.succ) (4 * (s + 1 / D)) k := by
  classical
  have hA0 : 0 ≤ A0 := le_trans (mul_nonneg (by norm_num) (log_pos' (hp 0)).le) (hA 0)
  have hKpos : (0 : ℝ) < K := by linarith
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
  set M : ℤ := 16 * (X : ℤ) + 1 with hM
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
  set η : ℝ := sqrt (1 / (2 * 17 ^ m * K)) with hη
  have hηpos : 0 < η := sqrt_pos.mpr (by positivity)
  have hη2 : η ^ 2 = 1 / (2 * 17 ^ m * K) := sq_sqrt (by positivity)
  have hlogη : -log η = log (2 * 17 ^ m * K) / 2 := by
    rw [hη, log_sqrt (by positivity), one_div, log_inv]; ring
  have hVlt : 24 * (D : ℝ) ^ 2 * (-log η) < V + 1 := by
    have h := Nat.lt_floor_add_one (12 * (D : ℝ) ^ 2 * log (2 * 17 ^ m * K))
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
  have hrR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  -- the twisted exponential sum is small everywhere
  have hspec : ∀ θ : ℝ, ‖∑ x ∈ I', e ((G x : ℝ) * θ + (Pf x : ℝ) / r)‖ ≤ η * I'.card := by
    intro θ
    set φ : ℝ := θ with hφθ
    set Θ : Fin (m + 1) → ℝ :=
      Fin.cons ((∑ l : Fin m, (M : ℝ) ^ (l : ℕ) * θ) + ((1 : ℤ) : ℝ) / r)
        (fun l : Fin m => (M : ℝ) ^ (l : ℕ) * θ) with hΘ
    set ψ : Fin (m + 1) → ℝ :=
      Fin.cons ((∑ l : Fin m, (M : ℝ) ^ (l : ℕ) * θ) + ((1 : ℤ) : ℝ) / r)
        (fun l : Fin m => -((M : ℝ) ^ (l : ℕ) * θ)) with hψ
    have hfactor : (∑ x ∈ I', e ((G x : ℝ) * θ + (Pf x : ℝ) / r))
        = (∑ w ∈ W, e ((enc M w : ℝ) * θ + (u w : ℝ) / r))
          * ∏ j : Fin (m + 1), ∑ y ∈ vectors (p j) D (N j), e ((value (p j) y : ℝ) * ψ j) := by
      rw [hI', sum_product, sum_mul]
      refine sum_congr rfl (fun w _ => ?_)
      rw [prod_univ_sum, ← hY, mul_sum]
      refine sum_congr rfl (fun y _ => ?_)
      rw [hexp, ← e_add]
      congr 1
      rw [Fin.sum_univ_succ]
      simp only [hψ, Fin.cons_zero, Fin.cons_succ, hG, hg, hPf, enc]
      have := hrR.ne'
      push_cast
      simp only [sub_mul, add_mul, mul_add, sum_add_distrib, sum_sub_distrib, sum_mul, mul_sum,
        mul_neg, sum_neg_distrib]
      field_simp
      ring_nf
      have hcomm : ∑ x : Fin m, (w x : ℝ) * (M : ℝ) ^ (x : ℕ) * θ
          = ∑ x : Fin m, (M : ℝ) ^ (x : ℕ) * θ * (w x : ℝ) :=
        sum_congr rfl (fun _ _ => by ring)
      rw [hcomm]
      ring
    have heven : ∀ j : Fin (m + 1),
        |prodDigit (p j) D (N j) (ψ j)| = |prodDigit (p j) D (N j) (Θ j)| := by
      intro j
      refine Fin.cases ?_ (fun l => ?_) j
      · simp only [hψ, hΘ, Fin.cons_zero]
      · simp only [hψ, hΘ, Fin.cons_succ]
        have : prodDigit (p l.succ) D (N l.succ) (-((M : ℝ) ^ (l : ℕ) * θ))
            = prodDigit (p l.succ) D (N l.succ) ((M : ℝ) ^ (l : ℕ) * θ) := by
          unfold prodDigit
          exact prod_congr rfl (fun n _ => by rw [mul_neg, digit_neg])
        rw [this]
    have hWs : ‖∑ w ∈ W, e ((enc M w : ℝ) * θ + (u w : ℝ) / r)‖ ≤ (W.card : ℝ) := by
      refine le_trans (norm_sum_le _ _) ?_
      have : ∀ w ∈ W, ‖e ((enc M w : ℝ) * θ + (u w : ℝ) / r)‖ = 1 := by
        intro w _
        unfold e
        exact Complex.norm_exp_ofReal_mul_I _
      rw [sum_congr rfl this]; simp
    have hprodn : ‖∏ j : Fin (m + 1),
          ∑ y ∈ vectors (p j) D (N j), e ((value (p j) y : ℝ) * ψ j)‖
        = (Y.card : ℝ) * ∏ j, |prodDigit (p j) D (N j) (Θ j)| := by
      rw [norm_prod, hY, Fintype.card_piFinset, Nat.cast_prod, ← prod_mul_distrib]
      refine prod_congr rfl (fun j _ => ?_)
      rw [sum_vectors, Complex.norm_real, Real.norm_eq_abs, abs_mul, Nat.abs_cast, heven]
    have hnorm : ‖∑ x ∈ I', e ((G x : ℝ) * θ + (Pf x : ℝ) / r)‖
        ≤ (I'.card : ℝ) * ∏ j, |prodDigit (p j) D (N j) (Θ j)| := by
      rw [hfactor, norm_mul, hprodn, hcard, mul_assoc]
      exact mul_le_mul_of_nonneg_right hWs (by positivity)
    by_contra hbig
    have hIpos : (0 : ℝ) < I'.card := by exact_mod_cast card_pos.mpr hIne
    have hprod : η ≤ ∏ j, |prodDigit (p j) D (N j) (Θ j)| := by
      have := le_trans (not_le.mp hbig).le hnorm
      rw [mul_comm η] at this
      exact le_of_mul_le_mul_left this hIpos
    have hΘ0 : Θ 0 = (∑ i : Fin m, Θ i.succ) + ((1 : ℤ) : ℝ) / r := by
      simp only [hΘ, Fin.cons_zero, Fin.cons_succ]
    have hdvd := rigidity_M39 hm p N hp hD r (by omega) hrco hrA 1 Θ hΘ0 hηpos hVlt hA hDA
      (fun j => le_rfl) hprod
    have : (r : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdvd
    omega
  have hnum : η ^ 2 * (1 / (W.card : ℝ)) < 1 / (((16 * X + 1) ^ m : ℕ) : ℝ) := by
    rw [hη2]
    have hXm : (0 : ℝ) < (X : ℝ) ^ m := pow_pos hXpos m
    have e1 : 1 / (W.card : ℝ) ≤ K / (X : ℝ) ^ m := by
      rw [div_le_div_iff₀ hWpos hXm, one_mul]; exact hW
    have e2 := mul_le_mul_of_nonneg_left e1
      (show (0 : ℝ) ≤ 1 / (2 * 17 ^ m * K) by positivity)
    have e3 : 1 / (2 * 17 ^ m * K) * (K / (X : ℝ) ^ m) = (1 / 2) / (17 * (X : ℝ)) ^ m := by
      rw [mul_pow]; field_simp
    refine lt_of_le_of_lt (le_trans e2 (le_of_eq e3)) ?_
    have e4 : (((16 * X + 1) ^ m : ℕ) : ℝ) ≤ (17 * (X : ℝ)) ^ m := by
      push_cast
      refine pow_le_pow_left₀ (by positivity) ?_ m
      have : (1 : ℝ) ≤ X := by exact_mod_cast hX1
      linarith
    have e5 : (0 : ℝ) < (((16 * X + 1) ^ m : ℕ) : ℝ) := by positivity
    have e6 : (0 : ℝ) < (17 * (X : ℝ)) ^ m := by positivity
    rw [div_lt_div_iff₀ e6 e5]
    linarith
  obtain ⟨i1, m1, i2, m2, i3, m3, i4, m4, hsum, hndv⟩ :=
    nondiv_four I' G Pf r (by omega) R ((16 * X + 1) ^ m) η (1 / W.card) hIne hR hcoll hsupp
      hspec hnum
  have hvec : ∀ l, (g i1 l - g i2 l) + (g i3 l - g i4 l) = 0 := by
    have h2 : enc M ((g i1 - g i2) + (g i3 - g i4)) = 0 := by
      rw [enc_add, enc_sub, enc_sub]
      simpa only [hG] using hsum
    have h3 : (g i1 - g i2) + (g i3 - g i4) = 0 := by
      have hsm : ∀ l, |((g i1 - g i2) + (g i3 - g i4)) l| < M := by
        intro l
        have a1 := hgbox i1 m1 l
        have a2 := hgbox i2 m2 l
        have a3 := hgbox i3 m3 l
        have a4 := hgbox i4 m4 l
        rw [abs_le] at a1 a2 a3 a4
        simp only [Pi.add_apply, Pi.sub_apply]
        have hM' : M = 16 * (X : ℤ) + 1 := hM
        rw [abs_lt, hM']
        omega
      exact enc_eq_zero _ hsm h2
    intro l
    have := congrFun h3 l
    simpa only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply] using this
  set Qf : Fin m → (Fin m → ℤ) × ((j : Fin (m + 1)) → Fin (N j) → ℤ) → ℤ :=
    fun l x => u x.1 - x.1 l + value (p l.succ) (x.2 l.succ) with hQf
  have hPQ : ∀ x l, g x l = Pf x - Qf l x := by
    intro x l
    simp only [hg, hPf, hQf]; ring
  have sP : ∀ x ∈ I', Small (p 0) (s + 1 / D) (Pf x) := fun x hx =>
    (h0 _ (hmem x hx).1).add (small_value (hp 0) hD ((hmem x hx).2 0))
  have sQ : ∀ l, ∀ x ∈ I', Small (p l.succ) (s + 1 / D) (Qf l x) := fun l x hx =>
    (h1 _ (hmem x hx).1 l).add (small_value (hp l.succ) hD ((hmem x hx).2 l.succ))
  have e4 : 4 * (s + 1 / (D : ℝ))
      = ((s + 1 / D) + (s + 1 / D)) + ((s + 1 / D) + (s + 1 / D)) := by ring
  refine ⟨(Pf i1 - Pf i2) + (Pf i3 - Pf i4), ?_, hndv, ?_, ?_⟩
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
    have hk : (Pf i1 - Pf i2) + (Pf i3 - Pf i4)
        = (Qf l i1 - Qf l i2) + (Qf l i3 - Qf l i4) := by
      have h2 := hvec l
      rw [hPQ i1, hPQ i2, hPQ i3, hPQ i4] at h2
      omega
    rw [e4, hk]
    exact ((sQ l _ m1).sub (sQ l _ m2)).add ((sQ l _ m3).sub (sQ l _ m4))

end ThreePrimesNondivM39
