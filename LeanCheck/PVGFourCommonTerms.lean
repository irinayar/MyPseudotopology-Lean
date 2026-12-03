import Mathlib

/-!
# PVGfour: common sets of the sequences `p ^ n ^ 2` and `q ^ m ^ 2`

Let `p, q > 1`, `θ = log p / log q` and `α = √θ`. If `θ` is rational, or if there are
arbitrarily large `Q` with `Q * |Q α - P|` arbitrarily small, then there is `a > 0` such that
`|a * p ^ (N ^ 2) - q ^ (M ^ 2)| ≤ 1` for arbitrarily large `N` and `M`.

So the ideals of the two sequences have an unbounded set in common. The statements on the
ideals and on pseudotopologies are not formalized here.
-/

namespace PVGFour

open Real

/-- Nested intervals: it is enough that the numbers `M ^ 2 - θ * N ^ 2` with large `N`, `M`
are dense in some interval. -/
theorem common_terms_of_dense {p q θ u v : ℝ} (hq : 1 < q) (hθ : p = q ^ θ) (huv : u < v)
    (hd : ∀ (N0 : ℕ) (c d : ℝ), u ≤ c → c < d → d ≤ v →
      ∃ N M : ℕ, N0 < N ∧ N0 < M ∧ (M : ℝ) ^ 2 - θ * (N : ℝ) ^ 2 ∈ Set.Ioo c d) :
    ∃ a : ℝ, 0 < a ∧ ∀ K : ℕ, ∃ N M : ℕ, K < N ∧ K < M ∧
      |a * p ^ (N ^ 2) - q ^ (M ^ 2)| ≤ 1 := by
  classical
  have hq0 : 0 < q := lt_trans one_pos hq
  have hL : 0 < Real.log q := Real.log_pos hq
  set C : ℝ := max 1 (2 * Real.log q) with hC
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC0 : 0 < C := lt_of_lt_of_le one_pos hC1
  -- the radius attached to `M`
  set ρ : ℕ → ℝ := fun M => (q ^ (M ^ 2))⁻¹ / C with hρ
  have hρ0 : ∀ M, 0 < ρ M := fun M => by
    have : 0 < q ^ (M ^ 2) := pow_pos hq0 _
    exact div_pos (inv_pos.2 this) hC0
  -- one step of the construction
  let Good : ℝ × ℝ → Prop := fun I => u ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ v
  have step : ∀ (k : ℕ) (I : {I : ℝ × ℝ // Good I}),
      ∃ (J : {J : ℝ × ℝ // Good J}) (N M : ℕ), k < N ∧ k < M ∧
        I.1.1 ≤ J.1.1 ∧ J.1.2 ≤ I.1.2 ∧
        (M : ℝ) ^ 2 - θ * (N : ℝ) ^ 2 - ρ M ≤ J.1.1 ∧
        J.1.2 ≤ (M : ℝ) ^ 2 - θ * (N : ℝ) ^ 2 + ρ M := by
    intro k I
    obtain ⟨h1, h2, h3⟩ := I.2
    obtain ⟨N, M, hN, hM, hw⟩ := hd k I.1.1 I.1.2 h1 h2 h3
    set w : ℝ := (M : ℝ) ^ 2 - θ * (N : ℝ) ^ 2 with hwdef
    have hr := hρ0 M
    have hGood : Good (max I.1.1 (w - ρ M), min I.1.2 (w + ρ M)) := by
      refine ⟨le_trans h1 (le_max_left _ _), ?_, le_trans (min_le_left _ _) h3⟩
      have hlt1 : I.1.1 < w := hw.1
      have hlt2 : w < I.1.2 := hw.2
      apply max_lt
      · exact lt_min h2 (by linarith)
      · exact lt_min (by linarith) (by linarith)
    exact ⟨⟨_, hGood⟩, N, M, hN, hM, le_max_left _ _, min_le_left _ _, le_max_right _ _,
      min_le_right _ _⟩
  choose next Nf Mf hNf hMf hlo hhi hlo' hhi' using step
  have h0 : Good (u, v) := ⟨le_rfl, huv, le_rfl⟩
  let I : ℕ → {I : ℝ × ℝ // Good I} := fun k => Nat.rec ⟨(u, v), h0⟩ (fun k J => next k J) k
  have hIs : ∀ k, I (k + 1) = next k (I k) := fun k => rfl
  have hmono : Monotone fun k => (I k).1.1 :=
    monotone_nat_of_le_succ fun k => by
      show (I k).1.1 ≤ (I (k + 1)).1.1
      rw [hIs]; exact hlo k (I k)
  have hanti : Antitone fun k => (I k).1.2 :=
    antitone_nat_of_succ_le fun k => by
      show (I (k + 1)).1.2 ≤ (I k).1.2
      rw [hIs]; exact hhi k (I k)
  have hcross : ∀ i j, (I i).1.1 ≤ (I j).1.2 := fun i j => by
    have h1 : (I i).1.1 ≤ (I (max i j)).1.1 := hmono (le_max_left _ _)
    have h2 : (I (max i j)).1.2 ≤ (I j).1.2 := hanti (le_max_right _ _)
    exact le_trans h1 (le_trans (le_of_lt (I (max i j)).2.2.1) h2)
  have hbdd : BddAbove (Set.range fun k => (I k).1.1) :=
    ⟨(I 0).1.2, by rintro x ⟨i, rfl⟩; exact hcross i 0⟩
  set b : ℝ := ⨆ k, (I k).1.1 with hb
  have hblo : ∀ k, (I k).1.1 ≤ b := fun k => le_ciSup hbdd k
  have hbhi : ∀ k, b ≤ (I k).1.2 := fun k => ciSup_le fun i => hcross i k
  refine ⟨q ^ b, Real.rpow_pos_of_pos hq0 _, fun K => ?_⟩
  refine ⟨Nf K (I K), Mf K (I K), hNf K (I K), hMf K (I K), ?_⟩
  set N := Nf K (I K) with hNdef
  set M := Mf K (I K) with hMdef
  set w : ℝ := (M : ℝ) ^ 2 - θ * (N : ℝ) ^ 2 with hwdef
  have hbl : w - ρ M ≤ b := by
    have := hlo' K (I K)
    rw [← hIs] at this
    exact le_trans this (hblo (K + 1))
  have hbr : b ≤ w + ρ M := by
    have := hhi' K (I K)
    rw [← hIs] at this
    exact le_trans (hbhi (K + 1)) this
  have hh : |b - w| ≤ ρ M := abs_le.2 ⟨by linarith, by linarith⟩
  have hqM : 0 < q ^ (M ^ 2) := pow_pos hq0 _
  have hqM1 : 1 ≤ q ^ (M ^ 2) := one_le_pow₀ hq.le
  have hρle : ρ M ≤ 1 / C := by
    rw [hρ]
    exact div_le_div_of_nonneg_right (inv_le_one_of_one_le₀ hqM1) hC0.le
  have hx : |Real.log q * (b - w)| ≤ 1 := by
    rw [abs_mul, abs_of_pos hL]
    have h2L : 2 * Real.log q ≤ C := le_max_right _ _
    have h1 : |b - w| ≤ 1 / C := le_trans hh hρle
    have h3 : Real.log q * |b - w| ≤ Real.log q * (1 / C) :=
      mul_le_mul_of_nonneg_left h1 hL.le
    have h4 : Real.log q * (1 / C) ≤ 1 := by
      rw [mul_one_div, div_le_one hC0]; linarith
    linarith
  have hexp : |q ^ (b - w) - 1| ≤ C * |b - w| := by
    rw [Real.rpow_def_of_pos hq0]
    have h1 := Real.abs_exp_sub_one_le hx
    have h2 : 2 * |Real.log q * (b - w)| ≤ C * |b - w| := by
      rw [abs_mul, abs_of_pos hL]
      have h2L : 2 * Real.log q ≤ C := le_max_right _ _
      have := mul_le_mul_of_nonneg_right h2L (abs_nonneg (b - w))
      linarith
    exact le_trans h1 h2
  have hpow : q ^ b * p ^ (N ^ 2) = q ^ (M ^ 2) * q ^ (b - w) := by
    rw [hθ, ← Real.rpow_natCast (q ^ θ), ← Real.rpow_mul hq0.le, ← Real.rpow_natCast q (M ^ 2),
      ← Real.rpow_add hq0, ← Real.rpow_add hq0]
    congr 1
    push_cast
    rw [hwdef]; ring
  have hfac : q ^ b * p ^ (N ^ 2) - q ^ (M ^ 2) = q ^ (M ^ 2) * (q ^ (b - w) - 1) := by
    rw [hpow]; ring
  rw [hfac, abs_mul, abs_of_pos hqM]
  have h1 : |q ^ (b - w) - 1| ≤ C * ρ M :=
    le_trans hexp (mul_le_mul_of_nonneg_left hh hC0.le)
  have h2 : C * ρ M = (q ^ (M ^ 2))⁻¹ := by
    rw [hρ]; field_simp
  calc q ^ (M ^ 2) * |q ^ (b - w) - 1| ≤ q ^ (M ^ 2) * (q ^ (M ^ 2))⁻¹ :=
        mul_le_mul_of_nonneg_left (h2 ▸ h1) hqM.le
    _ = 1 := mul_inv_cancel₀ hqM.ne'

/-- One sign of `Q α - P` occurring with `Q |Q α - P|` small gives density in an interval. -/
lemma dense_of_sign {θ α σ u v : ℝ} (hα : α ^ 2 = θ) (hα0 : 0 < α) (hσ : σ = 1 ∨ σ = -1)
    (huv : ∀ x : ℝ, u ≤ x → x ≤ v → 1 ≤ -σ * x ∧ -σ * x ≤ 2)
    (h : ∀ ε : ℝ, 0 < ε → ∀ N0 : ℕ, ∃ Q P : ℕ, N0 < Q ∧
      (Q : ℝ) * |(Q : ℝ) * α - P| < ε ∧ 0 < σ * ((Q : ℝ) * α - P))
    (N0 : ℕ) (c d : ℝ) (huc : u ≤ c) (hcd : c < d) (hdv : d ≤ v) :
    ∃ N M : ℕ, N0 < N ∧ N0 < M ∧ (M : ℝ) ^ 2 - θ * (N : ℝ) ^ 2 ∈ Set.Ioo c d := by
  have hσσ : σ * σ = 1 := by rcases hσ with h1 | h1 <;> subst h1 <;> norm_num
  have hσabs : |σ| = 1 := by rcases hσ with h1 | h1 <;> subst h1 <;> norm_num
  set m : ℝ := (c + d) / 2 with hm
  set r : ℝ := (d - c) / 2 with hr
  have hr0 : 0 < r := by rw [hr]; linarith
  set t : ℝ := -σ * m with ht
  have hum : u ≤ m := by rw [hm]; linarith
  have hmv : m ≤ v := by rw [hm]; linarith
  have ht1 : 1 ≤ t := (huv m hum hmv).1
  have ht2 : t ≤ 2 := (huv m hum hmv).2
  have hr1 : r ≤ 1 / 2 := by
    have h1 := huv c huc (le_trans hcd.le hdv)
    have h2 := huv d (le_trans huc hcd.le) hdv
    rcases hσ with h3 | h3 <;> subst h3 <;> rw [hr] <;> nlinarith [h1.1, h1.2, h2.1, h2.2]
  set ε : ℝ := r ^ 2 / (16 * (2 * α + 1)) with hε
  have hε0 : 0 < ε := by rw [hε]; positivity
  have hε1 : ε ≤ 1 := by
    rw [hε, div_le_one (by positivity)]
    nlinarith
  obtain ⟨n1, hn1⟩ := exists_nat_gt (((N0 : ℝ) + 2) / α)
  obtain ⟨Q, P, hQ, hsmall, hsign⟩ := h ε hε0 (max N0 n1)
  have hQN : N0 < Q := lt_of_le_of_lt (le_max_left _ _) hQ
  have hQn1 : n1 < Q := lt_of_le_of_lt (le_max_right _ _) hQ
  have hQ1 : (1 : ℝ) ≤ Q := by
    have : 1 ≤ Q := by omega
    exact_mod_cast this
  set δ : ℝ := (Q : ℝ) * α - P with hδ
  have hδ0 : δ ≠ 0 := by
    intro h0; rw [h0] at hsign; simp at hsign
  have hδε : |δ| < ε := by
    have : |δ| ≤ (Q : ℝ) * |δ| := le_mul_of_one_le_left (abs_nonneg _) hQ1
    exact lt_of_le_of_lt this hsmall
  have hδ1 : |δ| ≤ 1 := le_trans hδε.le hε1
  have hQα : (N0 : ℝ) + 2 < (Q : ℝ) * α := by
    have h1 : ((N0 : ℝ) + 2) / α < Q := lt_trans hn1 (by exact_mod_cast hQn1)
    rwa [div_lt_iff₀ hα0] at h1
  have hPgt : (N0 : ℝ) < P := by
    have h1 : δ ≤ 1 := le_trans (le_abs_self _) hδ1
    rw [hδ] at h1
    linarith
  have hPN : N0 < P := by exact_mod_cast hPgt
  set η : ℝ := θ * (Q : ℝ) ^ 2 - (P : ℝ) ^ 2 with hη
  have hsum0 : 0 < (Q : ℝ) * α + P := by
    have : (0 : ℝ) ≤ P := Nat.cast_nonneg _
    have : 0 < (Q : ℝ) * α := lt_of_le_of_lt (by positivity) hQα
    linarith
  have hηfac : η = δ * ((Q : ℝ) * α + P) := by
    rw [hη, hδ, ← hα]; ring
  have hση : 0 < σ * η := by
    rw [hηfac, ← mul_assoc]; exact mul_pos hsign hsum0
  have hηabs : |η| = σ * η := by
    have : |σ * η| = |η| := by rw [abs_mul, hσabs, one_mul]
    rw [← this, abs_of_pos hση]
  set e : ℝ := σ * η with he
  have he_le : e ≤ r ^ 2 / 16 := by
    have h1 : (Q : ℝ) * α + P ≤ (Q : ℝ) * (2 * α) + 1 := by
      have h2 : -1 ≤ δ := (abs_le.1 hδ1).1
      rw [hδ] at h2
      linarith
    have h3 : e = |δ| * ((Q : ℝ) * α + P) := by
      rw [← hηabs, hηfac, abs_mul, abs_of_pos hsum0]
    have h4 : |δ| * ((Q : ℝ) * α + P) ≤ |δ| * ((Q : ℝ) * (2 * α + 1)) := by
      refine mul_le_mul_of_nonneg_left (le_trans h1 ?_) (abs_nonneg _)
      linarith
    have h5 : |δ| * ((Q : ℝ) * (2 * α + 1)) = ((Q : ℝ) * |δ|) * (2 * α + 1) := by ring
    have h6 : ((Q : ℝ) * |δ|) * (2 * α + 1) ≤ ε * (2 * α + 1) :=
      mul_le_mul_of_nonneg_right hsmall.le (by positivity)
    have h7 : ε * (2 * α + 1) = r ^ 2 / 16 := by
      rw [hε]; field_simp
    linarith
  have hte : 1 ≤ t / e := by
    rw [one_le_div hση]
    nlinarith
  set k : ℕ := ⌊Real.sqrt (t / e)⌋₊ with hk
  have hk1 : 1 ≤ k := by
    rw [hk]
    exact Nat.le_floor (by
      rw [Nat.cast_one, Real.one_le_sqrt]; exact hte)
  have hte0 : 0 ≤ t / e := le_trans zero_le_one hte
  have hks : (k : ℝ) ≤ Real.sqrt (t / e) := Nat.floor_le (Real.sqrt_nonneg _)
  have hks' : Real.sqrt (t / e) < (k : ℝ) + 1 := Nat.lt_floor_add_one _
  have hsq : Real.sqrt (t / e) ^ 2 = t / e := Real.sq_sqrt hte0
  have hk2 : (k : ℝ) ^ 2 * e ≤ t := by
    have h1 : (k : ℝ) ^ 2 ≤ t / e := by
      rw [← hsq]; exact pow_le_pow_left₀ (Nat.cast_nonneg _) hks 2
    rwa [le_div_iff₀ hση] at h1
  have hk3 : t < ((k : ℝ) + 1) ^ 2 * e := by
    have h1 : t / e < ((k : ℝ) + 1) ^ 2 := by
      rw [← hsq]; exact pow_lt_pow_left₀ hks' (Real.sqrt_nonneg _) two_ne_zero
    rwa [div_lt_iff₀ hση] at h1
  have hx0 : 0 ≤ (k : ℝ) * e := mul_nonneg (Nat.cast_nonneg _) hση.le
  have hx2 : ((k : ℝ) * e) ^ 2 ≤ r ^ 2 / 8 := by
    have h2 : ((k : ℝ) * e) ^ 2 = ((k : ℝ) ^ 2 * e) * e := by ring
    have h3 : ((k : ℝ) ^ 2 * e) * e ≤ 2 * (r ^ 2 / 16) :=
      mul_le_mul (le_trans hk2 ht2) he_le hση.le (by norm_num)
    rw [h2]; linarith only [h3]
  have hx : (k : ℝ) * e ≤ 3 * r / 8 := by
    have h1 : ((k : ℝ) * e) ^ 2 ≤ (3 * r / 8) ^ 2 := by
      have h2 : (3 * r / 8) ^ 2 = r ^ 2 / 8 + r ^ 2 / 64 := by ring
      have h3 : 0 ≤ r ^ 2 / 64 := by positivity
      rw [h2]; linarith only [hx2, h3]
    exact (pow_le_pow_iff_left₀ hx0 (by linarith only [hr0]) two_ne_zero).1 h1
  have hesmall : e ≤ r / 32 := by
    have h1 : r ^ 2 ≤ r * (1 / 2) := by
      rw [sq]; exact mul_le_mul_of_nonneg_left hr1 hr0.le
    linarith only [he_le, h1]
  have herr : t - (k : ℝ) ^ 2 * e < r := by
    have h1 : t - (k : ℝ) ^ 2 * e < 2 * ((k : ℝ) * e) + e := by
      have h2 : ((k : ℝ) + 1) ^ 2 * e = (k : ℝ) ^ 2 * e + 2 * ((k : ℝ) * e) + e := by ring
      linarith only [h2, hk3]
    linarith only [h1, hx, hesmall, hr0]
  refine ⟨k * Q, k * P, ?_, ?_, ?_⟩
  · exact lt_of_lt_of_le hQN (Nat.le_mul_of_pos_left _ hk1)
  · exact lt_of_lt_of_le hPN (Nat.le_mul_of_pos_left _ hk1)
  · have hw : ((k * P : ℕ) : ℝ) ^ 2 - θ * ((k * Q : ℕ) : ℝ) ^ 2 = -((k : ℝ) ^ 2 * η) := by
      push_cast; rw [hη]; ring
    rw [hw]
    have hηe : η = σ * e := by rw [he, ← mul_assoc, hσσ, one_mul]
    have h1 : t - r < (k : ℝ) ^ 2 * e := by linarith only [herr]
    have h2 : (k : ℝ) ^ 2 * e < t + r := by linarith only [hk2, hr0]
    have hcm : c = m - r := by rw [hm, hr]; ring
    have hdm : d = m + r := by rw [hm, hr]; ring
    have hrw : -((k : ℝ) ^ 2 * η) = -σ * ((k : ℝ) ^ 2 * e) := by rw [hηe]; ring
    rw [hrw, hcm, hdm]
    rcases hσ with h3 | h3
    · subst h3
      have : t = -m := by rw [ht]; ring
      exact ⟨by linarith, by linarith⟩
    · subst h3
      have : t = m := by rw [ht]; ring
      exact ⟨by linarith, by linarith⟩

/-- The case of an irrational `√θ` that is not badly approximable. -/
theorem common_terms_of_well {p q θ α : ℝ} (hq : 1 < q) (hθ : p = q ^ θ) (hα : α ^ 2 = θ)
    (hα0 : 0 < α) (hirr : Irrational α)
    (h : ∀ ε : ℝ, 0 < ε → ∀ N0 : ℕ, ∃ Q P : ℕ, N0 < Q ∧ (Q : ℝ) * |(Q : ℝ) * α - P| < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ K : ℕ, ∃ N M : ℕ, K < N ∧ K < M ∧
      |a * p ^ (N ^ 2) - q ^ (M ^ 2)| ≤ 1 := by
  have hsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ ε : ℝ, 0 < ε → ∀ N0 : ℕ, ∃ Q P : ℕ, N0 < Q ∧
      (Q : ℝ) * |(Q : ℝ) * α - P| < ε ∧ 0 < σ * ((Q : ℝ) * α - P) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ε1, hε1, N1, h1⟩ := hcon 1 (Or.inl rfl)
    obtain ⟨ε2, hε2, N2, h2⟩ := hcon (-1) (Or.inr rfl)
    obtain ⟨Q, P, hQ, hs⟩ := h (min ε1 ε2) (lt_min hε1 hε2) (max N1 N2)
    have hQ0 : Q ≠ 0 := by omega
    have a1 := h1 Q P (lt_of_le_of_lt (le_max_left _ _) hQ) (lt_of_lt_of_le hs (min_le_left _ _))
    have a2 := h2 Q P (lt_of_le_of_lt (le_max_right _ _) hQ) (lt_of_lt_of_le hs (min_le_right _ _))
    have h0 : (Q : ℝ) * α - P = 0 := by linarith
    have hne : (Q : ℝ) * α ≠ (P : ℝ) := (hirr.natCast_mul hQ0).ne_nat P
    exact hne (by linarith)
  obtain ⟨σ, hσ, hs⟩ := hsign
  rcases hσ with h1 | h1
  · have huv : ∀ x : ℝ, (-2 : ℝ) ≤ x → x ≤ -1 → 1 ≤ -σ * x ∧ -σ * x ≤ 2 := by
      intro x hx1 hx2; rw [h1]; constructor <;> linarith
    refine common_terms_of_dense (u := -2) (v := -1) hq hθ (by norm_num) ?_
    intro N0 c d hc hcd hd'
    exact dense_of_sign hα hα0 (Or.inl h1) huv hs N0 c d hc hcd hd'
  · have huv : ∀ x : ℝ, (1 : ℝ) ≤ x → x ≤ 2 → 1 ≤ -σ * x ∧ -σ * x ≤ 2 := by
      intro x hx1 hx2; rw [h1]; constructor <;> linarith
    refine common_terms_of_dense (u := 1) (v := 2) hq hθ (by norm_num) ?_
    intro N0 c d hc hcd hd'
    exact dense_of_sign hα hα0 (Or.inr h1) huv hs N0 c d hc hcd hd'

/-- Pell's equation has solutions with both unknowns arbitrarily large. -/
lemma pell_large (D : ℤ) (hD : 0 < D) (hsq : ¬IsSquare D) (K : ℕ) :
    ∃ x y : ℕ, K < x ∧ K < y ∧ (x : ℤ) ^ 2 - D * (y : ℤ) ^ 2 = 1 := by
  obtain ⟨x0, y0, h0, hy0⟩ := Pell.exists_of_not_isSquare hD hsq
  have base : ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ (x : ℤ) ^ 2 - D * (y : ℤ) ^ 2 = 1 := by
    refine ⟨x0.natAbs, y0.natAbs, ?_, ?_, ?_⟩
    · have hx0 : x0 ≠ 0 := by
        intro h
        rw [h] at h0
        have : 0 ≤ D * y0 ^ 2 := mul_nonneg hD.le (sq_nonneg _)
        nlinarith
      have := Int.natAbs_pos.2 hx0
      omega
    · have := Int.natAbs_pos.2 hy0
      omega
    · rw [Int.natCast_natAbs, Int.natCast_natAbs, sq_abs, sq_abs]
      exact h0
  have grow : ∀ n : ℕ, ∃ x y : ℕ, 1 ≤ x ∧ n < y ∧ (x : ℤ) ^ 2 - D * (y : ℤ) ^ 2 = 1 := by
    intro n
    induction n with
    | zero =>
      obtain ⟨x, y, hx, hy, he⟩ := base
      exact ⟨x, y, hx, by omega, he⟩
    | succ n ih =>
      obtain ⟨x, y, hx, hy, he⟩ := ih
      refine ⟨x ^ 2 + D.toNat * y ^ 2, 2 * x * y, ?_, ?_, ?_⟩
      · exact le_trans (Nat.one_le_pow _ _ hx) (Nat.le_add_right _ _)
      · have : y ≤ x * y := Nat.le_mul_of_pos_left _ hx
        have h2 : 2 * x * y = x * y + x * y := by ring
        omega
      · have hDn : ((D.toNat : ℕ) : ℤ) = D := Int.toNat_of_nonneg hD.le
        push_cast
        rw [hDn]
        linear_combination ((x : ℤ) ^ 2 - D * (y : ℤ) ^ 2 + 1) * he
  obtain ⟨x, y, hx, hy, he⟩ := grow K
  refine ⟨x, y, ?_, hy, he⟩
  have hD1 : (1 : ℤ) ≤ D := hD
  have h1 : (y : ℤ) ^ 2 ≤ D * (y : ℤ) ^ 2 := le_mul_of_one_le_left (sq_nonneg _) hD1
  have h2 : (y : ℤ) ^ 2 < (x : ℤ) ^ 2 := by linarith
  have h3 : (y : ℤ) < (x : ℤ) :=
    lt_of_pow_lt_pow_left₀ 2 (Int.natCast_nonneg _) h2
  have h4 : y < x := by exact_mod_cast h3
  omega

/-- The theorem: `θ` rational, or `√θ` not badly approximable. -/
theorem common_terms {p q : ℝ} (hp : 1 < p) (hq : 1 < q)
    (h : (∃ r s : ℕ, 0 < s ∧ Real.log p / Real.log q = (r : ℝ) / s) ∨
      ∀ ε : ℝ, 0 < ε → ∀ N0 : ℕ, ∃ Q P : ℕ, N0 < Q ∧
        (Q : ℝ) * |(Q : ℝ) * Real.sqrt (Real.log p / Real.log q) - P| < ε) :
    ∃ a : ℝ, 0 < a ∧ ∀ K : ℕ, ∃ N M : ℕ, K < N ∧ K < M ∧
      |a * p ^ (N ^ 2) - q ^ (M ^ 2)| ≤ 1 := by
  set θ : ℝ := Real.log p / Real.log q with hθdef
  have hq0 : 0 < q := lt_trans one_pos hq
  have hp0 : 0 < p := lt_trans one_pos hp
  have hθ0 : 0 < θ := div_pos (Real.log_pos hp) (Real.log_pos hq)
  have hθ : p = q ^ θ := by
    have := Real.rpow_logb hq0 hq.ne' hp0
    rw [← Real.log_div_log, ← hθdef] at this
    exact this.symm
  set α : ℝ := Real.sqrt θ with hαdef
  have hα0 : 0 < α := Real.sqrt_pos.2 hθ0
  have hα : α ^ 2 = θ := Real.sq_sqrt hθ0.le
  have hpq : ∀ N : ℕ, p ^ (N ^ 2) = q ^ (θ * (N : ℝ) ^ 2) := by
    intro N
    rw [hθ, ← Real.rpow_natCast (q ^ θ), ← Real.rpow_mul hq0.le]
    push_cast; ring_nf
  by_cases hirr : Irrational α
  swap
  · -- `α` rational: equality with `a = 1`
    obtain ⟨c, hc⟩ : ∃ c : ℚ, (c : ℝ) = α := by
      unfold Irrational at hirr
      push Not at hirr
      exact hirr
    have hc0 : 0 < c := by
      have : (0 : ℝ) < (c : ℝ) := by rw [hc]; exact hα0
      exact_mod_cast this
    have hnum : 0 < c.num := Rat.num_pos.2 hc0
    set U : ℕ := c.num.toNat with hU
    set V : ℕ := c.den with hV
    have hU0 : 0 < U := by omega
    have hV0 : 0 < V := c.den_pos
    have hαUV : α * V = U := by
      have h1 : (c : ℝ) = (c.num : ℝ) / (c.den : ℝ) := Rat.cast_def c
      have h2 : ((U : ℕ) : ℝ) = (c.num : ℝ) := by
        have : ((U : ℕ) : ℤ) = c.num := Int.toNat_of_nonneg hnum.le
        exact_mod_cast this
      have h3 : (c.den : ℝ) ≠ 0 := by exact_mod_cast c.den_pos.ne'
      rw [← hc, h1, h2, hV]
      field_simp
    refine ⟨1, one_pos, fun K => ⟨V * (K + 1), U * (K + 1), ?_, ?_, ?_⟩⟩
    · exact lt_of_lt_of_le (Nat.lt_succ_self K) (Nat.le_mul_of_pos_left _ hV0)
    · exact lt_of_lt_of_le (Nat.lt_succ_self K) (Nat.le_mul_of_pos_left _ hU0)
    · have he : θ * ((V * (K + 1) : ℕ) : ℝ) ^ 2 = (((U * (K + 1)) ^ 2 : ℕ) : ℝ) := by
        push_cast
        rw [← hα, ← hαUV]; ring
      rw [one_mul, hpq, he, Real.rpow_natCast, sub_self, abs_zero]
      exact zero_le_one
  rcases h with ⟨r, s, hs, hrs⟩ | hwell
  swap
  · exact common_terms_of_well hq hθ hα hα0 hirr hwell
  · -- `θ = r / s` and `α` irrational: Pell's equation
    have hr0 : 0 < r := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · exfalso
        rw [h0] at hrs
        simp at hrs
        linarith
      · exact h0
    have hs' : (s : ℝ) ≠ 0 := by exact_mod_cast hs.ne'
    have hsqrs : ¬IsSquare ((r * s : ℕ) : ℤ) := by
      rintro ⟨z, hz⟩
      apply hirr
      have h1 : α = ((z.natAbs : ℕ) : ℝ) / (s : ℝ) := by
        have hzz : ((r : ℝ) * s) = ((z.natAbs : ℕ) : ℝ) ^ 2 := by
          have : ((r * s : ℕ) : ℤ) = ((z.natAbs : ℕ) : ℤ) ^ 2 := by
            rw [hz, Int.natCast_natAbs, sq_abs, sq]
          exact_mod_cast this
        have h2 : θ = (((z.natAbs : ℕ) : ℝ) / s) ^ 2 := by
          rw [hrs, div_pow, ← hzz]; field_simp
        rw [hαdef, h2, Real.sqrt_sq (by positivity)]
      exact ⟨((z.natAbs : ℕ) : ℚ) / (s : ℚ), by push_cast; rw [h1]⟩
    have hD : (0 : ℤ) < ((r * s : ℕ) : ℤ) := by exact_mod_cast Nat.mul_pos hr0 hs
    refine ⟨q, hq0, fun K => ?_⟩
    obtain ⟨x, y, hx, hy, he⟩ := pell_large _ hD hsqrs K
    refine ⟨s * y, x, lt_of_lt_of_le hy (Nat.le_mul_of_pos_left _ hs), hx, ?_⟩
    have hw : 1 + θ * ((s * y : ℕ) : ℝ) ^ 2 = ((x ^ 2 : ℕ) : ℝ) := by
      have heR : (x : ℝ) ^ 2 - ((r : ℝ) * s) * (y : ℝ) ^ 2 = 1 := by
        have := congrArg (fun z : ℤ => (z : ℝ)) he
        push_cast at this
        exact this
      have h1 : θ * ((s * y : ℕ) : ℝ) ^ 2 = ((r : ℝ) * s) * (y : ℝ) ^ 2 := by
        push_cast
        rw [hrs]; field_simp
      rw [h1]; push_cast; linarith
    have h2 : q * p ^ ((s * y) ^ 2) = q ^ (x ^ 2) := by
      rw [hpq]
      have h3 : q * q ^ (θ * ((s * y : ℕ) : ℝ) ^ 2)
          = q ^ (1 + θ * ((s * y : ℕ) : ℝ) ^ 2) := by
        rw [Real.rpow_add hq0, Real.rpow_one]
      rw [h3, hw, Real.rpow_natCast]
    rw [h2, sub_self, abs_zero]
    exact zero_le_one

end PVGFour

#print axioms PVGFour.common_terms
