import LeanCheck.PVGFourCommonTerms

/-!
# PVGfour: the differences of the two sequences can be dense

If `√(log p / log q)` is irrational and not badly approximable, then for every sequence of
targets `h k` and tolerances `ε k > 0` there is one `r > 0` such that each target is
approximated: `|q ^ (m ^ 2) - r * p ^ (n ^ 2) - h k| ≤ ε k`. So with suitable `r` the numbers
`q ^ (m ^ 2) - r * p ^ (n ^ 2)` are dense in `ℝ`.

The statements on ideals and pseudotopologies are not formalized.
-/

namespace PVGFour

open Real

/-- Nested intervals with prescribed targets. -/
theorem targets_of_dense {p q θ u v : ℝ} (hp : 1 < p) (hq : 1 < q) (hθ : p = q ^ θ) (huv : u < v)
    (hd : ∀ (N0 : ℕ) (c d : ℝ), u ≤ c → c < d → d ≤ v →
      ∃ N M : ℕ, N0 < N ∧ N0 < M ∧ (M : ℝ) ^ 2 - θ * (N : ℝ) ^ 2 ∈ Set.Ioo c d)
    (h ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, ∃ N M : ℕ, k < N ∧ k < M ∧
      |q ^ (M ^ 2) - r * p ^ (N ^ 2) - h k| ≤ ε k := by
  classical
  have hq0 : 0 < q := lt_trans one_pos hq
  have hp0 : 0 < p := lt_trans one_pos hp
  have hL : 0 < Real.log q := Real.log_pos hq
  have hpq : ∀ N : ℕ, p ^ (N ^ 2) = q ^ (θ * (N : ℝ) ^ 2) := by
    intro N
    rw [hθ, ← Real.rpow_natCast (q ^ θ), ← Real.rpow_mul hq0.le]
    push_cast; ring_nf
  let Good : ℝ × ℝ → Prop := fun I => u ≤ I.1 ∧ I.1 < I.2 ∧ I.2 ≤ v
  have step : ∀ (k : ℕ) (I : {I : ℝ × ℝ // Good I}),
      ∃ (J : {J : ℝ × ℝ // Good J}) (N M : ℕ), k < N ∧ k < M ∧
        I.1.1 ≤ J.1.1 ∧ J.1.2 ≤ I.1.2 ∧
        ∀ b : ℝ, J.1.1 ≤ b → b ≤ J.1.2 → |q ^ (M ^ 2) - q ^ b * p ^ (N ^ 2) - h k| ≤ ε k := by
    intro k I
    obtain ⟨h1, h2, h3⟩ := I.2
    set c := I.1.1 with hc
    set d := I.1.2 with hdd
    set δ : ℝ := (d - c) / 4 with hδ
    have hδ0 : 0 < δ := by rw [hδ]; linarith
    -- how small the shift `h k / p ^ N ^ 2` has to be
    set η : ℝ := min (q ^ c * (1 - q ^ (-δ))) (q ^ c * (q ^ δ - 1)) / 2 with hη
    have hA : 0 < 1 - q ^ (-δ) := by
      have : q ^ (-δ) < 1 := Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.2 hδ0)
      linarith
    have hB : 0 < q ^ δ - 1 := by
      have : 1 < q ^ δ := Real.one_lt_rpow hq hδ0
      linarith
    have hqc : 0 < q ^ c := Real.rpow_pos_of_pos hq0 _
    have hη0 : 0 < η := by
      rw [hη]; exact div_pos (lt_min (mul_pos hqc hA) (mul_pos hqc hB)) two_pos
    -- `N` so large that `|h k| < η * p ^ N ^ 2`
    obtain ⟨n1, hn1⟩ : ∃ n1 : ℕ, |h k| / η < p ^ n1 := pow_unbounded_of_one_lt _ hp
    obtain ⟨N, M, hN, hM, hw⟩ := hd (max k n1) (c + δ) (d - δ)
      (by linarith) (by rw [hδ] at *; linarith) (by linarith)
    have hkN : k < N := lt_of_le_of_lt (le_max_left _ _) hN
    have hkM : k < M := lt_of_le_of_lt (le_max_left _ _) hM
    have hn1N : n1 < N := lt_of_le_of_lt (le_max_right _ _) hN
    set w : ℝ := (M : ℝ) ^ 2 - θ * (N : ℝ) ^ 2 with hwdef
    have hP : 0 < p ^ (N ^ 2) := pow_pos hp0 _
    have hQ : q ^ (M ^ 2) = q ^ w * p ^ (N ^ 2) := by
      rw [hpq, ← Real.rpow_add hq0, ← Real.rpow_natCast q (M ^ 2)]
      congr 1; push_cast; rw [hwdef]; ring
    set s : ℝ := h k / p ^ (N ^ 2) with hs
    have hsη : |s| < η := by
      rw [hs, abs_div, abs_of_pos hP, div_lt_iff₀ hP]
      have h4 : |h k| / η < p ^ (N ^ 2) := by
        refine lt_of_lt_of_le hn1 (pow_le_pow_right₀ hp.le ?_)
        have : N ≤ N ^ 2 := Nat.le_self_pow two_ne_zero N
        omega
      rw [div_lt_iff₀ hη0] at h4
      linarith
    have hw1 : c + δ < w := hw.1
    have hw2 : w < d - δ := hw.2
    have hqw : q ^ c ≤ q ^ w := Real.rpow_le_rpow_of_exponent_le hq.le (by linarith)
    -- the exact solution `y = q ^ w - s` lies strictly inside
    set y : ℝ := q ^ w - s with hy
    have hylo : q ^ (w - δ) < y := by
      have h5 : q ^ (w - δ) = q ^ w * q ^ (-δ) := by
        rw [← Real.rpow_add hq0, sub_eq_add_neg]
      have h6 : η ≤ q ^ c * (1 - q ^ (-δ)) / 2 := by
        rw [hη]; exact div_le_div_of_nonneg_right (min_le_left _ _) two_pos.le
      have h7 : q ^ c * (1 - q ^ (-δ)) ≤ q ^ w * (1 - q ^ (-δ)) :=
        mul_le_mul_of_nonneg_right hqw hA.le
      have h8 : 0 < q ^ c * (1 - q ^ (-δ)) := mul_pos hqc hA
      have h9 : s ≤ |s| := le_abs_self _
      have h10 : q ^ w * (1 - q ^ (-δ)) = q ^ w - q ^ w * q ^ (-δ) := by ring
      rw [h5, hy]; linarith
    have hyhi : y < q ^ (w + δ) := by
      have h5 : q ^ (w + δ) = q ^ w * q ^ δ := Real.rpow_add hq0 _ _
      have h6 : η ≤ q ^ c * (q ^ δ - 1) / 2 := by
        rw [hη]; exact div_le_div_of_nonneg_right (min_le_right _ _) two_pos.le
      have h7 : q ^ c * (q ^ δ - 1) ≤ q ^ w * (q ^ δ - 1) :=
        mul_le_mul_of_nonneg_right hqw hB.le
      have h8 : 0 < q ^ c * (q ^ δ - 1) := mul_pos hqc hB
      have h9 : -s ≤ |s| := neg_le_abs _
      have h10 : q ^ w * (q ^ δ - 1) = q ^ w * q ^ δ - q ^ w := by ring
      rw [h5, hy]; linarith
    have hy0 : 0 < y := lt_trans (Real.rpow_pos_of_pos hq0 _) hylo
    set b0 : ℝ := Real.logb q y with hb0
    have hqb0 : q ^ b0 = y := Real.rpow_logb hq0 hq.ne' hy0
    have hb0lo : w - δ < b0 := by
      have := (Real.rpow_lt_rpow_left_iff hq).1 (hqb0 ▸ hylo)
      exact this
    have hb0hi : b0 < w + δ := by
      have := (Real.rpow_lt_rpow_left_iff hq).1 (hqb0 ▸ hyhi)
      exact this
    -- the interval of admissible values of `r` around `y`
    set τ : ℝ := ε k / p ^ (N ^ 2) with hτ
    have hτ0 : 0 < τ := div_pos (hε k) hP
    set τ' : ℝ := min τ (y / 2) with hτ'
    have hτ'0 : 0 < τ' := lt_min hτ0 (by linarith)
    have hlow : 0 < y - τ' := by
      have : τ' ≤ y / 2 := min_le_right _ _
      linarith
    have hup : 0 < y + τ' := by linarith
    set l : ℝ := Real.logb q (y - τ') with hl
    set g : ℝ := Real.logb q (y + τ') with hg
    have hlb : l < b0 := Real.logb_lt_logb hq hlow (by linarith)
    have hbg : b0 < g := Real.logb_lt_logb hq hy0 (by linarith)
    have hGood : Good (max c l, min d g) := by
      refine ⟨le_trans h1 (le_max_left _ _), ?_, le_trans (min_le_left _ _) h3⟩
      have e1 : c < b0 := by linarith
      have e2 : b0 < d := by linarith
      exact lt_trans (max_lt e1 hlb) (lt_min e2 hbg)
    refine ⟨⟨_, hGood⟩, N, M, hkN, hkM, le_max_left _ _, min_le_left _ _, ?_⟩
    intro b hb1 hb2
    have h11 : l ≤ b := le_trans (le_max_right _ _) hb1
    have h12 : b ≤ g := le_trans hb2 (min_le_right _ _)
    have h13 : y - τ' ≤ q ^ b := by
      have := Real.rpow_le_rpow_of_exponent_le hq.le h11
      rwa [hl, Real.rpow_logb hq0 hq.ne' hlow] at this
    have h14 : q ^ b ≤ y + τ' := by
      have := Real.rpow_le_rpow_of_exponent_le hq.le h12
      rwa [hg, Real.rpow_logb hq0 hq.ne' hup] at this
    have h15 : |q ^ b - y| ≤ τ :=
      le_trans (abs_le.2 ⟨by linarith, by linarith⟩) (min_le_left _ _)
    have hfac : q ^ (M ^ 2) - q ^ b * p ^ (N ^ 2) - h k = -((q ^ b - y) * p ^ (N ^ 2)) := by
      have hhk : h k = s * p ^ (N ^ 2) := by rw [hs, div_mul_cancel₀ _ hP.ne']
      rw [hQ, hhk, hy]; ring
    rw [hfac, abs_neg, abs_mul, abs_of_pos hP]
    have h16 : τ * p ^ (N ^ 2) = ε k := by rw [hτ, div_mul_cancel₀ _ hP.ne']
    exact h16 ▸ mul_le_mul_of_nonneg_right h15 hP.le
  choose next Nf Mf hNf hMf hlo hhi hfit using step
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
  refine hfit K (I K) b ?_ ?_
  · have := hblo (K + 1); rwa [hIs] at this
  · have := hbhi (K + 1); rwa [hIs] at this

/-- The theorem for an irrational `√θ` that is not badly approximable. -/
theorem targets_of_well {p q θ α : ℝ} (hp : 1 < p) (hq : 1 < q) (hθ : p = q ^ θ) (hα : α ^ 2 = θ)
    (hα0 : 0 < α) (hirr : Irrational α)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ N0 : ℕ, ∃ Q P : ℕ, N0 < Q ∧ (Q : ℝ) * |(Q : ℝ) * α - P| < ε)
    (h ε : ℕ → ℝ) (hε : ∀ k, 0 < ε k) :
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, ∃ N M : ℕ, k < N ∧ k < M ∧
      |q ^ (M ^ 2) - r * p ^ (N ^ 2) - h k| ≤ ε k := by
  have hsign : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ ε : ℝ, 0 < ε → ∀ N0 : ℕ, ∃ Q P : ℕ, N0 < Q ∧
      (Q : ℝ) * |(Q : ℝ) * α - P| < ε ∧ 0 < σ * ((Q : ℝ) * α - P) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨ε1, hε1, N1, h1⟩ := hcon 1 (Or.inl rfl)
    obtain ⟨ε2, hε2, N2, h2⟩ := hcon (-1) (Or.inr rfl)
    obtain ⟨Q, P, hQ, hs⟩ := hw (min ε1 ε2) (lt_min hε1 hε2) (max N1 N2)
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
    refine targets_of_dense (u := -2) (v := -1) hp hq hθ (by norm_num) ?_ h ε hε
    intro N0 c d hc hcd hd'
    exact dense_of_sign hα hα0 (Or.inl h1) huv hs N0 c d hc hcd hd'
  · have huv : ∀ x : ℝ, (1 : ℝ) ≤ x → x ≤ 2 → 1 ≤ -σ * x ∧ -σ * x ≤ 2 := by
      intro x hx1 hx2; rw [h1]; constructor <;> linarith
    refine targets_of_dense (u := 1) (v := 2) hp hq hθ (by norm_num) ?_ h ε hε
    intro N0 c d hc hcd hd'
    exact dense_of_sign hα hα0 (Or.inr h1) huv hs N0 c d hc hcd hd'

/-- With a suitable `r` every real number is within `ε` of some `q ^ (m ^ 2) - r * p ^ (n ^ 2)`. -/
theorem dense_differences {p q θ α : ℝ} (hp : 1 < p) (hq : 1 < q) (hθ : p = q ^ θ)
    (hα : α ^ 2 = θ) (hα0 : 0 < α) (hirr : Irrational α)
    (hw : ∀ ε : ℝ, 0 < ε → ∀ N0 : ℕ, ∃ Q P : ℕ, N0 < Q ∧ (Q : ℝ) * |(Q : ℝ) * α - P| < ε) :
    ∃ r : ℝ, 0 < r ∧
      Dense (Set.range fun x : ℕ × ℕ => q ^ (x.2 ^ 2) - r * p ^ (x.1 ^ 2)) := by
  -- the targets: all rationals with all tolerances `1 / (j + 1)`
  obtain ⟨f, hf⟩ := exists_surjective_nat (ℚ × ℕ)
  obtain ⟨r, hr, H⟩ := targets_of_well hp hq hθ hα hα0 hirr hw
    (fun k => ((f k).1 : ℝ)) (fun k => 1 / (((f k).2 : ℝ) + 1)) (fun k => by positivity)
  refine ⟨r, hr, Metric.dense_iff.2 fun x e he => ?_⟩
  obtain ⟨s, hs1, hs2⟩ := exists_rat_btwn (show x - e / 2 < x + e / 2 by linarith)
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (show (0 : ℝ) < e / 2 by linarith)
  obtain ⟨k, hk⟩ := hf (s, j)
  obtain ⟨N, M, _, _, hNM⟩ := H k
  rw [hk] at hNM
  refine ⟨q ^ (M ^ 2) - r * p ^ (N ^ 2), ?_, (N, M), rfl⟩
  rw [Metric.mem_ball, Real.dist_eq]
  have h1 : |(s : ℝ) - x| < e / 2 := abs_lt.2 ⟨by linarith, by linarith⟩
  have h2 : |q ^ (M ^ 2) - r * p ^ (N ^ 2) - (s : ℝ)| < e / 2 := lt_of_le_of_lt hNM hj
  have h3 := abs_sub_le (q ^ (M ^ 2) - r * p ^ (N ^ 2)) (s : ℝ) x
  linarith

end PVGFour

#print axioms PVGFour.dense_differences
