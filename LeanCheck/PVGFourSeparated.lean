import Mathlib

/-!
# PVGfour: quadratic bases are separated

Let `α > 0` be a quadratic irrational with conjugate `β`, `α + β ≠ 0` (so `α ^ 2` is
irrational), and put `w N M = M ^ 2 - α ^ 2 * N ^ 2`. Then for every `b` and `K`, and
`p, q > 1`, only finitely many pairs satisfy
`|w N M - b| ≤ K * max (p ^ (-2 N)) (q ^ (-2 M))`.

The independence of the limits and the statements on pseudotopologies are not formalized.
-/

namespace PVGFour

open Filter Topology

/-- The data of a quadratic irrational: `α`, its conjugate `β`, and a common denominator. -/
structure Quad where
  α : ℝ
  β : ℝ
  D : ℤ
  A : ℤ
  B : ℤ
  hD : 0 < D
  hA : (α + β) * D = A
  hB : α * β * D = B
  hne : α ≠ β
  hsum : α + β ≠ 0
  hpos : 0 < α
  hirr : Irrational α

lemma Quad.irr_beta (Q : Quad) : Irrational Q.β := by
  have hD : (Q.D : ℝ) ≠ 0 := by exact_mod_cast Q.hD.ne'
  have h : Q.β = ((Q.A / Q.D : ℚ) : ℝ) - Q.α := by
    push_cast
    rw [← Q.hA]; field_simp; ring
  rw [h]
  exact Q.hirr.ratCast_sub _

/-- For each value `z` of the norm form the distance from `w` to `b` is at least `c / N ^ 2`. -/
lemma Quad.lower_fixed (Q : Quad) (b : ℝ) (z : ℤ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N M : ℕ, N0 ≤ N →
      Q.D * (M : ℤ) ^ 2 - Q.A * M * N + Q.B * (N : ℤ) ^ 2 = z →
      |(M : ℝ) ^ 2 - Q.α ^ 2 * (N : ℝ) ^ 2 - b| < 1 →
      c / (N : ℝ) ^ 2 ≤ |(M : ℝ) ^ 2 - Q.α ^ 2 * (N : ℝ) ^ 2 - b| := by
  have hDR : (0 : ℝ) < Q.D := by exact_mod_cast Q.hD
  set α := Q.α with hα
  set β := Q.β with hβ
  have hα0 : 0 < α := Q.hpos
  set d : ℝ := |α - β| with hd
  have hd0 : 0 < d := abs_pos.2 (sub_ne_zero.2 Q.hne)
  have hs0 : 0 < |α + β| := abs_pos.2 Q.hsum
  -- the norm
  set ν : ℝ := (z : ℝ) / Q.D with hν
  have hnorm : ∀ N M : ℕ, Q.D * (M : ℤ) ^ 2 - Q.A * M * N + Q.B * (N : ℤ) ^ 2 = z →
      ((M : ℝ) - α * N) * ((M : ℝ) - β * N) = ν := by
    intro N M h
    have h' : (Q.D : ℝ) * (M : ℝ) ^ 2 - Q.A * M * N + Q.B * (N : ℝ) ^ 2 = z := by
      exact_mod_cast h
    rw [← Q.hA, ← Q.hB, ← hα, ← hβ] at h'
    rw [hν, eq_div_iff hDR.ne', ← h']; ring
  by_cases hz : z = 0
  · refine ⟨1, one_pos, 1, fun N M hN h _ => ?_⟩
    exfalso
    have hN0 : N ≠ 0 := by omega
    have h0 := hnorm N M h
    rw [hν, hz] at h0
    simp only [Int.cast_zero, zero_div, mul_eq_zero, sub_eq_zero] at h0
    rcases h0 with h1 | h1
    · exact ((Q.hirr.mul_natCast hN0).ne_nat M) h1.symm
    · exact ((Q.irr_beta.mul_natCast hN0).ne_nat M) h1.symm
  have hν0 : ν ≠ 0 := div_ne_zero (by exact_mod_cast hz) hDR.ne'
  set bz : ℝ := 2 * ν * α / (α - β) with hbz
  set W : ℝ := |b| + 1 with hW
  have hW0 : 0 < W := by positivity
  -- for large `N`: control of `η`, of `M - β N`, and the formula for `w - bz`
  have key : ∃ N1 : ℕ, ∀ N M : ℕ, N1 ≤ N →
      Q.D * (M : ℤ) ^ 2 - Q.A * M * N + Q.B * (N : ℤ) ^ 2 = z →
      |(M : ℝ) ^ 2 - α ^ 2 * (N : ℝ) ^ 2 - b| < 1 →
      ν ^ 2 * |α + β| / (4 * d ^ 3) / (N : ℝ) ^ 2 ≤ |(M : ℝ) ^ 2 - α ^ 2 * (N : ℝ) ^ 2 - bz| ∧
      |(M : ℝ) ^ 2 - α ^ 2 * (N : ℝ) ^ 2 - bz| ≤ 4 * ν ^ 2 * |α + β| / d ^ 3 / (N : ℝ) ^ 2 := by
    obtain ⟨n1, hn1⟩ := exists_nat_gt (W / α * (2 / d + 1) + 1)
    refine ⟨n1, fun N M hN h hw => ?_⟩
    have hNR : W / α * (2 / d + 1) + 1 < (N : ℝ) := lt_of_lt_of_le hn1 (by exact_mod_cast hN)
    have hpos1 : 0 ≤ W / α * (2 / d + 1) := by positivity
    have hN1 : (1 : ℝ) < N := by linarith
    have hN0 : (0 : ℝ) < N := lt_trans one_pos hN1
    set w : ℝ := (M : ℝ) ^ 2 - α ^ 2 * (N : ℝ) ^ 2 with hwdef
    have hwW : |w| ≤ W := by
      have h1 : |w| - |b| ≤ |w - b| := abs_sub_abs_le_abs_sub w b
      rw [hW]; linarith
    set η : ℝ := (M : ℝ) - α * N with hη
    have hsum : 0 < (M : ℝ) + α * N := by
      have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
      have : 0 < α * N := mul_pos hα0 hN0
      linarith
    have hwfac : w = η * ((M : ℝ) + α * N) := by rw [hwdef, hη]; ring
    have hηle : |η| ≤ W / α := by
      have h1 : |η| * ((M : ℝ) + α * N) ≤ W := by
        rw [← abs_of_pos hsum, ← abs_mul, ← hwfac]; exact hwW
      have h2 : α ≤ (M : ℝ) + α * N := by
        have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
        nlinarith
      have h3 : |η| * α ≤ W := le_trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) h1
      rwa [le_div_iff₀ hα0]
    have hηd : |η| ≤ d * N / 2 := by
      have h1 : W / α * (2 / d) ≤ (N : ℝ) := by
        have h2 : W / α * (2 / d + 1) = W / α * (2 / d) + W / α := by ring
        have h3 : 0 ≤ W / α := by positivity
        linarith
      have h4 : W / α ≤ d * N / 2 := by
        have h5 := mul_le_mul_of_nonneg_right h1 (by positivity : (0 : ℝ) ≤ d / 2)
        have h6 : W / α * (2 / d) * (d / 2) = W / α := by field_simp
        rw [h6] at h5
        linarith
      exact le_trans hηle h4
    set u : ℝ := (M : ℝ) - β * N with hu
    have huη : u = η + (α - β) * N := by rw [hu, hη]; ring
    have habs : |(α - β) * (N : ℝ)| = d * N := by rw [abs_mul, abs_of_pos hN0]
    have hulo : d * N / 2 ≤ |u| := by
      have h1 : |(α - β) * (N : ℝ)| - |η| ≤ |(α - β) * (N : ℝ) + η| := by
        have := abs_sub_abs_le_abs_sub ((α - β) * (N : ℝ)) (-η)
        rwa [abs_neg, sub_neg_eq_add] at this
      rw [huη, add_comm]
      rw [habs] at h1
      linarith
    have huhi : |u| ≤ 2 * d * N := by
      rw [huη]
      have h1 := abs_add_le η ((α - β) * (N : ℝ))
      rw [habs] at h1
      have : 0 ≤ d * (N : ℝ) := mul_nonneg hd0.le hN0.le
      linarith
    have hu0 : 0 < |u| := lt_of_lt_of_le (by positivity) hulo
    have hune : u ≠ 0 := abs_pos.1 hu0
    have hνu : η * u = ν := hnorm N M h
    have hηu : η = ν / u := by rw [← hνu]; field_simp
    have hform : w - bz = -(ν ^ 2 * (α + β)) / ((α - β) * u ^ 2) := by
      have hαβ : α - β ≠ 0 := sub_ne_zero.2 Q.hne
      have hM : (M : ℝ) = η + α * N := by rw [hη]; ring
      have hw2 : w = η * (2 * α * N + η) := by rw [hwfac, hM]; ring
      have hN' : (α - β) * (N : ℝ) = u - η := by rw [huη]; ring
      have h1 : (w - bz) * (α - β) = -(η * (α + β)) * η * 1 - 0 + (2 * α * η * u - 2 * ν * α) := by
        rw [hw2, hbz]
        have h2 : (η * (2 * α * N + η) - 2 * ν * α / (α - β)) * (α - β)
            = 2 * α * η * ((α - β) * N) + η ^ 2 * (α - β) - 2 * ν * α := by
          field_simp
        rw [h2, hN']; try ring
      have h3 : (w - bz) * (α - β) = -(η ^ 2 * (α + β)) := by
        rw [h1, ← hνu]; ring
      have h4 : w - bz = -(η ^ 2 * (α + β)) / (α - β) := by
        rw [eq_div_iff hαβ]; exact h3
      rw [h4, hηu]; field_simp
    have hval : |w - bz| = ν ^ 2 * |α + β| / (d * |u| ^ 2) := by
      rw [hform, abs_div, abs_neg, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ν), abs_pow, ← hd]
    have hnum : 0 ≤ ν ^ 2 * |α + β| := mul_nonneg (sq_nonneg _) (abs_nonneg _)
    refine ⟨?_, ?_⟩
    · rw [hval]
      have h1 : d * |u| ^ 2 ≤ 4 * d ^ 3 * (N : ℝ) ^ 2 := by
        have h2 : |u| ^ 2 ≤ (2 * d * N) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) huhi 2
        have h3 := mul_le_mul_of_nonneg_left h2 hd0.le
        have h4 : d * (2 * d * N) ^ 2 = 4 * d ^ 3 * (N : ℝ) ^ 2 := by ring
        linarith
      rw [div_div]
      exact div_le_div_of_nonneg_left hnum (by positivity) h1
    · rw [hval]
      have h1 : d ^ 3 * (N : ℝ) ^ 2 / 4 ≤ d * |u| ^ 2 := by
        have h2 : (d * N / 2) ^ 2 ≤ |u| ^ 2 := pow_le_pow_left₀ (by positivity) hulo 2
        have h3 := mul_le_mul_of_nonneg_left h2 hd0.le
        have h4 : d * (d * N / 2) ^ 2 = d ^ 3 * (N : ℝ) ^ 2 / 4 := by ring
        linarith
      have h5 := div_le_div_of_nonneg_left hnum (by positivity) h1
      have h6 : ν ^ 2 * |α + β| / (d ^ 3 * (N : ℝ) ^ 2 / 4)
          = 4 * ν ^ 2 * |α + β| / d ^ 3 / (N : ℝ) ^ 2 := by field_simp
      rw [h6] at h5
      exact h5
  obtain ⟨N1, hN1⟩ := key
  set C1 : ℝ := ν ^ 2 * |α + β| / (4 * d ^ 3) with hC1
  set C2 : ℝ := 4 * ν ^ 2 * |α + β| / d ^ 3 with hC2
  have hν2 : 0 < ν ^ 2 := by positivity
  have hC10 : 0 < C1 := by rw [hC1]; positivity
  have hC20 : 0 ≤ C2 := by rw [hC2]; positivity
  by_cases hbb : b = bz
  · refine ⟨C1, hC10, N1, fun N M hN h hw => ?_⟩
    have := (hN1 N M hN h hw).1
    rwa [hbb]
  · set e : ℝ := |b - bz| with he
    have he0 : 0 < e := abs_pos.2 (sub_ne_zero.2 hbb)
    obtain ⟨n2, hn2⟩ := exists_nat_gt (2 * C2 / e + 1)
    refine ⟨e / 2, by positivity, max N1 n2, fun N M hN h hw => ?_⟩
    have hNn2 : 2 * C2 / e + 1 < (N : ℝ) :=
      lt_of_lt_of_le hn2 (by exact_mod_cast le_trans (le_max_right _ _) hN)
    have hq : 0 ≤ 2 * C2 / e := by positivity
    have hN1' : (1 : ℝ) ≤ N := by linarith
    have hsq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    have h1 := (hN1 N M (le_trans (le_max_left _ _) hN) h hw).2
    have h2 : C2 / (N : ℝ) ^ 2 ≤ e / 2 := by
      rw [div_le_iff₀ (by positivity)]
      have h3 : 2 * C2 / e ≤ (N : ℝ) ^ 2 := by linarith
      rw [div_le_iff₀ he0] at h3
      linarith
    have h4 : e / 2 ≤ |(M : ℝ) ^ 2 - α ^ 2 * (N : ℝ) ^ 2 - b| := by
      set w : ℝ := (M : ℝ) ^ 2 - α ^ 2 * (N : ℝ) ^ 2 with hwdef
      have h5 : |b - bz| ≤ |b - w| + |w - bz| := abs_sub_le _ _ _
      rw [abs_sub_comm b w, ← he] at h5
      linarith
    have h6 : e / 2 / (N : ℝ) ^ 2 ≤ e / 2 :=
      div_le_self (by positivity) (le_trans hN1' hsq)
    exact le_trans h6 h4

/-- `|w - b| ≥ c / N ^ 2` for all large `N` and all `M` with `|w - b| < 1`. -/
theorem Quad.lower (Q : Quad) (b : ℝ) :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ N M : ℕ, N0 ≤ N →
      |(M : ℝ) ^ 2 - Q.α ^ 2 * (N : ℝ) ^ 2 - b| < 1 →
      c / (N : ℝ) ^ 2 ≤ |(M : ℝ) ^ 2 - Q.α ^ 2 * (N : ℝ) ^ 2 - b| := by
  have hDR : (0 : ℝ) < Q.D := by exact_mod_cast Q.hD
  set α := Q.α with hα
  set β := Q.β with hβ
  have hα0 : 0 < α := Q.hpos
  set W : ℝ := |b| + 1 with hW
  have hW0 : 0 < W := by positivity
  set V : ℝ := W / α * (W / α + |α - β|) with hV
  obtain ⟨Z, hZ⟩ := exists_nat_gt ((Q.D : ℝ) * V)
  -- uniform constants over the finitely many values of the norm form
  have hfin : ∀ s : Finset ℤ, ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ z ∈ s, ∀ N M : ℕ, N0 ≤ N →
      Q.D * (M : ℤ) ^ 2 - Q.A * M * N + Q.B * (N : ℤ) ^ 2 = z →
      |(M : ℝ) ^ 2 - α ^ 2 * (N : ℝ) ^ 2 - b| < 1 →
      c / (N : ℝ) ^ 2 ≤ |(M : ℝ) ^ 2 - α ^ 2 * (N : ℝ) ^ 2 - b| := by
    intro s
    induction s using Finset.induction with
    | empty => exact ⟨1, one_pos, 0, fun z hz => absurd hz (Finset.notMem_empty z)⟩
    | insert a s _ ih =>
      obtain ⟨c1, hc1, n1, h1⟩ := ih
      obtain ⟨c2, hc2, n2, h2⟩ := Q.lower_fixed b a
      refine ⟨min c1 c2, lt_min hc1 hc2, max n1 n2, fun z hz N M hN h hw => ?_⟩
      have hsq : 0 ≤ (N : ℝ) ^ 2 := sq_nonneg _
      rcases Finset.mem_insert.1 hz with rfl | hz
      · exact le_trans (div_le_div_of_nonneg_right (min_le_right _ _) hsq)
          (h2 N M (le_trans (le_max_right _ _) hN) h hw)
      · exact le_trans (div_le_div_of_nonneg_right (min_le_left _ _) hsq)
          (h1 z hz N M (le_trans (le_max_left _ _) hN) h hw)
  obtain ⟨c, hc, N0, h0⟩ := hfin (Finset.Icc (-(Z : ℤ)) Z)
  refine ⟨c, hc, max N0 1, fun N M hN hw => ?_⟩
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast le_trans (le_max_right _ _) hN
  have hN0 : (0 : ℝ) < N := lt_of_lt_of_le one_pos hN1
  refine h0 _ ?_ N M (le_trans (le_max_left _ _) hN) rfl hw
  set z : ℤ := Q.D * (M : ℤ) ^ 2 - Q.A * M * N + Q.B * (N : ℤ) ^ 2 with hzdef
  set η : ℝ := (M : ℝ) - α * N with hη
  have hzR : (z : ℝ) = Q.D * (η * ((M : ℝ) - β * N)) := by
    rw [hzdef]; push_cast
    rw [← Q.hA, ← Q.hB, ← hα, ← hβ, hη]; ring
  set w : ℝ := (M : ℝ) ^ 2 - α ^ 2 * (N : ℝ) ^ 2 with hwdef
  have hwW : |w| ≤ W := by
    have h1 : |w| - |b| ≤ |w - b| := abs_sub_abs_le_abs_sub w b
    rw [hW]; linarith
  have hsum : 0 < (M : ℝ) + α * N := by
    have : (0 : ℝ) ≤ M := Nat.cast_nonneg _
    have : 0 < α * N := mul_pos hα0 hN0
    linarith
  have hηle : |η| ≤ W / α / N := by
    have h1 : |η| * ((M : ℝ) + α * N) ≤ W := by
      have hwfac : w = η * ((M : ℝ) + α * N) := by rw [hwdef, hη]; ring
      rw [← abs_of_pos hsum, ← abs_mul, ← hwfac]; exact hwW
    have h2 : α * N ≤ (M : ℝ) + α * N := le_add_of_nonneg_left (Nat.cast_nonneg _)
    have h3 : |η| * (α * N) ≤ W := le_trans (mul_le_mul_of_nonneg_left h2 (abs_nonneg _)) h1
    rw [div_div, le_div_iff₀ (mul_pos hα0 hN0)]
    exact h3
  have hu : |(M : ℝ) - β * N| ≤ (W / α + |α - β|) * N := by
    have h1 : (M : ℝ) - β * N = η + (α - β) * N := by rw [hη]; ring
    rw [h1]
    have h2 := abs_add_le η ((α - β) * (N : ℝ))
    rw [abs_mul, abs_of_pos hN0] at h2
    have h3 : |η| ≤ W / α * N := by
      refine le_trans hηle ?_
      have h4 : W / α / N ≤ W / α := div_le_self (by positivity) hN1
      exact le_trans h4 (le_mul_of_one_le_right (by positivity) hN1)
    nlinarith
  have hbound : |(z : ℝ)| ≤ (Q.D : ℝ) * V := by
    rw [hzR, abs_mul, abs_of_pos hDR, abs_mul]
    refine mul_le_mul_of_nonneg_left ?_ hDR.le
    have h1 := mul_le_mul hηle hu (abs_nonneg _) (by positivity)
    have h2 : W / α / N * ((W / α + |α - β|) * N) = V := by
      rw [hV]; field_simp
    linarith
  have hlt : |z| < (Z : ℤ) := by
    have : |(z : ℝ)| < (Z : ℝ) := lt_of_le_of_lt hbound hZ
    exact_mod_cast this
  rw [Finset.mem_Icc]
  exact ⟨(abs_lt.1 hlt).1.le, (abs_lt.1 hlt).2.le⟩

/-- Quadratic bases are separated. -/
theorem Quad.separated (Q : Quad) {p q : ℝ} (hp : 1 < p) (hq : 1 < q) (b K : ℝ) :
    {x : ℕ × ℕ | |(x.2 : ℝ) ^ 2 - Q.α ^ 2 * (x.1 : ℝ) ^ 2 - b|
      ≤ K * max ((p ^ (2 * x.1))⁻¹) ((q ^ (2 * x.2))⁻¹)}.Finite := by
  obtain ⟨c, hc, N0, hlow⟩ := Q.lower b
  set α := Q.α with hα
  have hα0 : 0 < α := Q.hpos
  have hp0 : 0 < p := lt_trans one_pos hp
  have hq0 : 0 < q := lt_trans one_pos hq
  set K' : ℝ := max K 0 with hK'
  have hK0 : 0 ≤ K' := le_max_right _ _
  -- the right side is at most `K'`
  have hR : ∀ N M : ℕ, K * max ((p ^ (2 * N))⁻¹) ((q ^ (2 * M))⁻¹) ≤ K' := by
    intro N M
    have h1 : max ((p ^ (2 * N))⁻¹) ((q ^ (2 * M))⁻¹) ≤ 1 :=
      max_le (inv_le_one_of_one_le₀ (one_le_pow₀ hp.le)) (inv_le_one_of_one_le₀ (one_le_pow₀ hq.le))
    have h2 : 0 ≤ max ((p ^ (2 * N))⁻¹) ((q ^ (2 * M))⁻¹) :=
      le_trans (by positivity) (le_max_left _ _)
    calc K * max ((p ^ (2 * N))⁻¹) ((q ^ (2 * M))⁻¹)
        ≤ K' * max ((p ^ (2 * N))⁻¹) ((q ^ (2 * M))⁻¹) :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) h2
      _ ≤ K' * 1 := mul_le_mul_of_nonneg_left h1 hK0
      _ = K' := mul_one _
  set W : ℝ := |b| + K' + 1 with hW
  -- a ratio below `1` that dominates both powers when `M` is comparable with `N`
  set r : ℝ := max ((p ^ (2 : ℕ))⁻¹) (q ^ (-α)) with hr
  have hr0 : 0 < r := lt_of_lt_of_le (by positivity) (le_max_left _ _)
  have hr1 : r < 1 := by
    refine max_lt ?_ ?_
    · exact inv_lt_one_of_one_lt₀ (one_lt_pow₀ hp two_ne_zero)
    · exact Real.rpow_lt_one_of_one_lt_of_neg hq (neg_lt_zero.2 hα0)
  have hlim : Tendsto (fun n : ℕ => (n : ℝ) ^ 2 * r ^ n) atTop (𝓝 0) :=
    tendsto_pow_const_mul_const_pow_of_abs_lt_one 2 (by rwa [abs_of_pos hr0])
  have hev : ∀ᶠ n : ℕ in atTop, K' * ((n : ℝ) ^ 2 * r ^ n) < min c 1 := by
    have h1 := hlim.const_mul K'
    rw [mul_zero] at h1
    exact h1.eventually_lt_const (lt_min hc one_pos)
  obtain ⟨n1, hn1⟩ := eventually_atTop.1 hev
  obtain ⟨n2, hn2⟩ := exists_nat_gt (4 * W / (3 * α ^ 2) + 1)
  set Nb : ℕ := max (max N0 n1) (max n2 1) with hNb
  obtain ⟨Mb, hMb⟩ := exists_nat_gt (α ^ 2 * (Nb : ℝ) ^ 2 + W + α * Nb + 1)
  -- it is enough that `N ≤ Nb`: then `M` is bounded too
  have hNle : ∀ N M : ℕ, |(M : ℝ) ^ 2 - α ^ 2 * (N : ℝ) ^ 2 - b|
      ≤ K * max ((p ^ (2 * N))⁻¹) ((q ^ (2 * M))⁻¹) → N ≤ Nb := by
    intro N M h
    by_contra hcon
    push Not at hcon
    have hN0 : N0 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hcon.le
    have hNn1 : n1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hcon.le
    have hNn2 : n2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hcon.le
    have hN1 : 1 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hcon.le
    have hNR1 : (1 : ℝ) ≤ N := by exact_mod_cast hN1
    have hNR : 4 * W / (3 * α ^ 2) + 1 < (N : ℝ) := lt_of_lt_of_le hn2 (by exact_mod_cast hNn2)
    -- `M ≥ α N / 2`
    have hMlow : α * N / 2 ≤ (M : ℝ) := by
      have h1 : |(M : ℝ) ^ 2 - α ^ 2 * (N : ℝ) ^ 2 - b| ≤ K' := le_trans h (hR N M)
      have h2 := (abs_le.1 h1).1
      have h3 : -|b| ≤ b := neg_abs_le b
      have h4 : α ^ 2 * (N : ℝ) ^ 2 - W ≤ (M : ℝ) ^ 2 := by rw [hW]; linarith
      have h5 : 4 * W ≤ 3 * α ^ 2 * N := by
        have h6 : 4 * W / (3 * α ^ 2) ≤ (N : ℝ) := by linarith
        rw [div_le_iff₀ (by positivity)] at h6
        linarith
      have h7 : (3 * α ^ 2 * N : ℝ) ≤ 3 * α ^ 2 * (N : ℝ) ^ 2 := by
        have : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        exact mul_le_mul_of_nonneg_left this (by positivity)
      have h8 : (α * N / 2) ^ 2 ≤ (M : ℝ) ^ 2 := by
        have h9 : (α * (N : ℝ) / 2) ^ 2 = α ^ 2 * (N : ℝ) ^ 2 / 4 := by ring
        rw [h9]; linarith
      exact (pow_le_pow_iff_left₀ (by positivity) (Nat.cast_nonneg _) two_ne_zero).1 h8
    have hmax : max ((p ^ (2 * N))⁻¹) ((q ^ (2 * M))⁻¹) ≤ r ^ N := by
      refine max_le ?_ ?_
      · rw [pow_mul, ← inv_pow]
        exact pow_le_pow_left₀ (by positivity) (le_max_left _ _) N
      · have h1 : (q ^ (2 * M))⁻¹ ≤ (q ^ (-α)) ^ N := by
          rw [← Real.rpow_natCast q (2 * M), ← Real.rpow_neg hq0.le,
            ← Real.rpow_natCast (q ^ (-α)) N, ← Real.rpow_mul hq0.le]
          refine Real.rpow_le_rpow_of_exponent_le hq.le ?_
          push_cast
          linarith
        exact le_trans h1 (pow_le_pow_left₀ (by positivity) (le_max_right _ _) N)
    have hsmall : K' * ((N : ℝ) ^ 2 * r ^ N) < min c 1 := hn1 N hNn1
    have hupper : |(M : ℝ) ^ 2 - α ^ 2 * (N : ℝ) ^ 2 - b| ≤ K' * r ^ N := by
      have h0 : 0 ≤ max ((p ^ (2 * N))⁻¹) ((q ^ (2 * M))⁻¹) :=
        le_trans (by positivity) (le_max_left _ _)
      exact le_trans h (le_trans (mul_le_mul_of_nonneg_right (le_max_left K 0) h0)
        (mul_le_mul_of_nonneg_left hmax hK0))
    have hsq1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := one_le_pow₀ hNR1
    have hKr : 0 ≤ K' * r ^ N := mul_nonneg hK0 (by positivity)
    have hprod : (K' * r ^ N) * (N : ℝ) ^ 2 < min c 1 := by
      have : (K' * r ^ N) * (N : ℝ) ^ 2 = K' * ((N : ℝ) ^ 2 * r ^ N) := by ring
      rw [this]; exact hsmall
    have hlt1 : |(M : ℝ) ^ 2 - α ^ 2 * (N : ℝ) ^ 2 - b| < 1 := by
      have h1 : K' * r ^ N ≤ (K' * r ^ N) * (N : ℝ) ^ 2 := le_mul_of_one_le_right hKr hsq1
      exact lt_of_le_of_lt hupper (lt_of_le_of_lt h1 (lt_of_lt_of_le hprod (min_le_right _ _)))
    have hl := hlow N M hN0 hlt1
    rw [div_le_iff₀ (by positivity)] at hl
    have h2 : c ≤ (K' * r ^ N) * (N : ℝ) ^ 2 :=
      le_trans hl (mul_le_mul_of_nonneg_right hupper (sq_nonneg _))
    exact absurd (lt_of_le_of_lt h2 (lt_of_lt_of_le hprod (min_le_left _ _))) (lt_irrefl _)
  refine Set.Finite.subset ((Set.finite_Iic Nb).prod (Set.finite_Iic Mb)) ?_
  rintro ⟨N, M⟩ h
  have hN := hNle N M h
  refine Set.mem_prod.2 ⟨hN, ?_⟩
  show M ≤ Mb
  by_contra hcon
  push Not at hcon
  have hMR : α ^ 2 * (Nb : ℝ) ^ 2 + W + α * Nb + 1 < (M : ℝ) := lt_trans hMb (by exact_mod_cast hcon)
  have h1 : |(M : ℝ) ^ 2 - α ^ 2 * (N : ℝ) ^ 2 - b| ≤ K' := le_trans h (hR N M)
  have h2 := (abs_le.1 h1).2
  have hNR : (N : ℝ) ≤ Nb := by exact_mod_cast hN
  have h3 : α ^ 2 * (N : ℝ) ^ 2 ≤ α ^ 2 * (Nb : ℝ) ^ 2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hNR 2) (sq_nonneg _)
  have h4 : 0 ≤ α ^ 2 * (Nb : ℝ) ^ 2 := by positivity
  have h5 : 0 ≤ α * (Nb : ℝ) := mul_nonneg hα0.le (Nat.cast_nonneg _)
  have h6 : 0 ≤ W := by rw [hW]; positivity
  have hM1 : (1 : ℝ) ≤ M := by linarith
  have h7 : (M : ℝ) ≤ (M : ℝ) ^ 2 := by nlinarith
  have h8 : b ≤ |b| := le_abs_self b
  have h9 : W = |b| + K' + 1 := hW
  linarith

/-- The example `α = 1 + √2`. -/
noncomputable def Quad.example : Quad where
  α := 1 + Real.sqrt 2
  β := 1 - Real.sqrt 2
  D := 1
  A := 2
  B := -1
  hD := one_pos
  hA := by push_cast; ring
  hB := by
    have h : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    push_cast; nlinarith [h]
  hne := by
    have h : 0 < Real.sqrt 2 := by positivity
    intro hc; linarith
  hsum := by
    intro hc; linarith
  hpos := by positivity
  hirr := by
    have := irrational_sqrt_two.ratCast_add 1
    simpa using this

end PVGFour

#print axioms PVGFour.Quad.separated
