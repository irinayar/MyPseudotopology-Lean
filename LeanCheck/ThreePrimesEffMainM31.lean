import LeanCheck.ThreePrimesEffWindowM30
import LeanCheck.ThreePrimesMainM28

/-!
# An effective form of diagonal density, second part: the choice of scale and the theorem

Formalises Sections 7.3, 7.4, 7.6 and 7.7 of the article.

Contents: the drop lemma (`drop`), the count at a good height (`good_count`), the count at some
height in every range (`scale`) and the theorem (`effective_density`).

The hypotheses of the theorem are `TwoLogForms`, `TwoTermSeparation` (as in M28) and
`QuadForms` (Lemma 7.2 of the article, a consequence of Fel'dman's theorem, not formalised).
Lean states only the existence of the constants; it does not state that they are computable.
-/

namespace ThreePrimesEffMainM31

open Real Filter Topology ThreePrimesCountsM18 ThreePrimesLinesM19 ThreePrimesIndepM20
open ThreePrimesRelationM21 ThreePrimesEffLocalM29 ThreePrimesEffWindowM30 Finset
open ThreePrimesShiftsM23 (Buffered exists_buffered)
open ThreePrimesStepM27 (NB count_relation realised_count)
open ThreePrimesMainM28 (TwoLogForms TwoTermSeparation mkLogs)

variable (P : Logs)

/-! ### Section 7.3: the alternative -/

/-- Dirichlet's argument in two variables. -/
lemma dirichlet2 (T : ℕ) (hT : 1 ≤ T) :
    ∃ η ∈ box (3 * T), |pairing P η| ≤ 1 / (T:ℝ) ^ 2 := by
  classical
  have hTr : (1:ℝ) ≤ T := by exact_mod_cast hT
  have hT2 : (0:ℝ) < (T:ℝ) ^ 2 := pow_pos (lt_of_lt_of_le one_pos hTr) 2
  set f : ℕ × ℕ → ℕ := fun p =>
    ⌊(T:ℝ) ^ 2 * Int.fract ((p.1:ℝ) * alpha P 1 + p.2 * alpha P 2)⌋₊ with hf
  have hmaps : ∀ p ∈ Finset.range (T + 1) ×ˢ Finset.range (T + 1), f p ∈ Finset.range (T ^ 2) := by
    intro p _
    rw [Finset.mem_range]
    simp only [hf]
    have h1 := Int.fract_lt_one ((p.1:ℝ) * alpha P 1 + p.2 * alpha P 2)
    have h2 := Int.fract_nonneg ((p.1:ℝ) * alpha P 1 + p.2 * alpha P 2)
    rw [Nat.floor_lt (mul_nonneg hT2.le h2)]
    push_cast
    exact mul_lt_of_lt_one_right hT2 h1
  have hcard : (Finset.range (T ^ 2)).card < (Finset.range (T + 1) ×ˢ Finset.range (T + 1)).card := by
    rw [Finset.card_product, Finset.card_range, Finset.card_range, sq]
    exact Nat.mul_lt_mul'' (Nat.lt_succ_self T) (Nat.lt_succ_self T)
  obtain ⟨p, hp, q, hq, hpq, hfpq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp hq
  set x : ℝ := (p.1:ℝ) * alpha P 1 + p.2 * alpha P 2 with hx
  set y : ℝ := (q.1:ℝ) * alpha P 1 + q.2 * alpha P 2 with hy
  have hclose : |Int.fract x - Int.fract y| ≤ 1 / (T:ℝ) ^ 2 := by
    have a := Nat.floor_le (mul_nonneg hT2.le (Int.fract_nonneg x))
    have b := Nat.lt_floor_add_one ((T:ℝ) ^ 2 * Int.fract x)
    have c := Nat.floor_le (mul_nonneg hT2.le (Int.fract_nonneg y))
    have d := Nat.lt_floor_add_one ((T:ℝ) ^ 2 * Int.fract y)
    have e : ⌊(T:ℝ) ^ 2 * Int.fract x⌋₊ = ⌊(T:ℝ) ^ 2 * Int.fract y⌋₊ := hfpq
    rw [e] at a b
    have h1 : |(T:ℝ) ^ 2 * (Int.fract x - Int.fract y)| ≤ 1 := by
      rw [mul_sub, abs_le]
      exact ⟨by linarith, by linarith⟩
    rw [abs_mul, abs_of_pos hT2] at h1
    rw [le_div_iff₀ hT2, mul_comm]
    exact h1
  set d1 : ℤ := (p.1:ℤ) - q.1 with hd1
  set d2 : ℤ := (p.2:ℤ) - q.2 with hd2
  set n : ℤ := ⌊x⌋ - ⌊y⌋ with hn
  have hval : pairing P (-n, d1, d2) = Int.fract x - Int.fract y := by
    unfold pairing Int.fract
    simp only [hn, hd1, hd2, hx, hy]
    push_cast
    ring
  have hb1 : |d1| ≤ (T:ℤ) := by
    rw [abs_le]; omega
  have hb2 : |d2| ≤ (T:ℤ) := by
    rw [abs_le]; omega
  have hbn : |n| ≤ 3 * (T:ℤ) := by
    have h1 : |(d1:ℝ) * alpha P 1| ≤ T := by
      rw [abs_mul, abs_of_pos (alpha_pos P 1)]
      have h : |(d1:ℝ)| ≤ T := by exact_mod_cast hb1
      exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (alpha_le_one P 1)) h
    have h2 : |(d2:ℝ) * alpha P 2| ≤ T := by
      rw [abs_mul, abs_of_pos (alpha_pos P 2)]
      have h : |(d2:ℝ)| ≤ T := by exact_mod_cast hb2
      exact le_trans (mul_le_of_le_one_right (abs_nonneg _) (alpha_le_one P 2)) h
    have h3 : |Int.fract x - Int.fract y| ≤ 1 := by
      refine le_trans hclose ?_
      rw [div_le_one hT2]; exact one_le_pow₀ hTr
    have e : (n:ℝ) = (d1:ℝ) * alpha P 1 + (d2:ℝ) * alpha P 2 - (Int.fract x - Int.fract y) := by
      unfold Int.fract
      simp only [hn, hd1, hd2, hx, hy]
      push_cast
      ring
    have h4 : |(n:ℝ)| ≤ 3 * T := by
      rw [e]
      refine le_trans (abs_sub _ _) (le_trans (add_le_add (abs_add_le _ _) le_rfl) ?_)
      linarith
    exact_mod_cast h4
  have hne : (-n, d1, d2) ≠ ((0, 0, 0) : ℤ × ℤ × ℤ) := by
    intro h
    simp only [Prod.mk.injEq] at h
    apply hpq
    exact Prod.ext (by omega) (by omega)
  refine ⟨(-n, d1, d2), mem_box.mpr ⟨hne, ?_, ?_, ?_⟩, ?_⟩
  · show |-n| ≤ ((3 * T : ℕ) : ℤ)
    rw [abs_neg]; exact_mod_cast hbn
  · show |d1| ≤ ((3 * T : ℕ) : ℤ)
    refine le_trans hb1 ?_
    exact_mod_cast (show T ≤ 3 * T by omega)
  · show |d2| ≤ ((3 * T : ℕ) : ℤ)
    refine le_trans hb2 ?_
    exact_mod_cast (show T ≤ 3 * T by omega)
  · rw [hval]; exact hclose

set_option maxHeartbeats 1000000 in
/-- The argument of Lemma 6.19 of the article at a place where the minimum drops. -/
lemma cross_step {c1 : ℝ} (hc1 : 0 < c1) {K : ℕ}
    (hirr : ∀ i j : ℤ, j ≠ 0 → ∀ H : ℝ, 1 ≤ H → |(i : ℝ)| ≤ H → |(j : ℝ)| ≤ H →
      c1 / H ^ (2 * K + 1) ≤ |(j : ℝ) * alpha P 1 - i|)
    (T : ℕ) (hT2 : 2 ≤ T) (η η' : ℤ × ℤ × ℤ) (hηm : η ∈ box (T - 1)) (hη'm : η' ∈ box T)
    (hlt : |pairing P η'| < |pairing P η|)
    (hmin : ∀ x ∈ box (T - 1), |pairing P η| ≤ |pairing P x|) (hpos : 0 < |pairing P η|) :
    min (1 / 2) (c1 / 2 ^ (2 * K + 1 + 1)) / 2 ^ (2 * (2 * K + 1) + 1)
      / ((T - 1 : ℕ) : ℝ) ^ (2 * (2 * K + 1) + 1) ≤ |pairing P η| := by
  set k0 : ℕ := 2 * K + 1 with hk0
  set J : ℕ := 2 * k0 + 1 with hJ
  set c : ℝ := min (1 / 2) (c1 / 2 ^ (k0 + 1)) / 2 ^ J with hc
  set δ : ℝ := |pairing P η| with hδ
  have hηb := mem_box.mp hηm
  have hη'b := mem_box.mp hη'm
  have hδpos : 0 < δ := hpos
  have hδη : |pairing P η| = δ := rfl
  have hTm : 1 ≤ T - 1 := by omega
  have hT1 : 1 ≤ T := le_trans one_le_two hT2
  have hTr : (2:ℝ) ≤ (T:ℝ) := by exact_mod_cast hT2
  have hTpos : (0:ℝ) < (T:ℝ) := by linarith
  have hbound : ∀ x : ℤ, |x| ≤ (T:ℤ) → |(x:ℝ)| ≤ T := fun x hx => by exact_mod_cast hx
  have hTc : ((T - 1 : ℕ) : ℤ) ≤ T := by exact_mod_cast Nat.sub_le T 1
  have hδ'lt : |pairing P η'| < δ := hlt
  -- the two minimisers are not parallel
  set π1 : ℤ := η.2.1 * η'.2.2 - η.2.2 * η'.2.1 with hπ1
  set π2 : ℤ := η.2.2 * η'.1 - η.1 * η'.2.2 with hπ2
  set π3 : ℤ := η.1 * η'.2.1 - η.2.1 * η'.1 with hπ3
  have hnp : ¬ (π1 = 0 ∧ π2 = 0 ∧ π3 = 0) := by
    rintro ⟨z1, z2, z3⟩
    have c1 : η.2.1 * η'.2.2 = η.2.2 * η'.2.1 := sub_eq_zero.mp z1
    have c2 : η.2.2 * η'.1 = η.1 * η'.2.2 := sub_eq_zero.mp z2
    have c3 : η.1 * η'.2.1 = η.2.1 * η'.1 := sub_eq_zero.mp z3
    -- a nonzero component of the first vector
    have key : ∃ e e' : ℤ, e ≠ 0 ∧ e * η'.1 = e' * η.1 ∧ e * η'.2.1 = e' * η.2.1 ∧
        e * η'.2.2 = e' * η.2.2 ∧ (|e'| < |e| → |η'.1| ≤ |η.1| ∧ |η'.2.1| ≤ |η.2.1| ∧
          |η'.2.2| ≤ |η.2.2|) := by
      have scale : ∀ e e' x y : ℤ, e ≠ 0 → e * y = e' * x → |e'| < |e| → |y| ≤ |x| := by
        intro e e' x y he h hlt
        have h1 : |e| * |y| = |e'| * |x| := by rw [← abs_mul, ← abs_mul, h]
        have h2 : |e'| * |x| ≤ |e| * |x| := mul_le_mul_of_nonneg_right hlt.le (abs_nonneg _)
        exact le_of_mul_le_mul_left (h1.le.trans h2) (abs_pos.mpr he)
      have pack : ∀ e e' : ℤ, e ≠ 0 → e * η'.1 = e' * η.1 → e * η'.2.1 = e' * η.2.1 →
          e * η'.2.2 = e' * η.2.2 → ∃ e e' : ℤ, e ≠ 0 ∧ e * η'.1 = e' * η.1 ∧
            e * η'.2.1 = e' * η.2.1 ∧ e * η'.2.2 = e' * η.2.2 ∧ (|e'| < |e| →
              |η'.1| ≤ |η.1| ∧ |η'.2.1| ≤ |η.2.1| ∧ |η'.2.2| ≤ |η.2.2|) :=
        fun e e' he h1 h2 h3 => ⟨e, e', he, h1, h2, h3, fun hlt =>
          ⟨scale e e' _ _ he h1 hlt, scale e e' _ _ he h2 hlt, scale e e' _ _ he h3 hlt⟩⟩
      by_cases h1 : η.1 ≠ 0
      · exact pack η.1 η'.1 h1 (by ring) (by linear_combination c3) (by linear_combination -c2)
      by_cases h2 : η.2.1 ≠ 0
      · exact pack η.2.1 η'.2.1 h2 (by linear_combination -c3) (by ring) (by linear_combination c1)
      by_cases h3 : η.2.2 ≠ 0
      · exact pack η.2.2 η'.2.2 h3 (by linear_combination c2) (by linear_combination -c1) (by ring)
      exact absurd (Prod.ext (not_not.mp h1) (Prod.ext (not_not.mp h2) (not_not.mp h3))) hηb.1
    obtain ⟨e, e', he, s1, s2, s3, hsmall⟩ := key
    have her : (e:ℝ) ≠ 0 := by exact_mod_cast he
    have hp : (e:ℝ) * pairing P η' = (e':ℝ) * pairing P η := by
      have r1 : (e:ℝ) * η'.1 = e' * η.1 := by exact_mod_cast s1
      have r2 : (e:ℝ) * η'.2.1 = e' * η.2.1 := by exact_mod_cast s2
      have r3 : (e:ℝ) * η'.2.2 = e' * η.2.2 := by exact_mod_cast s3
      unfold pairing
      linear_combination r1 + alpha P 1 * r2 + alpha P 2 * r3
    have habs : |(e:ℝ)| * |pairing P η'| = |(e':ℝ)| * δ := by
      rw [← hδη, ← abs_mul, ← abs_mul, hp]
    by_cases hlt : |e'| < |e|
    · obtain ⟨a1, a2, a3⟩ := hsmall hlt
      have hmem : η' ∈ box (T - 1) := mem_box.mpr
        ⟨hη'b.1, le_trans a1 hηb.2.1, le_trans a2 hηb.2.2.1, le_trans a3 hηb.2.2.2⟩
      have h := hmin _ hmem
      exact absurd hδ'lt (not_lt.mpr h)
    · have h1 : |(e:ℝ)| ≤ |(e':ℝ)| := by exact_mod_cast not_lt.mp hlt
      have h2 : |(e:ℝ)| * δ ≤ |(e':ℝ)| * δ := mul_le_mul_of_nonneg_right h1 hδpos.le
      have h3 : |(e:ℝ)| * |pairing P η'| < |(e:ℝ)| * δ :=
        mul_lt_mul_of_pos_left hδ'lt (abs_pos.mpr her)
      linarith
  -- the cross product is small in two coordinates
  have i2 : (π2:ℝ) - alpha P 1 * π1
      = (η.2.2 : ℝ) * pairing P η' - (η'.2.2 : ℝ) * pairing P η := by
    rw [hπ1, hπ2]; unfold pairing; push_cast; ring
  have i3 : (π3:ℝ) - alpha P 2 * π1
      = (η'.2.1 : ℝ) * pairing P η - (η.2.1 : ℝ) * pairing P η' := by
    rw [hπ1, hπ3]; unfold pairing; push_cast; ring
  have hηT : |η.1| ≤ (T:ℤ) ∧ |η.2.1| ≤ (T:ℤ) ∧ |η.2.2| ≤ (T:ℤ) :=
    ⟨le_trans hηb.2.1 hTc, le_trans hηb.2.2.1 hTc, le_trans hηb.2.2.2 hTc⟩
  have two : ∀ (x y : ℤ) (u v : ℝ), |x| ≤ (T:ℤ) → |y| ≤ (T:ℤ) → |u| ≤ δ → |v| ≤ δ →
      |(x:ℝ) * u - (y:ℝ) * v| ≤ 2 * T * δ := by
    intro x y u v hx hy hu hv
    have h1 : |(x:ℝ) * u| ≤ T * δ := by
      rw [abs_mul]; exact mul_le_mul (hbound x hx) hu (abs_nonneg _) hTpos.le
    have h2 : |(y:ℝ) * v| ≤ T * δ := by
      rw [abs_mul]; exact mul_le_mul (hbound y hy) hv (abs_nonneg _) hTpos.le
    refine le_trans (abs_sub _ _) ?_
    linarith
  have b2 : |(π2:ℝ) - alpha P 1 * π1| ≤ 2 * T * δ := by
    rw [i2]; exact two _ _ _ _ hηT.2.2 hη'b.2.2.2 hδ'lt.le hδη.le
  have b3 : |(π3:ℝ) - alpha P 2 * π1| ≤ 2 * T * δ := by
    rw [i3]; exact two _ _ _ _ hη'b.2.2.1 hηT.2.1 hδη.le hδ'lt.le
  have hprod : ∀ x y z w : ℤ, |x| ≤ (T:ℤ) → |y| ≤ (T:ℤ) → |z| ≤ (T:ℤ) → |w| ≤ (T:ℤ) →
      |((x * y - z * w : ℤ) : ℝ)| ≤ 2 * (T:ℝ) ^ 2 := by
    intro x y z w hx hy hz hw
    push_cast
    have h1 : |(x:ℝ) * y| ≤ T * T := by
      rw [abs_mul]; exact mul_le_mul (hbound x hx) (hbound y hy) (abs_nonneg _) hTpos.le
    have h2 : |(z:ℝ) * w| ≤ T * T := by
      rw [abs_mul]; exact mul_le_mul (hbound z hz) (hbound w hw) (abs_nonneg _) hTpos.le
    refine le_trans (abs_sub _ _) ?_
    rw [sq]; linarith
  set m0 : ℝ := min (1 / 2) (c1 / 2 ^ (k0 + 1)) with hm0
  have hm0pos : 0 < m0 := lt_min (by norm_num) (div_pos hc1 (by positivity))
  have hT1r : (1:ℝ) ≤ (T:ℝ) := le_trans one_le_two hTr
  have hmain : m0 ≤ δ * (T:ℝ) ^ J := by
    by_cases h1 : π1 = 0
    · have h2 : 1 ≤ 2 * (T:ℝ) * δ := by
        have z0 : (π1 : ℝ) = 0 := by exact_mod_cast h1
        have int1 : ∀ x : ℤ, x ≠ 0 → |(x:ℝ) - alpha P 1 * π1| ≤ 2 * T * δ →
            1 ≤ 2 * (T:ℝ) * δ := by
          intro x hx h
          rw [z0, mul_zero, sub_zero] at h
          exact le_trans (by exact_mod_cast Int.one_le_abs hx) h
        by_cases h2 : π2 ≠ 0
        · exact int1 π2 h2 b2
        have h3 : π3 ≠ 0 := fun h3 => hnp ⟨h1, not_not.mp h2, h3⟩
        have h := b3
        rw [z0, mul_zero, sub_zero] at h
        exact le_trans (by exact_mod_cast Int.one_le_abs h3) h
      have h3 : (T:ℝ) ≤ (T:ℝ) ^ J := le_self_pow₀ hT1r (by omega)
      have h4 := mul_le_mul_of_nonneg_left h3 hδpos.le
      have h5 : m0 ≤ 1 / 2 := min_le_left _ _
      linarith
    · have hH : (1:ℝ) ≤ 2 * (T:ℝ) ^ 2 := by
        have : (1:ℝ) ≤ (T:ℝ) ^ 2 := one_le_pow₀ hT1r
        linarith
      have h := hirr π2 π1 h1 (2 * (T:ℝ) ^ 2) hH
        (hprod _ _ _ _ hηT.2.2 hη'b.2.1 hηT.1 hη'b.2.2.2)
        (hprod _ _ _ _ hηT.2.1 hη'b.2.2.2 hηT.2.2 hη'b.2.2.1)
      rw [abs_sub_comm, mul_comm (π1:ℝ)] at h
      have h2 := le_trans h b2
      rw [div_le_iff₀ (pow_pos (lt_of_lt_of_le one_pos hH) _)] at h2
      have e : 2 * (T:ℝ) * δ * (2 * (T:ℝ) ^ 2) ^ k0 = 2 ^ (k0 + 1) * (δ * (T:ℝ) ^ J) := by
        rw [hJ, mul_pow, ← pow_mul, pow_succ (2:ℝ) k0, pow_succ (T:ℝ) (2 * k0)]; ring
      rw [e] at h2
      refine le_trans (min_le_right _ _) ?_
      rw [div_le_iff₀ (by positivity), mul_comm (δ * (T:ℝ) ^ J)]
      exact h2
  have hHr : (1:ℝ) ≤ ((T - 1 : ℕ) : ℝ) := by exact_mod_cast hTm
  have hTH : (T:ℝ) ≤ 2 * ((T - 1 : ℕ) : ℝ) := by
    have : T ≤ 2 * (T - 1) := by omega
    exact_mod_cast this
  rw [div_le_iff₀ (pow_pos (lt_of_lt_of_le one_pos hHr) _)]
  have h1 : (T:ℝ) ^ J ≤ 2 ^ J * ((T - 1 : ℕ) : ℝ) ^ J := by
    rw [← mul_pow]; exact pow_le_pow_left₀ hTpos.le hTH J
  have h2 : m0 ≤ δ * (2 ^ J * ((T - 1 : ℕ) : ℝ) ^ J) :=
    le_trans hmain (mul_le_mul_of_nonneg_left h1 hδpos.le)
  rw [hc, div_le_iff₀ (by positivity)]
  have e : δ * ((T - 1 : ℕ) : ℝ) ^ J * 2 ^ J = δ * (2 ^ J * ((T - 1 : ℕ) : ℝ) ^ J) := by ring
  rw [e]; exact h2


/-- Lemma 7.3: from a height `H0` with a non-zero minimum one reaches a good height. -/
theorem drop : ∃ c : ℝ, 0 < c ∧ ∃ J : ℕ, 2 ≤ J ∧ ∀ H0 : ℕ, 1 ≤ H0 → ∀ η0 ∈ box H0,
    (∀ x ∈ box H0, |pairing P η0| ≤ |pairing P x|) → 0 < |pairing P η0| →
    ∃ H : ℕ, H0 ≤ H ∧ (H:ℝ) ≤ 3 * (sqrt |pairing P η0|)⁻¹ + 3 ∧
      (∀ η ∈ box H, |pairing P η0| ≤ |pairing P η|) ∧
      c / (H:ℝ) ^ J ≤ |pairing P η0| := by
  obtain ⟨c1, hc1, K, hirr⟩ := alpha_irrational_bound P
  set c : ℝ := min (1 / 2) (c1 / 2 ^ (2 * K + 1 + 1)) / 2 ^ (2 * (2 * K + 1) + 1) with hc
  have hcpos : 0 < c := by
    rw [hc]
    exact div_pos (lt_min (by norm_num) (div_pos hc1 (by positivity))) (by positivity)
  refine ⟨c, hcpos, 2 * (2 * K + 1) + 1, by omega, fun H0 hH0 η0 hη0 hmin0 hpos => ?_⟩
  classical
  set δ0 : ℝ := |pairing P η0| with hδ0
  set T : ℕ := ⌊(sqrt δ0)⁻¹⌋₊ + 1 with hT
  have hsq : 0 < sqrt δ0 := sqrt_pos.mpr hpos
  have hT1 : 1 ≤ T := by omega
  have hTr : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hTlow : (sqrt δ0)⁻¹ < T := by
    rw [hT]; push_cast; exact Nat.lt_floor_add_one _
  have hTup : (T:ℝ) ≤ (sqrt δ0)⁻¹ + 1 := by
    rw [hT]; push_cast
    have := Nat.floor_le (inv_nonneg.mpr (sqrt_nonneg δ0))
    linarith
  have hsmall : 1 / (T:ℝ) ^ 2 < δ0 := by
    have h1 : 1 < sqrt δ0 * T := by
      have h2 := mul_lt_mul_of_pos_left hTlow hsq
      rwa [mul_inv_cancel₀ hsq.ne'] at h2
    have h3 := one_lt_pow₀ h1 two_ne_zero
    rw [mul_pow, sq_sqrt hpos.le] at h3
    rw [div_lt_iff₀ (pow_pos hTr 2)]; exact h3
  set Pdrop : ℕ → Prop := fun H => ∃ η ∈ box H, |pairing P η| < δ0 with hPdrop
  have hex : ∃ H, Pdrop H := by
    obtain ⟨η, hη, h⟩ := dirichlet2 P T hT1
    exact ⟨3 * T, η, hη, lt_of_le_of_lt h hsmall⟩
  set H1 : ℕ := Nat.find hex with hH1
  have hH1s : Pdrop H1 := Nat.find_spec hex
  have hmono : ∀ H H' : ℕ, H ≤ H' → ∀ η ∈ box H, η ∈ box H' := by
    intro H H' h η hη
    have h1 := mem_box.mp hη
    have hc' : (H:ℤ) ≤ H' := by exact_mod_cast h
    exact mem_box.mpr
      ⟨h1.1, le_trans h1.2.1 hc', le_trans h1.2.2.1 hc', le_trans h1.2.2.2 hc'⟩
  have hH1H0 : H0 < H1 := by
    by_contra h
    rw [not_lt] at h
    obtain ⟨η, hη, h2⟩ := hH1s
    exact absurd h2 (not_lt.mpr (hmin0 η (hmono _ _ h η hη)))
  have hH1T : H1 ≤ 3 * T := by
    refine Nat.find_min' hex ?_
    obtain ⟨η, hη, h⟩ := dirichlet2 P T hT1
    exact ⟨η, hη, lt_of_le_of_lt h hsmall⟩
  set H : ℕ := H1 - 1 with hH
  have hH0H : H0 ≤ H := by omega
  have hall : ∀ x ∈ box H, δ0 ≤ |pairing P x| := by
    intro x hx
    by_contra h
    rw [not_le] at h
    exact Nat.find_min hex (show H < Nat.find hex by omega) ⟨x, hx, h⟩
  refine ⟨H, hH0H, ?_, hall, ?_⟩
  · have h1 : (H:ℝ) + 1 ≤ 3 * T := by
      exact_mod_cast (show H + 1 ≤ 3 * T by omega)
    linarith
  obtain ⟨η', hη', h'⟩ := hH1s
  have h := cross_step P hc1 hirr H1 (by omega) η0 η' (hmono _ _ hH0H η0 hη0) hη' h'
    (fun x hx => hall x hx) hpos
  exact h

/-! ### Lemma 7.4 of the article: the count at a good height -/

set_option maxHeartbeats 2000000 in
theorem good_count (B : ℕ) (c : ℝ) (hc : 0 < c) (J : ℕ) (hJ2 : 2 ≤ J) :
    ∃ T c2 c3 : ℕ, ∀ Pw : ℕ, 2 * J ≤ Pw → ∀ᶠ H : ℕ in atTop,
      (∀ η ∈ box H, c / (H : ℝ) ^ J ≤ |pairing P η|) → ∀ S : Finset (Fin 3 → ℕ),
        (∀ z ∈ S, Late T z ∧ Small P B z ∧ z 0 ≤ H ^ Pw) →
          (S.card : ℝ) ≤ c2 * J * log H + c3 * Pw := by
  obtain ⟨T1, C, hC, hlev⟩ := levels P B
  obtain ⟨T2, -, hray⟩ := on_ray P B
  obtain ⟨T3, M3, hpre⟩ := prefix_bound P B
  set cB : ℝ := C + 1 with hcB
  have hcBpos : 0 < cB := by linarith
  set MB : ℕ := 4 * B * (2 * B + 1) ^ 2 with hMB
  refine ⟨max T1 (max T2 (max T3 1)), 4 * M3, 4 * MB, fun Pw hPw => ?_⟩
  have hPw1 : 1 ≤ Pw := by omega
  have hPr : (1:ℝ) ≤ Pw := by exact_mod_cast hPw1
  have hev1 : ∀ᶠ x : ℝ in atTop, cB * log x ≤ x := by
    have h := log_pow_small 1 (ε := 1 / cB) (by positivity)
    filter_upwards [h, eventually_ge_atTop (1:ℝ)] with x hx hx1
    rw [pow_one] at hx
    have h1 : log x ≤ log (2 * x) := log_le_log (by linarith) (by linarith)
    have h2 := mul_le_mul_of_nonneg_left (le_trans h1 hx) hcBpos.le
    have e : cB * (1 / cB * x) = x := by field_simp
    rwa [e] at h2
  obtain ⟨x1, hx1⟩ := eventually_atTop.mp hev1
  have hev : ∀ᶠ x : ℝ in atTop, x1 ≤ x ∧ 1 ≤ x ∧ 2 ≤ log x ∧
      16 * cB * Pw * log x ≤ sqrt x ∧ 2 * cB ^ 2 * Pw ^ 2 * log x ^ 2 < c * x := by
    have h2 : ∀ᶠ x : ℝ in atTop, 2 ≤ log x := tendsto_log_atTop.eventually (eventually_ge_atTop _)
    have h3 := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).def
      (c := 1 / (16 * cB * Pw)) (by positivity)
    have h4 := log_pow_small 2 (ε := c / (4 * cB ^ 2 * Pw ^ 2)) (div_pos hc (by positivity))
    filter_upwards [eventually_ge_atTop x1, eventually_ge_atTop (1:ℝ), h2, h3, h4]
      with x a1 a2 a3 a4 a5
    have hx0 : 0 < x := lt_of_lt_of_le one_pos a2
    have hlog : 0 ≤ log x := le_trans (by norm_num) a3
    refine ⟨a1, a2, a3, ?_, ?_⟩
    · rw [norm_of_nonneg hlog, norm_of_nonneg (rpow_nonneg hx0.le _), ← sqrt_eq_rpow,
        one_div_mul_eq_div, le_div_iff₀ (by positivity), mul_comm] at a4
      exact a4
    · have h5 : log x ^ 2 ≤ log (2 * x) ^ 2 :=
        pow_le_pow_left₀ hlog (log_le_log hx0 (by linarith)) 2
      have h6 := mul_le_mul_of_nonneg_left (le_trans h5 a5)
        (show 0 ≤ 2 * cB ^ 2 * (Pw:ℝ) ^ 2 by positivity)
      have hPne : (Pw:ℝ) ≠ 0 := by positivity
      have e : 2 * cB ^ 2 * (Pw:ℝ) ^ 2 * (c / (4 * cB ^ 2 * Pw ^ 2) * x) = c * x / 2 := by
        field_simp; ring
      rw [e] at h6
      have : 0 < c * x := mul_pos hc hx0
      linarith
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hev] with H hH hHbox S hS
  obtain ⟨a1, a2, a3, a4, a5⟩ := hH
  have hHpos : (0:ℝ) < H := lt_of_lt_of_le one_pos a2
  set L : ℝ := log H with hL
  have hL0 : 0 < L := lt_of_lt_of_le two_pos a3
  set n0 : ℕ := H ^ J with hn0
  have hn0r : (n0:ℝ) = (H:ℝ) ^ J := by rw [hn0]; push_cast; rfl
  have hn0H : (H:ℝ) ≤ n0 := by
    rw [hn0r]; exact le_self_pow₀ a2 (by omega)
  have hn0pos : (0:ℝ) < n0 := lt_of_lt_of_le hHpos hn0H
  set LN : ℝ := Pw * L with hLN
  have hLN0 : 0 < LN := by rw [hLN]; positivity
  set Λ : ℝ := (H:ℝ) / (16 * cB * LN) with hΛ
  have hden : 0 < 16 * cB * LN := by positivity
  have hsqrtH : 0 < sqrt H := sqrt_pos.mpr hHpos
  have hΛsq : sqrt H ≤ Λ := by
    rw [hΛ, le_div_iff₀ hden]
    have e : 16 * cB * LN = 16 * cB * Pw * L := by rw [hLN]; ring
    have h1 := mul_le_mul_of_nonneg_left a4 hsqrtH.le
    rw [mul_self_sqrt hHpos.le] at h1
    rwa [e]
  have hΛpos : 0 < Λ := lt_of_lt_of_le hsqrtH hΛsq
  have hlogΛ : L / 2 ≤ log Λ := by
    have h1 := log_le_log hsqrtH hΛsq
    rwa [log_sqrt hHpos.le] at h1
  have hlogΛpos : 0 < log Λ := lt_of_lt_of_le (by positivity) hlogΛ
  have hlogN : ∀ z ∈ S, (0:ℝ) < z 0 → log (z 0) ≤ LN := by
    intro z hz hz0
    have h1 : (z 0 : ℝ) ≤ (H:ℝ) ^ Pw := by exact_mod_cast (hS z hz).2.2
    have h2 := log_le_log hz0 h1
    rwa [log_pow] at h2
  have hlate : ∀ z ∈ S, Late T1 z ∧ Late T2 z ∧ Late T3 z ∧ Late 1 z := by
    intro z hz
    have h := (hS z hz).1
    exact ⟨fun i => le_trans (le_max_left _ _) (h i),
      fun i => le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (h i),
      fun i => le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _)) (h i),
      fun i => le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
        (le_max_right _ _)) (h i)⟩
  set S1 := S.filter (fun z => z 0 < n0) with hS1
  set S2 := S.filter (fun z => ¬ z 0 < n0) with hS2
  have hsplit : S1.card + S2.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun z => z 0 < n0)
  have hb1 : (S1.card : ℝ) ≤ (4 * M3 : ℕ) * J * L := by
    have h := hpre n0 S1 (fun z hz => by
      rw [hS1, Finset.mem_filter] at hz
      exact ⟨(hlate z hz.1).2.2.1, (hS z hz.1).2.1, hz.2.le⟩)
    have hlog2 : ((Nat.log 2 n0 : ℕ) : ℝ) ≤ 2 * J * L := by
      have hn00 : n0 ≠ 0 := by
        intro h0; rw [h0] at hn0pos; simp at hn0pos
      have h1 : (2:ℝ) ^ (Nat.log 2 n0) ≤ (n0:ℝ) := by exact_mod_cast Nat.pow_log_le_self 2 hn00
      have h2 := log_le_log (by positivity) h1
      rw [log_pow, hn0r, log_pow, ← hL] at h2
      have h3 := log_two_gt_d9
      have h4 : ((Nat.log 2 n0 : ℕ) : ℝ) * 0.5 ≤ (Nat.log 2 n0 : ℕ) * log 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
      linarith
    have h5 : (S1.card : ℝ) ≤ M3 * ((Nat.log 2 n0 : ℕ) + 1) := by exact_mod_cast h
    refine le_trans h5 ?_
    have hJL : 1 ≤ (J:ℝ) * L := by
      have : (2:ℝ) ≤ J := by exact_mod_cast hJ2
      exact one_le_mul_of_one_le_of_one_le (by linarith) (by linarith)
    push_cast
    have e : 4 * (M3:ℝ) * J * L = M3 * (4 * J * L) := by ring
    rw [e]
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have e2 : 4 * (J:ℝ) * L = 2 * J * L + 2 * (J * L) := by ring
    linarith
  have hb2 : (S2.card : ℝ) ≤ (4 * MB : ℕ) * Pw := by
    have hmem2 : ∀ z ∈ S2, z ∈ S ∧ (n0:ℝ) ≤ z 0 := by
      intro z hz
      rw [hS2, Finset.mem_filter] at hz
      exact ⟨hz.1, by exact_mod_cast not_lt.mp hz.2⟩
    set f : (Fin 3 → ℕ) → ℕ := fun z => ⌊(log (z 0) - log n0) / log Λ⌋₊ with hf
    have hrange : ∀ z ∈ S2, f z ∈ Finset.range (2 * Pw + 1) := by
      intro z hz
      obtain ⟨hzS, hzn⟩ := hmem2 z hz
      rw [Finset.mem_range]
      refine Nat.lt_succ_of_le (Nat.floor_le_of_le ?_)
      rw [div_le_iff₀ hlogΛpos]
      have h1 := hlogN z hzS (lt_of_lt_of_le hn0pos hzn)
      have h2 : 0 ≤ log n0 := log_nonneg (le_trans a2 hn0H)
      have h3 := mul_le_mul_of_nonneg_left hlogΛ (show 0 ≤ 2 * (Pw:ℝ) by positivity)
      have e : 2 * (Pw:ℝ) * (L / 2) = LN := by rw [hLN]; ring
      push_cast
      linarith
    have hfib : ∀ k ∈ Finset.range (2 * Pw + 1), (S2.filter (fun z => f z = k)).card ≤ MB := by
      intro k _
      set F := S2.filter (fun z => f z = k) with hF
      refine hray F (fun z hz => ?_) (fun x hx z hz => ?_)
      · rw [hF, Finset.mem_filter] at hz
        have hzS := (hmem2 z hz.1).1
        exact ⟨(hlate z hzS).2.1, (hS z hzS).2.1⟩
      rw [hF, Finset.mem_filter] at hx hz
      obtain ⟨hxS, hxn⟩ := hmem2 x hx.1
      obtain ⟨hzS, hzn⟩ := hmem2 z hz.1
      have hxpos : (0:ℝ) < x 0 := lt_of_lt_of_le hn0pos hxn
      have hzpos : (0:ℝ) < z 0 := lt_of_lt_of_le hn0pos hzn
      have hfl : ∀ w : Fin 3 → ℕ, (n0:ℝ) ≤ w 0 → f w = k →
          (k:ℝ) * log Λ ≤ log (w 0) - log n0 ∧ log (w 0) - log n0 < ((k:ℝ) + 1) * log Λ := by
        intro w hw hk
        have h0 : 0 ≤ (log (w 0) - log n0) / log Λ :=
          div_nonneg (sub_nonneg.mpr (log_le_log hn0pos hw)) hlogΛpos.le
        have h1 := Nat.floor_le h0
        have h2 := Nat.lt_floor_add_one ((log (w 0) - log n0) / log Λ)
        have e : ⌊(log (w 0) - log n0) / log Λ⌋₊ = k := hk
        rw [e] at h1 h2
        exact ⟨(le_div_iff₀ hlogΛpos).mp h1, (div_lt_iff₀ hlogΛpos).mp h2⟩
      have fx := hfl x hxn hx.2
      have fz := hfl z hzn hz.2
      have eq1 : ((k:ℝ) + 1) * log Λ = k * log Λ + log Λ := by ring
      have ratio : ∀ u v : ℝ, 0 < u → 0 < v → log v - log u ≤ log Λ → v ≤ Λ * u := by
        intro u v hu hv h
        have h1 : log v ≤ log (Λ * u) := by
          rw [log_mul hΛpos.ne' hu.ne']; linarith
        exact (log_le_log_iff hv (mul_pos hΛpos hu)).mp h1
      have r1 : (z 0 : ℝ) ≤ Λ * x 0 := ratio _ _ hxpos hzpos (by linarith [fx.1, fz.2])
      have r2 : (x 0 : ℝ) ≤ Λ * z 0 := ratio _ _ hzpos hxpos (by linarith [fz.1, fx.2])
      have dev : ∀ w ∈ S, (n0:ℝ) ≤ w 0 → ∃ δ : ℝ, δ = cB * log (w 0) / w 0 ∧ δ ≤ 1 ∧
          δ ≤ cB * LN / n0 ∧ (∀ i, |(w i : ℝ) - alpha P i * w 0| ≤ δ) ∧ (1:ℝ) ≤ w 0 := by
        intro w hwS hwn
        obtain ⟨-, ⟨σ, a, b, c'', h⟩, -⟩ := hS w hwS
        have hw1 : (1:ℝ) ≤ w 0 := le_trans (le_trans a2 hn0H) hwn
        have hwpos : (0:ℝ) < w 0 := lt_of_lt_of_le one_pos hw1
        have hlogw : 0 ≤ log (w 0) := log_nonneg hw1
        have hlogwL := hlogN w hwS hwpos
        refine ⟨_, rfl, ?_, ?_, fun i => ?_, hw1⟩
        · rw [div_le_one hwpos]
          exact hx1 _ (le_trans a1 (le_trans hn0H hwn))
        · exact div_le_div₀ (by positivity) (mul_le_mul_of_nonneg_left hlogwL hcBpos.le) hn0pos hwn
        · obtain ⟨d, -⟩ := hlev w σ a b c'' (hlate w hwS).1 h
          refine le_trans (d i) (div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (by linarith) hlogw) hwpos.le)
      obtain ⟨δ, eδ, δ1, δn, vx, x1'⟩ := dev x hxS hxn
      obtain ⟨δ', eδ', δ'1, δ'n, vz, z1'⟩ := dev z hzS hzn
      have h := cross_bounds (α1 := alpha P 1) (α2 := alpha P 2) (n := (x 0 : ℝ))
        (n' := (z 0 : ℝ)) (u1 := (x 1 : ℝ) - alpha P 1 * x 0) (u2 := (x 2 : ℝ) - alpha P 2 * x 0)
        (u1' := (z 1 : ℝ) - alpha P 1 * z 0) (u2' := (z 2 : ℝ) - alpha P 2 * z 0)
        (δ := δ) (δ' := δ') (alpha_pos P 1).le (alpha_le_one P 1) (alpha_pos P 2).le
        (alpha_le_one P 2) x1' z1' (vx 1) (vx 2) (vz 1) (vz 2) δ1
      have r : ∀ (a x y : ℝ), a * x + (y - a * x) = y := fun a x y => by ring
      simp only [r] at h
      obtain ⟨q0, q1, q2, q3⟩ := h
      have hT' : 4 * ((z 0 : ℝ) * δ + (x 0 : ℝ) * δ') ≤ H := by
        have side : ∀ u v d : ℝ, 0 < u → d = cB * log u / u → v ≤ Λ * u → 0 ≤ log u →
            log u ≤ LN → v * d ≤ cB * Λ * LN := by
          intro u v d hu hd hv h0 h1
          have h2 : v * d ≤ Λ * u * d := by
            refine mul_le_mul_of_nonneg_right hv ?_
            rw [hd]; exact div_nonneg (mul_nonneg hcBpos.le h0) hu.le
          have e : Λ * u * d = cB * Λ * log u := by rw [hd]; field_simp
          exact le_trans h2 (e.le.trans (mul_le_mul_of_nonneg_left h1 (by positivity)))
        have s1 := side (x 0) (z 0) δ hxpos eδ r1 (log_nonneg x1') (hlogN x hxS hxpos)
        have s2 := side (z 0) (x 0) δ' hzpos eδ' r2 (log_nonneg z1') (hlogN z hzS hzpos)
        have e : cB * Λ * LN = H / 16 := by
          rw [hΛ]; field_simp
        linarith
      have hsmallω : 2 * (δ * δ') < c / (H:ℝ) ^ J := by
        have hδ'0 : 0 ≤ δ' := le_trans (abs_nonneg _) (vz 1)
        have h1 : δ * δ' ≤ (cB * LN / n0) * (cB * LN / n0) :=
          mul_le_mul δn δ'n hδ'0 (by positivity)
        have e : 2 * ((cB * LN / n0) * (cB * LN / n0))
            = 2 * cB ^ 2 * Pw ^ 2 * L ^ 2 / ((H:ℝ) ^ J * (H:ℝ) ^ J) := by
          rw [← hn0r, hLN]; field_simp
        have h2 : 2 * cB ^ 2 * Pw ^ 2 * L ^ 2 < c * (H:ℝ) ^ J := by
          refine lt_of_lt_of_le a5 (mul_le_mul_of_nonneg_left ?_ hc.le)
          exact le_self_pow₀ a2 (by omega)
        have hHJ : (0:ℝ) < (H:ℝ) ^ J := pow_pos hHpos _
        have h3 : 2 * cB ^ 2 * Pw ^ 2 * L ^ 2 / ((H:ℝ) ^ J * (H:ℝ) ^ J) < c / (H:ℝ) ^ J := by
          rw [div_lt_div_iff₀ (mul_pos hHJ hHJ) hHJ]
          have h4 := mul_lt_mul_of_pos_right h2 hHJ
          have e' : c * ((H:ℝ) ^ J * (H:ℝ) ^ J) = c * (H:ℝ) ^ J * (H:ℝ) ^ J := by ring
          rw [e']; exact h4
        linarith
      set PP : ℤ × ℤ × ℤ := ((x 1 : ℤ) * z 2 - (x 2 : ℤ) * z 1, (x 2 : ℤ) * z 0 - (x 0 : ℤ) * z 2,
        (x 0 : ℤ) * z 1 - (x 1 : ℤ) * z 0) with hPP
      by_contra hne
      have hPP0 : PP ≠ (0, 0, 0) := by
        intro h0
        apply hne
        rw [hPP] at h0
        simp only [Prod.mk.injEq] at h0
        exact h0
      have e0 : (PP.1 : ℝ) = (x 1 : ℝ) * z 2 - (x 2 : ℝ) * z 1 := by simp [hPP]
      have e1 : (PP.2.1 : ℝ) = (x 2 : ℝ) * z 0 - (x 0 : ℝ) * z 2 := by simp [hPP]
      have e2 : (PP.2.2 : ℝ) = (x 0 : ℝ) * z 1 - (x 1 : ℝ) * z 0 := by simp [hPP]
      have hbox : PP ∈ box H := by
        have conv : ∀ m : ℤ, |(m:ℝ)| ≤ H → |m| ≤ (H:ℤ) := fun m hm => by exact_mod_cast hm
        refine mem_box.mpr ⟨hPP0, conv _ ?_, conv _ ?_, conv _ ?_⟩
        · rw [e0]; exact le_trans q0 hT'
        · rw [e1]; exact le_trans q1 hT'
        · rw [e2]; exact le_trans q2 hT'
      have hlow := hHbox PP hbox
      have hup : |pairing P PP| ≤ 2 * (δ * δ') := by
        unfold pairing
        rw [e0, e1, e2, mul_comm ((x 2 : ℝ) * z 0 - (x 0 : ℝ) * z 2),
          mul_comm ((x 0 : ℝ) * z 1 - (x 1 : ℝ) * z 0)]
        exact q3
      linarith
    have h := Finset.card_le_mul_card_image_of_maps_to hrange MB hfib
    rw [Finset.card_range] at h
    have h1 : S2.card ≤ 4 * MB * Pw := by
      refine le_trans h ?_
      have : MB * (2 * Pw + 1) ≤ MB * (4 * Pw) := Nat.mul_le_mul_left _ (by omega)
      refine le_trans this (le_of_eq (by ring))
    exact_mod_cast h1
  have h : (S.card : ℝ) = S1.card + S2.card := by exact_mod_cast hsplit.symm
  rw [h]
  exact add_le_add hb1 hb2

/-! ### Proposition 7.13 of the article: a height with few small triples in every range -/

/-- Triples whose first level has logarithm in `[u, v]`. -/
lemma log_block (B : ℕ) : ∃ T MB : ℕ, 1 ≤ T ∧ ∀ u v : ℝ, u ≤ v → ∀ S : Finset (Fin 3 → ℕ),
    (∀ z ∈ S, Late T z ∧ Small P B z ∧ u ≤ log (z 0) ∧ log (z 0) ≤ v) →
      (S.card : ℝ) ≤ MB * (2 * (v - u) + 1) := by
  obtain ⟨Tb, MB, hblock⟩ := block_bound P B
  refine ⟨max Tb 1, MB, le_max_right _ _, fun u v huv S hS => ?_⟩
  rcases Finset.eq_empty_or_nonempty S with h0 | hne
  · rw [h0]
    simp only [Finset.card_empty, Nat.cast_zero]
    exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image S (fun z => z 0) hne
  set n1 : ℕ := y 0 with hn1
  have hlate : ∀ z ∈ S, Late Tb z ∧ 1 ≤ z 0 := by
    intro z hz
    have h := (hS z hz).1
    exact ⟨fun i => le_trans (le_max_left _ _) (h i), le_trans (le_max_right _ _) (h 0)⟩
  have hn1pos : 0 < n1 := (hlate y hy).2
  have hn1T : Tb ≤ n1 := (hlate y hy).1 0
  set K : ℕ := ⌊2 * (v - u)⌋₊ with hK
  have hmaps : ∀ z ∈ S, Nat.log 2 (z 0 / n1) ∈ Finset.range (K + 1) := by
    intro z hz
    rw [Finset.mem_range]
    refine Nat.lt_succ_of_le (Nat.le_floor ?_)
    have hq : 1 ≤ z 0 / n1 :=
      (Nat.le_div_iff_mul_le hn1pos).mpr (by rw [one_mul]; exact hmin z hz)
    have h1 : 2 ^ (Nat.log 2 (z 0 / n1)) * n1 ≤ z 0 :=
      (Nat.le_div_iff_mul_le hn1pos).mp (Nat.pow_log_le_self 2 (by omega))
    have h2 : (2:ℝ) ^ (Nat.log 2 (z 0 / n1)) * n1 ≤ (z 0 : ℝ) := by exact_mod_cast h1
    have hn1r : (0:ℝ) < n1 := by exact_mod_cast hn1pos
    have h3 := log_le_log (mul_pos (pow_pos two_pos _) hn1r) h2
    rw [log_mul (pow_ne_zero _ two_ne_zero) hn1r.ne', log_pow] at h3
    have h4 := (hS z hz).2.2.2
    have h5 : u ≤ log n1 := (hS y hy).2.2.1
    have h6 := log_two_gt_d9
    have h7 : ((Nat.log 2 (z 0 / n1) : ℕ) : ℝ) * 0.5 ≤ (Nat.log 2 (z 0 / n1) : ℕ) * log 2 :=
      mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
    linarith
  have hfib : ∀ k ∈ Finset.range (K + 1),
      (S.filter (fun z => Nat.log 2 (z 0 / n1) = k)).card ≤ MB := by
    intro k _
    refine hblock (n1 * 2 ^ k) (le_trans hn1T (Nat.le_mul_of_pos_right _ (pow_pos (by norm_num) _)))
      _ (fun z hz => ?_)
    rw [Finset.mem_filter] at hz
    have hq : 1 ≤ z 0 / n1 :=
      (Nat.le_div_iff_mul_le hn1pos).mpr (by rw [one_mul]; exact hmin z hz.1)
    have h1 : 2 ^ k ≤ z 0 / n1 := by
      rw [← hz.2]
      exact Nat.pow_log_le_self 2 (by omega)
    have h2 : z 0 / n1 < 2 ^ (k + 1) := by
      rw [← hz.2]
      exact Nat.lt_pow_succ_log_self (by norm_num) _
    refine ⟨(hlate z hz.1).1, (hS z hz.1).2.1, ?_, ?_⟩
    · rw [mul_comm]
      exact (Nat.le_div_iff_mul_le hn1pos).mp h1
    · have h3 := (Nat.div_lt_iff_lt_mul hn1pos).mp h2
      have e : 2 ^ (k + 1) * n1 = 2 * (n1 * 2 ^ k) := by rw [pow_succ]; ring
      omega
  have h := Finset.card_le_mul_card_image_of_maps_to hmaps MB hfib
  rw [Finset.card_range] at h
  have h1 : (S.card : ℝ) ≤ MB * ((K:ℝ) + 1) := by exact_mod_cast h
  refine le_trans h1 (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
  have := Nat.floor_le (show 0 ≤ 2 * (v - u) by linarith)
  rw [← hK] at this
  linarith

set_option maxHeartbeats 2000000 in
theorem scale (B : ℕ) (hq : QuadHyp P) : ∀ ε : ℝ, 0 < ε → ∃ T cm cp H1 : ℕ, 1 ≤ cm ∧ cm ≤ cp ∧
    ∀ H0 : ℕ, H1 ≤ H0 → ∃ N : ℕ, H0 ^ cm ≤ N ∧ N ≤ H0 ^ cp ∧
      ∀ S : Finset (Fin 3 → ℕ), (∀ z ∈ S, Late T z ∧ Small P B z ∧ z 0 ≤ N) →
        (S.card : ℝ) ≤ ε * log N := by
  intro ε hε
  obtain ⟨Tw, a, A2, k1, KB, hA2, hwin⟩ := near_window P B hq
  obtain ⟨Tp, MP, hpre⟩ := prefix_bound P B
  obtain ⟨Tb, MB, hTb1, hblk⟩ := log_block P B
  obtain ⟨cd, hcd, J, hJ2, hdrop⟩ := drop P
  obtain ⟨Tg, c2, c3, hgood⟩ := good_count P B cd hcd J hJ2
  set τ : ℕ := (QS B).card with hτ
  -- the constants
  set Λ : ℝ := exp (4 * KB / ε + 1) with hΛ
  have hΛ1 : 1 ≤ Λ := by
    rw [hΛ]; exact one_le_exp (by positivity)
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ1
  have hlogΛ : log Λ = 4 * KB / ε + 1 := by rw [hΛ, log_exp]
  have hlogΛ0 : 0 < log Λ := by rw [hlogΛ]; positivity
  set ε' : ℝ := ε / (32 * ((MB:ℝ) + 1) * ((τ:ℝ) + 1)) with hε'
  have hε'0 : 0 < ε' := by rw [hε']; positivity
  set G : ℕ := ⌈12 * (A2:ℝ) / ε'⌉₊ + 2 with hG
  have hG2 : 2 ≤ G := by omega
  have hGlow : 12 * (A2:ℝ) < ε' * G := by
    have h1 : 12 * (A2:ℝ) / ε' < G := by
      have h2 := Nat.le_ceil (12 * (A2:ℝ) / ε')
      have h3 : ((⌈12 * (A2:ℝ) / ε'⌉₊ : ℕ) : ℝ) < (G:ℝ) := by
        exact_mod_cast (show ⌈12 * (A2:ℝ) / ε'⌉₊ < G by omega)
      linarith
    rwa [div_lt_iff₀ hε'0, mul_comm (G:ℝ)] at h1
  set P0 : ℕ := ⌈12 * (MP:ℝ) * (a + 1) / ε⌉₊ + 1 with hP0
  have hP01 : 1 ≤ P0 := by omega
  have hP0all : 12 * (MP:ℝ) * (a + 1) ≤ ε * P0 := by
    have h1 : 12 * (MP:ℝ) * (a + 1) / ε ≤ P0 := by
      refine le_trans (Nat.le_ceil _) ?_
      exact_mod_cast (show ⌈12 * (MP:ℝ) * (a + 1) / ε⌉₊ ≤ P0 by omega)
    rwa [div_le_iff₀ hε, mul_comm (P0:ℝ)] at h1
  have hP0split : 12 * (MP:ℝ) * (a + 1) = 12 * MP * a + 12 * MP := by ring
  have hP0low : 12 * (MP:ℝ) * a ≤ ε * P0 := by
    have : (0:ℝ) ≤ 12 * MP := by positivity
    linarith
  have hP0MP : 12 * (MP:ℝ) ≤ ε * P0 := by
    have : (0:ℝ) ≤ 12 * MP * a := by positivity
    linarith
  set M : ℕ := 8 * (P0 * G ^ τ) + k1 + 8 with hM
  set P1 : ℕ := 2 * J + ⌈2 * (c2:ℝ) * J / ε⌉₊ + 1 with hP1
  have hP1J : 2 * J ≤ P1 := by omega
  have hP1low : 2 * (c2:ℝ) * J ≤ ε * P1 := by
    have h1 : 2 * (c2:ℝ) * J / ε ≤ P1 := by
      refine le_trans (Nat.le_ceil _) ?_
      exact_mod_cast (show ⌈2 * (c2:ℝ) * J / ε⌉₊ ≤ P1 by omega)
    rwa [div_le_iff₀ hε, mul_comm (P1:ℝ)] at h1
  set cm : ℕ := min P0 P1 with hcm
  set cp : ℕ := P0 * G ^ τ + (M + 1) * P1 with hcp
  have hcm1 : 1 ≤ cm := le_min hP01 (by omega)
  have hcmcp : cm ≤ cp := by
    have h1 : cm ≤ P0 := min_le_left _ _
    have h2 : P0 ≤ P0 * G ^ τ := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    omega
  -- eventual conditions
  have hwinH := hwin Λ hΛ1 M (by omega)
  have hgoodH := hgood P1 hP1J
  obtain ⟨Hg, hHg⟩ := eventually_atTop.mp hgoodH
  have hlogev : ∀ᶠ H : ℕ in atTop,
      max (3 * ((KB:ℝ) + τ * MB) / ε) (2 * (c3:ℝ) / ε) ≤ log H :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  have hΛev : ∀ᶠ H : ℕ in atTop, Λ ≤ (H:ℝ) :=
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop _)
  obtain ⟨H1, hH1⟩ := eventually_atTop.mp (hwinH.and (hlogev.and (hΛev.and
    ((eventually_ge_atTop (max Hg 6))))))
  set T : ℕ := max Tw (max Tp (max Tb (max Tg 1))) with hT
  refine ⟨T, cm, cp, H1, hcm1, hcmcp, fun H0 hH0 => ?_⟩
  obtain ⟨hw, hlog, hΛH, hbig⟩ := hH1 H0 hH0
  have hH06 : 6 ≤ H0 := le_trans (le_max_right _ _) hbig
  have hHg0 : Hg ≤ H0 := le_trans (le_max_left _ _) hbig
  have hH01 : 1 ≤ H0 := by omega
  have hH0r : (1:ℝ) ≤ H0 := by exact_mod_cast hH01
  have hH0pos : (0:ℝ) < H0 := lt_of_lt_of_le one_pos hH0r
  have hlog1 : 3 * ((KB:ℝ) + τ * MB) / ε ≤ log H0 := le_trans (le_max_left _ _) hlog
  have hlog2 : 2 * (c3:ℝ) / ε ≤ log H0 := le_trans (le_max_right _ _) hlog
  have hlogH0 : 0 < log H0 := log_pos (by exact_mod_cast (show 1 < H0 by omega))
  have hlate : ∀ (T' : ℕ), T' ≤ T → ∀ z : Fin 3 → ℕ, Late T z → Late T' z :=
    fun T' h z hz i => le_trans h (hz i)
  have hTw : Tw ≤ T := le_max_left _ _
  have hTp : Tp ≤ T := le_trans (le_max_left _ _) (le_max_right _ _)
  have hTbT : Tb ≤ T := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have hTg : Tg ≤ T := le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)
  have hT1 : 1 ≤ T := le_trans (le_trans (le_trans (le_max_right _ _) (le_max_right _ _))
    (le_max_right _ _)) (le_max_right _ _)
  obtain ⟨η0, hη0, hη0min⟩ := Finset.exists_min_image (box H0) (fun η => |pairing P η|)
    (box_nonempty hH01)
  set δ0 : ℝ := |pairing P η0| with hδ0
  by_cases hR : δ0 * (H0:ℝ) ^ M ≤ 1
  · -- case (R)
    set η : Fin 3 → ℤ := ![η0.1, η0.2.1, η0.2.2] with hη
    have hmem := mem_box.mp hη0
    have e0 : η 0 = η0.1 := rfl
    have e1 : η 1 = η0.2.1 := rfl
    have e2 : η 2 = η0.2.2 := rfl
    have hηne : ∃ i, η i ≠ 0 := by
      by_contra h
      simp only [not_exists, not_not] at h
      exact hmem.1 (Prod.ext (h 0) (Prod.ext (h 1) (h 2)))
    have hηbox : ∀ i, |η i| ≤ (H0:ℤ) := by
      intro i
      fin_cases i
      exacts [hmem.2.1, hmem.2.2.1, hmem.2.2.2]
    have hpr : pr P η = pairing P η0 := by
      unfold pr pairing
      rw [Fin.sum_univ_three, alpha_zero, e0, e1, e2, mul_one]
    obtain ⟨ρ, hρ⟩ := hw η hηne hηbox (by rw [hpr]; exact hR)
    -- the excluded ranges
    set NN : ℕ → ℕ := fun j => H0 ^ (P0 * G ^ j) with hNN
    have hlogNN : ∀ j, log (NN j) = (P0 * G ^ j : ℕ) * log H0 := by
      intro j
      simp only [hNN]
      rw [Nat.cast_pow, log_pow]
    have hlogNN0 : ∀ j, 0 < log (NN j) := by
      intro j
      rw [hlogNN]
      refine mul_pos ?_ hlogH0
      exact_mod_cast Nat.mul_pos hP01 (pow_pos (by omega) _)
    classical
    set Sp : Quad → ℕ → Prop := fun q j => 0 < ρ q ∧ -log (ρ q) < 3 * log (NN j) ∧
      ε' * log (NN j) < 4 * A2 * (-log (ρ q)) with hSp
    have hone : ∀ q, ((Finset.range (τ + 1)).filter (Sp q)).card ≤ 1 := by
      intro q
      rw [Finset.card_le_one]
      intro i hi j hj
      rw [Finset.mem_filter] at hi hj
      have key : ∀ i j : ℕ, i < j → Sp q i → Sp q j → False := by
        intro i j hij hi hj
        have h1 : (G:ℝ) * log (NN i) ≤ log (NN j) := by
          rw [hlogNN, hlogNN, ← mul_assoc]
          refine mul_le_mul_of_nonneg_right ?_ hlogH0.le
          have h2 : G * (P0 * G ^ i) ≤ P0 * G ^ j := by
            have h3 : G ^ (i + 1) ≤ G ^ j := Nat.pow_le_pow_right (by omega) hij
            calc G * (P0 * G ^ i) = P0 * G ^ (i + 1) := by rw [pow_succ]; ring
              _ ≤ P0 * G ^ j := Nat.mul_le_mul_left _ h3
          exact_mod_cast h2
        have h4 := mul_le_mul_of_nonneg_left h1 hε'0.le
        have h5 := hj.2.2
        have h6 := hi.2.1
        have h7 := hlogNN0 i
        have h8 := mul_lt_mul_of_pos_right hGlow h7
        have h9 : 4 * (A2:ℝ) * (-log (ρ q)) ≤ 4 * A2 * (3 * log (NN i)) :=
          mul_le_mul_of_nonneg_left h6.le (by positivity)
        have e1 : ε' * ((G:ℝ) * log (NN i)) = ε' * G * log (NN i) := by ring
        have e2 : 4 * (A2:ℝ) * (3 * log (NN i)) = 12 * A2 * log (NN i) := by ring
        linarith
      rcases lt_trichotomy i j with h | h | h
      · exact absurd (key i j h hi.2 hj.2) not_false
      · exact h
      · exact absurd (key j i h hj.2 hi.2) not_false
    have hfree : ∃ j ∈ Finset.range (τ + 1), ∀ q ∈ QS B, ¬ Sp q j := by
      by_contra h
      have hsub : Finset.range (τ + 1)
          ⊆ (QS B).biUnion (fun q => (Finset.range (τ + 1)).filter (Sp q)) := by
        intro j hj
        rw [Finset.mem_biUnion]
        by_contra h'
        apply h
        exact ⟨j, hj, fun q hq' hs => h' ⟨q, hq', Finset.mem_filter.mpr ⟨hj, hs⟩⟩⟩
      have h1 := Finset.card_le_card hsub
      have h2 := le_trans h1 Finset.card_biUnion_le
      have h3 := le_trans h2 (Finset.sum_le_card_nsmul (QS B) _ 1 (fun q _ => hone q))
      rw [Finset.card_range, smul_eq_mul, mul_one] at h3
      omega
    obtain ⟨j, hj, hjfree⟩ := hfree
    rw [Finset.mem_range] at hj
    set N : ℕ := NN j with hN
    have hexp1 : P0 ≤ P0 * G ^ j := Nat.le_mul_of_pos_right _ (pow_pos (by omega) _)
    have hexp2 : P0 * G ^ j ≤ P0 * G ^ τ :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by omega) (by omega))
    refine ⟨N, ?_, ?_, fun S hS => ?_⟩
    · exact Nat.pow_le_pow_right (by omega) (le_trans (min_le_left _ _) hexp1)
    · exact Nat.pow_le_pow_right (by omega) (by omega)
    have hlogN : log N = (P0 * G ^ j : ℕ) * log H0 := hlogNN j
    have hlogNpos : 0 < log N := hlogNN0 j
    have hlogNH : (P0:ℝ) * log H0 ≤ log N := by
      rw [hlogN]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hexp1) hlogH0.le
    set S1 := S.filter (fun z => z 0 < H0 ^ a) with hS1
    set S2 := S.filter (fun z => ¬ z 0 < H0 ^ a) with hS2
    set Sg := S2.filter (fun z => ∀ q ∈ QS B, Good A2 (ρ q) (z 0)) with hSg
    set Sb := S2.filter (fun z => ¬ ∀ q ∈ QS B, Good A2 (ρ q) (z 0)) with hSb
    have hsplit : S1.card + S2.card = S.card :=
      Finset.card_filter_add_card_filter_not (s := S) (fun z => z 0 < H0 ^ a)
    have hsplit2 : Sg.card + Sb.card = S2.card :=
      Finset.card_filter_add_card_filter_not (s := S2)
        (fun z => ∀ q ∈ QS B, Good A2 (ρ q) (z 0))
    have hmem2 : ∀ z ∈ S2, z ∈ S ∧ H0 ^ a ≤ z 0 := by
      intro z hz
      rw [hS2, Finset.mem_filter] at hz
      exact ⟨hz.1, not_lt.mp hz.2⟩
    -- below `H0 ^ a`
    have hb1 : (S1.card : ℝ) ≤ ε / 4 * log N + MP := by
      have h := hpre (H0 ^ a) S1 (fun z hz => by
        rw [hS1, Finset.mem_filter] at hz
        exact ⟨hlate Tp hTp z (hS z hz.1).1, (hS z hz.1).2.1, hz.2.le⟩)
      have h2 : ((Nat.log 2 (H0 ^ a) : ℕ) : ℝ) ≤ 3 * a * log H0 / 1 := by
        rw [div_one]
        have h3 : (2:ℝ) ^ (Nat.log 2 (H0 ^ a)) ≤ ((H0 ^ a : ℕ) : ℝ) := by
          exact_mod_cast Nat.pow_log_le_self 2 (pow_ne_zero a (by omega : H0 ≠ 0))
        have h4 := log_le_log (by positivity) h3
        rw [log_pow, Nat.cast_pow, log_pow] at h4
        have h5 := log_two_gt_d9
        have h6 : ((Nat.log 2 (H0 ^ a) : ℕ) : ℝ) * 0.5 ≤ (Nat.log 2 (H0 ^ a) : ℕ) * log 2 :=
          mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg _)
        have h7 : 0 ≤ (a:ℝ) * log H0 := mul_nonneg (Nat.cast_nonneg _) hlogH0.le
        have e : 3 * (a:ℝ) * log H0 = 3 * (a * log H0) := by ring
        linarith
      rw [div_one] at h2
      have h8 : (S1.card : ℝ) ≤ MP * ((Nat.log 2 (H0 ^ a) : ℕ) + 1) := by exact_mod_cast h
      have h9 : (MP:ℝ) * (3 * a * log H0) ≤ ε / 4 * log N := by
        have h10 := mul_le_mul_of_nonneg_right hP0low hlogH0.le
        have h11 := mul_le_mul_of_nonneg_left hlogNH (show 0 ≤ ε / 4 by linarith)
        have e1 : 12 * (MP:ℝ) * a * log H0 = 4 * (MP * (3 * a * log H0)) := by ring
        have e2 : ε * (P0:ℝ) * log H0 = 4 * (ε / 4 * (P0 * log H0)) := by ring
        linarith
      have h12 := mul_le_mul_of_nonneg_left (add_le_add h2 (le_refl (1:ℝ))) (Nat.cast_nonneg (α := ℝ) MP)
      have e : (MP:ℝ) * (3 * a * log H0 + 1) = MP * (3 * a * log H0) + MP := by ring
      linarith
    -- good triples, window by window
    have hb2 : (Sg.card : ℝ) ≤ ε / 4 * log N + KB := by
      have haH : (0:ℝ) < (H0:ℝ) ^ a := pow_pos hH0pos _
      set f : (Fin 3 → ℕ) → ℕ := fun z => ⌊(log (z 0) - log ((H0:ℝ) ^ a)) / log Λ⌋₊ with hf
      have hmemg : ∀ z ∈ Sg, z ∈ S ∧ (H0:ℝ) ^ a ≤ z 0 ∧ ∀ q ∈ QS B, Good A2 (ρ q) (z 0) := by
        intro z hz
        rw [hSg, Finset.mem_filter] at hz
        obtain ⟨h1, h2⟩ := hmem2 z hz.1
        exact ⟨h1, by exact_mod_cast h2, hz.2⟩
      set KK : ℕ := ⌊log N / log Λ⌋₊ with hKK
      have hrange : ∀ z ∈ Sg, f z ∈ Finset.range (KK + 1) := by
        intro z hz
        obtain ⟨hzS, hza, -⟩ := hmemg z hz
        rw [Finset.mem_range]
        refine Nat.lt_succ_of_le (Nat.floor_le_floor ?_)
        refine div_le_div_of_nonneg_right ?_ hlogΛ0.le
        have h1 : log (z 0) ≤ log N :=
          log_le_log (lt_of_lt_of_le haH hza) (by exact_mod_cast (hS z hzS).2.2)
        have h2 : 0 ≤ log ((H0:ℝ) ^ a) := log_nonneg (one_le_pow₀ hH0r)
        linarith
      have hfib : ∀ k ∈ Finset.range (KK + 1), (Sg.filter (fun z => f z = k)).card ≤ KB := by
        intro k _
        set ν : ℝ := (H0:ℝ) ^ a * Λ ^ k with hν
        have hνpos : 0 < ν := mul_pos haH (pow_pos hΛ0 _)
        refine hρ ν ?_ _ (fun z hz => ?_)
        · exact le_mul_of_one_le_right haH.le (one_le_pow₀ hΛ1)
        rw [Finset.mem_filter] at hz
        obtain ⟨hzS, hza, hzg⟩ := hmemg z hz.1
        have hzpos : (0:ℝ) < z 0 := lt_of_lt_of_le haH hza
        have h0 : 0 ≤ (log (z 0) - log ((H0:ℝ) ^ a)) / log Λ :=
          div_nonneg (sub_nonneg.mpr (log_le_log haH hza)) hlogΛ0.le
        have h1 := Nat.floor_le h0
        have h2 := Nat.lt_floor_add_one ((log (z 0) - log ((H0:ℝ) ^ a)) / log Λ)
        have e : ⌊(log (z 0) - log ((H0:ℝ) ^ a)) / log Λ⌋₊ = k := hz.2
        rw [e, le_div_iff₀ hlogΛ0] at h1
        rw [e, div_lt_iff₀ hlogΛ0] at h2
        have hlogν : log ν = log ((H0:ℝ) ^ a) + k * log Λ := by
          rw [hν, log_mul haH.ne' (pow_ne_zero _ hΛ0.ne'), log_pow Λ]
        refine ⟨hlate Tw hTw z (hS z hzS).1, (hS z hzS).2.1, ?_, ?_, ?_, hzg⟩
        · refine (log_le_log_iff hνpos hzpos).mp ?_
          rw [hlogν]; linarith
        · refine (log_le_log_iff hzpos (mul_pos hΛ0 hνpos)).mp ?_
          rw [log_mul hΛ0.ne' hνpos.ne', hlogν]
          have e1 : ((k:ℝ) + 1) * log Λ = k * log Λ + log Λ := by ring
          linarith
        · have h3 : z 0 ≤ H0 ^ (P0 * G ^ τ) :=
            le_trans (hS z hzS).2.2 (Nat.pow_le_pow_right (by omega) hexp2)
          have h4 := Nat.pow_le_pow_left h3 8
          rw [← pow_mul] at h4
          exact le_trans h4 (Nat.pow_le_pow_right (by omega) (by omega))
      have h := Finset.card_le_mul_card_image_of_maps_to hrange KB hfib
      rw [Finset.card_range] at h
      have h1 : (Sg.card : ℝ) ≤ KB * ((KK:ℝ) + 1) := by exact_mod_cast h
      have h2 : (KK:ℝ) ≤ log N / log Λ := Nat.floor_le (div_nonneg hlogNpos.le hlogΛ0.le)
      have h3 : (KB:ℝ) * (log N / log Λ) ≤ ε / 4 * log N := by
        have h4 : (KB:ℝ) / log Λ ≤ ε / 4 := by
          rw [div_le_iff₀ hlogΛ0, hlogΛ]
          have e : ε / 4 * (4 * (KB:ℝ) / ε + 1) = KB + ε / 4 := by field_simp
          rw [e]; linarith
        have h5 := mul_le_mul_of_nonneg_right h4 hlogNpos.le
        have e : (KB:ℝ) * (log N / log Λ) = KB / log Λ * log N := by ring
        rw [e]; exact h5
      have h6 := mul_le_mul_of_nonneg_left (add_le_add h2 (le_refl (1:ℝ)))
        (Nat.cast_nonneg (α := ℝ) KB)
      have e : (KB:ℝ) * (log N / log Λ + 1) = KB * (log N / log Λ) + KB := by ring
      linarith
    -- the excluded triples
    have hb3 : (Sb.card : ℝ) ≤ ε / 16 * log N + τ * MB := by
      set Fq : Quad → Finset (Fin 3 → ℕ) := fun q => Sb.filter (fun z =>
        0 < ρ q ∧ -log (ρ q) < 3 * log (z 0) ∧ log (z 0) < 4 * A2 * (-log (ρ q))) with hFq
      have hcover : Sb ⊆ (QS B).biUnion Fq := by
        intro z hz
        have h := (Finset.mem_filter.mp (by rwa [hSb] at hz)).2
        simp only [not_forall] at h
        obtain ⟨q, hq', hbad⟩ := h
        unfold Good at hbad
        simp only [Classical.not_imp, not_not] at hbad
        rw [Finset.mem_biUnion]
        exact ⟨q, hq', Finset.mem_filter.mpr ⟨hz, hbad.1, hbad.2.1, hbad.2.2⟩⟩
      have hFqb : ∀ q ∈ QS B, ((Fq q).card : ℝ) ≤ MB * (2 * (ε' * log N) + 1) := by
        intro q hq'
        have h := hblk 0 (ε' * log N) (mul_nonneg hε'0.le hlogNpos.le) (Fq q) (fun z hz => ?_)
        · rwa [sub_zero] at h
        rw [hFq] at hz
        obtain ⟨hzb, hρ0, h1, h2⟩ := Finset.mem_filter.mp hz
        have hz2 : z ∈ S2 := by
          rw [hSb, Finset.mem_filter] at hzb
          exact hzb.1
        obtain ⟨hzS, hza⟩ := hmem2 z hz2
        have hzpos : (0:ℝ) < z 0 := by
          have : 0 < z 0 := lt_of_lt_of_le (pow_pos (by omega) _) hza
          exact_mod_cast this
        have hz1 : (1:ℝ) ≤ z 0 := by
          have : 1 ≤ z 0 := le_trans (Nat.one_le_pow _ _ (by omega)) hza
          exact_mod_cast this
        refine ⟨hlate Tb hTbT z (hS z hzS).1, (hS z hzS).2.1, log_nonneg hz1, ?_⟩
        have h3 : log (z 0) ≤ log N := log_le_log hzpos (by exact_mod_cast (hS z hzS).2.2)
        have h4 : -log (ρ q) < 3 * log N := by linarith
        have h5 : ¬ ε' * log N < 4 * A2 * (-log (ρ q)) := fun h =>
          hjfree q hq' ⟨hρ0, h4, h⟩
        rw [not_lt] at h5
        linarith
      have h1 := le_trans (Finset.card_le_card hcover) Finset.card_biUnion_le
      have h2 : (Sb.card : ℝ) ≤ ∑ q ∈ QS B, ((Fq q).card : ℝ) := by exact_mod_cast h1
      have h3 := le_trans h2 (Finset.sum_le_card_nsmul (QS B) _ _ hFqb)
      rw [nsmul_eq_mul, ← hτ] at h3
      refine le_trans h3 ?_
      have h4 : (τ:ℝ) * MB * (2 * ε') ≤ ε / 16 := by
        have e : (τ:ℝ) * MB * (2 * ε')
            = ε / 16 * (((τ:ℝ) / ((τ:ℝ) + 1)) * ((MB:ℝ) / ((MB:ℝ) + 1))) := by
          rw [hε']; field_simp; ring
        rw [e]
        refine mul_le_of_le_one_right (by linarith) ?_
        refine mul_le_one₀ ?_ (by positivity) ?_
        · rw [div_le_one (by positivity)]; linarith
        · rw [div_le_one (by positivity)]; linarith
      have h5 := mul_le_mul_of_nonneg_right h4 hlogNpos.le
      have e : (τ:ℝ) * (MB * (2 * (ε' * log N) + 1))
          = (τ:ℝ) * MB * (2 * ε') * log N + τ * MB := by ring
      linarith
    -- total
    have hrest : (KB:ℝ) + τ * MB ≤ ε / 3 * log N := by
      have h1 : 3 * ((KB:ℝ) + τ * MB) ≤ ε * log H0 := by
        rw [div_le_iff₀ hε, mul_comm (log (H0:ℝ))] at hlog1; exact hlog1
      have h2 : log H0 ≤ log N := by
        refine le_trans ?_ hlogNH
        exact le_mul_of_one_le_left hlogH0.le (by exact_mod_cast hP01)
      have h3 := mul_le_mul_of_nonneg_left h2 hε.le
      have e : ε / 3 * log N = ε * log N / 3 := by ring
      linarith
    have hMP : (MP:ℝ) ≤ ε / 12 * log N := by
      have h2 : (1:ℝ) ≤ log H0 := by
        rw [← log_exp 1]
        refine log_le_log (exp_pos _) (le_trans exp_one_lt_d9.le ?_)
        have : (6:ℝ) ≤ H0 := by exact_mod_cast hH06
        linarith [show (2.7182818286:ℝ) ≤ 6 by norm_num]
      have h3 := mul_le_mul_of_nonneg_left hlogNH (show 0 ≤ ε / 12 by linarith)
      have h4 : ε * (P0:ℝ) ≤ ε * P0 * log H0 :=
        le_mul_of_one_le_right (mul_nonneg hε.le (Nat.cast_nonneg _)) h2
      have e : ε / 12 * ((P0:ℝ) * log H0) = ε * P0 * log H0 / 12 := by ring
      linarith
    have h : (S.card : ℝ) = S1.card + (Sg.card + Sb.card) := by
      exact_mod_cast (show S.card = S1.card + (Sg.card + Sb.card) by omega)
    rw [h]
    have hpos : 0 ≤ ε * log N := mul_nonneg hε.le hlogNpos.le
    have e1 : ε / 4 * log N = (ε * log N) / 4 := by ring
    have e2 : ε / 16 * log N = (ε * log N) / 16 := by ring
    have e3 : ε / 3 * log N = (ε * log N) / 3 := by ring
    have e4 : ε / 12 * log N = (ε * log N) / 12 := by ring
    linarith
  · -- case (G)
    rw [not_le] at hR
    have hδpos : 0 < δ0 := by
      by_contra h
      rw [not_lt] at h
      have : δ0 * (H0:ℝ) ^ M ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h (pow_nonneg hH0pos.le _)
      linarith
    obtain ⟨H, hHH0, hHup, hHmin, hHlow⟩ := hdrop H0 hH01 η0 hη0 (fun x hx => hη0min x hx) hδpos
    have hHbox : ∀ η ∈ box H, cd / (H:ℝ) ^ J ≤ |pairing P η| := fun x hx =>
      le_trans hHlow (hHmin x hx)
    have hδ1 : δ0 ≤ 1 := by
      have h1 : ((1, 0, 0) : ℤ × ℤ × ℤ) ∈ box H0 := by
        have h0 : (1:ℤ) ≤ H0 := by exact_mod_cast hH01
        refine mem_box.mpr ⟨?_, ?_, ?_, ?_⟩
        · intro h
          exact one_ne_zero (congrArg Prod.fst h)
        · show |(1:ℤ)| ≤ H0
          rwa [abs_one]
        · show |(0:ℤ)| ≤ H0
          rw [abs_zero]; exact Int.natCast_nonneg _
        · show |(0:ℤ)| ≤ H0
          rw [abs_zero]; exact Int.natCast_nonneg _
      have h2 := hη0min _ h1
      have e : pairing P (1, 0, 0) = 1 := by unfold pairing; simp
      rwa [e, abs_one] at h2
    have hHM : H ≤ H0 ^ (M + 1) := by
      have h1 : (sqrt δ0)⁻¹ ≤ (H0:ℝ) ^ M := by
        have h2 : δ0 ≤ sqrt δ0 := by
          have h3 := mul_le_mul_of_nonneg_right (sqrt_le_one.mpr hδ1) (sqrt_nonneg δ0)
          rwa [mul_self_sqrt hδpos.le, one_mul] at h3
        have h4 : (sqrt δ0)⁻¹ ≤ δ0⁻¹ := inv_anti₀ hδpos h2
        refine le_trans h4 ?_
        rw [inv_eq_one_div, div_le_iff₀ hδpos, mul_comm]
        exact hR.le
      have h5 : (H:ℝ) ≤ (H0:ℝ) ^ (M + 1) := by
        have h6 : (1:ℝ) ≤ (H0:ℝ) ^ M := one_le_pow₀ hH0r
        have h7 : (6:ℝ) ≤ H0 := by exact_mod_cast hH06
        have h8 := mul_le_mul_of_nonneg_left h7 (le_trans zero_le_one h6)
        rw [← pow_succ] at h8
        linarith
      exact_mod_cast h5
    have hHpos : (0:ℝ) < H := lt_of_lt_of_le hH0pos (by exact_mod_cast hHH0)
    set N : ℕ := H ^ P1 with hN
    refine ⟨N, ?_, ?_, fun S hS => ?_⟩
    · exact le_trans (Nat.pow_le_pow_right (by omega) (min_le_right _ _))
        (Nat.pow_le_pow_left hHH0 _)
    · have h1 : H ^ P1 ≤ (H0 ^ (M + 1)) ^ P1 := Nat.pow_le_pow_left hHM _
      rw [← pow_mul] at h1
      exact le_trans h1 (Nat.pow_le_pow_right (by omega) (by omega))
    have h := hHg H (le_trans hHg0 hHH0) hHbox S
      (fun z hz => ⟨hlate Tg hTg z (hS z hz).1, (hS z hz).2.1, (hS z hz).2.2⟩)
    have hlogN : log N = P1 * log H := by rw [hN, Nat.cast_pow, log_pow]
    have hlogHH : log H0 ≤ log H := log_le_log hH0pos (by exact_mod_cast hHH0)
    have hlogHpos : 0 < log H := lt_of_lt_of_le hlogH0 hlogHH
    refine le_trans h ?_
    rw [hlogN]
    have h1 : (c2:ℝ) * J * log H ≤ ε * P1 / 2 * log H := by
      refine mul_le_mul_of_nonneg_right ?_ hlogHpos.le
      linarith
    have h2 : (c3:ℝ) * P1 ≤ ε * P1 / 2 * log H := by
      have h3 : 2 * (c3:ℝ) ≤ ε * log H := by
        have h4 := le_trans hlog2 hlogHH
        rw [div_le_iff₀ hε, mul_comm (log (H:ℝ))] at h4
        exact h4
      have h5 := mul_le_mul_of_nonneg_right h3 (Nat.cast_nonneg (α := ℝ) P1)
      have e1 : 2 * (c3:ℝ) * P1 = 2 * (c3 * P1) := by ring
      have e2 : ε * log H * P1 = 2 * (ε * P1 / 2 * log H) := by ring
      linarith
    have e : ε * ((P1:ℝ) * log H) = ε * P1 / 2 * log H + ε * P1 / 2 * log H := by ring
    linarith

/-! ### Section 7.7: the theorem -/

/-- Lemma 7.2 of the article for the bases `p`: a polynomial lower bound for
`u β² - v β + w`, `β = sqrt (log p_i / log p_j)`. It is a consequence of Fel'dman's theorem on
linear forms in logarithms with algebraic coefficients; neither is proved here. -/
def QuadForms (p : Fin 3 → ℕ) : Prop :=
  ∀ i j : Fin 3, i ≠ j → ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ, ∀ u v w : ℤ, (u ≠ 0 ∨ v ≠ 0 ∨ w ≠ 0) →
    ∀ H : ℝ, 2 ≤ H → |(u : ℝ)| ≤ H → |(v : ℝ)| ≤ H → |(w : ℝ)| ≤ H →
      c / H ^ A ≤ |(u : ℝ) * sqrt (log (p i) / log (p j)) ^ 2
        - v * sqrt (log (p i) / log (p j)) + w|

/-- `QuadForms` contains the Gelfond-Schneider consequence assumed in the density theorem. -/
lemma quadForms_notQuadratic {p : Fin 3 → ℕ} (hp : ∀ i, 2 ≤ p i) (h : QuadForms p) :
    ThreePrimesRaysM17.NotQuadratic (sqrt (log (p 0)) / sqrt (log (p 1))) := by
  obtain ⟨c, hc, A, hq⟩ := h 0 1 (by decide)
  have h0 : 0 ≤ log (p 0) := log_natCast_nonneg _
  rw [← sqrt_div h0]
  exact quadBound_notQuadratic hc hq

set_option maxHeartbeats 1000000 in
/-- **Theorem 7.1 of the article.** Under `TwoLogForms`, `TwoTermSeparation` and `QuadForms`, for
all integer shifts there is `k` with every `‖(k - b_i) / p_i ^ (n^2)‖ < ε` and
`|k - b_0| ≤ exp (C (log (2 + |b_1 - b_0| + |b_2 - b_0|)) ^ κ)`, where `C` and `κ` depend only on
the bases and `ε`. -/
theorem effective_density (p : Fin 3 → ℕ) (hp : ∀ i, 2 ≤ p i) (h01 : p 0 < p 1)
    (h12 : p 1 < p 2) (hco : ∀ i j, i ≠ j → Nat.Coprime (p i) (p j))
    (hM : TwoLogForms p) (hS : TwoTermSeparation p) (hQ : QuadForms p) (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∃ κ : ℕ, ∀ b : Fin 3 → ℤ, ∃ k : ℤ,
      (∀ i : Fin 3, ∀ n : ℕ,
        |((k - b i : ℤ) : ℝ) / (p i : ℝ) ^ (n ^ 2)
          - round (((k - b i : ℤ) : ℝ) / (p i : ℝ) ^ (n ^ 2))| < ε) ∧
      |((k - b 0 : ℤ) : ℝ)|
        ≤ exp (C * log (2 + |((b 1 - b 0 : ℤ) : ℝ)| + |((b 2 - b 0 : ℤ) : ℝ)|) ^ κ) := by
  haveI : ∀ i, NeZero (p i) := fun i => ⟨by have := hp i; omega⟩
  set P : Logs := mkLogs p hp h01 h12 hM hS with hP
  have hl : ∀ i, P.l i = log (p i) := fun _ => rfl
  have hsep : ThreePrimesLossM26.SepG P := hS
  have hqP : QuadHyp P := by
    intro i j hij
    obtain ⟨c, hc, A, h⟩ := hQ i j hij
    refine ⟨c, hc, A, ?_⟩
    have h0 : 0 ≤ log (p i) := log_natCast_nonneg _
    rw [hl, hl, ← sqrt_div h0]
    exact h
  -- the radius
  obtain ⟨D0, hD0⟩ : ∃ D0 : ℕ, 8 / ε < D0 := exists_nat_gt _
  obtain ⟨D, hD8, hDD0⟩ : ∃ D : ℕ, 8 ≤ D ∧ D0 ≤ D := ⟨max D0 8, le_max_right _ _, le_max_left _ _⟩
  have hDr : (8:ℝ) ≤ D := by exact_mod_cast hD8
  have hDpos : (0:ℝ) < D := by linarith
  have hD1 : 1 ≤ D := by omega
  have hrad : 4 * (1 / (D : ℝ) + 1 / D) < ε := by
    have h1 : 8 / ε < D := lt_of_lt_of_le hD0 (by exact_mod_cast hDD0)
    rw [div_lt_iff₀ hε] at h1
    have e : 4 * (1 / (D : ℝ) + 1 / D) = 8 / D := by ring
    rw [e, div_lt_iff₀ hDpos, mul_comm]; exact h1
  obtain ⟨R, hRdef⟩ : ∃ R : ℝ, R = 1 / (2 * (D : ℝ)) := ⟨_, rfl⟩
  have hR0 : 0 < R := by rw [hRdef]; positivity
  have hR16 : R ≤ 1 / 16 := by
    rw [hRdef]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have hR1 : R ≤ 1 := le_trans hR16 (by norm_num)
  have h2R : 2 * R = 1 / (D : ℝ) := by rw [hRdef]; field_simp
  obtain ⟨B, hBdef⟩ : ∃ B : ℕ, B = ⌈3 / (4 * R)⌉₊ - 1 := ⟨_, rfl⟩
  have hB' : 3 / (4 * R) ≤ (B : ℝ) + 1 := by
    have h1 : 0 < ⌈3 / (4 * R)⌉₊ := Nat.ceil_pos.2 (by positivity)
    have h2 : (B : ℝ) + 1 = (⌈3 / (4 * R)⌉₊ : ℝ) := by
      exact_mod_cast (show B + 1 = ⌈3 / (4 * R)⌉₊ by omega)
    rw [h2]
    exact Nat.le_ceil _
  obtain ⟨c, hc, X0, hreal⟩ := realised_count (ps := p) (P := P) (R := R) (B := B) hp hl hsep
    hR0 hR16 hB'
  obtain ⟨β, hβdef⟩ : ∃ β : ℝ, β = 2 * ThreePrimesWindowsM25.sstar R := ⟨_, rfl⟩
  rw [← hβdef] at hreal
  have hβ1 : 1 ≤ β := by
    rw [hβdef]
    exact ThreePrimesLossM26.one_le_beta R hR0 (lt_of_le_of_lt hR16 (by norm_num))
  have hβpos : 0 < β := lt_of_lt_of_le one_pos hβ1
  have hlogβ : 0 ≤ log β := log_nonneg hβ1
  have hlog3 : 0 < log 3 := log_pos (by norm_num)
  obtain ⟨γ, hγdef⟩ : ∃ γ : ℝ, γ = 1 / (48 * (D : ℝ) ^ 2 * log 3) := ⟨_, rfl⟩
  have hγ0 : 0 < γ := by rw [hγdef]; positivity
  obtain ⟨εc, hεcdef⟩ : ∃ εc : ℝ, εc = γ / (4 * (log β + 1)) := ⟨_, rfl⟩
  have hεc0 : 0 < εc := by rw [hεcdef]; exact div_pos hγ0 (by linarith)
  have hεcβ : εc * log β ≤ γ / 4 := by
    rw [hεcdef, div_mul_eq_mul_div, div_le_div_iff₀ (by linarith) (by norm_num)]
    have e1 : γ * (4 * (log β + 1)) = γ * log β * 4 + 4 * γ := by ring
    linarith
  obtain ⟨T, cm, cp, H1, hcm1, hcmcp, hscale⟩ := scale P B hqP εc hεc0
  obtain ⟨Cn, hCn⟩ := count_relation (ps := p) (P := P) hp hl B T
  obtain ⟨Y0, hY0⟩ := exists_buffered R hR0 hR1 p hp
  -- conditions on `N`
  have hexp : Tendsto (fun N : ℕ => exp ((N : ℝ) ^ 2 / 16)) atTop atTop := by
    refine tendsto_exp_atTop.comp (Tendsto.atTop_div_const (by norm_num) ?_)
    exact (tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop
  have hNev : ∀ᶠ N : ℕ in atTop, 36 ≤ N ∧
      max ((Y0 : ℝ) + 1) (max (((X0 : ℝ) + 1) ^ 2 + 1) 2) ≤ exp ((N : ℝ) ^ 2 / 16) ∧
      4 * (-log c + Cn * log β) / γ ≤ log N := by
    refine (eventually_ge_atTop 36).and ((hexp.eventually (eventually_ge_atTop _)).and ?_)
    exact (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  obtain ⟨N1, hN1⟩ := eventually_atTop.mp hNev
  -- the constants of the witness theorem
  obtain ⟨As, hAsdef⟩ : ∃ As : ℝ, As = ∑ j : Fin 3,
      (100 * log (p j : ℝ) + log (2 * D) ^ 2 / (4 * log (p j : ℝ))) := ⟨_, rfl⟩
  have hlp : ∀ j, 0 < log (p j : ℝ) := fun j =>
    log_pos (by exact_mod_cast (show 1 < p j by have := hp j; omega))
  have hterm : ∀ j : Fin 3, 0 ≤ 100 * log (p j : ℝ) + log (2 * D) ^ 2 / (4 * log (p j : ℝ)) := by
    intro j
    have := hlp j
    positivity
  have hAsj : ∀ j, 100 * log (p j : ℝ) + log (2 * D) ^ 2 / (4 * log (p j : ℝ)) ≤ As := by
    intro j
    rw [hAsdef]
    exact single_le_sum (f := fun j : Fin 3 =>
      100 * log (p j : ℝ) + log (2 * D) ^ 2 / (4 * log (p j : ℝ))) (fun j _ => hterm j) (mem_univ j)
  have hAs0 : 0 ≤ As := by
    rw [hAsdef]; exact sum_nonneg (fun j _ => hterm j)
  obtain ⟨cD, hcDdef⟩ : ∃ cD : ℝ, cD = exp (log 9 + 12 * (D : ℝ) ^ 2 * log 1445 * log 9) :=
    ⟨_, rfl⟩
  have hcD1 : 1 ≤ cD := by
    rw [hcDdef]
    refine one_le_exp (add_nonneg (log_nonneg (by norm_num)) ?_)
    exact mul_nonneg (mul_nonneg (by positivity) (log_nonneg (by norm_num)))
      (log_nonneg (by norm_num))
  have hcD0 : 0 < cD := lt_of_lt_of_le one_pos hcD1
  obtain ⟨Hs, hHsdef⟩ : ∃ Hs : ℕ, Hs = max H1 (max N1 1) := ⟨_, rfl⟩
  have hl2pos : 0 < log 2 := log_pos one_lt_two
  obtain ⟨Γ, hΓdef⟩ : ∃ Γ : ℝ, Γ = ((Hs : ℝ) + 6 * cD + 1) * (As / log 2 + 1) := ⟨_, rfl⟩
  refine ⟨Γ ^ (2 * cp), 2 * cp, fun b => ?_⟩
  obtain ⟨t, htdef⟩ : ∃ t : Fin 2 → ℤ, t = fun i => b i.succ - b 0 := ⟨_, rfl⟩
  have ht0 : t 0 = b 1 - b 0 := by rw [htdef]; rfl
  have ht1 : t 1 = b 2 - b 0 := by rw [htdef]; rfl
  rw [← ht0, ← ht1]
  obtain ⟨Lt, hLtdef⟩ : ∃ Lt : ℝ, Lt = log (2 + |((t 0 : ℤ) : ℝ)| + |((t 1 : ℤ) : ℝ)|) := ⟨_, rfl⟩
  rw [← hLtdef]
  have hLt2 : log 2 ≤ Lt := by
    rw [hLtdef]
    refine log_le_log two_pos ?_
    have := abs_nonneg ((t 0 : ℤ) : ℝ)
    have := abs_nonneg ((t 1 : ℤ) : ℝ)
    linarith
  have hLt0 : 0 < Lt := lt_of_lt_of_le hl2pos hLt2
  obtain ⟨A0, hA0def⟩ : ∃ A0 : ℝ, A0 = max As Lt := ⟨_, rfl⟩
  have hA0As : As ≤ A0 := by rw [hA0def]; exact le_max_left _ _
  have hA0Lt : Lt ≤ A0 := by rw [hA0def]; exact le_max_right _ _
  have hA00 : 0 ≤ A0 := le_trans hAs0 hA0As
  obtain ⟨H0, hH0def⟩ : ∃ H0 : ℕ, H0 = max Hs ⌈6 * cD * A0⌉₊ := ⟨_, rfl⟩
  have hHsH0 : Hs ≤ H0 := by rw [hH0def]; exact le_max_left _ _
  have hH1H0 : H1 ≤ H0 := le_trans (by rw [hHsdef]; exact le_max_left _ _) hHsH0
  have hN1H0 : N1 ≤ H0 :=
    le_trans (by rw [hHsdef]; exact le_trans (le_max_left _ _) (le_max_right _ _)) hHsH0
  have h1H0 : 1 ≤ H0 :=
    le_trans (by rw [hHsdef]; exact le_trans (le_max_right _ _) (le_max_right _ _)) hHsH0
  obtain ⟨N, hNlo, hNup, hcount⟩ := hscale H0 hH1H0
  have hH0N : H0 ≤ N := le_trans (Nat.le_self_pow (by omega) H0) hNlo
  obtain ⟨hN36, hNexp, hNlog⟩ := hN1 N (le_trans hN1H0 hH0N)
  have hN36r : (36:ℝ) ≤ N := by exact_mod_cast hN36
  have hNpos : (0:ℝ) < N := by linarith
  -- the height `X`
  obtain ⟨Y, hYdef⟩ : ∃ Y : ℕ, Y = ⌊exp ((N : ℝ) ^ 2 / 16)⌋₊ := ⟨_, rfl⟩
  have hYle : (Y : ℝ) ≤ exp ((N : ℝ) ^ 2 / 16) := by
    rw [hYdef]; exact Nat.floor_le (exp_pos _).le
  have hYgt : exp ((N : ℝ) ^ 2 / 16) < (Y : ℝ) + 1 := by
    rw [hYdef]; exact Nat.lt_floor_add_one _
  have hY0Y : Y0 ≤ Y := by
    have h1 := le_trans (le_max_left _ _) hNexp
    have h2 : (Y0 : ℝ) < (Y : ℝ) := by linarith
    have h3 : Y0 < Y := by exact_mod_cast h2
    omega
  obtain ⟨X, hbuf, hXlow, hXY⟩ := hY0 Y hY0Y
  have hX0Y : ((X0 : ℝ) + 1) ^ 2 ≤ (Y : ℝ) := by
    have h1 := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hNexp
    linarith
  have hX1X : (X0 : ℝ) + 1 ≤ (X : ℝ) := le_trans (le_sqrt_of_sq_le hX0Y) hXlow
  have hX0X : X0 ≤ X := by
    have h : (X0 : ℝ) ≤ (X : ℝ) := by linarith
    exact_mod_cast h
  have hX1 : 1 ≤ X := by
    have h : (1:ℝ) ≤ (X : ℝ) := by
      have : (0:ℝ) ≤ X0 := Nat.cast_nonneg _
      linarith
    exact_mod_cast h
  have hXpos : (0:ℝ) < X := by exact_mod_cast hX1
  have hY2 : (1:ℝ) ≤ (Y : ℝ) := by
    have h : 1 ≤ Y := le_trans hX1 hXY
    exact_mod_cast h
  have hYpos : (0:ℝ) < Y := lt_of_lt_of_le one_pos hY2
  have hlogXup : log X ≤ (N : ℝ) ^ 2 / 16 := by
    have h1 : (X : ℝ) ≤ exp ((N : ℝ) ^ 2 / 16) := le_trans (by exact_mod_cast hXY) hYle
    have h2 := log_le_log hXpos h1
    rwa [log_exp] at h2
  have hlogXlow : (N : ℝ) ^ 2 / 36 ≤ log X := by
    have h1 : exp ((N : ℝ) ^ 2 / 16) ≤ 2 * (Y : ℝ) := by linarith
    have h2 := log_le_log (exp_pos _) h1
    rw [log_exp, log_mul two_ne_zero hYpos.ne'] at h2
    have h3 : log Y / 2 ≤ log X := by
      have h4 := log_le_log (sqrt_pos.mpr hYpos) hXlow
      rwa [log_sqrt hYpos.le] at h4
    have h5 : log 2 ≤ 1 := by
      have := log_two_lt_d9
      linarith [show (0.6931471808:ℝ) ≤ 1 by norm_num]
    have h6 : (36:ℝ) * 36 ≤ (N : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul hN36r hN36r (by norm_num) hNpos.le
    linarith
  have hlogX0 : 0 < log X := lt_of_lt_of_le (div_pos (pow_pos hNpos 2) (by norm_num)) hlogXlow
  have hlogX1 : 1 ≤ log X := by
    have h6 : (36:ℝ) * 36 ≤ (N : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul hN36r hN36r (by norm_num) hNpos.le
    linarith
  have hllX : log N ≤ log (log X) := by
    have h1 : (N : ℝ) ≤ log X := by
      refine le_trans ?_ hlogXlow
      rw [le_div_iff₀ (by norm_num : (0:ℝ) < 36), sq]
      exact mul_le_mul_of_nonneg_left hN36r hNpos.le
    exact log_le_log hNpos h1
  have hll0 : 0 ≤ log (log X) := log_nonneg hlogX1
  -- the count of small triples
  obtain ⟨S3, hS3, hNB⟩ := hCn X hX1
  have hS3c : (S3.card : ℝ) ≤ εc * log N := by
    refine hcount S3 (fun z hz => ?_)
    obtain ⟨a1, a2, a3⟩ := hS3 z hz
    refine ⟨a1, a2, ?_⟩
    have h1 : sqrt (log X) ≤ (N : ℝ) / 4 := by
      have h2 : log X ≤ ((N : ℝ) / 4) ^ 2 := by
        have e : ((N : ℝ) / 4) ^ 2 = (N : ℝ) ^ 2 / 16 := by ring
        rw [e]; exact hlogXup
      have h3 := sqrt_le_sqrt h2
      rwa [sqrt_sq (by positivity)] at h3
    have h4 : (z 0 : ℝ) ≤ N := by linarith
    exact_mod_cast h4
  obtain ⟨S, u, hcard, hw, hu, hs0, hs1⟩ := hreal X hX0X hbuf
  have hNBb : (NB p P B X : ℝ) ≤ εc * log (log X) + Cn := by
    have h1 : (NB p P B X : ℝ) ≤ (S3.card : ℝ) + Cn := by exact_mod_cast hNB
    have h2 := mul_le_mul_of_nonneg_left hllX hεc0.le
    linarith
  have hpow : β ^ NB p P B X ≤ exp (γ / 4 * log (log X) + Cn * log β) := by
    have e : β ^ NB p P B X = exp ((NB p P B X : ℝ) * log β) := by
      rw [exp_nat_mul, exp_log hβpos]
    rw [e]
    refine exp_le_exp.2 ?_
    have h1 := mul_le_mul_of_nonneg_right hNBb hlogβ
    have h2 := mul_le_mul_of_nonneg_right hεcβ hll0
    have e2 : (εc * log (log X) + Cn) * log β
        = εc * log β * log (log X) + Cn * log β := by ring
    linarith
  have hconst : -log c + Cn * log β ≤ γ / 4 * log (log X) := by
    have h1 : 4 * (-log c + Cn * log β) ≤ log N * γ := (div_le_iff₀ hγ0).mp hNlog
    have h2 := mul_le_mul_of_nonneg_left hllX (show 0 ≤ γ / 4 by linarith)
    have e : γ / 4 * log N = log N * γ / 4 := by ring
    linarith
  have hfinal : (X : ℝ) ^ 2 ≤ (log X) ^ γ * S.card := by
    have h1 : (X : ℝ) ^ 2 ≤ c⁻¹ * (β ^ NB p P B X * S.card) := by
      rw [le_inv_mul_iff₀ hc]
      exact hcard
    have hcinv : c⁻¹ = exp (-log c) := by rw [exp_neg, exp_log hc]
    have h2 : c⁻¹ * β ^ NB p P B X ≤ (log X) ^ γ := by
      rw [rpow_def_of_pos hlogX0, hcinv]
      refine le_trans (mul_le_mul_of_nonneg_left hpow (exp_pos _).le) ?_
      rw [← exp_add]
      refine exp_le_exp.2 ?_
      have h3 : 0 ≤ γ / 4 * log (log X) := mul_nonneg (by linarith) hll0
      have e : log (log X) * γ = γ / 4 * log (log X) + γ / 4 * log (log X)
          + (γ / 4 * log (log X) + γ / 4 * log (log X)) := by ring
      linarith
    refine le_trans h1 ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg _)
  -- the witness theorem
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = (log X) ^ γ := ⟨_, rfl⟩
  have hK1 : 1 ≤ K := by rw [hKdef]; exact one_le_rpow hlogX1 hγ0.le
  have hK0 : 0 < K := lt_of_lt_of_le one_pos hK1
  have hA : ∀ j, 100 * log (p j) ≤ A0 := by
    intro j
    have h1 := le_trans (hAsj j) hA0As
    have h2 : 0 ≤ log (2 * D) ^ 2 / (4 * log (p j : ℝ)) := by
      have := hlp j
      positivity
    linarith
  have hDA : ∀ j, log (2 * D) ^ 2 ≤ 4 * log (p j) * A0 := by
    intro j
    have h1 : log (2 * D) ^ 2 / (4 * log (p j : ℝ)) ≤ A0 := by
      have h2 := le_trans (hAsj j) hA0As
      have := hlp j
      linarith
    rw [div_le_iff₀ (by have := hlp j; positivity)] at h1
    linarith
  obtain ⟨V, hVdef⟩ : ∃ V : ℕ, V = ⌊12 * (D : ℝ) ^ 2 * log (5 * 17 ^ 2 * K)⌋₊ := ⟨_, rfl⟩
  have hsqrtX : cD * A0 ≤ sqrt (log X) := by
    have h1 : 6 * cD * A0 ≤ (N : ℝ) := by
      refine le_trans (Nat.le_ceil _) ?_
      exact_mod_cast le_trans (show ⌈6 * cD * A0⌉₊ ≤ H0 by rw [hH0def]; exact le_max_right _ _) hH0N
    refine le_sqrt_of_sq_le (le_trans ?_ hlogXlow)
    have h2 : cD * A0 ≤ (N : ℝ) / 6 := by
      have e : 6 * cD * A0 = 6 * (cD * A0) := by ring
      linarith
    have h3 := pow_le_pow_left₀ (mul_nonneg hcD0.le hA00) h2 2
    have e : ((N : ℝ) / 6) ^ 2 = (N : ℝ) ^ 2 / 36 := by ring
    rwa [e] at h3
  have hXheight : exp (((2 + 1 : ℕ) : ℝ) ^ (2 * (V + 1)) * A0) ≤ X := by
    have h9 : ((2 + 1 : ℕ) : ℝ) ^ (2 * (V + 1)) = exp (((V : ℝ) + 1) * log 9) := by
      have e : ((2 + 1 : ℕ) : ℝ) ^ (2 * (V + 1)) = (9:ℝ) ^ (V + 1) := by
        rw [pow_mul]; norm_num
      rw [e, show ((V : ℝ) + 1) = ((V + 1 : ℕ) : ℝ) by push_cast; ring, exp_nat_mul,
        exp_log (by norm_num : (0:ℝ) < 9)]
    have hlog9 : 0 ≤ log 9 := log_nonneg (by norm_num)
    have hlogK : log (5 * 17 ^ 2 * K) = log 1445 + γ * log (log X) := by
      have e : (5:ℝ) * 17 ^ 2 = 1445 := by norm_num
      rw [e, log_mul (by norm_num) hK0.ne', hKdef, log_rpow hlogX0]
    have hlogK0 : 0 ≤ log (5 * 17 ^ 2 * K) := by
      rw [hlogK]
      exact add_nonneg (log_nonneg (by norm_num)) (mul_nonneg hγ0.le hll0)
    have hV : (V : ℝ) ≤ 12 * (D : ℝ) ^ 2 * log (5 * 17 ^ 2 * K) := by
      rw [hVdef]; exact Nat.floor_le (mul_nonneg (by positivity) hlogK0)
    have hhalf : 12 * (D : ℝ) ^ 2 * γ * log 9 = 1 / 2 := by
      have e : log 9 = 2 * log 3 := by
        rw [show (9:ℝ) = 3 ^ 2 by norm_num, log_pow]; norm_num
      rw [e, hγdef]
      have := hlog3.ne'
      have := hDpos.ne'
      field_simp
      ring
    have hexpb : ((V : ℝ) + 1) * log 9
        ≤ (log 9 + 12 * (D : ℝ) ^ 2 * log 1445 * log 9) + log (log X) / 2 := by
      have h1 := mul_le_mul_of_nonneg_right hV hlog9
      rw [hlogK] at h1
      have e : 12 * (D : ℝ) ^ 2 * (log 1445 + γ * log (log X)) * log 9
          = 12 * (D : ℝ) ^ 2 * log 1445 * log 9
            + (12 * (D : ℝ) ^ 2 * γ * log 9) * log (log X) := by ring
      rw [e, hhalf] at h1
      have e2 : ((V : ℝ) + 1) * log 9 = (V : ℝ) * log 9 + log 9 := by ring
      linarith
    have h9b : ((2 + 1 : ℕ) : ℝ) ^ (2 * (V + 1)) ≤ cD * sqrt (log X) := by
      rw [h9]
      have e : cD * sqrt (log X)
          = exp ((log 9 + 12 * (D : ℝ) ^ 2 * log 1445 * log 9) + log (log X) / 2) := by
        have es : sqrt (log X) = exp (log (log X) / 2) := by
          rw [← log_sqrt hlogX0.le, exp_log (sqrt_pos.mpr hlogX0)]
        rw [exp_add, ← hcDdef, es]
      rw [e]
      exact exp_le_exp.2 hexpb
    have h1 : ((2 + 1 : ℕ) : ℝ) ^ (2 * (V + 1)) * A0 ≤ log X := by
      refine le_trans (mul_le_mul_of_nonneg_right h9b hA00) ?_
      have e : cD * sqrt (log X) * A0 = (cD * A0) * sqrt (log X) := by ring
      rw [e]
      have h2 := mul_le_mul_of_nonneg_right hsqrtX (sqrt_nonneg (log X))
      rwa [mul_self_sqrt hlogX0.le] at h2
    have h3 := exp_le_exp.2 h1
    rwa [exp_log hXpos] at h3
  have htsum : ∑ i, |(t i : ℝ)| ≤ exp (3 * A0) := by
    rw [Fin.sum_univ_two]
    have h1 : |((t 0 : ℤ) : ℝ)| + |((t 1 : ℤ) : ℝ)| ≤ exp Lt := by
      rw [hLtdef, exp_log (by positivity)]
      linarith
    exact le_trans h1 (exp_le_exp.2 (by linarith))
  have hW : (X : ℝ) ^ 2 ≤ K * S.card := by rw [hKdef]; exact hfinal
  obtain ⟨k, hk8, hk0, hki⟩ := ThreePrimesDensityM13.witness_of_density_M13 (m := 2) (D := D)
    (by norm_num) p hp hco hD1 (K := K) (A0 := A0) (r := 1 / (D : ℝ)) hK1 hA hDA (V := V) hVdef
    (X := X) hXheight S hW hw u hu (fun w h => by rw [← h2R]; exact hs0 w h)
    (fun w h i => by rw [← h2R]; exact hs1 w h i) t htsum
  refine ⟨k + b 0, fun i n => ?_, ?_⟩
  · have key : TwoPrimesEffective.Small (p i) (4 * (1 / (D : ℝ) + 1 / D)) (k + b 0 - b i) := by
      have cases : ∀ j : Fin 3, j = 0 ∨ j = (0 : Fin 2).succ ∨ j = (1 : Fin 2).succ := by decide
      rcases cases i with h | h | h
      · rw [h, add_sub_cancel_right]; exact hk0
      · have e : k + b 0 - b ((0 : Fin 2).succ) = k - t 0 := by rw [htdef]; ring
        rw [h, e]; exact hki 0
      · have e : k + b 0 - b ((1 : Fin 2).succ) = k - t 1 := by rw [htdef]; ring
        rw [h, e]; exact hki 1
    exact lt_trans (key n) hrad
  have e : ((k + b 0 - b 0 : ℤ) : ℝ) = (k : ℝ) := by rw [add_sub_cancel_right]
  rw [e]
  have h1 : |(k : ℝ)| ≤ 8 * (X : ℝ) := by exact_mod_cast hk8
  have h2 : |(k : ℝ)| ≤ exp ((N : ℝ) ^ 2 / 16 + 3) := by
    refine le_trans h1 ?_
    rw [exp_add, mul_comm (exp _)]
    have h3 : (8:ℝ) ≤ exp 3 := by
      have h4 : exp 3 = exp 1 ^ 3 := by
        rw [← exp_nat_mul]; norm_num
      have h5 : (2:ℝ) ≤ exp 1 := by
        have := add_one_le_exp (1:ℝ)
        linarith
      rw [h4]
      exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) h5 3)
    exact mul_le_mul h3 (le_trans (by exact_mod_cast hXY) hYle) (Nat.cast_nonneg _) (exp_pos _).le
  refine le_trans h2 (exp_le_exp.2 ?_)
  have h3 : (N : ℝ) ^ 2 / 16 + 3 ≤ (N : ℝ) ^ 2 := by
    have h6 : (36:ℝ) * 36 ≤ (N : ℝ) ^ 2 := by
      rw [sq]; exact mul_le_mul hN36r hN36r (by norm_num) hNpos.le
    linarith
  have h4 : (N : ℝ) ^ 2 ≤ (H0 : ℝ) ^ (2 * cp) := by
    have h5 : (N : ℝ) ≤ (H0 : ℝ) ^ cp := by exact_mod_cast hNup
    have h6 := pow_le_pow_left₀ hNpos.le h5 2
    rwa [← pow_mul, mul_comm cp] at h6
  have h5 : (H0 : ℝ) ≤ Γ * Lt := by
    have hA0L : A0 ≤ (As / log 2 + 1) * Lt := by
      have h6 : As ≤ As / log 2 * Lt := by
        rw [div_mul_eq_mul_div, le_div_iff₀ hl2pos]
        exact mul_le_mul_of_nonneg_left hLt2 hAs0
      have h7 : 0 ≤ As / log 2 * Lt := mul_nonneg (div_nonneg hAs0 hl2pos.le) hLt0.le
      have e2 : (As / log 2 + 1) * Lt = As / log 2 * Lt + Lt := by ring
      rw [hA0def, e2]
      exact max_le (by linarith) (by linarith)
    have hA01 : 1 ≤ A0 := by
      have h6 := hA 0
      have h7 : log 2 ≤ log (p 0) := log_le_log two_pos (by exact_mod_cast hp 0)
      have := log_two_gt_d9
      linarith [show (1:ℝ) ≤ 100 * 0.6931471803 by norm_num]
    have h8 : (H0 : ℝ) ≤ ((Hs : ℝ) + 6 * cD + 1) * A0 := by
      have h9 : (H0 : ℝ) ≤ (Hs : ℝ) + (6 * cD * A0 + 1) := by
        have h10 : (⌈6 * cD * A0⌉₊ : ℝ) ≤ 6 * cD * A0 + 1 :=
          (Nat.ceil_lt_add_one (mul_nonneg (by linarith) hA00)).le
        have h11 : (0:ℝ) ≤ Hs := Nat.cast_nonneg _
        have h12 : (0:ℝ) ≤ 6 * cD * A0 + 1 := by
          have : 0 ≤ 6 * cD * A0 := mul_nonneg (by linarith) hA00
          linarith
        rw [hH0def, Nat.cast_max]
        exact max_le (by linarith) (by linarith)
      have h13 : (Hs : ℝ) ≤ (Hs : ℝ) * A0 := le_mul_of_one_le_right (Nat.cast_nonneg _) hA01
      have e2 : ((Hs : ℝ) + 6 * cD + 1) * A0 = (Hs : ℝ) * A0 + 6 * cD * A0 + A0 := by ring
      linarith
    rw [hΓdef, mul_assoc]
    refine le_trans h8 (mul_le_mul_of_nonneg_left hA0L ?_)
    have : (0:ℝ) ≤ Hs := Nat.cast_nonneg _
    linarith
  have h6 := pow_le_pow_left₀ (Nat.cast_nonneg H0) h5 (2 * cp)
  rw [mul_pow] at h6
  exact le_trans h3 (le_trans h4 h6)

end ThreePrimesEffMainM31
