import LeanCheck.ThreePrimesIndepM20

/-!
# The case of an exact relation (diagonal density for three bases, Section 6.7)

Contents: the dichotomy off the plane (Section 6.7.1), the reduction in the plane (Section 6.7.2),
the passage to `ThreePrimesRaysM17` (Proposition 6.22) and Corollary 6.23 (`relation_count`).
The use of the Gelfond--Schneider theorem is the hypothesis `NotQuadratic`.
-/

namespace ThreePrimesRelationM21

open Real Filter Topology ThreePrimesCountsM18 ThreePrimesLinesM19 ThreePrimesIndepM20
  ThreePrimesRaysM17

variable (P : Logs)

/-! ### Two of the three directions are never rationally dependent -/

lemma sqrt_indep {i j : Fin 3} (hij : i ≠ j) {a b : ℤ}
    (h : (a:ℝ) * sqrt (P.l i) = b * sqrt (P.l j)) : a = 0 ∧ b = 0 := by
  by_contra hcon
  rw [not_and_or] at hcon
  obtain ⟨c, hc, K, htwo⟩ := twoLog_sqrt P
  set H : ℝ := |(a:ℝ)| + |(b:ℝ)| + 1 with hH
  have h1 : 1 ≤ H := by
    have := abs_nonneg (a:ℝ)
    have := abs_nonneg (b:ℝ)
    rw [hH]; linarith
  have h2 := htwo i j hij a b hcon H h1 (by rw [hH]; linarith [abs_nonneg (b:ℝ)])
    (by rw [hH]; linarith [abs_nonneg (a:ℝ)])
  rw [h, sub_self, abs_zero] at h2
  exact absurd h2 (not_le.mpr (div_pos hc (pow_pos (lt_of_lt_of_le one_pos h1) _)))

/-- All three entries of a non-zero integer relation are non-zero. -/
lemma relation_entries {ρ : ℤ × ℤ × ℤ} (hρ : ρ ≠ (0, 0, 0)) (h : pairing P ρ = 0) :
    ρ.1 ≠ 0 ∧ ρ.2.1 ≠ 0 ∧ ρ.2.2 ≠ 0 := by
  have s0 : sqrt (P.l 0) ≠ 0 := (sqrt_pos.mpr (l_pos P 0)).ne'
  have s1 : sqrt (P.l 1) ≠ 0 := (sqrt_pos.mpr (l_pos P 1)).ne'
  have s2 : sqrt (P.l 2) ≠ 0 := (sqrt_pos.mpr (l_pos P 2)).ne'
  have key : (ρ.1:ℝ) * sqrt (P.l 1) * sqrt (P.l 2) + ρ.2.1 * sqrt (P.l 0) * sqrt (P.l 2)
      + ρ.2.2 * sqrt (P.l 0) * sqrt (P.l 1) = 0 := by
    have e : (ρ.1:ℝ) * sqrt (P.l 1) * sqrt (P.l 2) + ρ.2.1 * sqrt (P.l 0) * sqrt (P.l 2)
        + ρ.2.2 * sqrt (P.l 0) * sqrt (P.l 1)
        = pairing P ρ * (sqrt (P.l 1) * sqrt (P.l 2)) := by
      unfold pairing alpha; field_simp
    rw [e, h, zero_mul]
  have all : ∀ x y z : ℤ, ρ = (x, y, z) → x = 0 → y = 0 → z = 0 → False := by
    intro x y z e a b c
    apply hρ; rw [e, a, b, c]
  refine ⟨fun h0 => ?_, fun h1 => ?_, fun h2 => ?_⟩
  · rw [h0] at key
    push_cast at key
    have e : (ρ.2.1:ℝ) * sqrt (P.l 2) = ((-ρ.2.2 : ℤ) : ℝ) * sqrt (P.l 1) := by
      have h3 : sqrt (P.l 0) * ((ρ.2.1:ℝ) * sqrt (P.l 2) + ρ.2.2 * sqrt (P.l 1)) = 0 := by
        linear_combination key
      have h4 := (mul_eq_zero.mp h3).resolve_left s0
      push_cast; linear_combination h4
    obtain ⟨a, b⟩ := sqrt_indep P (show (2 : Fin 3) ≠ 1 by decide) e
    exact all _ _ _ rfl h0 a (neg_eq_zero.mp b)
  · rw [h1] at key
    push_cast at key
    have e : (ρ.1:ℝ) * sqrt (P.l 2) = ((-ρ.2.2 : ℤ) : ℝ) * sqrt (P.l 0) := by
      have h3 : sqrt (P.l 1) * ((ρ.1:ℝ) * sqrt (P.l 2) + ρ.2.2 * sqrt (P.l 0)) = 0 := by
        linear_combination key
      have h4 := (mul_eq_zero.mp h3).resolve_left s1
      push_cast; linear_combination h4
    obtain ⟨a, b⟩ := sqrt_indep P (show (2 : Fin 3) ≠ 0 by decide) e
    exact all _ _ _ rfl a h1 (neg_eq_zero.mp b)
  · rw [h2] at key
    push_cast at key
    have e : (ρ.1:ℝ) * sqrt (P.l 1) = ((-ρ.2.1 : ℤ) : ℝ) * sqrt (P.l 0) := by
      have h3 : sqrt (P.l 2) * ((ρ.1:ℝ) * sqrt (P.l 1) + ρ.2.1 * sqrt (P.l 0)) = 0 := by
        linear_combination key
      have h4 := (mul_eq_zero.mp h3).resolve_left s2
      push_cast; linear_combination h4
    obtain ⟨a, b⟩ := sqrt_indep P (show (1 : Fin 3) ≠ 0 by decide) e
    exact all _ _ _ rfl a (neg_eq_zero.mp b) h2

/-- `vv` is a rational multiple of `ρ` (written for `ρ` with non-zero third entry). -/
def Par (ρ vv : ℤ × ℤ × ℤ) : Prop := ρ.2.2 * vv.1 = vv.2.2 * ρ.1 ∧ ρ.2.2 * vv.2.1 = vv.2.2 * ρ.2.1

/-- Section 6.7.1: a vector which is not a multiple of the relation has a pairing which is not too
small. -/
lemma off_plane {ρ : ℤ × ℤ × ℤ} (hρ : ρ ≠ (0, 0, 0)) (h : pairing P ρ = 0) :
    ∃ c : ℝ, 0 < c ∧ ∃ k : ℕ, ∀ vv : ℤ × ℤ × ℤ, ¬ Par ρ vv → ∀ H : ℝ, 1 ≤ H →
      |(vv.1:ℝ)| ≤ H → |(vv.2.1:ℝ)| ≤ H → |(vv.2.2:ℝ)| ≤ H → c / H ^ k ≤ |pairing P vv| := by
  obtain ⟨-, -, h2⟩ := relation_entries P hρ h
  obtain ⟨c, hc, K, htwo⟩ := twoLog_sqrt P
  have s1 : 0 < sqrt (P.l 1) := sqrt_pos.mpr (l_pos P 1)
  set R : ℝ := |(ρ.1:ℝ)| + |(ρ.2.1:ℝ)| + |(ρ.2.2:ℝ)| + 1 with hR
  have a0 := abs_nonneg (ρ.1:ℝ)
  have a1 := abs_nonneg (ρ.2.1:ℝ)
  have a2 := abs_nonneg (ρ.2.2:ℝ)
  have hR1 : 1 ≤ R := by rw [hR]; linarith
  have hRpos : 0 < R := lt_of_lt_of_le one_pos hR1
  have hr2 : 0 < |(ρ.2.2:ℝ)| := abs_pos.mpr (by exact_mod_cast h2)
  refine ⟨c / (sqrt (P.l 1) * |(ρ.2.2:ℝ)| * (2 * R) ^ (2 * K + 1)),
    div_pos hc (mul_pos (mul_pos s1 hr2) (pow_pos (by linarith) _)), 2 * K + 1,
    fun vv hvv H hH p0 p1 p2 => ?_⟩
  have hHpos : 0 < H := lt_of_lt_of_le one_pos hH
  set m0 : ℤ := ρ.2.2 * vv.1 - vv.2.2 * ρ.1 with hm0
  set m1 : ℤ := ρ.2.2 * vv.2.1 - vv.2.2 * ρ.2.1 with hm1
  have hm : m0 ≠ 0 ∨ -m1 ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not, neg_eq_zero] at hcon
    exact hvv ⟨sub_eq_zero.mp hcon.1, sub_eq_zero.mp hcon.2⟩
  have hb : ∀ x y z w : ℤ, |(x:ℝ)| ≤ R → |(y:ℝ)| ≤ H → |(z:ℝ)| ≤ H → |(w:ℝ)| ≤ R →
      |((x * y - z * w : ℤ) : ℝ)| ≤ 2 * R * H := by
    intro x y z w hx hy hz hw
    push_cast
    have t1 : |(x:ℝ) * y| ≤ R * H := by
      rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) hRpos.le
    have t2 : |(z:ℝ) * w| ≤ R * H := by
      rw [abs_mul, mul_comm R]; exact mul_le_mul hz hw (abs_nonneg _) hHpos.le
    refine le_trans (abs_sub _ _) ?_
    linarith
  have r0 : |(ρ.1:ℝ)| ≤ R := by rw [hR]; linarith
  have r1 : |(ρ.2.1:ℝ)| ≤ R := by rw [hR]; linarith
  have r2 : |(ρ.2.2:ℝ)| ≤ R := by rw [hR]; linarith
  have b0 : |(m0:ℝ)| ≤ 2 * R * H := hb _ _ _ _ r2 p0 p2 r0
  have b1 : |((-m1 : ℤ) : ℝ)| ≤ 2 * R * H := by
    push_cast; rw [abs_neg]
    have := hb _ _ _ _ r2 p1 p2 r1
    rwa [hm1]
  have hRH : 1 ≤ 2 * R * H := by
    have : 1 ≤ R * H := one_le_mul_of_one_le_of_one_le hR1 hH
    linarith
  have hlow := htwo 1 0 (by decide) m0 (-m1) hm (2 * R * H) hRH b0 b1
  have e : (ρ.2.2:ℝ) * pairing P vv
      = ((m0:ℝ) * sqrt (P.l 1) - ((-m1 : ℤ) : ℝ) * sqrt (P.l 0)) / sqrt (P.l 1) := by
    have hm' : (ρ.2.2:ℝ) * pairing P vv - (vv.2.2:ℝ) * pairing P ρ = m0 + m1 * alpha P 1 := by
      rw [hm0, hm1]; unfold pairing; push_cast; ring
    rw [h, mul_zero, sub_zero] at hm'
    rw [hm']
    unfold alpha
    push_cast
    field_simp
    ring
  have h3 : c / (2 * R * H) ^ (2 * K + 1) / sqrt (P.l 1) ≤ |(ρ.2.2:ℝ)| * |pairing P vv| := by
    rw [← abs_mul, e, abs_div, abs_of_pos s1]
    exact div_le_div_of_nonneg_right hlow s1.le
  have e2 : c / (sqrt (P.l 1) * |(ρ.2.2:ℝ)| * (2 * R) ^ (2 * K + 1)) / H ^ (2 * K + 1)
      = (c / (2 * R * H) ^ (2 * K + 1) / sqrt (P.l 1)) / |(ρ.2.2:ℝ)| := by
    rw [mul_pow (2 * R) H]
    have := hr2.ne'
    field_simp
  rw [e2, div_le_iff₀ hr2]
  linarith [h3]

/-! ### Rays -/

/-- The cross product of two level vectors vanishes. -/
def Prop0 (x z : Fin 3 → ℕ) : Prop :=
  (x 1 : ℤ) * z 2 - (x 2 : ℤ) * z 1 = 0 ∧ (x 2 : ℤ) * z 0 - (x 0 : ℤ) * z 2 = 0 ∧
    (x 0 : ℤ) * z 1 - (x 1 : ℤ) * z 0 = 0

/-- A set of late small triples on one ray has at most `4B(2B+1)^2` elements. -/
lemma on_ray (B : ℕ) : ∃ T : ℕ, 1 ≤ T ∧ ∀ F : Finset (Fin 3 → ℕ),
    (∀ z ∈ F, Late T z ∧ Small P B z) → (∀ x ∈ F, ∀ z ∈ F, Prop0 x z) →
      F.card ≤ 4 * B * (2 * B + 1) ^ 2 := by
  obtain ⟨T, hray⟩ := ray_bound P B
  refine ⟨max T 1, le_max_right _ _, fun F hF hpar => ?_⟩
  rcases Finset.eq_empty_or_nonempty F with h0 | ⟨y, hy⟩
  · rw [h0]; simp
  have hy1 : ∀ i, 1 ≤ y i := fun i => le_trans (le_max_right _ _) ((hF y hy).1 i)
  set g : ℕ := Finset.univ.gcd y with hg
  have hg0 : g ≠ 0 := by
    intro h
    rw [hg, Finset.gcd_eq_zero_iff] at h
    have h1 := h 0 (Finset.mem_univ _)
    have h2 := hy1 0
    omega
  obtain ⟨w, hw, hw1⟩ := Finset.extract_gcd y (Finset.univ_nonempty (α := Fin 3))
  have hyw : ∀ i, y i = g * w i := fun i => hw i (Finset.mem_univ i)
  have hwpos : ∀ i, 0 < w i := by
    intro i
    refine Nat.pos_of_ne_zero (fun h => ?_)
    have h1 := hy1 i
    rw [hyw i, h, mul_zero] at h1
    omega
  have hmul : ∀ x ∈ F, ∀ i, x i = (x 0 / w 0) * w i := by
    intro x hx
    have hcr : ∀ i, w 0 * x i = x 0 * w i := by
      intro i
      have h := hpar y hy x hx
      have hz : (y 0 : ℤ) * x i = (x 0 : ℤ) * y i := by
        fin_cases i
        · show (y 0 : ℤ) * x 0 = (x 0 : ℤ) * y 0
          ring
        · show (y 0 : ℤ) * x 1 = (x 0 : ℤ) * y 1
          linear_combination h.2.2
        · show (y 0 : ℤ) * x 2 = (x 0 : ℤ) * y 2
          linear_combination -h.2.1
      have hz' : y 0 * x i = x 0 * y i := by exact_mod_cast hz
      rw [hyw 0, hyw i] at hz'
      apply Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hg0)
      calc g * (w 0 * x i) = g * w 0 * x i := by ring
        _ = x 0 * (g * w i) := hz'
        _ = g * (x 0 * w i) := by ring
    have hdvd : w 0 ∣ x 0 := by
      have h1 : w 0 ∣ Finset.univ.gcd (fun i => x 0 * w i) :=
        Finset.dvd_gcd (fun i _ => ⟨x i, (hcr i).symm⟩)
      rwa [Finset.gcd_mul_left, hw1, mul_one, normalize_eq] at h1
    intro i
    obtain ⟨k', hk'⟩ := hdvd
    have e : x 0 / w 0 = k' := by rw [hk']; exact Nat.mul_div_cancel_left _ (hwpos 0)
    rw [e]
    apply Nat.eq_of_mul_eq_mul_left (hwpos 0)
    rw [hcr i, hk']; ring
  set d : (Fin 3 → ℕ) → ℕ := fun x => x 0 / w 0 with hd
  have hinj : Set.InjOn d F := by
    intro x hx z hz h
    funext i
    rw [hmul x hx i, hmul z hz i]
    show d x * w i = d z * w i
    rw [h]
  have h := hray w (F.image d) (by
    intro m hm
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hm
    have e : (fun i => d x * w i) = x := funext fun i => (hmul x hx i).symm
    rw [e]
    exact ⟨fun i => le_trans (le_max_left _ _) ((hF x hx).1 i), (hF x hx).2⟩)
  rwa [Finset.card_image_of_injOn hinj] at h

/-- More than twice the ray bound forces three different rays. -/
lemma three_rays {M : ℕ} (F : Finset (Fin 3 → ℕ))
    (hray : ∀ G : Finset (Fin 3 → ℕ), G ⊆ F → (∀ x ∈ G, ∀ z ∈ G, Prop0 x z) → G.card ≤ M)
    (hpos : ∀ z ∈ F, 0 < z 0) (hcard : 2 * M < F.card) :
    ∃ a ∈ F, ∃ b ∈ F, ∃ c ∈ F, ¬ Prop0 a b ∧ ¬ Prop0 a c ∧ ¬ Prop0 b c := by
  classical
  have trans : ∀ a x z : Fin 3 → ℕ, 0 < a 0 → Prop0 a x → Prop0 a z → Prop0 x z := by
    intro a x z ha h1 h2
    have ha0 : (a 0 : ℤ) ≠ 0 := by exact_mod_cast ha.ne'
    have ex : ∀ i, (a 0 : ℤ) * x i = (x 0 : ℤ) * a i := by
      intro i
      fin_cases i
      · show (a 0 : ℤ) * x 0 = (x 0 : ℤ) * a 0
        ring
      · show (a 0 : ℤ) * x 1 = (x 0 : ℤ) * a 1
        linear_combination h1.2.2
      · show (a 0 : ℤ) * x 2 = (x 0 : ℤ) * a 2
        linear_combination -h1.2.1
    have ez : ∀ i, (a 0 : ℤ) * z i = (z 0 : ℤ) * a i := by
      intro i
      fin_cases i
      · show (a 0 : ℤ) * z 0 = (z 0 : ℤ) * a 0
        ring
      · show (a 0 : ℤ) * z 1 = (z 0 : ℤ) * a 1
        linear_combination h2.2.2
      · show (a 0 : ℤ) * z 2 = (z 0 : ℤ) * a 2
        linear_combination -h2.2.1
    have key : ∀ i j, (x i : ℤ) * z j - (x j : ℤ) * z i = 0 := by
      intro i j
      have h : (a 0 : ℤ) ^ 2 * ((x i : ℤ) * z j - (x j : ℤ) * z i) = 0 := by
        have e : (a 0 : ℤ) ^ 2 * ((x i : ℤ) * z j - (x j : ℤ) * z i)
            = ((a 0 : ℤ) * x i) * ((a 0 : ℤ) * z j) - ((a 0 : ℤ) * x j) * ((a 0 : ℤ) * z i) := by
          ring
        rw [e, ex, ex, ez, ez]; ring
      exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 ha0)
    exact ⟨key 1 2, key 2 0, key 0 1⟩
  have self : ∀ a : Fin 3 → ℕ, Prop0 a a := fun a => ⟨by ring, by ring, by ring⟩
  have cls : ∀ a ∈ F, (F.filter (fun w => Prop0 a w)).card ≤ M := by
    intro a ha
    refine hray _ (Finset.filter_subset _ _) (fun x hx z hz => ?_)
    rw [Finset.mem_filter] at hx hz
    exact trans a x z (hpos a ha) hx.2 hz.2
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) hcard)
  have h1 := cls a ha
  have s1 := Finset.card_filter_add_card_filter_not (s := F) (fun w => Prop0 a w)
  obtain ⟨b, hb⟩ : (F.filter (fun w => ¬ Prop0 a w)).Nonempty :=
    Finset.card_pos.mp (by omega)
  rw [Finset.mem_filter] at hb
  have h2 := cls b hb.1
  have h3 : (F.filter (fun w => Prop0 a w) ∪ F.filter (fun w => Prop0 b w)).card < F.card := by
    have := Finset.card_union_le (F.filter (fun w => Prop0 a w)) (F.filter (fun w => Prop0 b w))
    omega
  obtain ⟨c, hcF, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card h3
  rw [Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_filter] at hc
  exact ⟨a, ha, b, hb.1, c, hcF, hb.2, fun h => hc.1 ⟨hcF, h⟩, fun h => hc.2 ⟨hcF, h⟩⟩

/-! ### The three-term function in the plane -/

/-- The zeros of `a0 + a1 e^{-x} + a2 e^{-χx}` are at most two. -/
lemma plane_zeros {a0 a1 a2 χ : ℝ} (ha2 : a2 ≠ 0) (hχ0 : χ ≠ 0) (hχ1 : χ ≠ 1) :
    ∃ Z : Finset ℝ, Z.card ≤ 2 ∧
      ∀ x, x ∈ Z ↔ a0 + a1 * exp (-x) + a2 * exp (-(χ * x)) = 0 := by
  set F : ℝ → ℝ := fun x => a0 + a1 * exp (-x) + a2 * exp (-(χ * x)) with hF
  set F1 : ℝ → ℝ := fun x => -(a1 * exp (-x)) - χ * (a2 * exp (-(χ * x))) with hF1
  have hd : ∀ x, HasDerivAt F (F1 x) x := by
    intro x
    have e1 : HasDerivAt (fun x => exp (-x)) (-exp (-x)) x :=
      ((hasDerivAt_id x).neg.exp).congr_deriv (by simp)
    have e2 : HasDerivAt (fun x => exp (-(χ * x))) (-(χ * exp (-(χ * x)))) x :=
      (((hasDerivAt_id x).const_mul χ).neg.exp).congr_deriv (by simp [mul_comm])
    exact (((e1.const_mul a1).const_add a0).add (e2.const_mul a2)).congr_deriv (by
      simp only [hF1]; ring)
  have hone : ∀ u v, F1 u = 0 → F1 v = 0 → u = v := by
    intro u v hu hv
    have key : ∀ w, F1 w = 0 → a1 + χ * a2 * exp ((1 - χ) * w) = 0 := by
      intro w hw
      have e : exp (-(χ * w)) = exp (-w) * exp ((1 - χ) * w) := by
        rw [← exp_add]; ring_nf
      have h : exp (-w) * (a1 + χ * a2 * exp ((1 - χ) * w)) = 0 := by
        simp only [hF1] at hw
        rw [e] at hw
        linear_combination -hw
      exact (mul_eq_zero.mp h).resolve_left (exp_pos _).ne'
    have h1 := key u hu
    have h2 := key v hv
    have h3 : χ * a2 * (exp ((1 - χ) * u) - exp ((1 - χ) * v)) = 0 := by
      linear_combination h1 - h2
    have h4 := sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left (mul_ne_zero hχ0 ha2))
    exact mul_left_cancel₀ (sub_ne_zero.mpr (Ne.symm hχ1)) (exp_injective h4)
  have hbound : ∀ S : Finset ℝ, (∀ x ∈ S, F x = 0) → S.card ≤ 2 := by
    intro S hS
    by_contra hcon
    have hne : S.Nonempty := Finset.card_pos.mp (by omega)
    set x1 := S.min' hne with hx1
    have m1 : x1 ∈ S := S.min'_mem hne
    have c2 : 1 < (S.erase x1).card := by rw [Finset.card_erase_of_mem m1]; omega
    have hne2 : (S.erase x1).Nonempty := Finset.card_pos.mp (by omega)
    set x2 := (S.erase x1).min' hne2 with hx2
    have m2 : x2 ∈ S.erase x1 := (S.erase x1).min'_mem hne2
    have c3 : 0 < ((S.erase x1).erase x2).card := by rw [Finset.card_erase_of_mem m2]; omega
    obtain ⟨x3, m3⟩ := Finset.card_pos.mp c3
    have m3' := Finset.mem_erase.mp m3
    have m2' := Finset.mem_erase.mp m2
    have l12 : x1 < x2 := lt_of_le_of_ne (S.min'_le x2 m2'.2) (Ne.symm m2'.1)
    have l23 : x2 < x3 := lt_of_le_of_ne ((S.erase x1).min'_le x3 m3'.2) (Ne.symm m3'.1)
    have hc : Continuous F := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
    have z1 := hS x1 m1
    have z2 := hS x2 m2'.2
    have z3 := hS x3 (Finset.mem_erase.mp m3'.2).2
    obtain ⟨c1, h1, e1⟩ := exists_hasDerivAt_eq_zero l12 hc.continuousOn (z1.trans z2.symm)
      (fun x _ => hd x)
    obtain ⟨c2', h2, e2⟩ := exists_hasDerivAt_eq_zero l23 hc.continuousOn (z2.trans z3.symm)
      (fun x _ => hd x)
    have := hone c1 c2' e1 e2
    linarith [h1.2, h2.1]
  have hfin : {x | F x = 0}.Finite := by
    by_contra hinf
    obtain ⟨S, hS, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf 3
    have := hbound S (fun x hx => hS hx)
    omega
  refine ⟨hfin.toFinset, hbound _ (fun x hx => (Set.Finite.mem_toFinset hfin).mp hx), fun x => ?_⟩
  rw [Set.Finite.mem_toFinset]; rfl

/-- On a bounded interval a continuous function is small only near its zeros. -/
lemma near_zeros {F : ℝ → ℝ} (hF : Continuous F) (Z : Finset ℝ) (hZ : ∀ x, F x = 0 → x ∈ Z)
    (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x, |x| ≤ K → |F x| < η → ∃ r ∈ Z, |x - r| < ε := by
  set U : Set ℝ := ⋃ r ∈ Z, Metric.ball r ε with hU
  have hUo : IsOpen U := isOpen_biUnion (fun _ _ => Metric.isOpen_ball)
  set C : Set ℝ := Set.Icc (-K) K \ U with hC
  have hCc : IsCompact C := isCompact_Icc.diff hUo
  have conv : ∀ x, |x| ≤ K → x ∉ C → ∃ r ∈ Z, |x - r| < ε := by
    intro x hx hxC
    have h1 : x ∈ U := by
      by_contra h
      exact hxC ⟨abs_le.mp hx, h⟩
    rw [hU, Set.mem_iUnion₂] at h1
    obtain ⟨r, hr, hb⟩ := h1
    exact ⟨r, hr, by rwa [Metric.mem_ball, Real.dist_eq] at hb⟩
  rcases C.eq_empty_or_nonempty with h0 | hne
  · exact ⟨1, one_pos, fun x hx _ => conv x hx (by rw [h0]; simp)⟩
  obtain ⟨y, hy, hmin⟩ := hCc.exists_isMinOn hne (continuous_abs.comp hF).continuousOn
  have hy0 : 0 < |F y| := by
    rw [abs_pos]
    intro h
    apply hy.2
    rw [hU, Set.mem_iUnion₂]
    exact ⟨y, hZ y h, Metric.mem_ball_self hε⟩
  refine ⟨|F y|, hy0, fun x hx hlt => conv x hx (fun hxC => ?_)⟩
  exact absurd (hmin hxC) (not_le.mpr hlt)

/-! ### The reduction in the plane -/

/-- `x = log (Q at the second base) - log (Q at the first base)`. -/
noncomputable def xx (z : Fin 3 → ℕ) : ℝ := Lam P z 1 - Lam P z 0

/-- `u = n₁ - α₁ n`. -/
noncomputable def uu (z : Fin 3 → ℕ) : ℝ := (z 1 : ℝ) - alpha P 1 * z 0

noncomputable def Theta : ℝ := 2 * sqrt (P.l 0) * sqrt (P.l 1)

noncomputable def chi (ρ : ℤ × ℤ × ℤ) : ℝ :=
  -(ρ.2.1 : ℝ) / ρ.2.2 * (sqrt (P.l 2) / sqrt (P.l 1))

/-- The exact expansions of `x` and `y` for a level vector in the plane of the relation. -/
lemma plane_expansion {ρ : ℤ × ℤ × ℤ} (h2 : ρ.2.2 ≠ 0) (hrel : pairing P ρ = 0)
    (z : Fin 3 → ℕ) (hz : ρ.1 * (z 0 : ℤ) + ρ.2.1 * z 1 + ρ.2.2 * z 2 = 0) :
    xx P z = Theta P * z 0 * uu P z + P.l 1 * uu P z ^ 2 ∧
    Lam P z 2 - Lam P z 0
      = chi P ρ * xx P z + chi P ρ * (chi P ρ - 1) * P.l 1 * uu P z ^ 2 := by
  have h2r : (ρ.2.2 : ℝ) ≠ 0 := by exact_mod_cast h2
  have s0 : sqrt (P.l 0) ≠ 0 := (sqrt_pos.mpr (l_pos P 0)).ne'
  have s1 : sqrt (P.l 1) ≠ 0 := (sqrt_pos.mpr (l_pos P 1)).ne'
  have s2 : sqrt (P.l 2) ≠ 0 := (sqrt_pos.mpr (l_pos P 2)).ne'
  have e0 : P.l 0 = sqrt (P.l 0) ^ 2 := (sq_sqrt (l_pos P 0).le).symm
  have e1 : P.l 1 = sqrt (P.l 1) ^ 2 := (sq_sqrt (l_pos P 1).le).symm
  have e2 : P.l 2 = sqrt (P.l 2) ^ 2 := (sq_sqrt (l_pos P 2).le).symm
  have hz1 : (z 1 : ℝ) = alpha P 1 * z 0 + uu P z := by unfold uu; ring
  have hz2 : (z 2 : ℝ) = alpha P 2 * z 0 + (-(ρ.2.1 : ℝ) / ρ.2.2) * uu P z := by
    have hzr : (ρ.1 : ℝ) * z 0 + ρ.2.1 * z 1 + ρ.2.2 * z 2 = 0 := by exact_mod_cast hz
    have hr : (ρ.1 : ℝ) + ρ.2.1 * alpha P 1 + ρ.2.2 * alpha P 2 = 0 := hrel
    have h : (ρ.2.2 : ℝ) * ((z 2 : ℝ) - alpha P 2 * z 0) = -(ρ.2.1 : ℝ) * uu P z := by
      unfold uu
      linear_combination hzr - (z 0 : ℝ) * hr
    field_simp
    linear_combination h
  have hx : xx P z = Theta P * z 0 * uu P z + P.l 1 * uu P z ^ 2 := by
    unfold xx Lam
    rw [hz1]
    unfold Theta alpha
    rw [e0, e1]
    simp only [sqrt_sq (sqrt_nonneg _)]
    field_simp
    ring
  refine ⟨hx, ?_⟩
  rw [hx]
  unfold Lam
  rw [hz2]
  unfold chi Theta alpha
  rw [e0, e1, e2]
  simp only [sqrt_sq (sqrt_nonneg _)]
  field_simp
  ring

lemma chi_ne {ρ : ℤ × ℤ × ℤ} (hρ : ρ ≠ (0, 0, 0)) (hrel : pairing P ρ = 0) :
    chi P ρ ≠ 0 ∧ chi P ρ ≠ 1 := by
  obtain ⟨-, h1, h2⟩ := relation_entries P hρ hrel
  have h1r : (ρ.2.1 : ℝ) ≠ 0 := by exact_mod_cast h1
  have h2r : (ρ.2.2 : ℝ) ≠ 0 := by exact_mod_cast h2
  have s1 : sqrt (P.l 1) ≠ 0 := (sqrt_pos.mpr (l_pos P 1)).ne'
  have s2 : sqrt (P.l 2) ≠ 0 := (sqrt_pos.mpr (l_pos P 2)).ne'
  refine ⟨mul_ne_zero (div_ne_zero (neg_ne_zero.mpr h1r) h2r) (div_ne_zero s2 s1), fun h => ?_⟩
  unfold chi at h
  have e : (ρ.2.1 : ℝ) * sqrt (P.l 2) = ((-ρ.2.2 : ℤ) : ℝ) * sqrt (P.l 1) := by
    field_simp at h
    push_cast
    linear_combination -h
  obtain ⟨a, -⟩ := sqrt_indep P (show (2 : Fin 3) ≠ 1 by decide) e
  exact h1 a

/-- The entries of the near-resonant vector, indexed by the bases. -/
def byBase (σ : Equiv.Perm (Fin 3)) (a b c : ℤ) (i : Fin 3) : ℤ := ![a, b, c] (σ.symm i)

lemma byBase_sum (σ : Equiv.Perm (Fin 3)) (a b c : ℤ) (z : Fin 3 → ℕ) :
    (byBase σ a b c 0 : ℝ) + byBase σ a b c 1 * exp (-(Lam P z 1 - Lam P z 0))
        + byBase σ a b c 2 * exp (-(Lam P z 2 - Lam P z 0))
      = exp (-(Lam P z (σ 0) - Lam P z 0))
        * ((a:ℝ) + b * exp (-(XX P z σ)) + c * exp (-(YY P z σ))) := by
  set f : Fin 3 → ℝ := fun i => (byBase σ a b c i : ℝ) * exp (-(Lam P z i - Lam P z 0)) with hf
  have h := Equiv.sum_comp σ f
  rw [Fin.sum_univ_three, Fin.sum_univ_three] at h
  have e0 : f 0 = (byBase σ a b c 0 : ℝ) := by simp [hf]
  have b0 : byBase σ a b c (σ 0) = a := by simp [byBase]
  have b1 : byBase σ a b c (σ 1) = b := by simp [byBase]
  have b2 : byBase σ a b c (σ 2) = c := by simp [byBase]
  have g : ∀ i, f i = (byBase σ a b c i : ℝ) * exp (-(Lam P z i - Lam P z 0)) := fun i => rfl
  rw [e0, g (σ 0), g (σ 1), g (σ 2), b0, b1, b2, g 1, g 2] at h
  rw [← h]
  have s1 : exp (-(Lam P z (σ 1) - Lam P z 0))
      = exp (-(Lam P z (σ 0) - Lam P z 0)) * exp (-(XX P z σ)) := by
    rw [← exp_add]; unfold XX; ring_nf
  have s2 : exp (-(Lam P z (σ 2) - Lam P z 0))
      = exp (-(Lam P z (σ 0) - Lam P z 0)) * exp (-(YY P z σ)) := by
    rw [← exp_add]; unfold YY; ring_nf
  rw [s1, s2]; ring

/-- Late small triples in the plane: `x` is bounded, `u = O(1/n)`, the near-resonance holds in
the variables `x, u`, and `x` is a near-zero of the three-term function. -/
lemma plane_bounds {ρ : ℤ × ℤ × ℤ} (hρ : ρ ≠ (0, 0, 0)) (hrel : pairing P ρ = 0) (B : ℕ) :
    ∃ T N1 : ℕ, ∃ K C0 : ℝ, ∀ z : Fin 3 → ℕ, Late T z → N1 ≤ z 0 →
      ρ.1 * (z 0 : ℤ) + ρ.2.1 * z 1 + ρ.2.2 * z 2 = 0 →
      ∀ (σ : Equiv.Perm (Fin 3)) (a b c : ℤ), Res P B z σ a b c →
        (∀ i, byBase σ a b c i ≠ 0 ∧ |byBase σ a b c i| ≤ B) ∧
        |xx P z| ≤ K ∧ |uu P z| ≤ C0 / (z 0 : ℝ) ∧
        |(byBase σ a b c 0 : ℝ) + byBase σ a b c 1 * exp (-(xx P z))
          + byBase σ a b c 2 * exp (-(chi P ρ * xx P z)
              - chi P ρ * (chi P ρ - 1) * P.l 1 * uu P z ^ 2)| ≤ C0 / (z 0 : ℝ) ^ 3 ∧
        |(byBase σ a b c 0 : ℝ) + byBase σ a b c 1 * exp (-(xx P z))
          + byBase σ a b c 2 * exp (-(chi P ρ * xx P z))| ≤ C0 / (z 0 : ℝ) ^ 2 := by
  obtain ⟨-, -, h2⟩ := relation_entries P hρ hrel
  obtain ⟨hχ0, hχ1⟩ := chi_ne P hρ hrel
  obtain ⟨T1, K1, htight⟩ := tight P B
  obtain ⟨T2, C, hC, hlev⟩ := levels P B
  set χ : ℝ := chi P ρ with hχ
  set E : ℝ := χ * (χ - 1) * P.l 1 with hE
  set K : ℝ := (|log (4 * B)| + 1) * (1 + 1 / |χ| + 1 / |1 - χ|) with hK
  set K2 : ℝ := K + (|χ| * K + 1) with hK2
  have hχa : 0 < |χ| := abs_pos.mpr hχ0
  have hχ1a : 0 < |1 - χ| := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hχ1))
  have hL0 : 0 ≤ |log (4 * B)| := abs_nonneg _
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hTh : 0 < Theta P := by
    unfold Theta
    exact mul_pos (mul_pos two_pos (sqrt_pos.mpr (l_pos P 0))) (sqrt_pos.mpr (l_pos P 1))
  have hl1 : 0 < P.l 1 := l_pos P 1
  set C3 : ℝ := |E| * (2 * K / Theta P * 2) ^ 2 with hC3
  set Cu : ℝ := 2 * K / Theta P with hCu
  have hCu0 : 0 ≤ Cu := by rw [hCu]; positivity
  set C0 : ℝ := Cu + (B:ℝ) * exp K2 + ((B:ℝ) * exp K2 + (B:ℝ) * exp (|χ| * K) * (2 * |E| * Cu ^ 2))
    with hC0
  set a3 : ℝ := |E| + 1 with ha3
  have ha30 : 0 < a3 := by rw [ha3]; positivity
  have hev : ∀ᶠ n : ℝ in atTop, 1 ≤ n ∧ C * log n / n ≤ min 1 (1 / a3) ∧
      2 * P.l 1 ≤ Theta P * n ∧ n ^ 3 * exp (-(0.4) * n) < 1 ∧ |E| * Cu ^ 2 + Cu ≤ n := by
    have h3 := pow_exp_small 3 (b := 0.4) (ε := 1) (by norm_num) one_pos
    have h1 := log_pow_small 1 (ε := min 1 (1 / a3) / (C + 1))
      (div_pos (lt_min one_pos (div_pos one_pos ha30)) (by linarith))
    filter_upwards [eventually_ge_atTop (1:ℝ), h1, h3,
      eventually_ge_atTop (2 * P.l 1 / Theta P), eventually_ge_atTop (|E| * Cu ^ 2 + Cu)]
      with n b1 b2 b3 b4 b5
    have hn0 : 0 < n := lt_of_lt_of_le one_pos b1
    refine ⟨b1, ?_, ?_, b3, b5⟩
    · rw [pow_one] at b2
      rw [div_le_iff₀ hn0]
      have h2n : log n ≤ log (2 * n) := log_le_log hn0 (by linarith)
      have h4 := mul_le_mul_of_nonneg_left b2 (show 0 ≤ C + 1 by linarith)
      have e : (C + 1) * (min 1 (1 / a3) / (C + 1) * n) = min 1 (1 / a3) * n := by
        have : C + 1 ≠ 0 := by linarith
        field_simp
      rw [e] at h4
      have h5 : C * log n ≤ (C + 1) * log (2 * n) :=
        mul_le_mul (by linarith) h2n (log_nonneg b1) (by linarith)
      linarith
    · rw [div_le_iff₀ hTh] at b4
      linarith
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  refine ⟨max T1 T2, ⌈x0⌉₊, K, C0, fun z hlate hN hz σ a b c h => ?_⟩
  have hl1' : Late T1 z := fun i => le_trans (le_max_left _ _) (hlate i)
  have hl2' : Late T2 z := fun i => le_trans (le_max_right _ _) (hlate i)
  obtain ⟨hX, hb, hc, -⟩ := htight z σ a b c hl1' h
  obtain ⟨hdev, hlow, -, -⟩ := hlev z σ a b c hl2' h
  set n : ℝ := (z 0 : ℝ) with hn
  have hnx : x0 ≤ n := le_trans (Nat.le_ceil _) (by rw [hn]; exact_mod_cast hN)
  obtain ⟨f1, f2, f3, f4, f5⟩ := hx0 n hnx
  have hnpos : 0 < n := lt_of_lt_of_le one_pos f1
  have hA : ∀ i, byBase σ a b c i ≠ 0 ∧ |byBase σ a b c i| ≤ B := by
    intro i
    obtain ⟨k, rfl⟩ := σ.surjective i
    fin_cases k
    · simpa [byBase] using ⟨h.ha, h.hA⟩
    · simpa [byBase] using ⟨hb, h.hB⟩
    · simpa [byBase] using ⟨hc, h.hC⟩
  have hu1 : |uu P z| ≤ min 1 (1 / a3) := le_trans (hdev 1) f2
  have hu11 : |uu P z| ≤ 1 := le_trans hu1 (min_le_left _ _)
  have hEu : |E| * uu P z ^ 2 ≤ 1 := by
    have h1 : |uu P z| ≤ 1 / a3 := le_trans hu1 (min_le_right _ _)
    have h3 : uu P z ^ 2 ≤ |uu P z| := by
      rw [← sq_abs, sq]
      exact mul_le_of_le_one_left (abs_nonneg _) hu11
    have h4 : |E| * |uu P z| ≤ a3 * (1 / a3) :=
      mul_le_mul (by rw [ha3]; linarith) h1 (abs_nonneg _) ha30.le
    rw [mul_one_div_cancel ha30.ne'] at h4
    exact le_trans (mul_le_mul_of_nonneg_left h3 (abs_nonneg _)) h4
  obtain ⟨ex, ey⟩ := plane_expansion P h2 hrel z hz
  rw [← hχ] at ey
  set x : ℝ := xx P z with hx
  set u : ℝ := uu P z with hu
  set y : ℝ := Lam P z 2 - Lam P z 0 with hy
  have hEu2 : |y - χ * x| ≤ 1 := by
    have e : y - χ * x = E * u ^ 2 := by rw [ey, hE]; ring
    rw [e, abs_mul, abs_of_nonneg (sq_nonneg u)]
    exact hEu
  -- the two smallest periods are comparable
  have hxK : |x| ≤ K := by
    have hX0 : 0 < XX P z σ := by unfold XX; linarith [h.o1]
    have hXa : |Lam P z (σ 1) - Lam P z (σ 0)| ≤ |log (4 * B)| := by
      unfold XX at hX0 hX
      rw [abs_of_pos hX0]
      exact le_trans hX (le_abs_self _)
    have hv : ∀ i j : Fin 3, i ≠ j →
        |Lam P z i - Lam P z j| ≤ |log (4 * B)| → |x| ≤ K := by
      have big : ∀ r : ℝ, r ≤ 1 + 1 / |χ| + 1 / |1 - χ| → |x| ≤ (|log (4 * B)| + 1) * r →
          |x| ≤ K := by
        intro r hr h
        exact le_trans h (mul_le_mul_of_nonneg_left hr (by linarith))
      have p1 : 0 ≤ 1 / |χ| := by positivity
      have p2 : 0 ≤ 1 / |1 - χ| := by positivity
      have c01 : |x| ≤ |log (4 * B)| → |x| ≤ K := fun h =>
        big 1 (by linarith) (by linarith)
      have c02 : |y| ≤ |log (4 * B)| → |x| ≤ K := by
        intro h
        have h1 : |χ| * |x| ≤ |log (4 * B)| + 1 := by
          rw [← abs_mul]
          have h3 := abs_sub y (y - χ * x)
          have e : y - (y - χ * x) = χ * x := by ring
          rw [e] at h3
          linarith
        refine big (1 / |χ|) (by linarith) ?_
        rw [mul_one_div, le_div_iff₀ hχa, mul_comm]
        exact h1
      have c12 : |x - y| ≤ |log (4 * B)| → |x| ≤ K := by
        intro h
        have h1 : |1 - χ| * |x| ≤ |log (4 * B)| + 1 := by
          rw [← abs_mul]
          have e : (1 - χ) * x = (x - y) + (y - χ * x) := by ring
          rw [e]
          exact le_trans (abs_add_le _ _) (by linarith)
        refine big (1 / |1 - χ|) (by linarith) ?_
        rw [mul_one_div, le_div_iff₀ hχ1a, mul_comm]
        exact h1
      have x01 : Lam P z 1 - Lam P z 0 = x := by rw [hx]; rfl
      have x12 : Lam P z 1 - Lam P z 2 = x - y := by rw [← x01, hy]; ring
      intro i j hij hv
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · change |Lam P z 0 - Lam P z 1| ≤ _ at hv
        rw [abs_sub_comm, x01] at hv
        exact c01 hv
      · change |Lam P z 0 - Lam P z 2| ≤ _ at hv
        rw [abs_sub_comm, ← hy] at hv
        exact c02 hv
      · change |Lam P z 1 - Lam P z 0| ≤ _ at hv
        rw [x01] at hv
        exact c01 hv
      · exact absurd rfl hij
      · change |Lam P z 1 - Lam P z 2| ≤ _ at hv
        rw [x12] at hv
        exact c12 hv
      · change |Lam P z 2 - Lam P z 0| ≤ _ at hv
        rw [← hy] at hv
        exact c02 hv
      · change |Lam P z 2 - Lam P z 1| ≤ _ at hv
        rw [abs_sub_comm, x12] at hv
        exact c12 hv
      · exact absurd rfl hij
    exact hv (σ 1) (σ 0) (fun hc => absurd (σ.injective hc) (by decide)) hXa
  have hyK : |y| ≤ |χ| * K + 1 := by
    have e : y = χ * x + (y - χ * x) := by ring
    rw [e]
    refine le_trans (abs_add_le _ _) (add_le_add ?_ hEu2)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hxK (abs_nonneg _)
  have huC : |u| ≤ Cu / n := by
    have h1 : Theta P * n / 2 ≤ |Theta P * n + P.l 1 * u| := by
      have h3 : |P.l 1 * u| ≤ P.l 1 := by
        rw [abs_mul, abs_of_pos hl1]
        exact mul_le_of_le_one_right hl1.le hu11
      have h4 := (abs_le.mp h3).1
      refine le_trans ?_ (le_abs_self _)
      linarith
    have h5 : |u| * (Theta P * n / 2) ≤ K := by
      have h6 : |u| * |Theta P * n + P.l 1 * u| = |x| := by
        rw [← abs_mul]; congr 1; rw [ex]; ring
      exact le_trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) (h6.le.trans hxK)
    rw [le_div_iff₀ hnpos, hCu, le_div_iff₀ hTh]
    have e : |u| * n * Theta P = 2 * (|u| * (Theta P * n / 2)) := by ring
    rw [e]; linarith
  have hres : |(byBase σ a b c 0 : ℝ) + byBase σ a b c 1 * exp (-x)
      + byBase σ a b c 2 * exp (-y)| ≤ exp K2 / n ^ 3 := by
    have hsum := byBase_sum P σ a b c z
    have x01 : Lam P z 1 - Lam P z 0 = x := by rw [hx]; rfl
    rw [x01, ← hy] at hsum
    rw [hsum, abs_mul, abs_of_pos (exp_pos _)]
    have hm : -(Lam P z (σ 0) - Lam P z 0) ≤ K2 := by
      have a1 := abs_le.mp hxK
      have a2 := abs_le.mp hyK
      have all : ∀ i, -K2 ≤ Lam P z i - Lam P z 0 := by
        intro i
        have p : 0 ≤ |χ| * K := mul_nonneg (abs_nonneg _) hK0
        fin_cases i
        · show -K2 ≤ Lam P z 0 - Lam P z 0
          rw [sub_self, hK2]; linarith
        · show -K2 ≤ Lam P z 1 - Lam P z 0
          rw [x01, hK2]; linarith [a1.1]
        · show -K2 ≤ Lam P z 2 - Lam P z 0
          rw [← hy, hK2]; linarith [a2.1]
      linarith [all (σ 0)]
    have h1 := h.near
    have h3 : exp (-(tt P z σ) / 2) ≤ 1 / n ^ 3 := by
      have h4 : exp (-(tt P z σ) / 2) ≤ exp (-(0.4) * n) := exp_le_exp.mpr (by linarith)
      rw [le_div_iff₀ (pow_pos hnpos 3)]
      have h5 := mul_le_mul_of_nonneg_right h4 (pow_nonneg hnpos.le 3)
      rw [mul_comm (exp (-(0.4) * n))] at h5
      linarith
    have h6 := mul_le_mul (exp_le_exp.mpr hm) (le_trans h1.le h3) (abs_nonneg _) (exp_pos _).le
    rwa [mul_one_div] at h6
  have hBr : (1:ℝ) ≤ B := by
    have h1 : (1:ℤ) ≤ |a| := Int.one_le_abs h.ha
    exact_mod_cast le_trans h1 h.hA
  have hres' : |(byBase σ a b c 0 : ℝ) + byBase σ a b c 1 * exp (-x)
      + byBase σ a b c 2 * exp (-y)| ≤ (B:ℝ) * exp K2 / n ^ 3 :=
    le_trans hres (div_le_div_of_nonneg_right (le_mul_of_one_le_left (exp_pos _).le hBr)
      (pow_nonneg hnpos.le _))
  have hC0a : Cu ≤ C0 := by
    rw [hC0]
    have p1 : 0 ≤ (B:ℝ) * exp K2 := by positivity
    have p2 : 0 ≤ (B:ℝ) * exp (|χ| * K) * (2 * |E| * Cu ^ 2) := by positivity
    linarith
  have hC0b : (B:ℝ) * exp K2 ≤ C0 := by
    rw [hC0]
    have p1 : 0 ≤ (B:ℝ) * exp K2 := by positivity
    have p2 : 0 ≤ (B:ℝ) * exp (|χ| * K) * (2 * |E| * Cu ^ 2) := by positivity
    linarith
  have hC0c : (B:ℝ) * exp K2 + (B:ℝ) * exp (|χ| * K) * (2 * |E| * Cu ^ 2) ≤ C0 := by
    rw [hC0]
    have p1 : 0 ≤ (B:ℝ) * exp K2 := by positivity
    linarith
  have ey' : -(χ * x) - χ * (χ - 1) * P.l 1 * u ^ 2 = -y := by rw [ey]; ring
  refine ⟨hA, hxK, le_trans huC (div_le_div_of_nonneg_right hC0a hnpos.le), ?_, ?_⟩
  · rw [ey']
    exact le_trans hres' (div_le_div_of_nonneg_right hC0b (pow_nonneg hnpos.le _))
  · have hA2 : |(byBase σ a b c 2 : ℝ)| ≤ B := by exact_mod_cast (hA 2).2
    have hdiff : |exp (-(χ * x)) - exp (-y)| ≤ exp (|χ| * K) * (2 * |E| * (Cu / n) ^ 2) := by
      have e : exp (-(χ * x)) - exp (-y) = -(exp (-(χ * x)) * (exp (-(E * u ^ 2)) - 1)) := by
        have e1 : exp (-y) = exp (-(χ * x)) * exp (-(E * u ^ 2)) := by
          rw [← exp_add]; congr 1; rw [ey, hE]; ring
        rw [e1]; ring
      rw [e, abs_neg, abs_mul, abs_of_pos (exp_pos _)]
      have h1 : |-(E * u ^ 2)| ≤ 1 := by
        rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg u)]; exact hEu
      have h3 := Real.abs_exp_sub_one_le h1
      rw [abs_neg, abs_mul, abs_of_nonneg (sq_nonneg u)] at h3
      have h4 : -(χ * x) ≤ |χ| * K := by
        refine le_trans (neg_le_abs _) ?_
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left hxK (abs_nonneg _)
      have h5 : u ^ 2 ≤ (Cu / n) ^ 2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) huC 2
      have h6 : 2 * (|E| * u ^ 2) ≤ 2 * |E| * (Cu / n) ^ 2 := by
        have := mul_le_mul_of_nonneg_left h5 (show 0 ≤ 2 * |E| by positivity)
        linarith
      exact mul_le_mul (exp_le_exp.mpr h4) (le_trans h3 h6) (abs_nonneg _) (exp_pos _).le
    have hsplit : |(byBase σ a b c 0 : ℝ) + byBase σ a b c 1 * exp (-x)
        + byBase σ a b c 2 * exp (-(χ * x))|
        ≤ (B:ℝ) * exp K2 / n ^ 3 + B * (exp (|χ| * K) * (2 * |E| * (Cu / n) ^ 2)) := by
      have e : (byBase σ a b c 0 : ℝ) + byBase σ a b c 1 * exp (-x)
          + byBase σ a b c 2 * exp (-(χ * x))
          = ((byBase σ a b c 0 : ℝ) + byBase σ a b c 1 * exp (-x)
              + byBase σ a b c 2 * exp (-y))
            + byBase σ a b c 2 * (exp (-(χ * x)) - exp (-y)) := by ring
      rw [e]
      refine le_trans (abs_add_le _ _) (add_le_add hres' ?_)
      rw [abs_mul]
      exact mul_le_mul hA2 hdiff (abs_nonneg _) (Nat.cast_nonneg _)
    refine le_trans hsplit ?_
    have h3 : (B:ℝ) * exp K2 / n ^ 3 ≤ (B:ℝ) * exp K2 / n ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (pow_pos hnpos 2)
        (pow_le_pow_right₀ f1 (by norm_num))
    have e : (B:ℝ) * (exp (|χ| * K) * (2 * |E| * (Cu / n) ^ 2))
        = (B:ℝ) * exp (|χ| * K) * (2 * |E| * Cu ^ 2) / n ^ 2 := by
      rw [div_pow]; ring
    rw [e]
    refine le_trans (add_le_add h3 le_rfl) ?_
    rw [← add_div]
    exact div_le_div_of_nonneg_right hC0c (pow_nonneg hnpos.le _)

/-! ### Windows and Corollary 6.23 -/

set_option maxHeartbeats 2000000 in
/-- In case of an exact relation, a window `[N, Λ N]` holds at most `M` late small triples,
with `M` independent of `Λ`. -/
theorem window_bound (hI : ¬ Indep P) (hGS : NotQuadratic (alpha P 1)) (B : ℕ) :
    ∃ T M : ℕ, 1 ≤ T ∧ ∀ Λ : ℕ, 1 ≤ Λ → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N →
      ∀ S : Finset (Fin 3 → ℕ),
        (∀ z ∈ S, Late T z ∧ Small P B z ∧ N ≤ z 0 ∧ z 0 ≤ Λ * N) → S.card ≤ M := by
  classical
  -- the relation
  obtain ⟨ρ, hρ, hrel⟩ : ∃ ρ : ℤ × ℤ × ℤ, ρ ≠ (0, 0, 0) ∧ pairing P ρ = 0 := by
    by_contra hcon
    push Not at hcon
    apply hI
    intro a b c h
    by_contra hne
    have : (a, b, c) ≠ ((0, 0, 0) : ℤ × ℤ × ℤ) := by
      intro e
      simp only [Prod.mk.injEq] at e
      exact hne e
    exact hcon (a, b, c) this h
  obtain ⟨h0r, h1r, h2⟩ := relation_entries P hρ hrel
  obtain ⟨hχ0, hχ1⟩ := chi_ne P hρ hrel
  set χ : ℝ := chi P ρ with hχ
  obtain ⟨c, hc, k, hoff⟩ := off_plane P hρ hrel
  obtain ⟨TR, hTR1, hray⟩ := on_ray P B
  obtain ⟨TP, N1, K, C0, hplane⟩ := plane_bounds P hρ hrel B
  obtain ⟨TL, C, hC, hlev⟩ := levels P B
  set MB : ℕ := 4 * B * (2 * B + 1) ^ 2 with hMB
  set T : ℕ := max TR (max TP TL) with hT
  set M : ℕ := 4 * (2 * B + 1) ^ 3 * (2 * MB) + MB with hM
  refine ⟨T, M, le_trans hTR1 (le_max_left _ _), fun Λ hΛ => ?_⟩
  -- the zero sets
  set Fv : ℤ × ℤ × ℤ → ℝ → ℝ := fun A x =>
    (A.1:ℝ) + A.2.1 * exp (-x) + A.2.2 * exp (-(χ * x)) with hFv
  have hzeros : ∀ A : ℤ × ℤ × ℤ, ∃ Z : Finset ℝ, A.2.2 ≠ 0 →
      Z.card ≤ 2 ∧ ∀ x, x ∈ Z ↔ Fv A x = 0 := by
    intro A
    by_cases hA : A.2.2 = 0
    · exact ⟨∅, fun h => absurd hA h⟩
    obtain ⟨Z, hZ⟩ := plane_zeros (a0 := (A.1:ℝ)) (a1 := (A.2.1:ℝ)) (a2 := (A.2.2:ℝ)) (χ := χ)
      (by exact_mod_cast hA) hχ0 hχ1
    exact ⟨Z, fun _ => hZ⟩
  choose Z hZ using hzeros
  set box3 : Finset (ℤ × ℤ × ℤ) :=
    Finset.Icc (-(B:ℤ)) B ×ˢ (Finset.Icc (-(B:ℤ)) B ×ˢ Finset.Icc (-(B:ℤ)) B) with hbox3
  set box2 : Finset (ℤ × ℤ × ℤ) := box3.filter (fun A => A.2.2 ≠ 0) with hbox2
  set V : Finset ((ℤ × ℤ × ℤ) × ℝ × ℤ) :=
    box2.biUnion (fun A => ((Z A) ×ˢ ({1, -1} : Finset ℤ)).image (fun p => (A, p.1, p.2))) with hV
  have hVcard : V.card ≤ 4 * (2 * B + 1) ^ 3 := by
    have h1 : (Finset.Icc (-(B:ℤ)) B).card = 2 * B + 1 := by rw [Int.card_Icc]; omega
    have h3 : box3.card = (2 * B + 1) ^ 3 := by
      rw [hbox3, Finset.card_product, Finset.card_product, h1]; ring
    have h4 : box2.card ≤ (2 * B + 1) ^ 3 := h3 ▸ Finset.card_filter_le _ _
    have h5 : ∀ A ∈ box2,
        (((Z A) ×ˢ ({1, -1} : Finset ℤ)).image (fun p => (A, p.1, p.2))).card ≤ 4 := by
      intro A hA
      rw [hbox2, Finset.mem_filter] at hA
      refine le_trans Finset.card_image_le ?_
      rw [Finset.card_product]
      have z2 := (hZ A hA.2).1
      have s2 : ({1, -1} : Finset ℤ).card ≤ 2 := Finset.card_le_two
      exact le_trans (Nat.mul_le_mul z2 s2) (by norm_num)
    rw [hV]
    refine le_trans (Finset.card_biUnion_le_card_mul _ _ 4 h5) ?_
    rw [mul_comm]
    exact Nat.mul_le_mul_left 4 h4
  -- large levels
  have hev : ∀ᶠ N : ℕ in atTop, N1 ≤ N ∧ 1 ≤ N ∧ Λ ≤ N ∧
      C * log ((Λ:ℝ) * N) / N < 1 / 2 ∧
      2 * (C * log ((Λ:ℝ) * N) / N) ^ 2 < c / (8 * Λ * C * log ((Λ:ℝ) * N) + 1) ^ k := by
    have hreal : ∀ᶠ x : ℝ in atTop, 1 ≤ x ∧ (Λ:ℝ) ≤ x ∧ C * log ((Λ:ℝ) * x) / x < 1 / 2 ∧
        2 * (C * log ((Λ:ℝ) * x) / x) ^ 2 < c / (8 * Λ * C * log ((Λ:ℝ) * x) + 1) ^ k := by
      set D : ℝ := 16 * Λ * C + 1 with hD
      have hΛr : (1:ℝ) ≤ Λ := by exact_mod_cast hΛ
      have hD1 : 1 ≤ D := by
        have : 0 ≤ 16 * (Λ:ℝ) * C := by positivity
        rw [hD]; linarith
      have h1 := log_pow_small 1 (ε := 1 / (8 * (C + 1))) (div_pos one_pos (by linarith))
      set Q : ℝ := c / (8 * C ^ 2 * D ^ k + 1) with hQ
      have hQpos : 0 < Q := div_pos hc (by positivity)
      have h3 := log_pow_small (k + 2) (ε := Q) hQpos
      have h4 : ∀ᶠ x : ℝ in atTop, 1 ≤ log (2 * x) :=
        (tendsto_log_atTop.comp (Tendsto.const_mul_atTop (by norm_num : (0:ℝ) < 2)
          tendsto_id)).eventually (eventually_ge_atTop 1)
      filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (Λ:ℝ), h1, h3, h4]
        with x b1 b2 b3 b4 b5
      have hx0 : 0 < x := lt_of_lt_of_le one_pos b1
      have hlg : log ((Λ:ℝ) * x) ≤ 2 * log (2 * x) := by
        have h6 : log ((Λ:ℝ) * x) ≤ log ((2 * x) ^ 2) := by
          refine log_le_log (mul_pos (lt_of_lt_of_le one_pos hΛr) hx0) ?_
          have h7 : (Λ:ℝ) * x ≤ x * x := mul_le_mul_of_nonneg_right b2 hx0.le
          nlinarith
        rw [log_pow] at h6
        simpa using h6
      have hlg0 : 0 ≤ log ((Λ:ℝ) * x) := log_nonneg (one_le_mul_of_one_le_of_one_le hΛr b1)
      set L : ℝ := log (2 * x) with hL
      rw [pow_one] at b3
      have hCL : C * log ((Λ:ℝ) * x) ≤ C * (2 * L) := mul_le_mul_of_nonneg_left hlg hC
      have hsmall : C * log ((Λ:ℝ) * x) / x < 1 / 2 := by
        rw [div_lt_iff₀ hx0]
        have h8 := mul_le_mul_of_nonneg_left b3 (show 0 ≤ 8 * (C + 1) by linarith)
        have e : 8 * (C + 1) * (1 / (8 * (C + 1)) * x) = x := by
          have : C + 1 ≠ 0 := by linarith
          field_simp
        rw [e] at h8
        have h9 : 0 ≤ C * L := mul_nonneg hC (le_trans zero_le_one b5)
        linarith
      refine ⟨b1, b2, hsmall, ?_⟩
      have hden : 8 * (Λ:ℝ) * C * log ((Λ:ℝ) * x) + 1 ≤ D * L := by
        have h6 := mul_le_mul_of_nonneg_left hlg (show 0 ≤ 8 * (Λ:ℝ) * C by positivity)
        have e : D * L = 8 * (Λ:ℝ) * C * (2 * L) + L := by rw [hD]; ring
        linarith
      have hdenpos : 0 < 8 * (Λ:ℝ) * C * log ((Λ:ℝ) * x) + 1 := by
        have : 0 ≤ 8 * (Λ:ℝ) * C * log ((Λ:ℝ) * x) := mul_nonneg (by positivity) hlg0
        linarith
      rw [lt_div_iff₀ (pow_pos hdenpos _)]
      have h10 : 2 * (C * log ((Λ:ℝ) * x) / x) ^ 2 ≤ 8 * C ^ 2 * L ^ 2 / x ^ 2 := by
        rw [div_pow]
        have h11 : (C * log ((Λ:ℝ) * x)) ^ 2 ≤ (C * (2 * L)) ^ 2 :=
          pow_le_pow_left₀ (mul_nonneg hC hlg0) hCL 2
        have e : 8 * C ^ 2 * L ^ 2 / x ^ 2 = 2 * ((C * (2 * L)) ^ 2 / x ^ 2) := by ring
        rw [e]
        exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h11 (sq_nonneg _))
          (by norm_num)
      have h12 : (8 * (Λ:ℝ) * C * log ((Λ:ℝ) * x) + 1) ^ k ≤ (D * L) ^ k :=
        pow_le_pow_left₀ hdenpos.le hden k
      have h13 := mul_le_mul h10 h12 (pow_nonneg hdenpos.le _)
        (div_nonneg (by positivity) (sq_nonneg _))
      refine lt_of_le_of_lt h13 ?_
      have e : 8 * C ^ 2 * L ^ 2 / x ^ 2 * (D * L) ^ k
          = (8 * C ^ 2 * D ^ k) * L ^ (k + 2) / x ^ 2 := by
        rw [mul_pow, pow_add]; ring
      rw [e, div_lt_iff₀ (pow_pos hx0 2)]
      have h14 := mul_le_mul_of_nonneg_left b4 (show 0 ≤ 8 * C ^ 2 * D ^ k by positivity)
      have h15 : (8 * C ^ 2 * D ^ k) * (Q * x) < c * x := by
        have h16 : (8 * C ^ 2 * D ^ k) * Q < c := by
          rw [hQ, mul_div_assoc', div_lt_iff₀ (by positivity)]
          have : 8 * C ^ 2 * D ^ k * c = c * (8 * C ^ 2 * D ^ k) := by ring
          rw [this]
          exact mul_lt_mul_of_pos_left (by linarith) hc
        have h17 := mul_lt_mul_of_pos_right h16 hx0
        rwa [mul_assoc] at h17
      have h18 : c * x ≤ c * x ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hc.le
        exact le_self_pow₀ b1 two_ne_zero
      linarith
    have h := tendsto_natCast_atTop_atTop.eventually hreal
    filter_upwards [h, eventually_ge_atTop N1, eventually_ge_atTop 1, eventually_ge_atTop Λ]
      with N a b1 b2 b3
    exact ⟨b1, b2, b3, a.2.2.1, a.2.2.2⟩
  obtain ⟨N2, hN2⟩ := eventually_atTop.mp hev
  have hη : ∀ A : ℤ × ℤ × ℤ, ∃ η : ℝ, 0 < η ∧
      (A.2.2 ≠ 0 → ∀ x, |x| ≤ K → |Fv A x| < η → ∃ r ∈ Z A, |x - r| < 1) := by
    intro A
    by_cases hA : A.2.2 = 0
    · exact ⟨1, one_pos, fun h => absurd hA h⟩
    have hcont : Continuous (Fv A) := by
      rw [hFv]; fun_prop
    obtain ⟨η, h0, h⟩ := near_zeros hcont (Z A) (fun y hy => ((hZ A hA).2 y).mpr hy) K one_pos
    exact ⟨η, h0, fun _ => h⟩
  choose η hη0 hηn using hη
  have hevη : ∀ᶠ N : ℕ in atTop, ∀ A ∈ box2, C0 / (N:ℝ) ^ 2 < η A := by
    refine (eventually_all_finset box2).mpr (fun A _ => ?_)
    have h : Tendsto (fun N : ℕ => C0 / (N:ℝ) ^ 2) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds
        ((tendsto_pow_atTop two_ne_zero).comp tendsto_natCast_atTop_atTop)
    exact h.eventually (gt_mem_nhds (hη0 A))
  obtain ⟨N4, hN4⟩ := eventually_atTop.mp hevη
  by_contra hcon
  push Not at hcon
  have hbad : ∀ t : ℕ, ∃ N : ℕ, max t (max N2 N4) ≤ N ∧ ∃ S : Finset (Fin 3 → ℕ),
      (∀ z ∈ S, Late T z ∧ Small P B z ∧ N ≤ z 0 ∧ z 0 ≤ Λ * N) ∧ M < S.card :=
    fun t => hcon (max t (max N2 N4))
  -- facts about the members of a window
  have hlate : ∀ z : Fin 3 → ℕ, Late T z → Late TR z ∧ Late TP z ∧ Late TL z := by
    intro z h
    exact ⟨fun i => le_trans (le_max_left _ _) (h i),
      fun i => le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (h i),
      fun i => le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (h i)⟩
  have hdev : ∀ N : ℕ, N2 ≤ N → ∀ z : Fin 3 → ℕ, Late T z → Small P B z → N ≤ z 0 →
      z 0 ≤ Λ * N → ∀ i, |(z i : ℝ) - alpha P i * z 0| ≤ C * log ((Λ:ℝ) * N) / N := by
    intro N hN z hl hs h1 h2' i
    obtain ⟨-, hN1, -, -, -⟩ := hN2 N hN
    obtain ⟨σ, a, b, c', h⟩ := hs
    obtain ⟨d, -⟩ := hlev z σ a b c' (hlate z hl).2.2 h
    have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
    have hn1 : (N:ℝ) ≤ z 0 := by exact_mod_cast h1
    have hn2 : (z 0 : ℝ) ≤ (Λ:ℝ) * N := by exact_mod_cast h2'
    have hzpos : (0:ℝ) < z 0 := lt_of_lt_of_le hNpos hn1
    have hz1 : (1:ℝ) ≤ z 0 := le_trans (by exact_mod_cast hN1) hn1
    have h3 : log (z 0 : ℝ) ≤ log ((Λ:ℝ) * N) := log_le_log hzpos hn2
    have h4 : 0 ≤ log (z 0 : ℝ) := log_nonneg hz1
    exact le_trans (d i) (div_le_div₀ (mul_nonneg hC (le_trans h4 h3))
      (mul_le_mul_of_nonneg_left h3 hC) hNpos hn1)
  -- Section 6.7.1: two members off one ray lie in the plane
  have hin : ∀ N : ℕ, N2 ≤ N → ∀ x z : Fin 3 → ℕ,
      (Late T x ∧ Small P B x ∧ N ≤ x 0 ∧ x 0 ≤ Λ * N) →
      (Late T z ∧ Small P B z ∧ N ≤ z 0 ∧ z 0 ≤ Λ * N) → ¬ Prop0 x z →
      ρ.1 * (x 0 : ℤ) + ρ.2.1 * x 1 + ρ.2.2 * x 2 = 0 ∧
      ρ.1 * (z 0 : ℤ) + ρ.2.1 * z 1 + ρ.2.2 * z 2 = 0 := by
    intro N hN x z hx hz hne
    obtain ⟨-, hN1, -, hs1, hs2⟩ := hN2 N hN
    have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
    have hΛr : (1:ℝ) ≤ Λ := by exact_mod_cast hΛ
    set δN : ℝ := C * log ((Λ:ℝ) * N) / N with hδN
    have hlg0 : 0 ≤ log ((Λ:ℝ) * N) :=
      log_nonneg (one_le_mul_of_one_le_of_one_le hΛr (by exact_mod_cast hN1))
    have hδ0 : 0 ≤ δN := div_nonneg (mul_nonneg hC hlg0) hNpos.le
    have vx := hdev N hN x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2
    have vz := hdev N hN z hz.1 hz.2.1 hz.2.2.1 hz.2.2.2
    have x1 : (1:ℝ) ≤ x 0 := by exact_mod_cast le_trans hN1 hx.2.2.1
    have z1 : (1:ℝ) ≤ z 0 := by exact_mod_cast le_trans hN1 hz.2.2.1
    have xu : (x 0 : ℝ) ≤ (Λ:ℝ) * N := by exact_mod_cast hx.2.2.2
    have zu : (z 0 : ℝ) ≤ (Λ:ℝ) * N := by exact_mod_cast hz.2.2.2
    have h := cross_bounds (α1 := alpha P 1) (α2 := alpha P 2) (n := (x 0 : ℝ))
      (n' := (z 0 : ℝ)) (u1 := (x 1 : ℝ) - alpha P 1 * x 0) (u2 := (x 2 : ℝ) - alpha P 2 * x 0)
      (u1' := (z 1 : ℝ) - alpha P 1 * z 0) (u2' := (z 2 : ℝ) - alpha P 2 * z 0)
      (δ := δN) (δ' := δN) (alpha_pos P 1).le (alpha_le_one P 1) (alpha_pos P 2).le
      (alpha_le_one P 2) x1 z1 (vx 1) (vx 2) (vz 1) (vz 2) (le_trans hs1.le (by norm_num))
    have r : ∀ (a x y : ℝ), a * x + (y - a * x) = y := fun a x y => by ring
    simp only [r] at h
    obtain ⟨q0, q1, q2, q3⟩ := h
    set vv : ℤ × ℤ × ℤ := ((x 1 : ℤ) * z 2 - (x 2 : ℤ) * z 1, (x 2 : ℤ) * z 0 - (x 0 : ℤ) * z 2,
      (x 0 : ℤ) * z 1 - (x 1 : ℤ) * z 0) with hvv
    have hpar : Par ρ vv := by
      by_contra hnp
      have hT' : 4 * ((z 0 : ℝ) * δN + (x 0 : ℝ) * δN) ≤ 8 * Λ * C * log ((Λ:ℝ) * N) + 1 := by
        have h1 := mul_le_mul_of_nonneg_right zu hδ0
        have h3 := mul_le_mul_of_nonneg_right xu hδ0
        have e : (Λ:ℝ) * N * δN = Λ * C * log ((Λ:ℝ) * N) := by
          rw [hδN]; field_simp
        linarith
      have hH1 : 1 ≤ 8 * Λ * C * log ((Λ:ℝ) * N) + 1 := by
        have : 0 ≤ 8 * (Λ:ℝ) * C * log ((Λ:ℝ) * N) := mul_nonneg (by positivity) hlg0
        linarith
      have e0 : (vv.1 : ℝ) = (x 1 : ℝ) * z 2 - (x 2 : ℝ) * z 1 := by simp [hvv]
      have e1 : (vv.2.1 : ℝ) = (x 2 : ℝ) * z 0 - (x 0 : ℝ) * z 2 := by simp [hvv]
      have e2 : (vv.2.2 : ℝ) = (x 0 : ℝ) * z 1 - (x 1 : ℝ) * z 0 := by simp [hvv]
      have hlow := hoff vv hnp _ hH1 (by rw [e0]; exact le_trans q0 hT')
        (by rw [e1]; exact le_trans q1 hT') (by rw [e2]; exact le_trans q2 hT')
      have hup : |pairing P vv| ≤ 2 * (δN * δN) := by
        unfold pairing
        rw [e0, e1, e2, mul_comm ((x 2 : ℝ) * z 0 - (x 0 : ℝ) * z 2),
          mul_comm ((x 0 : ℝ) * z 1 - (x 1 : ℝ) * z 0)]
        exact q3
      rw [sq] at hs2
      linarith
    have hvv2 : vv.2.2 ≠ 0 := by
      intro h0
      obtain ⟨a, b⟩ := hpar
      rw [h0, zero_mul] at a b
      have a' := (mul_eq_zero.mp a).resolve_left h2
      have b' := (mul_eq_zero.mp b).resolve_left h2
      exact hne ⟨a', b', h0⟩
    have orth : ∀ w : Fin 3 → ℕ, vv.1 * (w 0 : ℤ) + vv.2.1 * w 1 + vv.2.2 * w 2 = 0 →
        ρ.1 * (w 0 : ℤ) + ρ.2.1 * w 1 + ρ.2.2 * w 2 = 0 := by
      intro w hw
      have e : vv.2.2 * (ρ.1 * (w 0 : ℤ) + ρ.2.1 * w 1 + ρ.2.2 * w 2) = 0 := by
        have a := hpar.1
        have b := hpar.2
        linear_combination ρ.2.2 * hw - (w 0 : ℤ) * a - (w 1 : ℤ) * b
      exact (mul_eq_zero.mp e).resolve_left hvv2
    exact ⟨orth x (by simp only [hvv]; ring), orth z (by simp only [hvv]; ring)⟩
  -- every bad window gives three members of one type on three rays
  have htriple : ∀ t : ℕ, ∃ N : ℕ, t ≤ N ∧ N2 ≤ N ∧ ∃ τ ∈ V, ∃ w : Fin 3 → Fin 3 → ℕ,
      (∀ j, Late T (w j) ∧ Small P B (w j) ∧ N ≤ w j 0 ∧ w j 0 ≤ Λ * N) ∧
      w 0 0 < w 1 0 ∧ w 1 0 < w 2 0 ∧ (∀ i j : Fin 3, i < j → ¬ Prop0 (w i) (w j)) ∧
      (∀ j, ρ.1 * (w j 0 : ℤ) + ρ.2.1 * w j 1 + ρ.2.2 * w j 2 = 0) ∧
      (∀ j, ∃ σ : Equiv.Perm (Fin 3), ∃ a b c' : ℤ, Res P B (w j) σ a b c' ∧
        τ.1 = (byBase σ a b c' 0, byBase σ a b c' 1, byBase σ a b c' 2) ∧
        (∀ r ∈ Z τ.1, |xx P (w j) - τ.2.1| ≤ |xx P (w j) - r|) ∧
        0 ≤ (τ.2.2 : ℝ) * (xx P (w j) - τ.2.1) * uu P (w j)) := by
    intro t
    obtain ⟨N, hN, S, hS, hcard⟩ := hbad t
    have hNt : t ≤ N := le_trans (le_max_left _ _) hN
    have hNN : N2 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
    have hN4N : N4 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
    obtain ⟨hN1', hN1, -, hs1, -⟩ := hN2 N hNN
    refine ⟨N, hNt, hNN, ?_⟩
    have hrayS : ∀ G : Finset (Fin 3 → ℕ), G ⊆ S → (∀ x ∈ G, ∀ z ∈ G, Prop0 x z) → G.card ≤ MB :=
      fun G hG h => hray G (fun z hz => ⟨(hlate z (hS z (hG hz)).1).1, (hS z (hG hz)).2.1⟩) h
    -- all members are in the plane
    obtain ⟨a, ha, b, hb, hab⟩ : ∃ a ∈ S, ∃ b ∈ S, ¬ Prop0 a b := by
      by_contra h
      push Not at h
      have h1 := hrayS S (Finset.Subset.refl _) h
      omega
    have hinS : ∀ z ∈ S, ρ.1 * (z 0 : ℤ) + ρ.2.1 * z 1 + ρ.2.2 * z 2 = 0 := by
      intro z hz
      by_cases h1 : Prop0 z a
      · by_cases h3 : Prop0 z b
        · exfalso
          have hz0 : (z 0 : ℤ) ≠ 0 := by
            have : 0 < z 0 := lt_of_lt_of_le hN1 (hS z hz).2.2.1
            exact_mod_cast this.ne'
          have ex : ∀ y : Fin 3 → ℕ, Prop0 z y → ∀ i, (z 0 : ℤ) * y i = (y 0 : ℤ) * z i := by
            intro y hy i
            fin_cases i
            · show (z 0 : ℤ) * y 0 = (y 0 : ℤ) * z 0
              ring
            · show (z 0 : ℤ) * y 1 = (y 0 : ℤ) * z 1
              linear_combination hy.2.2
            · show (z 0 : ℤ) * y 2 = (y 0 : ℤ) * z 2
              linear_combination -hy.2.1
          have key : ∀ i j, (a i : ℤ) * b j - (a j : ℤ) * b i = 0 := by
            intro i j
            have h : (z 0 : ℤ) ^ 2 * ((a i : ℤ) * b j - (a j : ℤ) * b i) = 0 := by
              have e : (z 0 : ℤ) ^ 2 * ((a i : ℤ) * b j - (a j : ℤ) * b i)
                  = ((z 0 : ℤ) * a i) * ((z 0 : ℤ) * b j)
                    - ((z 0 : ℤ) * a j) * ((z 0 : ℤ) * b i) := by ring
              rw [e, ex a h1, ex a h1, ex b h3, ex b h3]; ring
            exact (mul_eq_zero.mp h).resolve_left (pow_ne_zero 2 hz0)
          exact hab ⟨key 1 2, key 2 0, key 0 1⟩
        · exact (hin N hNN z b (hS z hz) (hS b hb) h3).1
      · exact (hin N hNN z a (hS z hz) (hS a ha) h1).1
    -- the type of a member
    have hres : ∀ z ∈ S, ∃ τ : (ℤ × ℤ × ℤ) × ℝ × ℤ, τ ∈ V ∧
        ∃ σ : Equiv.Perm (Fin 3), ∃ a b c' : ℤ, Res P B z σ a b c' ∧
        τ.1 = (byBase σ a b c' 0, byBase σ a b c' 1, byBase σ a b c' 2) ∧
        (∀ r ∈ Z τ.1, |xx P z - τ.2.1| ≤ |xx P z - r|) ∧
        0 ≤ (τ.2.2 : ℝ) * (xx P z - τ.2.1) * uu P z := by
      intro z hz
      obtain ⟨σ, a', b', c', h⟩ := (hS z hz).2.1
      have hN1z : N1 ≤ z 0 := le_trans hN1' (hS z hz).2.2.1
      obtain ⟨hA, hxK, -, -, hF⟩ := hplane z (hlate z (hS z hz).1).2.1 hN1z (hinS z hz) σ a' b' c' h
      set A : ℤ × ℤ × ℤ := (byBase σ a' b' c' 0, byBase σ a' b' c' 1, byBase σ a' b' c' 2) with hAdef
      have hA2 : A.2.2 ≠ 0 := (hA 2).1
      have hAbox : A ∈ box2 := by
        rw [hbox2, Finset.mem_filter, hbox3, Finset.mem_product, Finset.mem_product,
          Finset.mem_Icc, Finset.mem_Icc, Finset.mem_Icc]
        exact ⟨⟨abs_le.mp (hA 0).2, abs_le.mp (hA 1).2, abs_le.mp (hA 2).2⟩, hA2⟩
      -- the zero set is non-empty for the types which occur
      have hne : (Z A).Nonempty := by
        have hNz : (N:ℝ) ≤ z 0 := by exact_mod_cast (hS z hz).2.2.1
        have hNpos : (0:ℝ) < N := by exact_mod_cast hN1
        have hzpos : (0:ℝ) < z 0 := lt_of_lt_of_le hNpos hNz
        have hF' : |Fv A (xx P z)| ≤ C0 / (z 0 : ℝ) ^ 2 := hF
        have hC00 : 0 ≤ C0 := by
          rcases le_or_gt 0 C0 with h0 | h0
          · exact h0
          · exact absurd (le_trans (abs_nonneg _) hF')
              (not_le.mpr (div_neg_of_neg_of_pos h0 (pow_pos hzpos 2)))
        have h1 : |Fv A (xx P z)| < η A := by
          refine lt_of_le_of_lt (le_trans hF' ?_) (hN4 N hN4N A hAbox)
          exact div_le_div_of_nonneg_left hC00 (pow_pos hNpos 2)
            (pow_le_pow_left₀ hNpos.le hNz 2)
        obtain ⟨r, hr, -⟩ := hηn A hA2 (xx P z) hxK h1
        exact ⟨r, hr⟩
      obtain ⟨r, hr, hmin⟩ := Finset.exists_min_image (Z A) (fun r => |xx P z - r|) hne
      set s : ℤ := if 0 ≤ (xx P z - r) * uu P z then 1 else -1 with hs
      refine ⟨(A, r, s), ?_, σ, a', b', c', h, rfl, hmin, ?_⟩
      · rw [hV, Finset.mem_biUnion]
        refine ⟨A, hAbox, Finset.mem_image.mpr ⟨(r, s), Finset.mem_product.mpr ⟨hr, ?_⟩, rfl⟩⟩
        rw [hs]; split_ifs <;> simp
      · show 0 ≤ (s : ℝ) * (xx P z - r) * uu P z
        rw [hs]
        split_ifs with h0
        · push_cast; linarith
        · push_cast
          have := not_le.mp h0
          linarith
    choose! τ hτV hτ using hres
    obtain ⟨τ0, hτ0, hfib⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := S) (t := V) (f := τ) (n := 2 * MB) hτV
      (lt_of_le_of_lt (Nat.mul_le_mul_right _ hVcard) (by omega))
    set F := S.filter (fun z => τ z = τ0) with hF
    have hFS : F ⊆ S := Finset.filter_subset _ _
    have hFpos : ∀ z ∈ F, 0 < z 0 := fun z hz => lt_of_lt_of_le hN1 (hS z (hFS hz)).2.2.1
    obtain ⟨a1, m1, a2, m2, a3, m3, n12, n13, n23⟩ := three_rays F
      (fun G hG h => hrayS G (hG.trans hFS) h) hFpos hfib
    -- different rays have different first levels
    have hz0 : ∀ x ∈ F, ∀ z ∈ F, ¬ Prop0 x z → x 0 ≠ z 0 := by
      intro x hx z hz hne h0
      apply hne
      have e : x = z := by
        funext i
        have hxS := hS x (hFS hx)
        have hzS := hS z (hFS hz)
        have vx := hdev N hNN x hxS.1 hxS.2.1 hxS.2.2.1 hxS.2.2.2 i
        have vz := hdev N hNN z hzS.1 hzS.2.1 hzS.2.2.1 hzS.2.2.2 i
        have h0r : (x 0 : ℝ) = z 0 := by exact_mod_cast h0
        rw [h0r] at vx
        have h1 : |(x i : ℝ) - z i| < 1 := by
          have h3 := abs_sub ((x i : ℝ) - alpha P i * z 0) ((z i : ℝ) - alpha P i * z 0)
          have e' : (x i : ℝ) - alpha P i * z 0 - ((z i : ℝ) - alpha P i * z 0)
              = (x i : ℝ) - z i := by ring
          rw [e'] at h3
          linarith
        have h4 : |(x i : ℤ) - (z i : ℤ)| < 1 := by exact_mod_cast h1
        have h5 := Int.abs_lt_one_iff.mp h4
        omega
      rw [e]
      exact ⟨by ring, by ring, by ring⟩
    have symm : ∀ x z : Fin 3 → ℕ, ¬ Prop0 x z → ¬ Prop0 z x := by
      intro x z h h'
      exact h ⟨by linear_combination -h'.1, by linear_combination -h'.2.1,
        by linear_combination -h'.2.2⟩
    have build : ∀ x ∈ F, ∀ y ∈ F, ∀ z ∈ F, ¬ Prop0 x y → ¬ Prop0 x z → ¬ Prop0 y z →
        x 0 < y 0 → y 0 < z 0 → ∃ τ ∈ V, ∃ w : Fin 3 → Fin 3 → ℕ,
        (∀ j, Late T (w j) ∧ Small P B (w j) ∧ N ≤ w j 0 ∧ w j 0 ≤ Λ * N) ∧
        w 0 0 < w 1 0 ∧ w 1 0 < w 2 0 ∧ (∀ i j : Fin 3, i < j → ¬ Prop0 (w i) (w j)) ∧
        (∀ j, ρ.1 * (w j 0 : ℤ) + ρ.2.1 * w j 1 + ρ.2.2 * w j 2 = 0) ∧
        (∀ j, ∃ σ : Equiv.Perm (Fin 3), ∃ a b c' : ℤ, Res P B (w j) σ a b c' ∧
          τ.1 = (byBase σ a b c' 0, byBase σ a b c' 1, byBase σ a b c' 2) ∧
          (∀ r ∈ Z τ.1, |xx P (w j) - τ.2.1| ≤ |xx P (w j) - r|) ∧
          0 ≤ (τ.2.2 : ℝ) * (xx P (w j) - τ.2.1) * uu P (w j)) := by
      intro x hx y hy z hz nxy nxz nyz l1 l2
      have mem : ∀ j : Fin 3, ![x, y, z] j ∈ F := by
        intro j; fin_cases j
        · exact hx
        · exact hy
        · exact hz
      refine ⟨τ0, hτ0, ![x, y, z], fun j => hS _ (hFS (mem j)), l1, l2, ?_,
        fun j => hinS _ (hFS (mem j)), fun j => ?_⟩
      · intro i j hij
        fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | assumption
      · have h := hτ _ (hFS (mem j))
        have e : τ (![x, y, z] j) = τ0 := (Finset.mem_filter.mp (mem j)).2
        rw [e] at h
        exact h
    have d12 := hz0 a1 m1 a2 m2 n12
    have d13 := hz0 a1 m1 a3 m3 n13
    have d23 := hz0 a2 m2 a3 m3 n23
    rcases lt_or_gt_of_ne d12 with h12 | h12 <;> rcases lt_or_gt_of_ne d13 with h13 | h13 <;>
      rcases lt_or_gt_of_ne d23 with h23 | h23
    · exact build a1 m1 a2 m2 a3 m3 n12 n13 n23 h12 h23
    · exact build a1 m1 a3 m3 a2 m2 n13 n12 (symm _ _ n23) h13 h23
    · omega
    · exact build a3 m3 a1 m1 a2 m2 (symm _ _ n13) (symm _ _ n23) n12 h13 h12
    · exact build a2 m2 a1 m1 a3 m3 (symm _ _ n12) n23 n13 h12 h13
    · omega
    · exact build a2 m2 a3 m3 a1 m1 n23 (symm _ _ n12) (symm _ _ n13) h23 h13
    · exact build a3 m3 a2 m2 a1 m1 (symm _ _ n23) (symm _ _ n13) (symm _ _ n12) h23 h12
  choose Nf hNt hNN τf hτfV wf hmem h01 h12 hne hpl hty using htriple
  -- one type occurs infinitely often
  obtain ⟨τ, hτ⟩ : ∃ τ ∈ V, ∃ᶠ t in atTop, τf t = τ := by
    by_contra hcon'
    push Not at hcon'
    have h : ∀ᶠ t in atTop, ∀ τ ∈ V, τf t ≠ τ :=
      (eventually_all_finset V).mpr (fun τ hτ => hcon' τ hτ)
    obtain ⟨t, ht⟩ := h.exists
    exact ht (τf t) (hτfV t) rfl
  obtain ⟨hτV, hfreq⟩ := hτ
  obtain ⟨φ, hφ, hφτ⟩ := extraction_of_frequently_atTop hfreq
  -- the data of the type
  rw [hV, Finset.mem_biUnion] at hτV
  obtain ⟨A, hAbox, hmemA⟩ := hτV
  obtain ⟨⟨r, s⟩, hrs, hτeq⟩ := Finset.mem_image.mp hmemA
  rw [Finset.mem_product] at hrs
  rw [hbox2, Finset.mem_filter] at hAbox
  have hA2 := hAbox.2
  have hr : r ∈ Z A := hrs.1
  have hs : s = 1 ∨ s = -1 := by simpa using hrs.2
  -- the sequences
  set n : Fin 3 → ℕ → ℤ := fun j i => (wf (φ i) j 0 : ℤ) with hn
  set m : Fin 3 → ℕ → ℤ := fun j i => (wf (φ i) j 1 : ℤ) with hm
  set u : Fin 3 → ℕ → ℝ := fun j i => uu P (wf (φ i) j) with hu
  set x : Fin 3 → ℕ → ℝ := fun j i => xx P (wf (φ i) j) with hx
  have hty' : ∀ (j : Fin 3) (i : ℕ), ∃ σ : Equiv.Perm (Fin 3), ∃ a b c' : ℤ,
      Res P B (wf (φ i) j) σ a b c' ∧
      A = (byBase σ a b c' 0, byBase σ a b c' 1, byBase σ a b c' 2) ∧
      (∀ r' ∈ Z A, |x j i - r| ≤ |x j i - r'|) ∧ 0 ≤ (s : ℝ) * (x j i - r) * u j i := by
    intro j i
    have h := hty (φ i) j
    rw [hφτ i, ← hτeq] at h
    exact h
  have hbounds : ∀ (j : Fin 3) (i : ℕ),
      |x j i| ≤ K ∧ |u j i| ≤ C0 / (wf (φ i) j 0 : ℝ) ∧
      |(A.1:ℝ) + A.2.1 * exp (-(x j i))
        + A.2.2 * exp (-(χ * x j i) - χ * (χ - 1) * P.l 1 * u j i ^ 2)|
          ≤ C0 / (wf (φ i) j 0 : ℝ) ^ 3 ∧
      |Fv A (x j i)| ≤ C0 / (wf (φ i) j 0 : ℝ) ^ 2 := by
    intro j i
    obtain ⟨σ, a, b, c', h, eA, -, -⟩ := hty' j i
    have hw := hmem (φ i) j
    have hN1' := (hN2 _ (hNN (φ i))).1
    have hp := hplane (wf (φ i) j) (hlate _ hw.1).2.1 (le_trans hN1' hw.2.2.1) (hpl (φ i) j)
      σ a b c' h
    obtain ⟨-, p1, p2, p3, p4⟩ := hp
    have e1 : (A.1 : ℝ) = byBase σ a b c' 0 := by rw [eA]
    have e2 : (A.2.1 : ℝ) = byBase σ a b c' 1 := by rw [eA]
    have e3 : (A.2.2 : ℝ) = byBase σ a b c' 2 := by rw [eA]
    refine ⟨p1, p2, ?_, ?_⟩
    · rw [e1, e2, e3]; exact p3
    · show |(A.1:ℝ) + A.2.1 * exp (-(x j i)) + A.2.2 * exp (-(χ * x j i))| ≤ _
      rw [e1, e2, e3]; exact p4
  have hlev0 : ∀ (j : Fin 3) (i : ℕ), i ≤ wf (φ i) j 0 := fun j i =>
    le_trans (hφ.id_le i) (le_trans (hNt (φ i)) (hmem (φ i) j).2.2.1)
  have htop : ∀ j : Fin 3, Tendsto (fun i => (n j i : ℝ)) atTop atTop := by
    intro j
    refine tendsto_atTop_mono (fun i => ?_) (tendsto_natCast_atTop_atTop (R := ℝ))
    show (i:ℝ) ≤ ((wf (φ i) j 0 : ℤ) : ℝ)
    exact_mod_cast hlev0 j i
  have hC00 : 0 ≤ C0 := by
    have h := (hbounds 0 0).2.1
    have hpos : (0:ℝ) < wf (φ 0) 0 0 := by
      have h1 := (hmem (φ 0) 0).1 0
      exact_mod_cast lt_of_lt_of_le Nat.one_pos
        (le_trans (le_trans hTR1 (le_max_left _ _)) h1)
    have h1 := le_trans (abs_nonneg _) h
    rcases le_or_gt 0 C0 with h0 | h0
    · exact h0
    · exact absurd h1 (not_le.mpr (div_neg_of_neg_of_pos h0 hpos))
  have hxlim : ∀ j : Fin 3, Tendsto (x j) atTop (𝓝 r) := by
    intro j
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hZA := hZ A hA2
    have hcont : Continuous (Fv A) := by
      rw [hFv]; fun_prop
    obtain ⟨η, hη, hnear⟩ := near_zeros hcont (Z A) (fun y hy => (hZA.2 y).mpr hy) K hε
    have hsmall : Tendsto (fun i => C0 / (n j i : ℝ) ^ 2) atTop (𝓝 0) :=
      Tendsto.div_atTop tendsto_const_nhds ((tendsto_pow_atTop two_ne_zero).comp (htop j))
    obtain ⟨i0, hi0⟩ := eventually_atTop.mp (hsmall.eventually (gt_mem_nhds hη))
    refine ⟨i0, fun i hi => ?_⟩
    have hb := hbounds j i
    have hlt : |Fv A (x j i)| < η := by
      refine lt_of_le_of_lt hb.2.2.2 ?_
      have h := hi0 i hi
      simpa [hn] using h
    obtain ⟨r', hr', hclose⟩ := hnear (x j i) hb.1 hlt
    obtain ⟨σ, a, b, c', -, -, hmin, -⟩ := hty' j i
    rw [Real.dist_eq]
    exact lt_of_le_of_lt (hmin r' hr') hclose
  -- apply the three-ray contradiction
  have hnpos : ∀ i, 0 < n 0 i := by
    intro i
    have h1 := (hmem (φ i) 0).1 0
    have : 0 < wf (φ i) 0 0 := lt_of_lt_of_le Nat.one_pos
      (le_trans (le_trans hTR1 (le_max_left _ _)) h1)
    show (0:ℤ) < (wf (φ i) 0 0 : ℤ)
    exact_mod_cast this
  have hl01 : ∀ i, n 0 i < n 1 i := fun i => by
    show (wf (φ i) 0 0 : ℤ) < (wf (φ i) 1 0 : ℤ)
    exact_mod_cast h01 (φ i)
  have hl12 : ∀ i, n 1 i < n 2 i := fun i => by
    show (wf (φ i) 1 0 : ℤ) < (wf (φ i) 2 0 : ℤ)
    exact_mod_cast h12 (φ i)
  have hratio : ∀ (j : Fin 3) (i : ℕ), (n j i : ℝ) ≤ (Λ:ℝ) * n 0 i := by
    intro j i
    have h1 := (hmem (φ i) j).2.2.2
    have h3 := (hmem (φ i) 0).2.2.1
    have h4 : wf (φ i) j 0 ≤ Λ * wf (φ i) 0 0 := le_trans h1 (Nat.mul_le_mul_left _ h3)
    show ((wf (φ i) j 0 : ℤ) : ℝ) ≤ (Λ:ℝ) * ((wf (φ i) 0 0 : ℤ) : ℝ)
    exact_mod_cast h4
  have hdet : ∀ i j : Fin 3, i < j → ∀ t, n i t * m j t - m i t * n j t ≠ 0 := by
    intro i j hij t h0
    apply hne (φ t) i j hij
    set y := wf (φ t) i with hy
    set y' := wf (φ t) j with hy'
    have h3 : (y 0 : ℤ) * y' 1 - (y 1 : ℤ) * y' 0 = 0 := h0
    have p := hpl (φ t) i
    have p' := hpl (φ t) j
    rw [← hy] at p
    rw [← hy'] at p'
    have e0 : ρ.2.2 * ((y 1 : ℤ) * y' 2 - (y 2 : ℤ) * y' 1) = 0 := by
      linear_combination (y 1 : ℤ) * p' - (y' 1 : ℤ) * p + ρ.1 * h3
    have e1 : ρ.2.2 * ((y 2 : ℤ) * y' 0 - (y 0 : ℤ) * y' 2) = 0 := by
      linear_combination (y' 0 : ℤ) * p - (y 0 : ℤ) * p' + ρ.2.1 * h3
    exact ⟨(mul_eq_zero.mp e0).resolve_left h2, (mul_eq_zero.mp e1).resolve_left h2, h3⟩
  have hudef : ∀ j t, u j t = (m j t : ℝ) - alpha P 1 * n j t := by
    intro j t
    simp only [hu, hm, hn, uu]
    push_cast; ring
  have hxdef : ∀ j t, x j t = Theta P * (n j t : ℝ) * u j t + P.l 1 * u j t ^ 2 := by
    intro j t
    have h := (plane_expansion P h2 hrel (wf (φ t) j) (hpl (φ t) j)).1
    simp only [hx, hn, hu]
    push_cast
    exact h
  have hubound : ∀ j t, |u j t| ≤ C0 / (n j t : ℝ) := by
    intro j t
    have h := (hbounds j t).2.1
    simpa [hn] using h
  have hTh : Theta P ≠ 0 := by
    unfold Theta
    exact (mul_pos (mul_pos two_pos (sqrt_pos.mpr (l_pos P 0))) (sqrt_pos.mpr (l_pos P 1))).ne'
  by_cases hr0 : r = 0
  · -- zero root: two rays are already impossible
    set n2 : Fin 2 → ℕ → ℤ := fun j t => n j.castSucc t with hn2
    set m2 : Fin 2 → ℕ → ℤ := fun j t => m j.castSucc t with hm2
    exact same_ray_of_root_zero (α := alpha P 1) (Θ := Theta P) (l1 := P.l 1) (Λ := (Λ:ℝ))
      (C0 := C0) hTh n2 m2 hnpos (fun t => (hl01 t).le) (fun t => hratio 1 t) (htop 0)
      (fun t => hdet 0 1 (by decide) t) (fun j t => u j.castSucc t) (fun j t => x j.castSucc t)
      (fun j t => hudef j.castSucc t) (fun j t => hxdef j.castSucc t)
      (fun j t => hubound j.castSucc t) (fun j => hr0 ▸ hxlim j.castSucc)
  · have hsr : ((s:ℝ)) ^ 2 = 1 := by
      rcases hs with h | h <;> rw [h] <;> norm_num
    have hA2r : (A.2.2 : ℝ) ≠ 0 := by exact_mod_cast hA2
    exact no_three_rays_type (α := alpha P 1) (Θ := Theta P) (l1 := P.l 1) (χ := χ)
      (a0 := (A.1:ℝ)) (a1 := (A.2.1:ℝ)) (a2 := (A.2.2:ℝ)) (xs := r) (Λ := (Λ:ℝ)) (C0 := C0)
      (σ := (s:ℝ)) hTh (l_pos P 1) hχ0 hχ1 hA2r hr0 hsr hGS n m hnpos hl01 hl12
      (fun t => hratio 2 t) (htop 0) hdet u x hudef hxdef hubound hxlim
      (fun j t => by
        have h := (hbounds j t).2.2.1
        simpa [hn] using h)
      (fun j t => by
        obtain ⟨σ, a, b, c', -, -, -, h⟩ := hty' j t
        exact h)

/-- **Corollary 6.23.** In case of an exact relation the number of late small triples with
`n ≤ N` is `o(log N)`. -/
theorem relation_count (hI : ¬ Indep P) (hGS : NotQuadratic (alpha P 1)) (B : ℕ) :
    ∃ T : ℕ, ∀ ε : ℝ, 0 < ε → ∃ N0 : ℕ, ∀ N : ℕ, N0 ≤ N → ∀ S : Finset (Fin 3 → ℕ),
      (∀ z ∈ S, Late T z ∧ Small P B z ∧ z 0 ≤ N) → (S.card : ℝ) ≤ ε * log N := by
  obtain ⟨TW, M, hTW, hwin⟩ := window_bound P hI hGS B
  obtain ⟨TP, MP, hpre⟩ := prefix_bound P B
  set T : ℕ := max TW TP with hT
  refine ⟨T, fun ε hε => ?_⟩
  have hl2 : (0:ℝ) < log 2 := log_pos (by norm_num)
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * (M:ℝ) / (ε * log 2) + 1)
  have hk1 : 1 ≤ k := by
    have h1 : (0:ℝ) ≤ 2 * (M:ℝ) / (ε * log 2) := by positivity
    have h2 : (1:ℝ) < k := by linarith
    have h3 : 1 < k := by exact_mod_cast h2
    omega
  set Λ : ℕ := 2 ^ k with hΛ
  have hΛ2 : 2 ≤ Λ := by
    rw [hΛ]; exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) hk1)
  obtain ⟨N1, hN1⟩ := hwin Λ (le_trans one_le_two hΛ2)
  set N2 : ℕ := max N1 (max T 1) with hN2
  set D : ℕ := MP * (Nat.log 2 N2 + 1) with hD
  have hlog : ∀ᶠ N : ℕ in atTop, 2 * ((D:ℝ) + M) / ε ≤ log N :=
    (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually (eventually_ge_atTop _)
  obtain ⟨N3, hN3⟩ := eventually_atTop.mp hlog
  refine ⟨max N3 1, fun N hN S hS => ?_⟩
  have hNpos : 1 ≤ N := le_trans (le_max_right _ _) hN
  have hlogN := hN3 N (le_trans (le_max_left _ _) hN)
  have hN2pos : 0 < N2 := lt_of_lt_of_le Nat.one_pos
    (le_trans (le_max_right _ _) (le_max_right _ _))
  set S1 := S.filter (fun z => z 0 < N2) with hS1
  set S2 := S.filter (fun z => ¬ z 0 < N2) with hS2
  have hsplit : S1.card + S2.card = S.card :=
    Finset.card_filter_add_card_filter_not (s := S) (fun z => z 0 < N2)
  have hb1 : S1.card ≤ D := by
    refine hpre N2 S1 (fun z hz => ?_)
    rw [hS1, Finset.mem_filter] at hz
    exact ⟨fun i => le_trans (le_max_right _ _) ((hS z hz.1).1 i), (hS z hz.1).2.1, hz.2.le⟩
  have hb2 : S2.card ≤ M * (Nat.log Λ N + 1) := by
    have hmaps : ∀ z ∈ S2, Nat.log Λ (z 0 / N2) ∈ Finset.range (Nat.log Λ N + 1) := by
      intro z hz
      rw [hS2, Finset.mem_filter] at hz
      rw [Finset.mem_range]
      exact Nat.lt_succ_of_le (Nat.log_mono_right
        (le_trans (Nat.div_le_self _ _) (hS z hz.1).2.2))
    have hfib : ∀ j ∈ Finset.range (Nat.log Λ N + 1),
        (S2.filter (fun z => Nat.log Λ (z 0 / N2) = j)).card ≤ M := by
      intro j _
      refine hN1 (N2 * Λ ^ j) (le_trans (le_max_left _ _)
        (Nat.le_mul_of_pos_right _ (pow_pos (by omega) _))) _ (fun z hz => ?_)
      rw [Finset.mem_filter, hS2, Finset.mem_filter] at hz
      obtain ⟨⟨hzS, hzN⟩, hj⟩ := hz
      obtain ⟨hlate, hsmall, -⟩ := hS z hzS
      have hz0 : N2 ≤ z 0 := not_lt.mp hzN
      have hq : 1 ≤ z 0 / N2 := (Nat.le_div_iff_mul_le hN2pos).mpr (by rw [one_mul]; exact hz0)
      have h1 : Λ ^ j ≤ z 0 / N2 := by
        rw [← hj]; exact Nat.pow_log_le_self Λ (by omega)
      have h2 : z 0 / N2 < Λ ^ (j + 1) := by
        rw [← hj]; exact Nat.lt_pow_succ_log_self (by omega) _
      refine ⟨fun i => le_trans (le_max_left _ _) (hlate i), hsmall, ?_, ?_⟩
      · rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hN2pos).mp h1
      · have h3 := (Nat.div_lt_iff_lt_mul hN2pos).mp h2
        have e : Λ ^ (j + 1) * N2 = Λ * (N2 * Λ ^ j) := by rw [pow_succ]; ring
        omega
    have h := Finset.card_le_mul_card_image_of_maps_to hmaps M hfib
    rwa [Finset.card_range] at h
  -- add up
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hNpos
  have hlogN0 : 0 ≤ log N := log_nonneg hNr
  have hj : ((Nat.log Λ N : ℕ) : ℝ) * (k * log 2) ≤ log N := by
    have h1 : Λ ^ (Nat.log Λ N) ≤ N := Nat.pow_log_le_self Λ (by omega)
    have h2 : (Λ:ℝ) ^ (Nat.log Λ N) ≤ N := by exact_mod_cast h1
    have h3 := log_le_log (pow_pos (by exact_mod_cast (lt_of_lt_of_le two_pos hΛ2)) _) h2
    rw [log_pow] at h3
    have e : log (Λ:ℝ) = k * log 2 := by rw [hΛ]; push_cast; rw [log_pow]
    rwa [e] at h3
  have hkpos : (0:ℝ) < k := by exact_mod_cast hk1
  have hMk : (M:ℝ) ≤ ε / 2 * (k * log 2) := by
    have h1 : 2 * (M:ℝ) / (ε * log 2) < k := by linarith
    rw [div_lt_iff₀ (mul_pos hε hl2)] at h1
    have e : ε / 2 * (k * log 2) = (k * (ε * log 2)) / 2 := by ring
    rw [e]; linarith
  have hMj : (M:ℝ) * (Nat.log Λ N : ℕ) ≤ ε / 2 * log N := by
    have h1 := mul_le_mul_of_nonneg_right hMk (Nat.cast_nonneg (α := ℝ) (Nat.log Λ N))
    have h2 := mul_le_mul_of_nonneg_left hj (show 0 ≤ ε / 2 by positivity)
    have e : ε / 2 * (k * log 2) * (Nat.log Λ N : ℕ)
        = ε / 2 * (((Nat.log Λ N : ℕ) : ℝ) * (k * log 2)) := by ring
    linarith
  have hDM : (D:ℝ) + M ≤ ε / 2 * log N := by
    rw [div_le_iff₀ hε] at hlogN
    linarith
  have hcard : (S.card : ℝ) ≤ D + M * ((Nat.log Λ N : ℕ) + 1) := by
    have h : S.card ≤ D + M * (Nat.log Λ N + 1) := by omega
    exact_mod_cast h
  have e : (D:ℝ) + M * ((Nat.log Λ N : ℕ) + 1) = (D + M) + M * (Nat.log Λ N : ℕ) := by ring
  rw [e] at hcard
  have e2 : ε * log N = ε / 2 * log N + ε / 2 * log N := by ring
  rw [e2]
  linarith

end ThreePrimesRelationM21
