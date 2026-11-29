import LeanCheck.ThreePrimesEffLocalM29

/-!
# An effective form of diagonal density, second part: the window count

Formalises Lemmas 7.5-7.7 and Proposition 7.12 of the article: the facts
about late small triples in the plane of an almost exact relation (`point_facts`), the vectors off
the plane (`parallel_of_small`) and the window count (`near_window`, Proposition 7.12).
-/

namespace ThreePrimesEffWindowM30

open Real Filter Topology ThreePrimesCountsM18 ThreePrimesLinesM19 ThreePrimesIndepM20
open ThreePrimesRelationM21 ThreePrimesEffLocalM29

variable (P : Logs)



/-- `η · ω`. -/
noncomputable def pr (η : Fin 3 → ℤ) : ℝ := ∑ i, (η i : ℝ) * alpha P i

/-- The quadratic bound for every ratio `sqrt (l i / l j)`. -/
def QuadHyp : Prop := ∀ i j : Fin 3, i ≠ j → ∃ c : ℝ, 0 < c ∧ ∃ A : ℕ,
  QuadBound (sqrt (P.l i) / sqrt (P.l j)) c A

/-- Order and near-resonant vector. -/
abbrev Quad := Equiv.Perm (Fin 3) × ℤ × ℤ × ℤ

noncomputable def QS (B : ℕ) : Finset Quad :=
  Finset.univ ×ˢ (Finset.Icc (-(B:ℤ)) B ×ˢ (Finset.Icc (-(B:ℤ)) B ×ˢ Finset.Icc (-(B:ℤ)) B))

/-- A level is outside the excluded range attached to `ρ`. -/
def Good (A2 : ℕ) (ρ n : ℝ) : Prop :=
  0 < ρ → ¬ (-log ρ < 3 * log n ∧ log n < 4 * A2 * (-log ρ))

noncomputable def chiq (η : Fin 3 → ℤ) (σ : Equiv.Perm (Fin 3)) : ℝ :=
  -(η (σ 1) : ℝ) / η (σ 2) * (sqrt (P.l (σ 2)) / sqrt (P.l (σ 1)))

lemma sum_perm (σ : Equiv.Perm (Fin 3)) (f : Fin 3 → ℝ) :
    ∑ i, f i = f (σ 0) + f (σ 1) + f (σ 2) := by
  rw [← Equiv.sum_comp σ f, Fin.sum_univ_three]

/-- All entries of an almost exact relation are non-zero. -/
lemma entries_ne : ∃ k : ℕ, ∀ᶠ H : ℕ in atTop, ∀ M : ℕ, k ≤ M → ∀ η : Fin 3 → ℤ,
    (∃ i, η i ≠ 0) → (∀ i, |η i| ≤ (H:ℤ)) → |pr P η| * (H:ℝ) ^ M ≤ 1 → ∀ i, η i ≠ 0 := by
  obtain ⟨c, hc, K, htwo⟩ := twoLog_sqrt P
  have hL : 0 < P.l 2 := l_pos P 2
  refine ⟨2 * K + 2, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (P.l 2 / (0.8 * c))), eventually_ge_atTop 1]
    with H hH hH1 M hM η hne hbox hpr k hk
  have hHr : (1:ℝ) ≤ H := by exact_mod_cast hH1
  have hH0 : (0:ℝ) < H := lt_of_lt_of_le one_pos hHr
  have key : ∀ k i j : Fin 3, i ≠ j → (∀ f : Fin 3 → ℝ, ∑ x, f x = f k + f i + f j) →
      (∀ x : Fin 3, x = k ∨ x = i ∨ x = j) → η k = 0 → False := by
    intro k i j hij hsum hcov hk0
    have hne' : η i ≠ 0 ∨ -η j ≠ 0 := by
      by_contra h
      simp only [not_or, not_not, neg_eq_zero] at h
      obtain ⟨x, hx⟩ := hne
      rcases hcov x with e | e | e <;> rw [e] at hx
      · exact hx hk0
      · exact hx h.1
      · exact hx h.2
    have hb : ∀ x, |(η x : ℝ)| ≤ H := fun x => by exact_mod_cast hbox x
    have h1 := htwo j i hij.symm (η i) (-η j) hne' H hHr (hb i)
      (by push_cast; rw [abs_neg]; exact hb j)
    have si : 0 < sqrt (P.l i) := sqrt_pos.mpr (l_pos P i)
    have sj : 0 < sqrt (P.l j) := sqrt_pos.mpr (l_pos P j)
    have s0 : (0.8:ℝ) ≤ sqrt (P.l 0) := sqrt_l_ge P 0
    have hprod : sqrt (P.l i) * sqrt (P.l j) ≤ P.l 2 := by
      have h := mul_le_mul (sqrt_le_sqrt (two_le_l P i)) (sqrt_le_sqrt (two_le_l P j)) sj.le
        (sqrt_nonneg _)
      rwa [mul_self_sqrt hL.le] at h
    have e : pr P η = sqrt (P.l 0) / (sqrt (P.l i) * sqrt (P.l j))
        * ((η i : ℝ) * sqrt (P.l j) - ((-η j : ℤ) : ℝ) * sqrt (P.l i)) := by
      unfold pr
      rw [hsum, hk0]
      unfold alpha
      have := si.ne'
      have := sj.ne'
      push_cast
      field_simp
      ring
    have h2 : 0.8 / P.l 2 * (c / (H:ℝ) ^ (2 * K + 1)) ≤ |pr P η| := by
      rw [e, abs_mul, abs_of_pos (div_pos (lt_of_lt_of_le (by norm_num) s0) (mul_pos si sj))]
      exact mul_le_mul (div_le_div₀ (sqrt_nonneg _) s0 (mul_pos si sj) hprod) h1
        (by positivity) (by positivity)
    have h3 : |pr P η| * (H:ℝ) ^ (2 * K + 2) ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hHr hM) (abs_nonneg _)) hpr
    have h4 := le_trans (mul_le_mul_of_nonneg_right h2 (pow_nonneg hH0.le (2 * K + 2))) h3
    have e2 : 0.8 / P.l 2 * (c / (H:ℝ) ^ (2 * K + 1)) * (H:ℝ) ^ (2 * K + 2)
        = H / (P.l 2 / (0.8 * c)) := by
      have := hH0.ne'
      have := hc.ne'
      have := hL.ne'
      rw [pow_succ (H:ℝ) (2 * K + 1)]
      field_simp
    rw [e2, div_le_one (div_pos hL (by positivity))] at h4
    exact absurd hH (not_lt.mpr h4)
  have s3 : ∀ f : Fin 3 → ℝ, ∑ x, f x = f 0 + f 1 + f 2 := Fin.sum_univ_three
  fin_cases k
  · exact key 0 1 2 (by decide) s3 (by decide) hk
  · exact key 1 0 2 (by decide) (fun f => by rw [s3]; ring) (by decide) hk
  · exact key 2 0 1 (by decide) (fun f => by rw [s3]; ring) (by decide) hk

/-- A short vector with a tiny pairing is a multiple of the relation. -/
lemma parallel_of_small : ∃ k : ℕ, ∀ᶠ H : ℕ in atTop, ∀ M : ℕ, k ≤ M → ∀ η : Fin 3 → ℤ,
    η 2 ≠ 0 → (∀ i, |η i| ≤ (H:ℤ)) → |pr P η| * (H:ℝ) ^ M ≤ 1 → ∀ pv : Fin 3 → ℤ,
    (∀ i, |pv i| ≤ (H:ℤ)) → |pr P pv| * (H:ℝ) ^ k ≤ 1 →
      η 2 * pv 0 = η 0 * pv 2 ∧ η 2 * pv 1 = η 1 * pv 2 := by
  obtain ⟨c, hc, K, hirr⟩ := alpha_irrational_bound P
  set k0 : ℕ := 2 * K + 1 with hk0
  set c' : ℝ := min c 1 with hc'
  have hc'0 : 0 < c' := lt_min hc one_pos
  refine ⟨2 * k0 + 2, ?_⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually
    (eventually_gt_atTop (2 ^ (k0 + 2) / c')), eventually_ge_atTop 1]
    with H hH hH1 M hM η hη2 hbox hpr pv hpv hprpv
  have hHr : (1:ℝ) ≤ H := by exact_mod_cast hH1
  have hH0 : (0:ℝ) < H := lt_of_lt_of_le one_pos hHr
  by_contra hcon
  set m1 : ℤ := η 2 * pv 0 - η 0 * pv 2 with hm1
  set m2 : ℤ := η 2 * pv 1 - η 1 * pv 2 with hm2
  have hm : m1 ≠ 0 ∨ m2 ≠ 0 := by
    by_contra h
    simp only [not_or, not_not] at h
    exact hcon ⟨sub_eq_zero.mp h.1, sub_eq_zero.mp h.2⟩
  have hb : ∀ x y z w : ℤ, |x| ≤ (H:ℤ) → |y| ≤ (H:ℤ) → |z| ≤ (H:ℤ) → |w| ≤ (H:ℤ) →
      |((x * y - z * w : ℤ) : ℝ)| ≤ 2 * (H:ℝ) ^ 2 := by
    intro x y z w hx hy hz hw
    have bb : ∀ t : ℤ, |t| ≤ (H:ℤ) → |(t:ℝ)| ≤ H := fun t ht => by exact_mod_cast ht
    push_cast
    have h1 : |(x:ℝ) * y| ≤ H * H := by
      rw [abs_mul]; exact mul_le_mul (bb x hx) (bb y hy) (abs_nonneg _) hH0.le
    have h2 : |(z:ℝ) * w| ≤ H * H := by
      rw [abs_mul]; exact mul_le_mul (bb z hz) (bb w hw) (abs_nonneg _) hH0.le
    refine le_trans (abs_sub _ _) ?_
    rw [sq]; linarith
  have b1 : |(m1:ℝ)| ≤ 2 * (H:ℝ) ^ 2 := hb _ _ _ _ (hbox 2) (hpv 0) (hbox 0) (hpv 2)
  have b2 : |(m2:ℝ)| ≤ 2 * (H:ℝ) ^ 2 := hb _ _ _ _ (hbox 2) (hpv 1) (hbox 1) (hpv 2)
  have h2H : 1 ≤ 2 * (H:ℝ) ^ 2 := by
    have : (1:ℝ) ≤ (H:ℝ) ^ 2 := one_le_pow₀ hHr
    linarith
  have hlow : c' / (2 * (H:ℝ) ^ 2) ^ k0 ≤ |(m1:ℝ) + m2 * alpha P 1| := by
    by_cases h : m2 = 0
    · have h1 : m1 ≠ 0 := hm.resolve_right (fun x => x h)
      rw [h, Int.cast_zero, zero_mul, add_zero]
      refine le_trans ?_ (show (1:ℝ) ≤ |(m1:ℝ)| by exact_mod_cast Int.one_le_abs h1)
      rw [div_le_one (pow_pos (lt_of_lt_of_le one_pos h2H) _)]
      exact le_trans (min_le_right _ _) (one_le_pow₀ h2H)
    · have h1 := hirr (-m1) m2 h (2 * (H:ℝ) ^ 2) h2H (by push_cast; rwa [abs_neg]) b2
      have e : (m2:ℝ) * alpha P 1 - ((-m1 : ℤ) : ℝ) = (m1:ℝ) + m2 * alpha P 1 := by
        push_cast; ring
      rw [e] at h1
      exact le_trans (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)) h1
  have hprr : ∀ v : Fin 3 → ℤ, pr P v = (v 0 : ℝ) + v 1 * alpha P 1 + v 2 * alpha P 2 := by
    intro v
    unfold pr
    rw [Fin.sum_univ_three, alpha_zero, mul_one]
  have hid : (m1:ℝ) + m2 * alpha P 1 = (η 2 : ℝ) * pr P pv - (pv 2 : ℝ) * pr P η := by
    rw [hprr, hprr, hm1, hm2]; push_cast; ring
  have bb : ∀ t : ℤ, |t| ≤ (H:ℤ) → |(t:ℝ)| ≤ H := fun t ht => by exact_mod_cast ht
  have hup : |(m1:ℝ) + m2 * alpha P 1| ≤ H * |pr P pv| + H * |pr P η| := by
    rw [hid]
    refine le_trans (abs_sub _ _) (add_le_add ?_ ?_)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (bb _ (hbox 2)) (abs_nonneg _)
    · rw [abs_mul]; exact mul_le_mul_of_nonneg_right (bb _ (hpv 2)) (abs_nonneg _)
  have small : ∀ y : ℝ, 0 ≤ y → y * (H:ℝ) ^ (2 * k0 + 2) ≤ 1 → H * y * (H:ℝ) ^ (2 * k0) ≤ 1 / H := by
    intro y hy h
    rw [le_div_iff₀ hH0]
    refine le_trans (le_of_eq ?_) h
    rw [pow_add]; ring
  have s1 := small _ (abs_nonneg (pr P pv)) hprpv
  have s2 := small _ (abs_nonneg (pr P η))
    (le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hHr hM) (abs_nonneg _)) hpr)
  have h3 := le_trans hlow hup
  have h4 := mul_le_mul_of_nonneg_right h3 (pow_nonneg hH0.le (2 * k0))
  have e1 : c' / (2 * (H:ℝ) ^ 2) ^ k0 * (H:ℝ) ^ (2 * k0) = c' / 2 ^ k0 := by
    rw [mul_pow, ← pow_mul]
    have := hH0.ne'
    field_simp
  rw [e1, add_mul] at h4
  have h5 : c' / 2 ^ k0 ≤ 2 / (H:ℝ) := by
    have e2 : 2 / (H:ℝ) = 1 / H + 1 / H := by ring
    linarith
  rw [div_le_div_iff₀ (by positivity) hH0] at h5
  rw [div_lt_iff₀ hc'0] at hH
  have e3 : (2:ℝ) ^ (k0 + 2) = 2 * 2 ^ k0 * 2 := by rw [pow_add, pow_two]; ring
  have : (0:ℝ) < 2 ^ k0 := by positivity
  have e4 : c' * (H:ℝ) = H * c' := mul_comm _ _
  linarith

/-- Transitivity of "on one ray". -/
lemma prop0_trans {a x z : Fin 3 → ℕ} (ha : 0 < a 0) (h1 : Prop0 a x) (h2 : Prop0 a z) :
    Prop0 x z := by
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

lemma prop0_symm {x z : Fin 3 → ℕ} (h : Prop0 x z) : Prop0 z x :=
  ⟨by linear_combination -h.1, by linear_combination -h.2.1, by linear_combination -h.2.2⟩

lemma prop0_refl (x : Fin 3 → ℕ) : Prop0 x x := ⟨by ring, by ring, by ring⟩

/-- Many points with small ray classes lie on many different rays. -/
lemma exists_rays (MB : ℕ) (F : Finset (Fin 3 → ℕ)) (hpos : ∀ z ∈ F, 0 < z 0)
    (hcls : ∀ G : Finset (Fin 3 → ℕ), G ⊆ F → (∀ x ∈ G, ∀ z ∈ G, Prop0 x z) → G.card ≤ MB) :
    ∀ k : ℕ, k * MB < F.card → ∃ G : Finset (Fin 3 → ℕ), G ⊆ F ∧ G.card = k + 1 ∧
      ∀ x ∈ G, ∀ z ∈ G, x ≠ z → ¬ Prop0 x z := by
  classical
  intro k
  induction k generalizing F with
  | zero =>
    intro h
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
    refine ⟨{a}, Finset.singleton_subset_iff.mpr ha, Finset.card_singleton _, fun x hx z hz h => ?_⟩
    rw [Finset.mem_singleton] at hx hz
    exact absurd (hx.trans hz.symm) h
  | succ k ih =>
    intro h
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) h)
    have hc : (F.filter (fun w => Prop0 a w)).card ≤ MB := by
      refine hcls _ (Finset.filter_subset _ _) (fun x hx z hz => ?_)
      rw [Finset.mem_filter] at hx hz
      exact prop0_trans (hpos a ha) hx.2 hz.2
    have s1 := Finset.card_filter_add_card_filter_not (s := F) (fun w => Prop0 a w)
    have h' : k * MB < (F.filter (fun w => ¬ Prop0 a w)).card := by
      have e : (k + 1) * MB = k * MB + MB := by ring
      omega
    obtain ⟨G, hG, hcard, hpar⟩ := ih (F.filter (fun w => ¬ Prop0 a w))
      (fun z hz => hpos z (Finset.mem_filter.mp hz).1)
      (fun G hG h => hcls G (hG.trans (Finset.filter_subset _ _)) h) h'
    have haG : a ∉ G := fun hm => (Finset.mem_filter.mp (hG hm)).2 (prop0_refl a)
    refine ⟨insert a G, ?_, ?_, ?_⟩
    · exact Finset.insert_subset ha (hG.trans (Finset.filter_subset _ _))
    · rw [Finset.card_insert_of_notMem haG, hcard]
    · intro x hx z hz hxz
      rw [Finset.mem_insert] at hx hz
      rcases hx with hx | hx <;> rcases hz with hz | hz
      · exact absurd (hx.trans hz.symm) hxz
      · rw [hx]; exact (Finset.mem_filter.mp (hG hz)).2
      · rw [hz]; exact fun h => (Finset.mem_filter.mp (hG hx)).2 (prop0_symm h)
      · exact hpar x hx z hz hxz

/-- A set in which no four rays can occur has at most `3 MB` elements. -/
lemma card_of_no_four (MB : ℕ) (F : Finset (Fin 3 → ℕ)) (hpos : ∀ z ∈ F, 0 < z 0)
    (hcls : ∀ G : Finset (Fin 3 → ℕ), G ⊆ F → (∀ x ∈ G, ∀ z ∈ G, Prop0 x z) → G.card ≤ MB)
    (r : Fin 3)
    (hfalse : ∀ w : Fin 4 → (Fin 3 → ℕ), (∀ i, w i ∈ F) → (∀ i j, i ≠ j → ¬ Prop0 (w i) (w j)) →
      (∀ i, w 0 r ≤ w i r) → False) : F.card ≤ 3 * MB := by
  classical
  by_contra hcon
  rw [not_le] at hcon
  obtain ⟨G, hG, hcard, hpar⟩ := exists_rays MB F hpos hcls 3 hcon
  obtain ⟨y, hy, hmin⟩ := Finset.exists_min_image G (fun z => z r)
    (Finset.card_pos.mp (by omega))
  have h3 : (G.erase y).card = 3 := by rw [Finset.card_erase_of_mem hy, hcard]
  obtain ⟨a, b, c, hab, hac, hbc, e⟩ := Finset.card_eq_three.mp h3
  have mem : ∀ t, t = a ∨ t = b ∨ t = c → t ∈ G ∧ t ≠ y := by
    intro t ht
    have h : t ∈ G.erase y := by rw [e]; simpa using ht
    rw [Finset.mem_erase] at h
    exact ⟨h.2, h.1⟩
  obtain ⟨a1, a2⟩ := mem a (Or.inl rfl)
  obtain ⟨b1, b2⟩ := mem b (Or.inr (Or.inl rfl))
  obtain ⟨c1, c2⟩ := mem c (Or.inr (Or.inr rfl))
  have hwG : ∀ i : Fin 4, (![y, a, b, c] : Fin 4 → (Fin 3 → ℕ)) i ∈ G := by
    intro i; fin_cases i
    exacts [hy, a1, b1, c1]
  have hinj : Function.Injective (![y, a, b, c] : Fin 4 → (Fin 3 → ℕ)) := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first
      | rfl
      | exact absurd h a2.symm | exact absurd h a2 | exact absurd h b2.symm | exact absurd h b2
      | exact absurd h c2.symm | exact absurd h c2 | exact absurd h hab
      | exact absurd h hab.symm | exact absurd h hac | exact absurd h hac.symm
      | exact absurd h hbc | exact absurd h hbc.symm
  refine hfalse ![y, a, b, c] (fun i => hG (hwG i)) (fun i j hij => ?_) (fun i => ?_)
  · exact hpar _ (hwG i) _ (hwG j) (fun h => hij (hinj h))
  · exact hmin _ (hwG i)

/-- In the plane, two points with proportional coordinates at two bases are on one ray. -/
lemma prop0_of_det {η : Fin 3 → ℤ} (hη : ∀ i, η i ≠ 0) (σ : Equiv.Perm (Fin 3))
    {x y : Fin 3 → ℕ} (hx : ∑ i, η i * (x i : ℤ) = 0) (hy : ∑ i, η i * (y i : ℤ) = 0)
    (hd : (x (σ 0) : ℤ) * y (σ 1) - (y (σ 0) : ℤ) * x (σ 1) = 0) : Prop0 x y := by
  have hs : ∀ f : Fin 3 → ℤ, ∑ i, f i = f (σ 0) + f (σ 1) + f (σ 2) := fun f => by
    rw [← Equiv.sum_comp σ f, Fin.sum_univ_three]
  rw [hs] at hx hy
  have h02 : (x (σ 0) : ℤ) * y (σ 2) = (x (σ 2) : ℤ) * y (σ 0) := by
    have h : η (σ 2) * ((x (σ 0) : ℤ) * y (σ 2) - (x (σ 2) : ℤ) * y (σ 0)) = 0 := by
      linear_combination (x (σ 0) : ℤ) * hy - (y (σ 0) : ℤ) * hx - η (σ 1) * hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hη _))
  have h12 : (x (σ 1) : ℤ) * y (σ 2) = (x (σ 2) : ℤ) * y (σ 1) := by
    have h : η (σ 2) * ((x (σ 1) : ℤ) * y (σ 2) - (x (σ 2) : ℤ) * y (σ 1)) = 0 := by
      linear_combination (x (σ 1) : ℤ) * hy - (y (σ 1) : ℤ) * hx + η (σ 0) * hd
    exact sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left (hη _))
  have h01 : (x (σ 0) : ℤ) * y (σ 1) = (x (σ 1) : ℤ) * y (σ 0) := by linear_combination hd
  have all : ∀ i j : Fin 3, (x i : ℤ) * y j = (x j : ℤ) * y i := by
    intro i j
    obtain ⟨i', rfl⟩ := σ.surjective i
    obtain ⟨j', rfl⟩ := σ.surjective j
    fin_cases i' <;> fin_cases j'
    exacts [rfl, h01, h02, h01.symm, rfl, h12, h02.symm, h12.symm, rfl]
  exact ⟨sub_eq_zero.mpr (all 1 2), sub_eq_zero.mpr (all 2 0), sub_eq_zero.mpr (all 0 1)⟩

lemma sqrt_bounds (i : Fin 3) : (0.8:ℝ) ≤ sqrt (P.l i) ∧ sqrt (P.l i) ≤ (P.l 2 + 1) / 2 := by
  refine ⟨sqrt_l_ge P i, le_trans (sqrt_le_sqrt (two_le_l P i)) ?_⟩
  have h := sq_nonneg (sqrt (P.l 2) - 1)
  have e : sqrt (P.l 2) ^ 2 = P.l 2 := sq_sqrt (l_pos P 2).le
  have e2 : (sqrt (P.l 2) - 1) ^ 2 = sqrt (P.l 2) ^ 2 - 2 * sqrt (P.l 2) + 1 := by ring
  linarith

lemma ratio_bounds (i j : Fin 3) : 1 / (P.l 2 + 1) ≤ sqrt (P.l i) / sqrt (P.l j)
    ∧ sqrt (P.l i) / sqrt (P.l j) ≤ P.l 2 + 1 := by
  have hL : 0 < P.l 2 := l_pos P 2
  obtain ⟨a1, a2⟩ := sqrt_bounds P i
  obtain ⟨b1, b2⟩ := sqrt_bounds P j
  have sj : 0 < sqrt (P.l j) := lt_of_lt_of_le (by norm_num) b1
  constructor
  · rw [div_le_div_iff₀ (by linarith) sj, one_mul]
    have h := mul_le_mul_of_nonneg_right a1 (show 0 ≤ P.l 2 + 1 by linarith)
    linarith
  · rw [div_le_iff₀ sj]
    have h := mul_le_mul_of_nonneg_left b1 (show 0 ≤ P.l 2 + 1 by linarith)
    linarith




/-- What is known about a late small triple in the plane (Lemmas 7.6 and 7.7). -/
structure Facts (B : ℕ) (K : ℝ) (H : ℝ) (η : Fin 3 → ℤ) (z : Fin 3 → ℕ) (q : Quad) (m v x : ℝ) :
    Prop where
  setup : Setup (q.2.2.1 : ℝ) (q.2.2.2 : ℝ) (chiq P η q.1) (P.l (q.1 0))
    (2 * sqrt (P.l (q.1 0)) * sqrt (P.l (q.1 1))) (log (4 * B)) K H
  pt : Pt (q.2.1 : ℝ) (q.2.2.1 : ℝ) (q.2.2.2 : ℝ) (chiq P η q.1) (P.l (q.1 0))
    (2 * sqrt (P.l (q.1 0)) * sqrt (P.l (q.1 1))) (log (4 * B)) K H m v x
  em : m = (z (q.1 0) : ℝ)
  ev : v = (z (q.1 1) : ℝ) - sqrt (P.l (q.1 0)) / sqrt (P.l (q.1 1)) * m
  mv0 : 0 < m * v
  mvK : m * v ≤ K
  mlo : alpha P (q.1 0) * (z 0 : ℝ) / 2 ≤ m
  mhi : m ≤ 3 / 2 * (alpha P (q.1 0) * (z 0 : ℝ))
  msucc : m ≤ (z 0 : ℝ) + 1

set_option maxHeartbeats 600000 in
theorem point_facts (B : ℕ) (hB : 1 ≤ B) : ∃ (K : ℝ) (T n0 : ℕ), 100 ≤ K ∧
    ∀ᶠ H : ℕ in atTop, ∀ M : ℕ, ∀ η : Fin 3 → ℤ, (∀ i, η i ≠ 0) → (∀ i, |η i| ≤ (H:ℤ)) →
      |pr P η| * (H:ℝ) ^ M ≤ 1 → ∀ (z : Fin 3 → ℕ) (q : Quad), Late T z →
      Res P B z q.1 q.2.1 q.2.2.1 q.2.2.2 → ∑ i, η i * (z i : ℤ) = 0 → n0 ≤ z 0 →
      (H:ℝ) ^ 21 ≤ (z 0 : ℝ) → (z 0) ^ 8 ≤ H ^ M →
      ∃ m v x : ℝ, Facts P B K H η z q m v x := by
  obtain ⟨T1, CL, hCL, hlev⟩ := levels P B
  obtain ⟨T2, K0, htight⟩ := tight P B
  set L : ℝ := P.l 2 with hLdef
  have hL : 0 < L := l_pos P 2
  set α2 : ℝ := alpha P 2 with hα2def
  have hα2 : 0 < α2 := alpha_pos P 2
  set cB : ℝ := CL + 1 with hcB
  have hcB0 : 0 < cB := by rw [hcB]; linarith
  set X : ℝ := log (4 * B) with hX
  have hBr : (1:ℝ) ≤ B := by exact_mod_cast hB
  have hX0 : 0 ≤ X := log_nonneg (by linarith)
  set Q : ℝ := L + 1 with hQ
  have hQ1 : 1 ≤ Q := by rw [hQ]; linarith
  have hQ0 : 0 < Q := lt_of_lt_of_le one_pos hQ1
  set Cχ : ℝ := 2 * Q with hCχ
  have hCχ0 : 0 < Cχ := by rw [hCχ]; linarith
  set Cv : ℝ := (1 + 1 / α2 * Q) * cB with hCv
  set Kmv : ℝ := L * X ^ 2 with hKmv
  set Ce : ℝ := 2 * L / α2 + 2 * L * Cχ * X / α2 + L / α2 ^ 2 with hCe
  set Cu : ℝ := Cχ ^ 2 * L * X ^ 2 + Ce with hCu
  set Cq : ℝ := 1 + 2 * B * (2 * Cχ ^ 2 * L * Kmv * X + Ce + Cu ^ 2) with hCq
  set CF : ℝ := B * Cχ ^ 2 * X ^ 2 + Cq with hCF
  have hKmv0 : 0 ≤ Kmv := by rw [hKmv]; positivity
  have hCe0 : 0 ≤ Ce := by rw [hCe]; positivity
  have hCu0 : 0 ≤ Cu := by rw [hCu]; positivity
  have hCq0 : 0 ≤ Cq := by rw [hCq]; positivity
  have hCF0 : 0 ≤ CF := by rw [hCF]; positivity
  obtain ⟨K, hKdef⟩ : ∃ K : ℝ, K = 100 + 12 * B + Cχ + Kmv + Cq + CF + X + L := ⟨_, rfl⟩
  have hB0 : (0:ℝ) ≤ B := by linarith
  have hK100 : 100 ≤ K := by rw [hKdef]; linarith
  -- the largeness of `n`
  have hev : ∀ᶠ n : ℝ in atTop, 1 ≤ n ∧ cB * log n ≤ sqrt n ∧
      Cv * log n / n ≤ min 1 (1 / (2 * L)) ∧ cB * log n / n ≤ α2 / 2 := by
    have h1 : ∀ c : ℝ, 0 < c → ∀ᶠ n : ℝ in atTop, log n ≤ c * n := by
      intro c hc
      filter_upwards [isLittleO_log_id_atTop.def hc, eventually_ge_atTop (1:ℝ)] with n h hn
      rwa [norm_of_nonneg (log_nonneg hn), id, norm_of_nonneg (by linarith)] at h
    have h2 : ∀ᶠ n : ℝ in atTop, cB * log n ≤ sqrt n := by
      have h := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).def
        (c := 1 / cB) (by positivity)
      filter_upwards [h, eventually_ge_atTop (1:ℝ)] with n hn hn1
      rw [norm_of_nonneg (log_nonneg hn1), norm_of_nonneg (rpow_nonneg (by linarith) _),
        ← sqrt_eq_rpow, one_div_mul_eq_div, le_div_iff₀ hcB0, mul_comm] at hn
      exact hn
    have hCv0 : 0 < Cv := by rw [hCv]; positivity
    have hm : 0 < min 1 (1 / (2 * L)) := lt_min one_pos (by positivity)
    filter_upwards [eventually_ge_atTop (1:ℝ), h2, h1 (min 1 (1 / (2 * L)) / Cv) (div_pos hm hCv0),
      h1 (α2 / 2 / cB) (by positivity)] with n a1 a2 a3 a4
    have hn0 : 0 < n := lt_of_lt_of_le one_pos a1
    refine ⟨a1, a2, ?_, ?_⟩
    · rw [div_le_iff₀ hn0]
      have h := mul_le_mul_of_nonneg_left a3 hCv0.le
      have e : Cv * (min 1 (1 / (2 * L)) / Cv * n) = min 1 (1 / (2 * L)) * n := by
        field_simp
      rwa [e] at h
    · rw [div_le_iff₀ hn0]
      have h := mul_le_mul_of_nonneg_left a4 hcB0.le
      have e : cB * (α2 / 2 / cB * n) = α2 / 2 * n := by field_simp
      rwa [e] at h
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  have hev4 : ∀ᶠ m : ℝ in atTop, m ^ 4 * exp (-(0.4) * m) < 1 :=
    pow_exp_small 4 (by norm_num) one_pos
  obtain ⟨x4, hx4⟩ := eventually_atTop.mp hev4
  refine ⟨K, max T1 (max T2 1), ⌈x0⌉₊, hK100, ?_⟩
  have hHev : ∀ᶠ h : ℝ in atTop, 1 ≤ h ∧ K ^ 40 ≤ h ∧ 2 / α2 ≤ h ∧ x4 ≤ h ∧
      2 * Cu ≤ h ∧ L + 1 ≤ h := by
    filter_upwards [eventually_ge_atTop (1:ℝ), eventually_ge_atTop (K ^ 40),
      eventually_ge_atTop (2 / α2), eventually_ge_atTop x4, eventually_ge_atTop (2 * Cu),
      eventually_ge_atTop (L + 1)] with h a b c d e f
    exact ⟨a, b, c, d, e, f⟩
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hHev]
    with H hHf M η hη hbox hpr z q hlate hres hplane hn0 hn21 hn8
  obtain ⟨hH1, hHK, hHα, hHx4, hHCu, hHL⟩ := hHf
  obtain ⟨σ, a, b, c⟩ := q
  simp only at hres hplane ⊢
  have hH0 : (0:ℝ) < H := lt_of_lt_of_le one_pos hH1
  set n : ℝ := (z 0 : ℝ) with hn
  have hnx : x0 ≤ n := le_trans (Nat.le_ceil _) (by rw [hn]; exact_mod_cast hn0)
  obtain ⟨hn1, hnsq, hnv, hnα⟩ := hx0 n hnx
  have hnpos : 0 < n := lt_of_lt_of_le one_pos hn1
  have hlogn : 0 ≤ log n := log_nonneg hn1
  have hl1 : Late T1 z := fun i => le_trans (le_max_left _ _) (hlate i)
  have hl2 : Late T2 z := fun i =>
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hlate i)
  obtain ⟨hdev, -, -, hzsucc⟩ := hlev z σ a b c hl1 hres
  obtain ⟨hXX, hb0, hc0, -⟩ := htight z σ a b c hl2 hres
  have hdev0 : ∀ i, |(z i : ℝ) - alpha P i * n| ≤ CL * log n / n := by
    rw [hn]; exact hdev
  have hCLB : CL * log n / n ≤ cB * log n / n := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ hlogn) hnpos.le
    rw [hcB]; linarith
  have hdev' : ∀ i, |(z i : ℝ) - alpha P i * n| ≤ cB * log n / n := fun i =>
    le_trans (hdev0 i) hCLB
  set r : Fin 3 := σ 0 with hr
  set s : Fin 3 := σ 1 with hs
  set w : Fin 3 := σ 2 with hw
  set sr : ℝ := sqrt (P.l r) with hsr
  set ss : ℝ := sqrt (P.l s) with hss
  set sw : ℝ := sqrt (P.l w) with hsw
  have sr0 : 0 < sr := sqrt_pos.mpr (l_pos P r)
  have ss0 : 0 < ss := sqrt_pos.mpr (l_pos P s)
  have sw0 : 0 < sw := sqrt_pos.mpr (l_pos P w)
  have elr : P.l r = sr ^ 2 := (sq_sqrt (l_pos P r).le).symm
  have els : P.l s = ss ^ 2 := (sq_sqrt (l_pos P s).le).symm
  have elw : P.l w = sw ^ 2 := (sq_sqrt (l_pos P w).le).symm
  have hαr0 : 0 < alpha P r := alpha_pos P r
  have hαr2 : α2 ≤ alpha P r := alpha_two_le P r
  have hαr1 : alpha P r ≤ 1 := alpha_le_one P r
  set m : ℝ := (z r : ℝ) with hm
  have hdevr := le_trans (hdev' r) hnα
  have hmr : alpha P r * n / 2 ≤ m ∧ m ≤ 3 / 2 * (alpha P r * n) := by
    have h := abs_le.mp hdevr
    have h2 : α2 / 2 ≤ alpha P r * n / 2 :=
      div_le_div_of_nonneg_right (le_trans hαr2 (le_mul_of_one_le_right hαr0.le hn1)) (by norm_num)
    rw [← hm] at h
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have hmH : (H:ℝ) ^ 20 ≤ m := by
    refine le_trans ?_ hmr.1
    have h1 : α2 * (H:ℝ) ^ 21 ≤ alpha P r * n :=
      mul_le_mul hαr2 hn21 (pow_nonneg hH0.le _) hαr0.le
    have h2 : 2 ≤ α2 * (H:ℝ) := by
      rw [div_le_iff₀ hα2, mul_comm] at hHα; exact hHα
    have h3 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hH0.le 20)
    have e : α2 * (H:ℝ) * (H:ℝ) ^ 20 = α2 * (H:ℝ) ^ 21 := by ring
    linarith
  have hm1 : 1 ≤ m := le_trans (one_le_pow₀ hH1) hmH
  have hm0 : 0 < m := lt_of_lt_of_le one_pos hm1
  have hHm : (H:ℝ) ≤ m := le_trans (le_self_pow₀ hH1 (by norm_num)) hmH
  have hmsucc : m ≤ n + 1 := by
    rw [hm, hn]; exact_mod_cast hzsucc r
  -- the deviation `v`
  set β : ℝ := sr / ss with hβ
  set v : ℝ := (z s : ℝ) - β * m with hv
  have hαsr : alpha P s = alpha P r * β := by
    rw [hβ]; unfold alpha
    rw [← hsr, ← hss]
    have := sr0.ne'
    have := ss0.ne'
    field_simp
  have hβQ : β ≤ Q := (ratio_bounds P r s).2
  have hβ0 : 0 < β := div_pos sr0 ss0
  have hvlog : |v| ≤ Cv * log n / n := by
    have e : v = ((z s : ℝ) - alpha P s * n) - β * (m - alpha P r * n) := by
      rw [hv, hαsr]; ring
    have h1 : |β * (m - alpha P r * n)| ≤ 1 / α2 * Q * (cB * log n / n) := by
      rw [abs_mul, abs_of_pos hβ0]
      have h2 : β ≤ 1 / α2 * Q := by
        refine le_trans hβQ (le_mul_of_one_le_left hQ0.le ?_)
        rw [le_div_iff₀ hα2, one_mul]
        exact le_trans hαr2 hαr1
      exact mul_le_mul h2 (hdev' r) (abs_nonneg _) (by positivity)
    have e2 : Cv * log n / n = cB * log n / n + 1 / α2 * Q * (cB * log n / n) := by
      rw [hCv]; ring
    rw [e, e2]
    exact le_trans (abs_sub _ _) (add_le_add (hdev' s) h1)
  have hv1 : |v| ≤ 1 := le_trans hvlog (le_trans hnv (min_le_left _ _))
  set x : ℝ := XX P z σ with hxdef
  have hx0' : 0 < x := by
    rw [hxdef]; unfold XX
    exact sub_pos.mpr hres.o1
  set Θ : ℝ := 2 * sr * ss with hΘ
  have hΘ1 : 1 ≤ Θ := by
    have h := mul_le_mul (sqrt_l_ge P r) (sqrt_l_ge P s) (by norm_num) (sqrt_nonneg _)
    rw [← hsr, ← hss] at h
    have e : Θ = 2 * (sr * ss) := by rw [hΘ]; ring
    have e2 : (0.8:ℝ) * 0.8 = 0.64 := by norm_num
    linarith
  have hΘ0 : 0 < Θ := lt_of_lt_of_le one_pos hΘ1
  have hzs : (z s : ℝ) = β * m + v := by rw [hv]; ring
  have hxeq : x = Θ * m * v + P.l s * v ^ 2 := by
    rw [hxdef]; unfold XX Lam
    rw [← hr, ← hs, ← hm, hzs, hΘ, hβ, elr, els]
    have := ss0.ne'
    field_simp
    ring
  have hlsL : P.l s ≤ L := two_le_l P s
  have hls0 : 0 < P.l s := l_pos P s
  have hxX : x ≤ X := hXX
  have hv0 : 0 < v := by
    by_contra h
    rw [not_lt] at h
    have h1 : 0 ≤ Θ * m + P.l s * v := by
      have h2 : |P.l s * v| ≤ L := by
        rw [abs_mul, abs_of_pos hls0]
        exact le_trans (mul_le_mul hlsL hv1 (abs_nonneg _) hL.le) (by rw [mul_one])
      have h3 : m ≤ Θ * m := le_mul_of_one_le_left hm0.le hΘ1
      have h4 : L ≤ m := le_trans (by linarith) hHm
      have := (abs_le.mp h2).1
      linarith
    have h5 : x = v * (Θ * m + P.l s * v) := by rw [hxeq]; ring
    have h6 : v * (Θ * m + P.l s * v) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg h h1
    linarith
  have hmv0 : 0 < m * v := mul_pos hm0 hv0
  have hsq0 : 0 ≤ P.l s * v ^ 2 := mul_nonneg hls0.le (sq_nonneg _)
  have hmvX : m * v ≤ X := by
    have h1 : m * v ≤ Θ * m * v := by
      rw [mul_assoc]; exact le_mul_of_one_le_left hmv0.le hΘ1
    linarith
  have hvX : v ≤ X / m := by
    rw [le_div_iff₀ hm0, mul_comm]; exact hmvX
  have habsv : |v| ≤ X / m := by rwa [abs_of_pos hv0]
  have hv2 : v ^ 2 ≤ X ^ 2 / m ^ 2 := by
    rw [← div_pow]; exact pow_le_pow_left₀ hv0.le hvX 2
  have hmvΘ : |m * v - x / Θ| ≤ Kmv / m ^ 2 := by
    have e : m * v - x / Θ = -(P.l s * v ^ 2) / Θ := by
      rw [hxeq]; have := hΘ0.ne'; field_simp; ring
    rw [e, abs_div, abs_neg, abs_of_nonneg hsq0, abs_of_pos hΘ0]
    refine le_trans (div_le_self hsq0 hΘ1) ?_
    rw [hKmv, mul_div_assoc]
    exact mul_le_mul hlsL hv2 (sq_nonneg _) hL.le
  have hxΘ : |x / Θ| ≤ X := by
    rw [abs_of_pos (div_pos hx0' hΘ0)]
    exact le_trans (div_le_self hx0'.le hΘ1) hxX
  have hv2x : |v ^ 2 - x ^ 2 / (Θ ^ 2 * m ^ 2)| ≤ 2 * Kmv * X / m ^ 4 := by
    have e : v ^ 2 - x ^ 2 / (Θ ^ 2 * m ^ 2) = (m * v - x / Θ) * (m * v + x / Θ) / m ^ 2 := by
      have := hΘ0.ne'; have := hm0.ne'; field_simp; ring
    have h1 : |m * v + x / Θ| ≤ 2 * X := by
      have h2 : |m * v| ≤ X := by rwa [abs_of_pos hmv0]
      exact le_trans (abs_add_le _ _) (by linarith)
    rw [e, abs_div, abs_mul, abs_of_pos (pow_pos hm0 2), div_le_iff₀ (pow_pos hm0 2)]
    refine le_trans (mul_le_mul hmvΘ h1 (abs_nonneg _) (by positivity)) (le_of_eq ?_)
    have := hm0.ne'; field_simp
  -- the relation
  have hbr : ∀ i, |(η i : ℝ)| ≤ H := fun i => by exact_mod_cast hbox i
  have hη1 : ∀ i, (1:ℝ) ≤ |(η i : ℝ)| := fun i => by exact_mod_cast Int.one_le_abs (hη i)
  have hηr : ∀ i, (η i : ℝ) ≠ 0 := fun i => by exact_mod_cast hη i
  set δ : ℝ := |pr P η| with hδ
  have hδm : δ * m ^ 7 ≤ 1 := by
    have h1 : m ^ 7 ≤ (H:ℝ) ^ M := by
      have h128 : 128 ≤ z 0 := by
        have h2 : (128:ℝ) ≤ n := by
          have h3 : (100:ℝ) ^ 40 ≤ H := le_trans (pow_le_pow_left₀ (by norm_num) hK100 40) hHK
          have h4 : (128:ℝ) ≤ (100:ℝ) ^ 40 := by norm_num
          exact le_trans (le_trans h4 h3) (le_trans (le_self_pow₀ hH1 (by norm_num)) hn21)
        rw [hn] at h2; exact_mod_cast h2
      have h5 : (n + 1) ^ 7 ≤ n ^ 8 := by
        have h6 : (128:ℝ) ≤ n := by rw [hn]; exact_mod_cast h128
        have h7 : (n + 1) ^ 7 ≤ (2 * n) ^ 7 :=
          pow_le_pow_left₀ (by linarith) (by linarith) 7
        have h8 : (2 * n) ^ 7 = 128 * n ^ 7 := by ring
        have h9 : 128 * n ^ 7 ≤ n * n ^ 7 := mul_le_mul_of_nonneg_right h6 (pow_nonneg hnpos.le 7)
        rw [h8] at h7
        exact le_trans h7 (le_trans h9 (le_of_eq (by ring)))
      have h10 : n ^ 8 ≤ (H:ℝ) ^ M := by rw [hn]; exact_mod_cast hn8
      exact le_trans (pow_le_pow_left₀ hm0.le hmsucc 7) (le_trans h5 h10)
    exact le_trans (mul_le_mul_of_nonneg_left h1 (abs_nonneg _)) hpr
  have hδ0 : 0 ≤ δ := abs_nonneg _
  have hδ5 : m ^ 2 * δ ≤ 1 / m ^ 5 := by
    rw [le_div_iff₀ (pow_pos hm0 5)]
    refine le_trans (le_of_eq ?_) hδm
    ring
  have hδ1 : δ ≤ 1 := by
    have h1 : δ ≤ δ * m ^ 7 := le_mul_of_one_le_right hδ0 (one_le_pow₀ hm1)
    exact le_trans h1 hδm
  have hδα : δ ≤ α2 / 2 := by
    have h1 : δ * m ≤ 1 :=
      le_trans (mul_le_mul_of_nonneg_left (le_self_pow₀ hm1 (by norm_num)) hδ0) hδm
    have h2 : 2 ≤ α2 * m := by
      have h3 := le_trans hHα hHm
      rw [div_le_iff₀ hα2, mul_comm] at h3
      exact h3
    refine le_of_mul_le_mul_right ?_ hm0
    have e : α2 / 2 * m = α2 * m / 2 := by ring
    linarith
  set δ' : ℝ := pr P η / alpha P r with hδ'
  have hδ'b : |δ'| ≤ δ / α2 := by
    rw [hδ', abs_div, abs_of_pos hαr0]
    exact div_le_div_of_nonneg_left hδ0 hα2 hαr2
  set βw : ℝ := sr / sw with hβw
  have hαwr : alpha P w = alpha P r * βw := by
    rw [hβw]; unfold alpha
    rw [← hsr, ← hsw]
    have := sr0.ne'
    have := sw0.ne'
    field_simp
  have hδ'eq : δ' = (η r : ℝ) + η s * β + η w * βw := by
    have h : pr P η = (η r : ℝ) * alpha P r + η s * alpha P s + η w * alpha P w := by
      unfold pr
      rw [sum_perm σ]
    rw [hδ', h, hαsr, hαwr]
    have := hαr0.ne'
    field_simp
  set vw : ℝ := (z w : ℝ) - βw * m with hvw
  have hrel : m * δ' + (η s : ℝ) * v + η w * vw = 0 := by
    have h : (η r : ℝ) * m + η s * (z s : ℝ) + η w * (z w : ℝ) = 0 := by
      have hs3 : ∀ f : Fin 3 → ℤ, ∑ i, f i = f (σ 0) + f (σ 1) + f (σ 2) := fun f => by
        rw [← Equiv.sum_comp σ f, Fin.sum_univ_three]
      have h1 := hplane
      rw [hs3, ← hr, ← hs, ← hw] at h1
      rw [hm]; exact_mod_cast h1
    rw [hδ'eq, hv, hvw]
    linear_combination h
  set χ : ℝ := chiq P η σ with hχ
  have hχe : χ = -(η s : ℝ) / η w * (sw / ss) := rfl
  have hvwe : vw = χ * (ss / sw) * v - m * δ' / η w := by
    have h : vw = -((η s : ℝ) * v + m * δ') / η w := by
      rw [eq_div_iff (hηr w)]
      linear_combination hrel
    rw [h, hχe]
    have := hηr w
    have := sw0.ne'
    have := ss0.ne'
    field_simp
    ring
  set y : ℝ := YY P z σ with hy
  have hzw : (z w : ℝ) = βw * m + vw := by rw [hvw]; ring
  set e : ℝ := -(2 * sr * sw) * m ^ 2 * δ' / η w - 2 * sw * ss * χ * v * m * δ' / η w
    + P.l w * m ^ 2 * δ' ^ 2 / (η w : ℝ) ^ 2 with he
  have hyeq : y = χ * x + χ * (χ - 1) * P.l s * v ^ 2 + e := by
    have h1 : y = P.l w * (βw * m + vw) ^ 2 - P.l r * m ^ 2 := by
      rw [hy]; unfold YY Lam
      rw [← hr, ← hw, ← hm, hzw]
      ring
    rw [h1, hvwe, he, hxeq, hΘ, hβw, elr, els, elw]
    have := hηr w
    have := sw0.ne'
    field_simp
    ring
  -- bounds for `χ`
  have hρs := ratio_bounds P w s
  rw [← hsw, ← hss, ← hLdef, ← hQ] at hρs
  have hρw := ratio_bounds P r w
  rw [← hsr, ← hsw, ← hLdef, ← hQ, ← hβw] at hρw
  have hχabs : |χ| = |(η s : ℝ)| / |(η w : ℝ)| * (sw / ss) := by
    rw [hχe, abs_mul, abs_div, abs_neg, abs_of_pos (div_pos sw0 ss0)]
  have hχup : |χ| ≤ Q * H := by
    rw [hχabs, mul_comm Q]
    refine mul_le_mul (le_trans (div_le_self (abs_nonneg _) (hη1 w)) (hbr s)) hρs.2
      (div_pos sw0 ss0).le hH0.le
  have hχlo : 1 / (Q * H) ≤ |χ| := by
    rw [hχabs]
    have h1 : 1 / (H:ℝ) ≤ |(η s : ℝ)| / |(η w : ℝ)| :=
      div_le_div₀ (abs_nonneg _) (hη1 s) (lt_of_lt_of_le one_pos (hη1 w)) (hbr w)
    have h2 := mul_le_mul h1 hρs.1 (by positivity) (by positivity)
    refine le_trans (le_of_eq ?_) h2
    ring
  have h1lo : 1 / (Cχ * H) ≤ |χ - 1| := by
    have hβw0 : 0 < βw := div_pos sr0 sw0
    have e1 : χ - 1 = -((η s : ℝ) * β + η w * βw) / (η w * βw) := by
      rw [hχe, hβ, hβw]
      have := hηr w
      have := sw0.ne'
      have := ss0.ne'
      have := sr0.ne'
      field_simp
      ring
    have h2 : 1 / 2 ≤ |(η s : ℝ) * β + η w * βw| := by
      have h3 : (η s : ℝ) * β + η w * βw = δ' - η r := by rw [hδ'eq]; ring
      have h4 : |δ'| ≤ 1 / 2 := by
        refine le_trans hδ'b ?_
        rw [div_le_iff₀ hα2]
        refine le_trans hδα (le_of_eq (by ring))
      rw [h3, abs_sub_comm]
      have h5 := abs_sub_abs_le_abs_sub (η r : ℝ) δ'
      linarith [hη1 r]
    rw [e1, abs_div, abs_neg, abs_mul, abs_of_pos hβw0]
    have h6 : |(η w : ℝ)| * βw ≤ H * Q := mul_le_mul (hbr w) hρw.2 hβw0.le hH0.le
    have h7 := div_le_div₀ (abs_nonneg _) h2
      (mul_pos (lt_of_lt_of_le one_pos (hη1 w)) hβw0) h6
    refine le_trans (le_of_eq ?_) h7
    rw [hCχ]; field_simp
  have hQH1 : 1 ≤ Q * H := one_le_mul_of_one_le_of_one_le hQ1 hH1
  have eCH : Cχ * H = Q * H + Q * H := by rw [hCχ]; ring
  have h1up : |χ - 1| ≤ Cχ * H := by
    refine le_trans (abs_sub _ _) ?_
    rw [abs_one]
    linarith
  have hχup' : |χ| ≤ Cχ * H := le_trans hχup (by linarith)
  have hχlo' : 1 / (Cχ * H) ≤ |χ| := by
    refine le_trans (one_div_le_one_div_of_le (mul_pos hQ0 hH0) ?_) hχlo
    linarith
  -- the error `e`
  have heb : |e| ≤ Ce / m ^ 5 := by
    have hsr2 : sr ≤ Q / 2 ∧ ss ≤ Q / 2 ∧ sw ≤ Q / 2 :=
      ⟨(sqrt_bounds P r).2, (sqrt_bounds P s).2, (sqrt_bounds P w).2⟩
    have hprodL : ∀ i j : Fin 3, sqrt (P.l i) * sqrt (P.l j) ≤ L := by
      intro i j
      have h := mul_le_mul (sqrt_le_sqrt (two_le_l P i)) (sqrt_le_sqrt (two_le_l P j))
        (sqrt_nonneg _) (sqrt_nonneg _)
      rwa [mul_self_sqrt (l_pos P 2).le] at h
    have h1 : |-(2 * sr * sw) * m ^ 2 * δ' / η w| ≤ 2 * L / α2 * (m ^ 2 * δ) := by
      rw [abs_div, abs_mul, abs_mul, abs_neg, abs_of_pos (show 0 < 2 * sr * sw by positivity),
        abs_of_pos (pow_pos hm0 2)]
      refine le_trans (div_le_self (by positivity) (hη1 w)) ?_
      have h2 : 2 * sr * sw ≤ 2 * L := by
        have := hprodL r w
        rw [← hsr, ← hsw] at this
        rw [mul_assoc]; exact mul_le_mul_of_nonneg_left this (by norm_num)
      refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right h2 (sq_nonneg _)) hδ'b
        (abs_nonneg _) (by positivity)) (le_of_eq (by ring))
    have h3 : |2 * sw * ss * χ * v * m * δ' / η w| ≤ 2 * L * Cχ * X / α2 * (m ^ 2 * δ) := by
      have e2 : 2 * sw * ss * χ * v * m * δ' / η w
          = (2 * (sw * ss)) * χ * (m * v) * δ' / η w := by ring
      rw [e2, abs_div, abs_mul, abs_mul, abs_mul,
        abs_of_pos (show 0 < 2 * (sw * ss) by positivity), abs_of_pos hmv0]
      refine le_trans (div_le_self (by positivity) (hη1 w)) ?_
      have h2 : 2 * (sw * ss) ≤ 2 * L := by
        have := hprodL w s
        rw [← hsw, ← hss] at this
        exact mul_le_mul_of_nonneg_left this (by norm_num)
      have h4 : |χ| ≤ Cχ * m ^ 2 :=
        le_trans hχup' (mul_le_mul_of_nonneg_left (le_trans hHm (le_self_pow₀ hm1 two_ne_zero))
          hCχ0.le)
      refine le_trans (mul_le_mul (mul_le_mul (mul_le_mul h2 h4 (abs_nonneg _) (by positivity))
        hmvX hmv0.le (by positivity)) hδ'b (abs_nonneg _) (by positivity)) (le_of_eq (by ring))
    have h5 : |P.l w * m ^ 2 * δ' ^ 2 / (η w : ℝ) ^ 2| ≤ L / α2 ^ 2 * (m ^ 2 * δ) := by
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (l_pos P w), abs_of_pos (pow_pos hm0 2),
        abs_pow, abs_pow]
      refine le_trans (div_le_self (mul_nonneg (mul_nonneg (l_pos P w).le (sq_nonneg _))
        (sq_nonneg _)) (one_le_pow₀ (hη1 w))) ?_
      have h6 : |δ'| ^ 2 ≤ δ / α2 ^ 2 := by
        refine le_trans (pow_le_pow_left₀ (abs_nonneg _) hδ'b 2) ?_
        rw [div_pow]
        refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
        rw [sq]; exact mul_le_of_le_one_left hδ0 hδ1
      refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_right (two_le_l P w) (sq_nonneg _)) h6
        (sq_nonneg _) (by positivity)) (le_of_eq (by ring))
    have h7 : |e| ≤ Ce * (m ^ 2 * δ) := by
      have e3 : Ce * (m ^ 2 * δ) = 2 * L / α2 * (m ^ 2 * δ) + 2 * L * Cχ * X / α2 * (m ^ 2 * δ)
          + L / α2 ^ 2 * (m ^ 2 * δ) := by rw [hCe]; ring
      rw [he, e3]
      exact le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_sub _ _) (add_le_add h1 h3)) h5)
    refine le_trans h7 (le_trans (mul_le_mul_of_nonneg_left hδ5 hCe0) (le_of_eq ?_))
    ring
  -- `u = y - χ x`
  set u : ℝ := χ * (χ - 1) * P.l s * v ^ 2 + e with hu
  have hχχ : |χ * (χ - 1)| ≤ Cχ ^ 2 * H ^ 2 := by
    rw [abs_mul]
    refine le_trans (mul_le_mul hχup' h1up (abs_nonneg _) (by positivity)) (le_of_eq (by ring))
  have hH2 : (1:ℝ) ≤ (H:ℝ) ^ 2 := one_le_pow₀ hH1
  have hm25 : m ^ 2 ≤ m ^ 5 := pow_le_pow_right₀ hm1 (by norm_num)
  have hub : |u| ≤ Cu * H ^ 2 / m ^ 2 := by
    have h1 : |χ * (χ - 1) * P.l s * v ^ 2| ≤ Cχ ^ 2 * L * X ^ 2 * H ^ 2 / m ^ 2 := by
      rw [abs_mul, abs_mul, abs_of_pos hls0, abs_of_nonneg (sq_nonneg v)]
      refine le_trans (mul_le_mul (mul_le_mul hχχ hlsL hls0.le (by positivity)) hv2
        (sq_nonneg _) (by positivity)) (le_of_eq (by ring))
    have h2 : |e| ≤ Ce * H ^ 2 / m ^ 2 := by
      refine le_trans heb (div_le_div₀ (by positivity) (le_mul_of_one_le_right hCe0 hH2)
        (pow_pos hm0 2) hm25)
    have e2 : Cu * H ^ 2 / m ^ 2
        = Cχ ^ 2 * L * X ^ 2 * H ^ 2 / m ^ 2 + Ce * H ^ 2 / m ^ 2 := by rw [hCu]; ring
    rw [e2]
    exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  have hH2m : (H:ℝ) ^ 2 ≤ m ^ 2 := pow_le_pow_left₀ hH0.le hHm 2
  have huhalf : |u| ≤ 1 / 2 := by
    refine le_trans hub ?_
    rw [div_le_iff₀ (pow_pos hm0 2)]
    have h1 : 2 * Cu * (H:ℝ) ^ 2 ≤ m ^ 2 := by
      have h2 : (H:ℝ) ^ 3 ≤ m := le_trans (pow_le_pow_right₀ hH1 (by norm_num)) hmH
      have h3 := mul_le_mul_of_nonneg_right hHCu (pow_nonneg hH0.le 2)
      rw [← pow_succ'] at h3
      exact le_trans (le_trans h3 h2) (le_self_pow₀ hm1 two_ne_zero)
    have e2 : 2 * Cu * (H:ℝ) ^ 2 = 2 * (Cu * (H:ℝ) ^ 2) := by ring
    linarith
  have hy0 : 0 < y := by
    rw [hy]; unfold YY
    have h1 := hres.o1
    have h2 := hres.o2
    exact sub_pos.mpr (lt_trans h1 h2)
  have hyu : y = χ * x + u := by rw [hyeq, hu]; ring
  have hexpu : exp u ≤ 2 := by
    have h8 := Real.abs_exp_sub_one_sub_id_le (x := u) (le_trans huhalf (by norm_num))
    have h9 := (abs_le.mp h8).2
    have h10 := (abs_le.mp huhalf).2
    have h11 : u ^ 2 ≤ (1 / 2) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) huhalf 2
    have e2 : ((1:ℝ) / 2) ^ 2 = 1 / 4 := by norm_num
    linarith
  have hexp : exp (-(χ * x)) ≤ 2 := by
    have e2 : exp (-(χ * x)) = exp (-y) * exp u := by
      rw [← exp_add, hyu]; ring_nf
    rw [e2]
    have h1 : exp (-y) ≤ 1 := by rw [exp_le_one_iff]; linarith
    exact le_trans (mul_le_mul h1 hexpu (exp_pos _).le zero_le_one) (by rw [one_mul])
  -- the near-resonance
  have hnear : |(a:ℝ) + b * exp (-x) + c * exp (-y)| ≤ 1 / m ^ 4 := by
    have h1 := hres.near
    rw [← hxdef, ← hy] at h1
    refine le_trans h1.le ?_
    have htt : (0.8:ℝ) * m ≤ tt P z σ := by
      unfold tt
      rw [sqrt_Lam, ← hr, ← hm, mul_comm]
      exact mul_le_mul_of_nonneg_left (sqrt_l_ge P r) hm0.le
    have h2 : exp (-(tt P z σ) / 2) ≤ exp (-(0.4) * m) := by
      refine exp_le_exp.2 ?_
      have e2 : (0.8:ℝ) * m = 2 * ((0.4) * m) := by ring_nf
      linarith
    refine le_trans h2 ?_
    rw [le_div_iff₀ (pow_pos hm0 4), mul_comm]
    exact (hx4 m (le_trans hHx4 hHm)).le
  have hbB : (1:ℝ) ≤ |(b:ℝ)| ∧ |(b:ℝ)| ≤ B :=
    ⟨by exact_mod_cast Int.one_le_abs hb0, by exact_mod_cast hres.hB⟩
  have hcB' : (1:ℝ) ≤ |(c:ℝ)| ∧ |(c:ℝ)| ≤ B :=
    ⟨by exact_mod_cast Int.one_le_abs hc0, by exact_mod_cast hres.hC⟩
  set lam : ℝ := (c:ℝ) * χ * (χ - 1) / (4 * P.l r) with hlam
  have heq : |F0 (a:ℝ) b c χ x - lam * exp (-(χ * x)) * x ^ 2 / m ^ 2| ≤ Cq * H ^ 4 / m ^ 4 := by
    set ρ1 : ℝ := 1 - exp (-u) - u with hρ1
    have hρ1b : |ρ1| ≤ u ^ 2 := by
      have h1 := exp_neg_T1 (u := u) (le_trans huhalf (by norm_num))
      have e2 : ρ1 = -(exp (-u) - 1 + u) := by rw [hρ1]; ring
      rwa [e2, abs_neg]
    have e2 : F0 (a:ℝ) b c χ x - lam * exp (-(χ * x)) * x ^ 2 / m ^ 2
        = ((a:ℝ) + b * exp (-x) + c * exp (-y))
          + (c * exp (-(χ * x))) * (χ * (χ - 1) * P.l s * (v ^ 2 - x ^ 2 / (Θ ^ 2 * m ^ 2))
            + e + ρ1) := by
      have e3 : exp (-y) = exp (-(χ * x)) * exp (-u) := by
        rw [← exp_add, hyu]; ring_nf
      have e4 : lam * exp (-(χ * x)) * x ^ 2 / m ^ 2
          = (c * exp (-(χ * x))) * (χ * (χ - 1) * P.l s * (x ^ 2 / (Θ ^ 2 * m ^ 2))) := by
        rw [hlam, hΘ, elr, els]
        have := sr0.ne'
        have := ss0.ne'
        have := hm0.ne'
        field_simp
        ring
      unfold F0
      rw [e3, e4, hρ1, hu]
      ring
    have hH4 : (1:ℝ) ≤ (H:ℝ) ^ 4 := one_le_pow₀ hH1
    have hH24 : (H:ℝ) ^ 2 ≤ (H:ℝ) ^ 4 := pow_le_pow_right₀ hH1 (by norm_num)
    have hm45 : m ^ 4 ≤ m ^ 5 := pow_le_pow_right₀ hm1 (by norm_num)
    have t1 : |χ * (χ - 1) * P.l s * (v ^ 2 - x ^ 2 / (Θ ^ 2 * m ^ 2))|
        ≤ 2 * Cχ ^ 2 * L * Kmv * X * H ^ 4 / m ^ 4 := by
      rw [abs_mul, abs_mul (χ * (χ - 1)), abs_of_pos hls0]
      refine le_trans (mul_le_mul (mul_le_mul hχχ hlsL hls0.le (by positivity)) hv2x
        (abs_nonneg _) (by positivity)) ?_
      have e5 : Cχ ^ 2 * H ^ 2 * L * (2 * Kmv * X / m ^ 4)
          = 2 * Cχ ^ 2 * L * Kmv * X * H ^ 2 / m ^ 4 := by ring
      rw [e5]
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hH24 (by positivity))
        (pow_nonneg hm0.le 4)
    have t2 : |e| ≤ Ce * H ^ 4 / m ^ 4 :=
      le_trans heb (div_le_div₀ (by positivity) (le_mul_of_one_le_right hCe0 hH4)
        (pow_pos hm0 4) hm45)
    have t3 : |ρ1| ≤ Cu ^ 2 * H ^ 4 / m ^ 4 := by
      refine le_trans hρ1b ?_
      rw [← sq_abs]
      refine le_trans (pow_le_pow_left₀ (abs_nonneg _) hub 2) (le_of_eq (by ring))
    have t4 : |(c:ℝ) * exp (-(χ * x))| ≤ 2 * B := by
      rw [abs_mul, abs_of_pos (exp_pos _)]
      refine le_trans (mul_le_mul hcB'.2 hexp (exp_pos _).le hB0) (le_of_eq (by ring))
    have t5 : 1 / m ^ 4 ≤ H ^ 4 / m ^ 4 := div_le_div_of_nonneg_right hH4 (pow_nonneg hm0.le 4)
    rw [e2]
    have e6 : Cq * H ^ 4 / m ^ 4 = H ^ 4 / m ^ 4 + 2 * B *
        (2 * Cχ ^ 2 * L * Kmv * X * H ^ 4 / m ^ 4 + Ce * H ^ 4 / m ^ 4
          + Cu ^ 2 * H ^ 4 / m ^ 4) := by rw [hCq]; ring
    rw [e6]
    refine le_trans (abs_add_le _ _) (add_le_add (le_trans hnear t5) ?_)
    rw [abs_mul]
    refine mul_le_mul t4 ?_ (abs_nonneg _) (by positivity)
    exact le_trans (abs_add_le _ _) (add_le_add (le_trans (abs_add_le _ _) (add_le_add t1 t2)) t3)
  have hFsmall : |F0 (a:ℝ) b c χ x| ≤ CF * H ^ 2 / m ^ 2 := by
    have h1 : |lam * exp (-(χ * x)) * x ^ 2 / m ^ 2| ≤ B * Cχ ^ 2 * X ^ 2 * H ^ 2 / m ^ 2 := by
      have h4l : (1:ℝ) * 2 ≤ 4 * P.l r := by
        have := l_ge P r
        have e7 : (0.69:ℝ) * 4 = 2.76 := by norm_num
        linarith
      have h2 : |lam| ≤ B * (Cχ ^ 2 * H ^ 2) / 2 := by
        rw [hlam, abs_div, abs_of_pos (mul_pos (by norm_num : (0:ℝ) < 4) (l_pos P r))]
        have e7 : (c:ℝ) * χ * (χ - 1) = c * (χ * (χ - 1)) := by ring
        rw [e7, abs_mul]
        exact div_le_div₀ (by positivity) (mul_le_mul hcB'.2 hχχ (abs_nonneg _) hB0)
          (by norm_num) (by linarith)
      rw [abs_div, abs_mul, abs_mul, abs_of_pos (exp_pos _), abs_of_nonneg (sq_nonneg x),
        abs_of_pos (pow_pos hm0 2)]
      refine div_le_div_of_nonneg_right ?_ (sq_nonneg _)
      refine le_trans (mul_le_mul (mul_le_mul h2 hexp (exp_pos _).le (by positivity))
        (pow_le_pow_left₀ hx0'.le hxX 2) (sq_nonneg _) (by positivity)) (le_of_eq (by ring))
    have h3 : Cq * H ^ 4 / m ^ 4 ≤ Cq * H ^ 2 / m ^ 2 := by
      have e7 : Cq * H ^ 4 / m ^ 4 = Cq * H ^ 2 / m ^ 2 * (H ^ 2 / m ^ 2) := by ring
      rw [e7]
      refine mul_le_of_le_one_right (by positivity) ?_
      rw [div_le_one (pow_pos hm0 2)]; exact hH2m
    have e8 : F0 (a:ℝ) b c χ x = lam * exp (-(χ * x)) * x ^ 2 / m ^ 2
        + (F0 (a:ℝ) b c χ x - lam * exp (-(χ * x)) * x ^ 2 / m ^ 2) := by ring
    have e9 : CF * H ^ 2 / m ^ 2
        = B * Cχ ^ 2 * X ^ 2 * H ^ 2 / m ^ 2 + Cq * H ^ 2 / m ^ 2 := by rw [hCF]; ring
    rw [e8, e9]
    exact le_trans (abs_add_le _ _) (add_le_add h1 (le_trans heq h3))
  -- assemble
  have hCχK : Cχ ≤ K := by rw [hKdef]; linarith
  have hKmvK : Kmv ≤ K := by rw [hKdef]; linarith
  have hCqK : Cq ≤ K := by rw [hKdef]; linarith
  have hCFK : CF ≤ K := by rw [hKdef]; linarith
  have hXK : X + 1 ≤ K := by rw [hKdef]; linarith
  have hBK : (B:ℝ) ≤ K := by rw [hKdef]; linarith
  have hLK : L ≤ K := by rw [hKdef]; linarith
  have hQK : Cχ * H ≤ K * H := mul_le_mul_of_nonneg_right hCχK hH0.le
  have hinvK : 1 / (K * H) ≤ 1 / (Cχ * H) :=
    one_div_le_one_div_of_le (mul_pos hCχ0 hH0) hQK
  have hXe : exp (X + 1) ≤ K := by
    rw [exp_add, hX, exp_log (by linarith : (0:ℝ) < 4 * B)]
    have h1 : exp 1 ≤ 3 := le_trans exp_one_lt_d9.le (by norm_num)
    have h2 := mul_le_mul_of_nonneg_left h1 (show (0:ℝ) ≤ 4 * B by linarith)
    refine le_trans h2 ?_
    rw [hKdef]; linarith
  have hXK' : X ≤ K := by linarith
  refine ⟨m, v, x, ?_⟩
  refine
    { setup := ?_, pt := ?_, em := rfl, ev := rfl, mv0 := hmv0, mvK := le_trans hmvX hXK',
      mlo := hmr.1, mhi := hmr.2, msucc := hmsucc }
  · exact
      { hK := hK100, hH := hHK, hb := hbB.1, hbK := le_trans hbB.2 hBK, hc := hcB'.1,
        hcK := le_trans hcB'.2 hBK, hχlo := le_trans hinvK hχlo', hχup := le_trans hχup' hQK,
        h1lo := le_trans hinvK h1lo, h1up := le_trans h1up hQK,
        hl := le_trans (by norm_num) (l_ge P r), hlK := le_trans (two_le_l P r) hLK,
        hΘ := hΘ1, hX0 := hX0, hXK := hXK, hXe := hXe }
  · exact
      { hm := hmH, hx0 := hx0', hxX := hxX,
        hmv := le_trans hmvΘ (div_le_div_of_nonneg_right hKmvK (sq_nonneg _)),
        heq := le_trans heq (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCqK (pow_nonneg hH0.le 4)) (pow_nonneg hm0.le 4)),
        hexp := hexp,
        hF := le_trans hFsmall (div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_right hCFK (pow_nonneg hH0.le 2)) (sq_nonneg _)) }



set_option maxHeartbeats 600000 in
/-- Proposition 7.12: with an almost exact relation, a window outside the excluded ranges holds
boundedly many small triples. The bound does not depend on the window ratio. -/
theorem near_window (B : ℕ) (hq : QuadHyp P) : ∃ T a A2 k1 KB : ℕ, 1 ≤ A2 ∧
    ∀ Λ : ℝ, 1 ≤ Λ → ∀ M : ℕ, k1 ≤ M → ∀ᶠ H : ℕ in atTop, ∀ η : Fin 3 → ℤ,
      (∃ i, η i ≠ 0) → (∀ i, |η i| ≤ (H:ℤ)) → |pr P η| * (H:ℝ) ^ M ≤ 1 →
      ∃ ρ : Quad → ℝ, ∀ ν : ℝ, (H:ℝ) ^ a ≤ ν → ∀ F : Finset (Fin 3 → ℕ),
        (∀ z ∈ F, Late T z ∧ Small P B z ∧ ν ≤ (z 0 : ℝ) ∧ (z 0 : ℝ) ≤ Λ * ν ∧
          (z 0) ^ 8 ≤ H ^ M ∧ ∀ q ∈ QS B, Good A2 (ρ q) (z 0)) → F.card ≤ KB := by
  rcases Nat.eq_zero_or_pos B with hB0 | hBpos
  · refine ⟨0, 0, 1, 0, 0, le_rfl, fun Λ _ M _ => Eventually.of_forall (fun H η _ _ _ => ?_)⟩
    refine ⟨fun _ => 0, fun ν _ F hF => ?_⟩
    rw [Nat.le_zero, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    obtain ⟨-, ⟨σ, a, b, c, h⟩, -⟩ := hF z hz
    have h1 := h.hA
    rw [hB0] at h1
    exact h.ha (abs_nonpos_iff.mp (by simpa using h1))
  have hB : 1 ≤ B := hBpos
  obtain ⟨K, TP, n0, hK100, hfacts⟩ := point_facts P B hB
  obtain ⟨TR, hTR1, hray⟩ := on_ray P B
  obtain ⟨TL, CL, hCL, hlev⟩ := levels P B
  obtain ⟨k1, hent⟩ := entries_ne P
  obtain ⟨k2, hparsm⟩ := parallel_of_small P
  -- the quadratic bounds with one exponent
  have hne01 : ∀ σ : Equiv.Perm (Fin 3), σ 0 ≠ σ 1 := fun σ h =>
    absurd (σ.injective h) (by decide)
  choose cq hcq Aq hAq using fun σ : Equiv.Perm (Fin 3) => hq (σ 0) (σ 1) (hne01 σ)
  set A : ℕ := (∑ σ : Equiv.Perm (Fin 3), Aq σ) + 1 with hAdef
  have hA1 : 1 ≤ A := by omega
  have hAσ : ∀ σ, Aq σ ≤ A := fun σ => by
    have := Finset.single_le_sum (f := Aq) (fun _ _ => Nat.zero_le _) (Finset.mem_univ σ)
    omega
  have hQB : ∀ σ : Equiv.Perm (Fin 3),
      QuadBound (sqrt (P.l (σ 0)) / sqrt (P.l (σ 1))) (cq σ) A := fun σ =>
    quadBound_mono (hAq σ) le_rfl (hcq σ).le (hAσ σ)
  set A2 : ℕ := 10 * (A + 1) with hA2def
  set aa : ℕ := 20 * A + k2 + 40 with haa
  set MB : ℕ := 4 * B * (2 * B + 1) ^ 2 with hMB
  refine ⟨max TP (max TR (max TL 1)), aa, A2, max k1 (max k2 1),
    (QS B).card * (15 * MB) + MB, by omega, fun Λ hΛ M hM => ?_⟩
  have hK0 : 0 < K := lt_of_lt_of_le (by norm_num) hK100
  have hK1 : 1 ≤ K := le_trans (by norm_num) hK100
  have hΛ0 : 0 < Λ := lt_of_lt_of_le one_pos hΛ
  set K3 : ℝ := 32 * Λ * K with hK3
  have hΛK : 1 ≤ Λ * K := one_le_mul_of_one_le_of_one_le hΛ hK1
  have hK31 : 1 ≤ K3 := by
    have e : K3 = 32 * (Λ * K) := by rw [hK3]; ring
    linarith
  choose C3 hC3 h3 using fun σ : Equiv.Perm (Fin 3) =>
    three_triples (hcq σ) hA1 (hQB σ) hK31
  choose C4 hC4 h4 using fun σ : Equiv.Perm (Fin 3) =>
    four_triples (sqrt (P.l (σ 0)) / sqrt (P.l (σ 1))) hK31
  set C3m : ℝ := ∑ σ : Equiv.Perm (Fin 3), C3 σ with hC3m
  set C4m : ℝ := ∑ σ : Equiv.Perm (Fin 3), C4 σ with hC4m
  have hC3le : ∀ σ, C3 σ ≤ C3m := fun σ =>
    Finset.single_le_sum (f := C3) (fun i _ => le_trans zero_le_one (hC3 i)) (Finset.mem_univ σ)
  have hC4le : ∀ σ, C4 σ ≤ C4m := fun σ =>
    Finset.single_le_sum (f := C4) (fun i _ => le_trans zero_le_one (hC4 i)) (Finset.mem_univ σ)
  have hC3m0 : 0 ≤ C3m := le_trans (le_trans zero_le_one (hC3 1)) (hC3le 1)
  have hC4m0 : 0 ≤ C4m := le_trans (le_trans zero_le_one (hC4 1)) (hC4le 1)
  set cB : ℝ := CL + 1 with hcB
  have hcB0 : 0 < cB := by rw [hcB]; linarith
  set α2 : ℝ := alpha P 2 with hα2def
  have hα2 : 0 < α2 := alpha_pos P 2
  -- largeness of `n`
  have hev : ∀ᶠ n : ℝ in atTop, 1 ≤ n ∧ cB * log n ≤ sqrt n := by
    have h := (isLittleO_log_rpow_atTop (r := 1/2) (by norm_num)).def
      (c := 1 / cB) (by positivity)
    filter_upwards [h, eventually_ge_atTop (1:ℝ)] with n hn hn1
    rw [norm_of_nonneg (log_nonneg hn1), norm_of_nonneg (rpow_nonneg (by linarith) _),
      ← sqrt_eq_rpow, one_div_mul_eq_div, le_div_iff₀ hcB0, mul_comm] at hn
    exact ⟨hn1, hn⟩
  obtain ⟨x0, hx0⟩ := eventually_atTop.mp hev
  have hlogH : ∀ᶠ h : ℝ in atTop, (4 * Λ * cB * M) * log h ≤ h := by
    have h := isLittleO_log_id_atTop.def (c := 1 / (4 * Λ * cB * M + 1))
      (by positivity)
    filter_upwards [h, eventually_ge_atTop (1:ℝ)] with t ht ht1
    rw [norm_of_nonneg (log_nonneg ht1), id, norm_of_nonneg (by linarith)] at ht
    have hk : (0:ℝ) < 4 * Λ * cB * M + 1 := by positivity
    have h2 := mul_le_mul_of_nonneg_left ht hk.le
    have e : (4 * Λ * cB * M + 1) * (1 / (4 * Λ * cB * M + 1) * t) = t := by field_simp
    rw [e] at h2
    have e2 : (4 * Λ * cB * M + 1) * log t = 4 * Λ * cB * M * log t + log t := by ring
    have := log_nonneg ht1
    linarith
  have hHev : ∀ᶠ h : ℝ in atTop, 100 ≤ h ∧ (4 * Λ * cB * M) * log h ≤ h ∧ x0 ≤ h ∧
      (n0:ℝ) ≤ h ∧ 2 / α2 ≤ h ∧ C3m * (3 * K) ^ A ≤ h ∧ C3m * (4 * K ^ 3) ^ A ≤ h ∧
      C4m * (17 * Λ * K) ≤ h ∧ 3 * K ≤ h ∧ 16 * Λ ≤ h ∧ 16 * Λ * K ≤ h ∧ 4 * K ^ 3 ≤ h ∧
      17 * Λ * K ≤ h := by
    filter_upwards [eventually_ge_atTop (100:ℝ), hlogH, eventually_ge_atTop x0,
      eventually_ge_atTop (n0:ℝ), eventually_ge_atTop (2 / α2),
      eventually_ge_atTop (C3m * (3 * K) ^ A), eventually_ge_atTop (C3m * (4 * K ^ 3) ^ A),
      eventually_ge_atTop (C4m * (17 * Λ * K)), eventually_ge_atTop (3 * K),
      eventually_ge_atTop (16 * Λ), eventually_ge_atTop (16 * Λ * K),
      eventually_ge_atTop (4 * K ^ 3), eventually_ge_atTop (17 * Λ * K)]
      with h a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩
  filter_upwards [hent, hparsm, hfacts, tendsto_natCast_atTop_atTop.eventually hHev]
    with H hentH hparH hfactsH hHf η hne hbox hpr
  obtain ⟨hH100, hHlog, hHx0, hHn0, hHα, hH3, hH3N, hH4, hH3K, hH16, hH16K, hH4K, hH17⟩ := hHf
  have hHr1 : (1:ℝ) ≤ H := le_trans (by norm_num) hH100
  have hH0 : (0:ℝ) < H := lt_of_lt_of_le one_pos hHr1
  have hη : ∀ i, η i ≠ 0 :=
    hentH M (le_trans (le_max_left _ _) hM) η hne hbox hpr
  set X : ℝ := log (4 * B) with hX
  set KN : Quad → Prop := fun q => ∃ xc,
    KindN (q.2.1:ℝ) q.2.2.1 q.2.2.2 (chiq P η q.1) X H xc with hKN
  classical
  set ρ : Quad → ℝ := fun q => if h : KN q then
    sqrt |sig (q.2.1:ℝ) q.2.2.1 q.2.2.2 (chiq P η q.1) (Classical.choose h)| else 0 with hρdef
  refine ⟨ρ, fun ν hν F hF => ?_⟩
  -- facts about members
  have hn : ∀ z ∈ F, (H:ℝ) ^ aa ≤ (z 0 : ℝ) := fun z hz => le_trans hν (hF z hz).2.2.1
  have hnH : ∀ z ∈ F, (H:ℝ) ≤ (z 0 : ℝ) := fun z hz =>
    le_trans (le_self_pow₀ hHr1 (by omega)) (hn z hz)
  have hpos : ∀ z ∈ F, 0 < z 0 := by
    intro z hz
    have : (0:ℝ) < (z 0 : ℝ) := lt_of_lt_of_le hH0 (hnH z hz)
    exact_mod_cast this
  have hlate : ∀ z ∈ F, Late TP z ∧ Late TR z ∧ Late TL z := by
    intro z hz
    have h := (hF z hz).1
    exact ⟨fun i => le_trans (le_max_left _ _) (h i),
      fun i => le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (h i),
      fun i => le_trans (le_trans (le_trans (le_max_left _ _) (le_max_right _ _))
        (le_max_right _ _)) (h i)⟩
  have hcls : ∀ G : Finset (Fin 3 → ℕ), G ⊆ F → (∀ x ∈ G, ∀ z ∈ G, Prop0 x z) → G.card ≤ MB :=
    fun G hG hp => hray G (fun z hz => ⟨(hlate z (hG hz)).2.1, (hF z (hG hz)).2.1⟩) hp
  by_cases hallpar : ∀ x ∈ F, ∀ y ∈ F, Prop0 x y
  · exact le_trans (hcls F (Finset.Subset.refl _) hallpar) (Nat.le_add_left _ _)
  push Not at hallpar
  obtain ⟨x1, hx1, y1, hy1, hxy⟩ := hallpar
  -- off the plane
  have hres : ∀ z ∈ F, ∃ q : Quad, Res P B z q.1 q.2.1 q.2.2.1 q.2.2.2 := by
    intro z hz
    obtain ⟨σ, a, b, c, h⟩ := (hF z hz).2.1
    exact ⟨(σ, a, b, c), h⟩
  have hdev : ∀ z ∈ F, (∀ i, |(z i : ℝ) - alpha P i * z 0| ≤ cB * log (z 0) / z 0) ∧
      cB * log (z 0) / z 0 ≤ 1 / sqrt (z 0) ∧ cB * log (z 0) / z 0 ≤ 1 ∧ (1:ℝ) ≤ z 0 ∧
      0 ≤ log (z 0) ∧ log (z 0) ≤ M * log H / 8 := by
    intro z hz
    obtain ⟨q, h⟩ := hres z hz
    obtain ⟨d, -⟩ := hlev z q.1 q.2.1 q.2.2.1 q.2.2.2 (hlate z hz).2.2 h
    obtain ⟨a1, a2⟩ := hx0 _ (le_trans hHx0 (hnH z hz))
    have hz0 : (0:ℝ) < z 0 := lt_of_lt_of_le one_pos a1
    have hlg : 0 ≤ log (z 0) := log_nonneg a1
    have hsq : 0 < sqrt (z 0) := sqrt_pos.mpr hz0
    have e : sqrt (z 0) / (z 0 : ℝ) = 1 / sqrt (z 0) := by
      rw [div_eq_div_iff hz0.ne' hsq.ne', one_mul, mul_self_sqrt hz0.le]
    have h2 : cB * log (z 0) / z 0 ≤ 1 / sqrt (z 0) := by
      rw [← e]; exact div_le_div_of_nonneg_right a2 hz0.le
    have h3 : 1 / sqrt (z 0) ≤ 1 := by
      rw [div_le_one hsq]
      exact le_trans (by rw [sqrt_one]) (sqrt_le_sqrt a1)
    refine ⟨fun i => le_trans (d i) (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by rw [hcB]; linarith) hlg) hz0.le), h2, le_trans h2 h3,
      a1, hlg, ?_⟩
    have h8 : (z 0 : ℝ) ^ 8 ≤ (H:ℝ) ^ M := by exact_mod_cast (hF z hz).2.2.2.2.1
    have h9 := log_le_log (pow_pos hz0 8) h8
    rw [log_pow, log_pow] at h9
    push_cast at h9
    linarith
  have hplane : ∀ x ∈ F, ∀ y ∈ F, ¬ Prop0 x y →
      ∑ i, η i * (x i : ℤ) = 0 ∧ ∑ i, η i * (y i : ℤ) = 0 := by
    intro x hx y hy hnp
    obtain ⟨dx, sx, ox, x1', lx, lxM⟩ := hdev x hx
    obtain ⟨dy, sy, oy, y1', ly, lyM⟩ := hdev y hy
    set δ : ℝ := cB * log (x 0) / x 0 with hδ
    set δ' : ℝ := cB * log (y 0) / y 0 with hδ'
    have h := cross_bounds (α1 := alpha P 1) (α2 := alpha P 2) (n := (x 0 : ℝ))
      (n' := (y 0 : ℝ)) (u1 := (x 1 : ℝ) - alpha P 1 * x 0) (u2 := (x 2 : ℝ) - alpha P 2 * x 0)
      (u1' := (y 1 : ℝ) - alpha P 1 * y 0) (u2' := (y 2 : ℝ) - alpha P 2 * y 0)
      (δ := δ) (δ' := δ') (alpha_pos P 1).le (alpha_le_one P 1) (alpha_pos P 2).le
      (alpha_le_one P 2) x1' y1' (dx 1) (dx 2) (dy 1) (dy 2) ox
    have rr : ∀ (a x y : ℝ), a * x + (y - a * x) = y := fun a x y => by ring
    simp only [rr] at h
    obtain ⟨q0, q1, q2, q3⟩ := h
    set pv : Fin 3 → ℤ := ![(x 1 : ℤ) * y 2 - (x 2 : ℤ) * y 1, (x 2 : ℤ) * y 0 - (x 0 : ℤ) * y 2,
      (x 0 : ℤ) * y 1 - (x 1 : ℤ) * y 0] with hpv
    have c0 : (pv 0 : ℝ) = (x 1 : ℝ) * y 2 - (x 2 : ℝ) * y 1 := by simp [hpv]
    have c1 : (pv 1 : ℝ) = (x 2 : ℝ) * y 0 - (x 0 : ℝ) * y 2 := by simp [hpv]
    have c2 : (pv 2 : ℝ) = (x 0 : ℝ) * y 1 - (x 1 : ℝ) * y 0 := by simp [hpv]
    have xpos : (0:ℝ) < x 0 := lt_of_lt_of_le one_pos x1'
    have ypos : (0:ℝ) < y 0 := lt_of_lt_of_le one_pos y1'
    have r1 : (y 0 : ℝ) ≤ Λ * x 0 :=
      le_trans (hF y hy).2.2.2.1 (mul_le_mul_of_nonneg_left (hF x hx).2.2.1 hΛ0.le)
    have r2 : (x 0 : ℝ) ≤ Λ * y 0 :=
      le_trans (hF x hx).2.2.2.1 (mul_le_mul_of_nonneg_left (hF y hy).2.2.1 hΛ0.le)
    have side : ∀ u v l : ℝ, 0 < u → v ≤ Λ * u → 0 ≤ l → v * (cB * l / u) ≤ Λ * cB * l := by
      intro u v l hu hv hl
      have h1 := mul_le_mul_of_nonneg_right hv (div_nonneg (mul_nonneg hcB0.le hl) hu.le)
      refine le_trans h1 (le_of_eq ?_)
      field_simp
    have hT : 4 * ((y 0 : ℝ) * δ + (x 0 : ℝ) * δ') ≤ H := by
      have s1 : (y 0 : ℝ) * δ ≤ Λ * cB * log (x 0) := side _ _ _ xpos r1 lx
      have s2 : (x 0 : ℝ) * δ' ≤ Λ * cB * log (y 0) := side _ _ _ ypos r2 ly
      have s3 : Λ * cB * log (x 0) ≤ Λ * cB * (M * log H / 8) :=
        mul_le_mul_of_nonneg_left lxM (by positivity)
      have s4 : Λ * cB * log (y 0) ≤ Λ * cB * (M * log H / 8) :=
        mul_le_mul_of_nonneg_left lyM (by positivity)
      have e : 4 * (Λ * cB * (M * log H / 8) + Λ * cB * (M * log H / 8))
          = Λ * cB * M * log H := by ring
      have h0 : 0 ≤ Λ * cB * M * log H :=
        mul_nonneg (mul_nonneg (mul_nonneg hΛ0.le hcB0.le) (Nat.cast_nonneg _)) (log_nonneg hHr1)
      have e2 : 4 * Λ * cB * M * log H = 4 * (Λ * cB * M * log H) := by ring
      linarith
    have conv : ∀ t : ℤ, |(t:ℝ)| ≤ H → |t| ≤ (H:ℤ) := fun t ht => by exact_mod_cast ht
    have hpvH : ∀ i, |pv i| ≤ (H:ℤ) := by
      intro i
      fin_cases i
      · exact conv _ (by show |(pv 0 : ℝ)| ≤ H; rw [c0]; exact le_trans q0 hT)
      · exact conv _ (by show |(pv 1 : ℝ)| ≤ H; rw [c1]; exact le_trans q1 hT)
      · exact conv _ (by show |(pv 2 : ℝ)| ≤ H; rw [c2]; exact le_trans q2 hT)
    have hsmallpv : |pr P pv| * (H:ℝ) ^ k2 ≤ 1 := by
      have h1 : |pr P pv| ≤ 2 * (δ * δ') := by
        have e : pr P pv = (pv 0 : ℝ) + alpha P 1 * (pv 1 : ℝ) + alpha P 2 * (pv 2 : ℝ) := by
          unfold pr
          rw [Fin.sum_univ_three, alpha_zero]; ring
        rw [e, c0, c1, c2]; exact q3
      have hsx : (H:ℝ) ^ aa ≤ sqrt (x 0) * sqrt (y 0) := by
        have h2 := mul_le_mul (sqrt_le_sqrt (hn x hx)) (sqrt_le_sqrt (hn y hy))
          (sqrt_nonneg _) (sqrt_nonneg _)
        rwa [mul_self_sqrt (pow_nonneg hH0.le _)] at h2
      have h3 : δ * δ' ≤ 1 / (H:ℝ) ^ aa := by
        have h4 := mul_le_mul sx sy (div_nonneg (mul_nonneg hcB0.le ly) ypos.le) (by positivity)
        refine le_trans h4 ?_
        rw [one_div_mul_one_div]
        exact one_div_le_one_div_of_le (pow_pos hH0 _) hsx
      have h5 : 2 * (H:ℝ) ^ k2 ≤ (H:ℝ) ^ aa := by
        have h6 : 2 * (H:ℝ) ^ k2 ≤ (H:ℝ) ^ (k2 + 1) := by
          rw [pow_succ']
          exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) hH100) (pow_nonneg hH0.le _)
        exact le_trans h6 (pow_le_pow_right₀ hHr1 (by omega))
      refine le_trans (mul_le_mul_of_nonneg_right (le_trans h1
        (mul_le_mul_of_nonneg_left h3 (by norm_num))) (pow_nonneg hH0.le _)) ?_
      have e : 2 * (1 / (H:ℝ) ^ aa) * (H:ℝ) ^ k2 = 2 * (H:ℝ) ^ k2 / (H:ℝ) ^ aa := by ring
      rw [e, div_le_one (pow_pos hH0 _)]; exact h5
    obtain ⟨p0, p1⟩ := hparH M (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hM)
      η (hη 2) hbox hpr pv hpvH hsmallpv
    have hpv2 : pv 2 ≠ 0 := by
      intro h
      apply hnp
      rw [h, mul_zero] at p0 p1
      have z0 := (mul_eq_zero.mp p0).resolve_left (hη 2)
      have z1 := (mul_eq_zero.mp p1).resolve_left (hη 2)
      exact ⟨by simpa [hpv] using z0, by simpa [hpv] using z1, by simpa [hpv] using h⟩
    have orth : ∀ w : Fin 3 → ℕ, pv 0 * (w 0 : ℤ) + pv 1 * w 1 + pv 2 * w 2 = 0 →
        ∑ i, η i * (w i : ℤ) = 0 := by
      intro w hw
      have h : pv 2 * (∑ i, η i * (w i : ℤ)) = 0 := by
        rw [Fin.sum_univ_three]
        linear_combination (η 2) * hw - (w 0 : ℤ) * p0 - (w 1 : ℤ) * p1
      exact (mul_eq_zero.mp h).resolve_left hpv2
    exact ⟨orth x (by simp [hpv]; ring), orth y (by simp [hpv]; ring)⟩
  have hall : ∀ z ∈ F, ∑ i, η i * (z i : ℤ) = 0 := by
    intro z hz
    by_cases h : Prop0 x1 z
    · have h' : ¬ Prop0 y1 z := by
        intro h2
        apply hxy
        exact prop0_trans (hpos z hz) (prop0_symm h) (prop0_symm h2)
      exact (hplane y1 hy1 z hz h').2
    · exact (hplane x1 hx1 z hz h).2
  -- per pair
  choose! qz hqz using hres
  have hqmem : ∀ z ∈ F, qz z ∈ QS B := by
    intro z hz
    have h := hqz z hz
    simp only [QS, Finset.mem_product, Finset.mem_univ, Finset.mem_Icc, true_and]
    exact ⟨abs_le.mp h.hA, abs_le.mp h.hB, abs_le.mp h.hC⟩
  have hfib : ∀ q ∈ QS B, (F.filter (fun z => qz z = q)).card ≤ 15 * MB := by
    intro q hqS
    set G := F.filter (fun z => qz z = q) with hG
    rcases Finset.eq_empty_or_nonempty G with h0 | ⟨y0, hy0⟩
    · rw [h0]; simp
    obtain ⟨σ, a, b, c⟩ := q
    have hmemG : ∀ z ∈ G, z ∈ F ∧ Res P B z σ a b c := by
      intro z hz
      rw [hG, Finset.mem_filter] at hz
      have h := hqz z hz.1
      rw [hz.2] at h
      exact ⟨hz.1, h⟩
    have hdata : ∀ z ∈ G, ∃ m v x : ℝ, Facts P B K H η z (σ, a, b, c) m v x := by
      intro z hz
      obtain ⟨hzF, hzr⟩ := hmemG z hz
      have h21 : (H:ℝ) ^ 21 ≤ (z 0 : ℝ) :=
        le_trans (pow_le_pow_right₀ hHr1 (by omega)) (hn z hzF)
      have hn0z : n0 ≤ z 0 := by
        have h : (n0:ℝ) ≤ (z 0 : ℝ) := le_trans hHn0 (hnH z hzF)
        exact_mod_cast h
      exact hfactsH M η hη hbox hpr z (σ, a, b, c) (hlate z hzF).1 hzr (hall z hzF) hn0z h21
        (hF z hzF).2.2.2.2.1
    choose! mm vv xx hfz using hdata
    set r : Fin 3 := σ 0 with hr
    set s : Fin 3 := σ 1 with hs
    set β : ℝ := sqrt (P.l r) / sqrt (P.l s) with hβ
    set χ : ℝ := chiq P η σ with hχ
    set l : ℝ := P.l r with hl
    set Θ : ℝ := 2 * sqrt (P.l r) * sqrt (P.l s) with hΘ
    have hS : Setup (b:ℝ) c χ l Θ X K H := (hfz y0 hy0).setup
    have hPt : ∀ z ∈ G, Pt (a:ℝ) b c χ l Θ X K H (mm z) (vv z) (xx z) := fun z hz => (hfz z hz).pt
    have em : ∀ z ∈ G, mm z = (z r : ℝ) := fun z hz => (hfz z hz).em
    have exi : ∀ z ∈ G, (z r : ℝ) * ((z s : ℝ) - β * (z r : ℝ)) = mm z * vv z := by
      intro z hz
      have h := (hfz z hz).ev
      simp only at h
      rw [← hr, ← hs, ← hl, ← hβ] at h
      rw [h, em z hz]
    have hmbig : ∀ z ∈ G, (H:ℝ) ^ (aa - 1) ≤ (z r : ℝ) := by
      intro z hz
      have hzF := (hmemG z hz).1
      have h1 := (hfz z hz).mlo
      simp only at h1
      rw [← hr, em z hz] at h1
      refine le_trans ?_ h1
      have h2 : 2 ≤ α2 * (H:ℝ) := by
        rw [div_le_iff₀ hα2, mul_comm] at hHα; exact hHα
      have h3 : α2 * (H:ℝ) ^ aa ≤ alpha P r * (z 0 : ℝ) :=
        mul_le_mul (alpha_two_le P r) (hn z hzF) (pow_nonneg hH0.le _) (alpha_pos P r).le
      have h4 := mul_le_mul_of_nonneg_right h2 (pow_nonneg hH0.le (aa - 1))
      have e : α2 * (H:ℝ) * (H:ℝ) ^ (aa - 1) = α2 * (H:ℝ) ^ aa := by
        rw [mul_assoc, ← pow_succ', show aa - 1 + 1 = aa by omega]
      linarith
    have hmH : ∀ z ∈ G, (H:ℝ) ≤ (z r : ℝ) := fun z hz =>
      le_trans (le_self_pow₀ hHr1 (by omega)) (hmbig z hz)
    have hposr : ∀ z ∈ G, (0:ℝ) < (z r : ℝ) := fun z hz => lt_of_lt_of_le hH0 (hmH z hz)
    have hposG : ∀ z ∈ G, 0 < z 0 := fun z hz => hpos z (hmemG z hz).1
    have hGF : G ⊆ F := fun z hz => (hmemG z hz).1
    have hratio : ∀ y ∈ G, ∀ z ∈ G, (y r : ℝ) ≤ 4 * Λ * (z r : ℝ) := by
      intro y hy z hz
      have h1 := (hfz y hy).mhi
      have h2 := (hfz z hz).mlo
      simp only at h1 h2
      rw [← hr, em y hy] at h1
      rw [← hr, em z hz] at h2
      have h3 : (y 0 : ℝ) ≤ Λ * (z 0 : ℝ) :=
        le_trans (hF y (hGF hy)).2.2.2.1
          (mul_le_mul_of_nonneg_left (hF z (hGF hz)).2.2.1 hΛ0.le)
      have hα := alpha_pos P r
      have h4 := mul_le_mul_of_nonneg_left h3 hα.le
      have h5 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ 3 * Λ by linarith)
      have h6 : 0 ≤ Λ * (z r : ℝ) := mul_nonneg hΛ0.le (hposr z hz).le
      have e1 : alpha P r * (Λ * (z 0 : ℝ)) * (3 / 2) = 3 * Λ * (alpha P r * (z 0 : ℝ) / 2) := by
        ring
      have e2 : 4 * Λ * (z r : ℝ) = 3 * Λ * (z r : ℝ) + Λ * (z r : ℝ) := by ring
      linarith
    have hcls' : ∀ G' : Finset (Fin 3 → ℕ), G' ⊆ G → ∀ G'' : Finset (Fin 3 → ℕ), G'' ⊆ G' →
        (∀ x ∈ G'', ∀ z ∈ G'', Prop0 x z) → G''.card ≤ MB :=
      fun G' h1 G'' h2 hp => hcls G'' (h2.trans (h1.trans hGF)) hp
    -- distinct rays
    have hrays : ∀ (n : ℕ) (w : Fin n → (Fin 3 → ℕ)), (∀ i, w i ∈ G) →
        (∀ i j, i ≠ j → ¬ Prop0 (w i) (w j)) → ∀ i j, i ≠ j →
        ((w i r : ℤ) * (w j s : ℤ) - (w j r : ℤ) * (w i s : ℤ) ≠ 0) ∧ w i r ≠ w j r := by
      intro n w hw hnp i j hij
      have hd : (w i r : ℤ) * (w j s : ℤ) - (w j r : ℤ) * (w i s : ℤ) ≠ 0 := by
        intro h
        exact hnp i j hij (prop0_of_det hη σ (hall _ (hGF (hw i))) (hall _ (hGF (hw j))) h)
      refine ⟨hd, fun he => hd ?_⟩
      by_contra hne'
      have e : (w i r : ℤ) * (w j s : ℤ) - (w j r : ℤ) * (w i s : ℤ)
          = (w i r : ℤ) * ((w j s : ℤ) - w i s) := by rw [← he]; ring
      have hdiff : (w j s : ℤ) - w i s ≠ 0 := by
        intro h
        exact hne' (by rw [e, h, mul_zero])
      have hbig : (w i r : ℝ) ≤ |(w i r : ℝ) * (w j s : ℝ) - (w j r : ℝ) * (w i s : ℝ)| := by
        have h1 : (1:ℝ) ≤ |(w j s : ℝ) - (w i s : ℝ)| := by exact_mod_cast Int.one_le_abs hdiff
        have e2 : (w i r : ℝ) * (w j s : ℝ) - (w j r : ℝ) * (w i s : ℝ)
            = (w i r : ℝ) * ((w j s : ℝ) - (w i s : ℝ)) := by rw [← he]; ring
        rw [e2, abs_mul, abs_of_pos (hposr _ (hw i))]
        exact le_mul_of_one_le_right (hposr _ (hw i)).le h1
      have hb : ∀ z ∈ G, |(z r : ℝ) * ((z s : ℝ) - β * (z r : ℝ))| ≤ K := by
        intro z hz
        rw [exi z hz, abs_of_pos (hfz z hz).mv0]
        exact (hfz z hz).mvK
      have hsm := det_bound β _ _ _ _ (4 * Λ) K (hposr _ (hw i)) (hposr _ (hw j))
        (hratio _ (hw i) _ (hw j)) (hratio _ (hw j) _ (hw i)) (hb _ (hw i)) (hb _ (hw j))
      have h2 := le_trans hbig hsm
      have h3 := le_trans (hmbig _ (hw i)) h2
      have h4 : (H:ℝ) ^ 2 ≤ (H:ℝ) ^ (aa - 1) := pow_le_pow_right₀ hHr1 (by omega)
      have h5 : 2 * (4 * Λ) * K < (H:ℝ) ^ 2 := by
        have e3 : 2 * (4 * Λ) * K = 8 * (Λ * K) := by ring
        have e4 : 16 * Λ * K = 16 * (Λ * K) := by ring
        have h6 : (H:ℝ) ≤ (H:ℝ) ^ 2 := le_self_pow₀ hHr1 two_ne_zero
        linarith
      linarith
    -- type: small centre
    set Gs := G.filter (fun z => mm z * vv z < 1 / (8 * Λ)) with hGs
    have hsmall : Gs.card ≤ 3 * MB := by
      have hsub : Gs ⊆ G := Finset.filter_subset _ _
      refine card_of_no_four MB Gs (fun z hz => hposG z (hsub hz)) (hcls' Gs hsub) r ?_
      intro w hw hnp _
      have hwG : ∀ i, w i ∈ G := fun i => hsub (hw i)
      obtain ⟨hd, -⟩ := hrays 4 w hwG hnp 0 1 (by decide)
      apply hd
      have h1 : (1:ℝ) ≤ |(w 0 r : ℝ) * (w 1 s : ℝ) - (w 1 r : ℝ) * (w 0 s : ℝ)| → False := by
        intro h
        have hxi : ∀ i, 0 < (w i r : ℝ) * ((w i s : ℝ) - β * (w i r : ℝ)) ∧
            (w i r : ℝ) * ((w i s : ℝ) - β * (w i r : ℝ)) < 1 / (8 * Λ) := by
          intro i
          rw [exi _ (hwG i)]
          exact ⟨(hfz _ (hwG i)).mv0, (Finset.mem_filter.mp (hw i)).2⟩
        have p0 := hposr _ (hwG 0)
        have p1 := hposr _ (hwG 1)
        rw [det_xi β _ _ _ _ p0.ne' p1.ne'] at h
        have a1 : (w 0 r : ℝ) / (w 1 r : ℝ) ≤ 4 * Λ := by
          rw [div_le_iff₀ p1]; exact hratio _ (hwG 0) _ (hwG 1)
        have a2 : (w 1 r : ℝ) / (w 0 r : ℝ) ≤ 4 * Λ := by
          rw [div_le_iff₀ p0]; exact hratio _ (hwG 1) _ (hwG 0)
        have e8 : 4 * Λ * (1 / (8 * Λ)) = 1 / 2 := by field_simp; ring
        have t : ∀ q x : ℝ, 0 < q → q ≤ 4 * Λ → 0 < x → x < 1 / (8 * Λ) →
            0 < q * x ∧ q * x < 1 / 2 := by
          intro q x hq1 hq2 hx1' hx2
          refine ⟨mul_pos hq1 hx1', ?_⟩
          rw [← e8]
          exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hq2 hx1'.le)
            (mul_lt_mul_of_pos_left hx2 (by linarith))
        have t1 := t _ _ (div_pos p0 p1) a1 (hxi 1).1 (hxi 1).2
        have t2 := t _ _ (div_pos p1 p0) a2 (hxi 0).1 (hxi 0).2
        refine absurd h (not_le.mpr (abs_lt.mpr ⟨?_, ?_⟩))
        · linarith [t1.1, t2.2]
        · linarith [t1.2, t2.1]
      by_contra h
      exact h1 (by exact_mod_cast Int.one_le_abs h)
    -- the centre of the remaining types
    have hcentre : ∀ z ∈ G, ¬ mm z * vv z < 1 / (8 * Λ) → ∀ ζ W : ℝ,
        |mm z * vv z - ζ| ≤ W / (mm z) ^ 2 → W ≤ mm z →
        1 / K3 ≤ 1 / (16 * Λ) ∧ 1 / (16 * Λ) ≤ ζ ∧ ζ ≤ K3 ∧ ζ ≤ K + 1 := by
      intro z hz hns ζ W h hW
      have hm := em z hz
      have hm0 : 0 < mm z := by rw [hm]; exact hposr z hz
      have hm16 : 16 * Λ ≤ mm z := by rw [hm]; exact le_trans hH16 (hmH z hz)
      have h1 : W / (mm z) ^ 2 ≤ 1 / (16 * Λ) := by
        have h2 : W / (mm z) ^ 2 ≤ 1 / mm z := by
          rw [div_le_div_iff₀ (pow_pos hm0 2) hm0, one_mul, sq]
          exact mul_le_mul_of_nonneg_right hW hm0.le
        exact le_trans h2 (one_div_le_one_div_of_le (by positivity) hm16)
      have h3 := abs_le.mp (le_trans h h1)
      have h4 : 1 / (8 * Λ) = 1 / (16 * Λ) + 1 / (16 * Λ) := by field_simp; ring
      have h5 : 1 / (16 * Λ) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      have h6 := not_lt.mp hns
      have h7 := (hfz z hz).mvK
      have h8 : ζ ≤ K + 1 := by linarith [h3.1]
      have h9 : K + 1 ≤ K3 := by
        have e : K3 = 32 * (Λ * K) := by rw [hK3]; ring
        have : K ≤ Λ * K := le_mul_of_one_le_left hK0.le hΛ
        linarith
      refine ⟨?_, by linarith [h3.2], le_trans h8 h9, h8⟩
      refine one_div_le_one_div_of_le (by positivity) ?_
      have e : K3 = 32 * (Λ * K) := by rw [hK3]; ring
      have : Λ ≤ Λ * K := le_mul_of_one_le_right hΛ0.le hK1
      linarith
    have hsimple : ∀ (xs W : ℝ) (G' : Finset (Fin 3 → ℕ)), G' ⊆ G → 1 ≤ W →
        (∀ z ∈ G', ¬ mm z * vv z < 1 / (8 * Λ) ∧ |mm z * vv z - xs / Θ| ≤ W / (mm z) ^ 2 ∧
          C3 σ * W ^ A ≤ mm z) → G'.card ≤ 3 * MB := by
      intro xs W G' hsub hW1 hG'
      refine card_of_no_four MB G' (fun z hz => hposG z (hsub hz)) (hcls' G' hsub) r ?_
      intro w hw hnp hmin
      have hwG : ∀ i, w i ∈ G := fun i => hsub (hw i)
      set w3 : Fin 3 → (Fin 3 → ℕ) := fun i => w i.castSucc with hw3
      have hw3G : ∀ i, w3 i ∈ G := fun i => hwG _
      have hnp3 : ∀ i j, i ≠ j → ¬ Prop0 (w3 i) (w3 j) := fun i j h =>
        hnp _ _ (fun e => h (Fin.castSucc_injective _ e))
      have hr3 := hrays 3 w3 hw3G hnp3
      obtain ⟨hns0, hnear0, hCW⟩ := hG' _ (hw 0)
      have hC31 := hC3 σ
      have hWA : W ≤ W ^ A := le_self_pow₀ hW1 (by omega)
      have hWm : W ≤ mm (w 0) :=
        le_trans hWA (le_trans (le_mul_of_one_le_left (le_trans (by linarith) hWA) hC31) hCW)
      obtain ⟨c1, c2, c3, -⟩ := hcentre _ (hwG 0) hns0 _ _ hnear0 hWm
      have e0 : w3 0 = w 0 := rfl
      refine h3 σ (fun i => (w3 i r : ℤ)) (fun i => (w3 i s : ℤ)) W (xs / Θ) hW1 ?_ ?_ ?_
        (le_trans c1 c2) c3 ?_ (hr3 0 1 (by decide)).1 (hr3 0 2 (by decide)).1
        (hr3 1 2 (by decide)).1
      · rw [em _ (hwG 0)] at hCW
        rw [Int.cast_natCast]; exact hCW
      · intro i
        show ((w 0 r : ℕ) : ℤ) ≤ ((w i.castSucc r : ℕ) : ℤ)
        exact_mod_cast hmin i.castSucc
      · intro i
        simp only [Int.cast_natCast]
        refine le_trans (hratio _ (hw3G i) _ (hw3G 0)) (mul_le_mul_of_nonneg_right ?_
          (Nat.cast_nonneg _))
        have e : K3 = 32 * (Λ * K) := by rw [hK3]; ring
        have : Λ ≤ Λ * K := le_mul_of_one_le_right hΛ0.le hK1
        linarith
      · intro i
        simp only [Int.cast_natCast]
        have h := (hG' (w3 i) (hw _)).2.1
        rw [exi _ (hw3G i)]
        rwa [← em _ (hw3G i)]
    -- the zeros
    obtain ⟨hχ0, hχ1⟩ := hS.chi_ne0
    have hc0 : (c:ℝ) ≠ 0 := abs_pos.mp (lt_of_lt_of_le one_pos hS.hc)
    obtain ⟨Z, hZ2, hZ⟩ := plane_zeros (a0 := (a:ℝ)) (a1 := (b:ℝ)) (a2 := (c:ℝ)) hc0 hχ0 hχ1
    have hZmem : ∀ x, F0 (a:ℝ) b c χ x = 0 → x ∈ Z := fun x h => (hZ x).mpr h
    have hbi : ∀ f : ℝ → Finset (Fin 3 → ℕ), (∀ xs ∈ Z, (f xs).card ≤ 3 * MB) →
        (Z.biUnion f).card ≤ 6 * MB := by
      intro f hf
      refine le_trans Finset.card_biUnion_le (le_trans (Finset.sum_le_card_nsmul Z _ _ hf) ?_)
      rw [smul_eq_mul]
      have := Nat.mul_le_mul_right (3 * MB) hZ2
      omega
    by_cases hKq : KN (σ, a, b, c)
    · set xc : ℝ := Classical.choose hKq with hxc
      have N : KindN (a:ℝ) b c χ X H xc := Classical.choose_spec hKq
      set ρq : ℝ := sqrt |sig (a:ℝ) b c χ xc| with hρq
      have hρeq : ρ (σ, a, b, c) = ρq := by
        simp only [hρdef, dif_pos hKq]
        rfl
      set W : ℝ := 4 * K ^ 3 * H ^ 3 / ρq with hW
      set Gm : ℝ → Finset (Fin 3 → ℕ) := fun xs => G.filter (fun z =>
        ¬ mm z * vv z < 1 / (8 * Λ) ∧ 0 < ρq ∧ |mm z * vv z - xs / Θ| ≤ W / (mm z) ^ 2
          ∧ ((H:ℝ) / ρq) ^ A2 ≤ mm z) with hGm
      set Gd : ℝ → Finset (Fin 3 → ℕ) := fun sg => G.filter (fun z =>
        ¬ mm z * vv z < 1 / (8 * Λ) ∧
          |mm z * vv z - xc / Θ - sg * (xc / Θ) / sqrt (2 * l) / mm z|
            ≤ 17 * Λ * K * H ^ 5 / (mm z) ^ 2) with hGd
      have hρ10 : ρq ^ 2 ≤ 1 / (H:ℝ) ^ 10 := by
        have h := (kindN_eq hS (hPt y0 hy0) N).2.2.2
        rw [hρq, sq_sqrt (abs_nonneg _)]; exact h
      have hρ1 : ρq ≤ 1 := by
        have h1 : ρq ^ 2 ≤ 1 := le_trans hρ10 (by
          rw [div_le_one (pow_pos hH0 _)]; exact one_le_pow₀ hHr1)
        have h2 := abs_le_abs_of_nonneg zero_le_one (le_refl (1:ℝ))
        have h3 := abs_le_of_sq_le_sq (a := ρq) (b := 1) (by rwa [one_pow]) zero_le_one
        rwa [abs_of_nonneg (by rw [hρq]; exact sqrt_nonneg _)] at h3
      have hsm : ∀ xs, (Gm xs).card ≤ 3 * MB := by
        intro xs
        rcases Finset.eq_empty_or_nonempty (Gm xs) with h0 | ⟨y2, hy2⟩
        · rw [h0]; simp
        have hρ0 : 0 < ρq := (Finset.mem_filter.mp hy2).2.2.1
        have hW1 : 1 ≤ W := by
          rw [hW, le_div_iff₀ hρ0, one_mul]
          have h1 : 1 ≤ 4 * K ^ 3 * (H:ℝ) ^ 3 := by
            have a1 : (1:ℝ) ≤ K ^ 3 := one_le_pow₀ hK1
            have a2 : (1:ℝ) ≤ (H:ℝ) ^ 3 := one_le_pow₀ hHr1
            exact one_le_mul_of_one_le_of_one_le (by linarith) a2
          linarith
        refine hsimple xs W (Gm xs) (Finset.filter_subset _ _) hW1 (fun z hz => ?_)
        obtain ⟨-, h1, -, h2, h3'⟩ := Finset.mem_filter.mp hz
        refine ⟨h1, h2, le_trans ?_ h3'⟩
        have hC30 : 0 ≤ C3 σ := le_trans zero_le_one (hC3 σ)
        have e1 : C3 σ * W ^ A
            = (C3 σ * (4 * K ^ 3) ^ A) * (H:ℝ) ^ (3 * A) / ρq ^ A := by
          rw [hW, div_pow, mul_pow, ← pow_mul]; ring
        have e2 : ((H:ℝ) / ρq) ^ A2 = (H:ℝ) ^ A2 / ρq ^ A2 := div_pow _ _ _
        rw [e1, e2]
        have h4 : C3 σ * (4 * K ^ 3) ^ A ≤ H :=
          le_trans (mul_le_mul_of_nonneg_right (hC3le σ) (by positivity)) hH3N
        have h5 : (C3 σ * (4 * K ^ 3) ^ A) * (H:ℝ) ^ (3 * A) ≤ (H:ℝ) ^ A2 := by
          refine le_trans (mul_le_mul_of_nonneg_right h4 (pow_nonneg hH0.le _)) ?_
          rw [← pow_succ']
          exact pow_le_pow_right₀ hHr1 (by omega)
        exact div_le_div₀ (pow_nonneg hH0.le _) h5 (pow_pos hρ0 _)
          (pow_le_pow_of_le_one hρ0.le hρ1 (by omega))
      have hdb : ∀ sg : ℝ, (sg = 1 ∨ sg = -1) → (Gd sg).card ≤ 3 * MB := by
        intro sg hsg
        have hsub : Gd sg ⊆ G := Finset.filter_subset _ _
        refine card_of_no_four MB (Gd sg) (fun z hz => hposG z (hsub hz)) (hcls' _ hsub) r ?_
        intro w hw hnp hmin
        have hwG : ∀ i, w i ∈ G := fun i => hsub (hw i)
        have hr4 := hrays 4 w hwG hnp
        obtain ⟨-, hns0, hnear0⟩ := Finset.mem_filter.mp (hw 0)
        set W' : ℝ := 17 * Λ * K * H ^ 5 with hW'
        have hW'1 : 1 ≤ W' := by
          have a1 : (1:ℝ) ≤ (H:ℝ) ^ 5 := one_le_pow₀ hHr1
          have e : 17 * Λ * K = 17 * (Λ * K) := by ring
          exact one_le_mul_of_one_le_of_one_le (by linarith) a1
        set ζ : ℝ := xc / Θ with hζ
        set Lc : ℝ := sg * ζ / sqrt (2 * l) with hLc
        have hCm : C4 σ * W' ≤ (w 0 r : ℝ) := by
          refine le_trans ?_ (hmbig _ (hwG 0))
          have h1 : C4 σ * (17 * Λ * K) ≤ H :=
            le_trans (mul_le_mul_of_nonneg_right (hC4le σ) (by positivity)) hH4
          have e : C4 σ * W' = (C4 σ * (17 * Λ * K)) * (H:ℝ) ^ 5 := by rw [hW']; ring
          rw [e]
          refine le_trans (mul_le_mul_of_nonneg_right h1 (pow_nonneg hH0.le _)) ?_
          rw [← pow_succ']
          exact pow_le_pow_right₀ hHr1 (by omega)
        -- the centre
        have hxcb : -(1 / 2) ≤ xc ∧ xc ≤ X + 1 / 2 := ⟨N.2.1, N.2.2.1⟩
        have hm0 : mm (w 0) = (w 0 r : ℝ) := em _ (hwG 0)
        have hζlow : 1 / (16 * Λ) ≤ ζ := by
          have hnear := kindN_near hS (hPt _ (hwG 0)) N
          have h1 := (hPt _ (hwG 0)).hmv
          have hΘ1 : 1 ≤ Θ := hS.hΘ
          have h2 : |mm (w 0) * vv (w 0) - ζ| ≤ K / (mm (w 0)) ^ 2 + 1 / (H:ℝ) ^ 5 := by
            have e : mm (w 0) * vv (w 0) - ζ
                = (mm (w 0) * vv (w 0) - xx (w 0) / Θ) + (xx (w 0) - xc) / Θ := by
              rw [hζ]; ring
            rw [e]
            refine le_trans (abs_add_le _ _) (add_le_add h1 ?_)
            rw [abs_div, abs_of_pos (lt_of_lt_of_le one_pos hΘ1)]
            exact le_trans (div_le_self (abs_nonneg _) hΘ1) hnear.le
          have h3 : K / (mm (w 0)) ^ 2 ≤ 1 / (H:ℝ) := by
            rw [hm0, div_le_div_iff₀ (pow_pos (hposr _ (hwG 0)) 2) hH0, one_mul, sq]
            have hKH : K ≤ H := le_trans (by linarith) hH3K
            exact mul_le_mul (le_trans hKH (hmH _ (hwG 0))) (hmH _ (hwG 0)) hH0.le
              (hposr _ (hwG 0)).le
          have h4 : 1 / (H:ℝ) ^ 5 ≤ 1 / (H:ℝ) :=
            one_div_le_one_div_of_le hH0 (le_self_pow₀ hHr1 (by norm_num))
          have h5 : 1 / (H:ℝ) + 1 / (H:ℝ) ≤ 1 / (16 * Λ) := by
            have h6 : 32 * Λ ≤ H := by
              have e : 16 * Λ * K = 16 * (Λ * K) := by ring
              have : Λ * 100 ≤ Λ * K := mul_le_mul_of_nonneg_left hK100 hΛ0.le
              linarith
            rw [← add_div, div_le_div_iff₀ hH0 (by positivity)]
            linarith
          have h7 := (abs_le.mp (le_trans h2 (le_trans (add_le_add h3 h4) h5))).2
          have h8 : 1 / (8 * Λ) = 1 / (16 * Λ) + 1 / (16 * Λ) := by field_simp; ring
          have h9 := not_lt.mp hns0
          linarith
        have hl0 : 0 < l := lt_of_lt_of_le (by norm_num) hS.hl
        have hsq1 : 1 ≤ sqrt (2 * l) :=
          le_trans (by rw [sqrt_one]) (sqrt_le_sqrt (by linarith [hS.hl]))
        have hsqK : sqrt (2 * l) ≤ K := by
          rw [← sqrt_sq hK0.le]
          refine sqrt_le_sqrt ?_
          have h1 : 2 * K ≤ K ^ 2 := by
            rw [sq]; exact mul_le_mul_of_nonneg_right (le_trans (by norm_num) hK100) hK0.le
          linarith [hS.hlK]
        have hζup : ζ ≤ K := by
          have h1 : ζ ≤ |xc| := by
            rw [hζ]
            refine le_trans (le_abs_self _) ?_
            rw [abs_div, abs_of_pos (lt_of_lt_of_le one_pos hS.hΘ)]
            exact div_le_self (abs_nonneg _) hS.hΘ
          have h2 : |xc| ≤ K := by
            have := hS.hXK
            rw [abs_le]
            exact ⟨by linarith [hxcb.1], by linarith [hxcb.2]⟩
          exact le_trans h1 h2
        have hζ0 : 0 < ζ := lt_of_lt_of_le (by positivity) hζlow
        have eK3 : K3 = 32 * (Λ * K) := by rw [hK3]; ring
        have hKK3 : K ≤ K3 := by
          have : K ≤ Λ * K := le_mul_of_one_le_left hK0.le hΛ
          linarith
        have habsL : |Lc| = ζ / sqrt (2 * l) := by
          rw [hLc, abs_div, abs_mul, abs_of_pos hζ0,
            abs_of_pos (lt_of_lt_of_le one_pos hsq1)]
          rcases hsg with h | h <;> rw [h] <;> simp
        have hLlow : 1 / K3 ≤ |Lc| := by
          rw [habsL]
          have h1 : 1 / (16 * Λ) / K ≤ ζ / sqrt (2 * l) :=
            div_le_div₀ hζ0.le hζlow (lt_of_lt_of_le one_pos hsq1) hsqK
          refine le_trans ?_ h1
          rw [div_div]
          refine one_div_le_one_div_of_le (by positivity) ?_
          have e : 16 * Λ * K = 16 * (Λ * K) := by ring
          linarith
        have hLup : |Lc| ≤ K3 := by
          rw [habsL]
          exact le_trans (div_le_self hζ0.le hsq1) (le_trans hζup hKK3)
        have hlow3 : 1 / K3 ≤ ζ := by
          refine le_trans (one_div_le_one_div_of_le (by positivity) ?_) hζlow
          have : Λ ≤ Λ * K := le_mul_of_one_le_right hΛ0.le hK1
          linarith
        refine h4 σ (fun i => (w i r : ℤ)) (fun i => (w i s : ℤ)) W' ζ Lc hW'1 ?_ ?_ ?_ ?_ ?_ ?_
          hlow3 (le_trans hζup hKK3) hLlow hLup ?_ (fun i j hij => (hr4 i j hij).1)
        · rw [Int.cast_natCast]; exact hCm
        · intro i; exact_mod_cast hmin i
        · intro i
          simp only [Int.cast_natCast]
          refine le_trans (hratio _ (hwG i) _ (hwG 0)) (mul_le_mul_of_nonneg_right ?_
            (Nat.cast_nonneg _))
          have : Λ ≤ Λ * K := le_mul_of_one_le_right hΛ0.le hK1
          linarith
        · exact fun h => (hr4 1 2 (by decide)).2 (by exact_mod_cast h)
        · exact fun h => (hr4 1 3 (by decide)).2 (by exact_mod_cast h)
        · exact fun h => (hr4 2 3 (by decide)).2 (by exact_mod_cast h)
        · intro i
          simp only [Int.cast_natCast]
          have h := (Finset.mem_filter.mp (hw i)).2.2
          rw [exi _ (hwG i), ← em _ (hwG i)]
          exact h
      have hcover : G ⊆ Gs ∪ Z.biUnion Gm ∪ Gd 1 ∪ Gd (-1) := by
        intro z hz
        simp only [Finset.mem_union]
        by_cases hs' : mm z * vv z < 1 / (8 * Λ)
        · exact Or.inl (Or.inl (Or.inl (Finset.mem_filter.mpr ⟨hz, hs'⟩)))
        have P' := hPt z hz
        have hm0 : 0 < mm z := by rw [em z hz]; exact hposr z hz
        by_cases hD : |sig (a:ℝ) b c χ xc| ≤ 1 / (mm z) ^ 3
        · have hζ : 1 / (16 * Λ) ≤ xc / Θ := by
            have hnear := kindN_near hS P' N
            have h1 := P'.hmv
            have h2 : |mm z * vv z - xc / Θ| ≤ K / (mm z) ^ 2 + 1 / (H:ℝ) ^ 5 := by
              have e : mm z * vv z - xc / Θ
                  = (mm z * vv z - xx z / Θ) + (xx z - xc) / Θ := by ring
              rw [e]
              refine le_trans (abs_add_le _ _) (add_le_add h1 ?_)
              rw [abs_div, abs_of_pos (lt_of_lt_of_le one_pos hS.hΘ)]
              exact le_trans (div_le_self (abs_nonneg _) hS.hΘ) hnear.le
            have h3 : K / (mm z) ^ 2 ≤ 1 / (H:ℝ) := by
              rw [div_le_div_iff₀ (pow_pos hm0 2) hH0, one_mul, sq]
              have hKH : K ≤ H := le_trans (by linarith) hH3K
              have hHm : (H:ℝ) ≤ mm z := by rw [em z hz]; exact hmH z hz
              exact mul_le_mul (le_trans hKH hHm) hHm hH0.le hm0.le
            have h4 : 1 / (H:ℝ) ^ 5 ≤ 1 / (H:ℝ) :=
              one_div_le_one_div_of_le hH0 (le_self_pow₀ hHr1 (by norm_num))
            have h5 : 1 / (H:ℝ) + 1 / (H:ℝ) ≤ 1 / (16 * Λ) := by
              have h6 : 32 * Λ ≤ H := by
                have e : 16 * Λ * K = 16 * (Λ * K) := by ring
                have : Λ * 100 ≤ Λ * K := mul_le_mul_of_nonneg_left hK100 hΛ0.le
                linarith
              rw [← add_div, div_le_div_iff₀ hH0 (by positivity)]
              linarith
            have h7 := (abs_le.mp (le_trans h2 (le_trans (add_le_add h3 h4) h5))).2
            have h8 : 1 / (8 * Λ) = 1 / (16 * Λ) + 1 / (16 * Λ) := by field_simp; ring
            have h9 := not_lt.mp hs'
            linarith
          obtain ⟨sg, hsg, h⟩ := kindN_double hS P' N hD hΛ hζ
          rcases hsg with e | e
          · refine Or.inl (Or.inr (Finset.mem_filter.mpr ⟨hz, hs', ?_⟩))
            rwa [e] at h
          · refine Or.inr (Finset.mem_filter.mpr ⟨hz, hs', ?_⟩)
            rwa [e] at h
        · rw [not_le] at hD
          have hρ0 : 0 < ρq := by
            rw [hρq]
            exact sqrt_pos.mpr (lt_trans (div_pos one_pos (pow_pos hm0 3)) hD)
          have hsimp : ((H:ℝ) / ρq) ^ A2 ≤ mm z := by
            by_contra hcon
            rw [not_le] at hcon
            have hzF := (hmemG z hz).1
            have hgood := (hF z hzF).2.2.2.2.2 (σ, a, b, c) hqS
            rw [hρeq] at hgood
            apply hgood hρ0
            set ℓ : ℝ := -log ρq with hℓ
            have hH2 : (2:ℝ) ≤ H := le_trans (by norm_num) hH100
            have hlogH0 : 0 < log H := log_pos (lt_of_lt_of_le one_lt_two hH2)
            have hℓ5 : 5 * log H ≤ ℓ := by
              have h1 := log_le_log (pow_pos hρ0 2) hρ10
              rw [log_pow, one_div, log_inv, log_pow] at h1
              rw [hℓ]; push_cast at h1; linarith
            have hn1 : (1:ℝ) ≤ z 0 := (hdev z hzF).2.2.2.1
            have hn0' : (0:ℝ) < z 0 := lt_of_lt_of_le one_pos hn1
            have hmsucc := (hfz z hz).msucc
            have hm2n : mm z ≤ 2 * (z 0 : ℝ) := by linarith
            have hlog2 : 0 ≤ log 2 := log_nonneg one_le_two
            have hlog2H : log 2 ≤ log H := log_le_log two_pos hH2
            constructor
            · have h1 : 1 < ρq ^ 2 * (mm z) ^ 3 := by
                have h2 : 1 / (mm z) ^ 3 < ρq ^ 2 := by
                  rw [hρq, sq_sqrt (abs_nonneg _)]; exact hD
                rwa [div_lt_iff₀ (pow_pos hm0 3)] at h2
              have h3 := log_lt_log one_pos h1
              rw [log_one, log_mul (pow_ne_zero 2 hρ0.ne') (pow_ne_zero 3 hm0.ne'), log_pow,
                log_pow] at h3
              have h4 := log_le_log hm0 hm2n
              rw [log_mul two_ne_zero hn0'.ne'] at h4
              push_cast at h3
              show ℓ < 3 * log (z 0 : ℝ)
              linarith
            · have h1 := log_lt_log hm0 hcon
              rw [log_pow, log_div hH0.ne' hρ0.ne'] at h1
              have h2 : alpha P r * (z 0 : ℝ) / 2 ≤ mm z := by
                have := (hfz z hz).mlo
                exact this
              have h3 : (z 0 : ℝ) ≤ mm z * (H:ℝ) := by
                have h4 : α2 * (z 0 : ℝ) ≤ 2 * mm z := by
                  have h5 := mul_le_mul_of_nonneg_right (alpha_two_le P r) hn0'.le
                  linarith
                have h6 : 2 ≤ α2 * (H:ℝ) := by
                  rw [div_le_iff₀ hα2, mul_comm] at hHα; exact hHα
                refine le_of_mul_le_mul_left ?_ hα2
                have h7 := mul_le_mul_of_nonneg_left h6 hm0.le
                have e : α2 * (mm z * (H:ℝ)) = mm z * (α2 * H) := by ring
                linarith
              have h8 := log_le_log hn0' h3
              rw [log_mul hm0.ne' hH0.ne'] at h8
              have h9 : (A2:ℝ) * (log H - log ρq) ≤ (A2:ℝ) * (2 * ℓ) := by
                refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
                rw [hℓ] at hℓ5 ⊢; linarith
              have hA21 : (1:ℝ) ≤ A2 := by exact_mod_cast (show 1 ≤ A2 by omega)
              have h10 : log H ≤ (A2:ℝ) * ℓ := by
                refine le_trans ?_ (le_mul_of_one_le_left (by linarith) hA21)
                linarith
              show log (z 0 : ℝ) < 4 * (A2:ℝ) * ℓ
              have e : (A2:ℝ) * (2 * ℓ) = 2 * ((A2:ℝ) * ℓ) := by ring
              have e2 : 4 * (A2:ℝ) * ℓ = 4 * ((A2:ℝ) * ℓ) := by ring
              have h11 : 0 < (A2:ℝ) * ℓ := lt_of_lt_of_le hlogH0 h10
              linarith
          have h10 : ((H:ℝ) / ρq) ^ 10 ≤ mm z := by
            refine le_trans (pow_le_pow_right₀ ?_ (by omega)) hsimp
            rw [le_div_iff₀ hρ0, one_mul]
            exact le_trans hρ1 hHr1
          obtain ⟨xs, hxs, h⟩ := kindN_simple hS P' N hρq hρ0 h10
          refine Or.inl (Or.inl (Or.inr (Finset.mem_biUnion.mpr ⟨xs, hZmem xs hxs, ?_⟩)))
          exact Finset.mem_filter.mpr ⟨hz, hs', hρ0, h, hsimp⟩
      have h1 := Finset.card_le_card hcover
      have h2 := Finset.card_union_le (Gs ∪ Z.biUnion Gm ∪ Gd 1) (Gd (-1))
      have h3 := Finset.card_union_le (Gs ∪ Z.biUnion Gm) (Gd 1)
      have h4' := Finset.card_union_le Gs (Z.biUnion Gm)
      have h5 := hbi Gm (fun xs _ => hsm xs)
      have h6 := hdb 1 (Or.inl rfl)
      have h7 := hdb (-1) (Or.inr rfl)
      omega
    · set W : ℝ := 3 * K * H ^ 12 with hW
      set Gm : ℝ → Finset (Fin 3 → ℕ) := fun xs => G.filter (fun z =>
        ¬ mm z * vv z < 1 / (8 * Λ) ∧ |mm z * vv z - xs / Θ| ≤ W / (mm z) ^ 2) with hGm
      have hW1 : 1 ≤ W := by
        have a1 : (1:ℝ) ≤ (H:ℝ) ^ 12 := one_le_pow₀ hHr1
        exact one_le_mul_of_one_le_of_one_le (by linarith) a1
      have hsm : ∀ xs, (Gm xs).card ≤ 3 * MB := by
        intro xs
        refine hsimple xs W (Gm xs) (Finset.filter_subset _ _) hW1 (fun z hz => ?_)
        obtain ⟨hzG, h1, h2⟩ := Finset.mem_filter.mp hz
        refine ⟨h1, h2, ?_⟩
        rw [em z hzG]
        refine le_trans ?_ (hmbig z hzG)
        have h4 : C3 σ * (3 * K) ^ A ≤ H :=
          le_trans (mul_le_mul_of_nonneg_right (hC3le σ) (by positivity)) hH3
        have e1 : C3 σ * W ^ A = (C3 σ * (3 * K) ^ A) * (H:ℝ) ^ (12 * A) := by
          rw [hW, mul_pow, ← pow_mul]; ring
        rw [e1]
        refine le_trans (mul_le_mul_of_nonneg_right h4 (pow_nonneg hH0.le _)) ?_
        rw [← pow_succ']
        exact pow_le_pow_right₀ hHr1 (by omega)
      have hcover : G ⊆ Gs ∪ Z.biUnion Gm := by
        intro z hz
        rw [Finset.mem_union]
        by_cases hs' : mm z * vv z < 1 / (8 * Λ)
        · exact Or.inl (Finset.mem_filter.mpr ⟨hz, hs'⟩)
        obtain ⟨xs, hxs, h⟩ := kindS hS (hPt z hz) (fun h => hKq h)
        exact Or.inr (Finset.mem_biUnion.mpr ⟨xs, hZmem xs hxs,
          Finset.mem_filter.mpr ⟨hz, hs', h⟩⟩)
      have h1 := Finset.card_le_card hcover
      have h2 := Finset.card_union_le Gs (Z.biUnion Gm)
      have h5 := hbi Gm (fun xs _ => hsm xs)
      omega
  have h := Finset.card_le_mul_card_image_of_maps_to hqmem (15 * MB) hfib
  rw [mul_comm] at h
  exact le_trans h (Nat.le_add_right _ _)


end ThreePrimesEffWindowM30
