import LeanCheck.ThreePrimesHolderM65

/-!
# ThreePrimesPointwiseM66: every residue class

The Hölder argument of `ThreePrimesHolderM65`, with `2P` groups and the first power of the factors
instead of the second, bounds `∑_h ‖E e(h S / q)‖` itself.  Hence every single residue class gets
its share of the ball, up to a relative error.

* `holder_sup`: `∑_h ∏_j ‖φ_j‖ ≤ (1 + 10 ρ^(2P-2)/r^2)^(n/(2P))`.
* `class_close`: for a set with independent top digits, `|q Pr(x ≡ z) - 1| ≤ ∑_{h ≠ 0} ‖hat h‖`.
* `sandwich`: the ball of depth `N` lies between two such sets with radii `r ∓ ε`.
* `pointwise_count`: the relative error of every class of the ball.
* `pointwise_power`, `pointwise_limit`, `pointwise_comparable`: three ranges of moduli.
* `set_count`: the same for any set of classes.
No `sorry`, no new axiom.
-/

namespace ThreePrimesPointwiseM66

open Finset Real Filter Topology ThreePrimesAllBlocksM54 ThreePrimesAllModuliM55
  ThreePrimesSegmentsM56 ThreePrimesParentsM62 ThreePrimesHolderM65
open scoped Classical

/-! ### The sum of the first powers -/

theorem holder_sup (θ : ℕ → ℝ) (r ρ : ℝ) (p q m N : ℕ) [NeZero q] (hp : 0 < p) (hr0 : 0 < r)
    (hr : r < 1 / 2) (hρ : 0 ≤ ρ) (hcop : Nat.Coprime p q) (P : ℕ) (hP : 1 ≤ P) (a b : ℕ → ℕ)
    (hab : ∀ t < 2 * P, a t < b t) (hin : ∀ t < 2 * P, m ≤ a t ∧ b t ≤ N)
    (hdisj : ∀ s < 2 * P, ∀ t < 2 * P, s < t → b s ≤ a t)
    (hbig : ∀ t < 2 * P, q ≤ W p (a t) (b t + 1))
    (hT : ∀ j ∈ Ioc m N, 1 ≤ r * (T p j : ℝ))
    (hfac : ∀ j ∈ Ioc m N, ∀ x : ℝ, 1 / (2 * (T p j : ℝ)) ≤ nd x → ‖mean (J θ r p j) x‖ ≤ ρ) :
    ∑ h ∈ range q, ∏ j ∈ Ioc m N, ‖fac θ r p q h j‖
      ≤ (1 + 10 * ρ ^ (2 * P - 2) / r ^ 2)
          ^ (((∑ t ∈ range (2 * P), (b t - a t) : ℕ) : ℝ) / (2 * P : ℕ)) := by
  set K : ℝ := 1 + 10 * ρ ^ (2 * P - 2) / r ^ 2 with hK
  have hK0 : 0 < K := by
    have : 0 ≤ 10 * ρ ^ (2 * P - 2) / r ^ 2 :=
      div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hρ _)) (sq_nonneg _)
    linarith
  have hsub : ∀ t < 2 * P, Ioc (a t) (b t) ⊆ Ioc m N := by
    intro t ht j hj
    have h1 := hin t ht
    rw [mem_Ioc] at hj ⊢
    omega
  set U := (range (2 * P)).biUnion (fun t => Ioc (a t) (b t)) with hU
  have hUsub : U ⊆ Ioc m N := by
    intro j hj
    obtain ⟨t, ht, hj'⟩ := mem_biUnion.mp hj
    exact hsub t (mem_range.mp ht) hj'
  have hpd : ((range (2 * P) : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun t => Ioc (a t) (b t)) := by
    intro s hs t ht hst
    rw [coe_range, Set.mem_Iio] at hs ht
    rw [Function.onFun, disjoint_left]
    intro j h1 h2
    rw [mem_Ioc] at h1 h2
    rcases lt_or_gt_of_ne hst with h | h
    · have := hdisj s hs t ht h
      omega
    · have := hdisj t ht s hs h
      omega
  have h1 : ∀ h, ∏ j ∈ Ioc m N, ‖fac θ r p q h j‖
      ≤ ∏ t ∈ range (2 * P), ∏ j ∈ Ioc (a t) (b t), ‖fac θ r p q h j‖ := by
    intro h
    rw [← prod_biUnion hpd, ← hU, ← prod_sdiff hUsub]
    refine mul_le_of_le_one_left (prod_nonneg (fun _ _ => norm_nonneg _)) ?_
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => norm_mean_le_one _ _)
  have h2 := holder_prod (range q) (range (2 * P)) ⟨0, mem_range.mpr (by omega)⟩
    (fun t h => ∏ j ∈ Ioc (a t) (b t), ‖fac θ r p q h j‖)
    (fun _ _ _ _ => prod_nonneg (fun _ _ => norm_nonneg _))
  rw [card_range] at h2
  have h3 : ∀ t ∈ range (2 * P),
      (∑ h ∈ range q, (∏ j ∈ Ioc (a t) (b t), ‖fac θ r p q h j‖) ^ (2 * P))
          ^ (((2 * P : ℕ) : ℝ)⁻¹)
        ≤ K ^ (((b t - a t : ℕ) : ℝ) / (2 * P : ℕ)) := by
    intro t ht
    rw [mem_range] at ht
    have h4 := group_sum θ r ρ p q (a t) (b t) P hp hr0 hr hρ hP hcop (hab t ht) (hbig t ht)
      (fun j hj => hT j (hsub t ht hj)) (fun j hj => hfac j (hsub t ht hj))
    rw [← hK] at h4
    have e1 : ∑ h ∈ range q, (∏ j ∈ Ioc (a t) (b t), ‖fac θ r p q h j‖) ^ (2 * P)
        = ∑ h ∈ range q, (∏ j ∈ Ioc (a t) (b t), ‖fac θ r p q h j‖ ^ 2) ^ P := by
      refine sum_congr rfl (fun h _ => ?_)
      rw [pow_mul, ← prod_pow]
    rw [e1]
    have h5 := rpow_le_rpow (sum_nonneg (fun _ _ => pow_nonneg
      (prod_nonneg (fun _ _ => sq_nonneg _)) _)) h4
      (inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (2 * P)))
    refine le_trans h5 (le_of_eq ?_)
    rw [← rpow_natCast, ← rpow_mul hK0.le, div_eq_mul_inv]
  refine le_trans (sum_le_sum (fun h _ => h1 h)) (le_trans h2 ?_)
  refine le_trans (prod_le_prod₀ (fun t _ => rpow_nonneg (sum_nonneg (fun _ _ => pow_nonneg
    (prod_nonneg (fun _ _ => norm_nonneg _)) _)) _) h3) (le_of_eq ?_)
  rw [← rpow_sum_of_pos hK0, ← sum_div, Nat.cast_sum]

/-! ### Inversion -/

lemma sum_e_div (q : ℕ) (hq : 0 < q) (k : ℤ) :
    ∑ h ∈ range q, e ((h : ℝ) * ((k : ℝ) / q)) = if (q : ℤ) ∣ k then (q : ℂ) else 0 := by
  have hqr : (q : ℝ) ≠ 0 := by
    have : (0 : ℝ) < q := by exact_mod_cast hq
    exact this.ne'
  rw [sum_congr rfl (fun h _ => e_nat_mul h ((k : ℝ) / q))]
  split_ifs with hd
  · obtain ⟨c, hc⟩ := hd
    have h1 : (k : ℝ) / q = (c : ℝ) := by
      rw [hc]
      push_cast
      field_simp
    rw [h1, e_int]
    simp
  · have hne : e ((k : ℝ) / q) ≠ 1 := by
      intro hc
      have h1 := norm_e_sub_one ((k : ℝ) / q)
      rw [hc, sub_self, norm_zero] at h1
      have h2 : sin (π * ((k : ℝ) / q)) = 0 := by
        have := abs_nonneg (sin (π * ((k : ℝ) / q)))
        exact abs_eq_zero.mp (by linarith)
      obtain ⟨n, hn⟩ := sin_eq_zero_iff.mp h2
      have h3 : (k : ℝ) / q = (n : ℝ) := by
        have h4 : π * ((k : ℝ) / q) = π * n := by
          rw [← hn, mul_comm]
        exact mul_left_cancel₀ pi_ne_zero h4
      rw [div_eq_iff hqr] at h3
      have h5 : k = n * (q : ℤ) := by exact_mod_cast h3
      exact hd ⟨n, by rw [h5, mul_comm]⟩
    have h6 : e ((k : ℝ) / q) ^ q = 1 := by
      rw [← e_nat_mul]
      have : (q : ℝ) * ((k : ℝ) / q) = (k : ℝ) := by field_simp
      rw [this, e_int]
    rw [geom_sum_eq hne, h6, sub_self, zero_div]

lemma class_inversion (F : Finset ℕ) (q : ℕ) [NeZero q] (z : ZMod q) :
    ∑ h ∈ range q, hat F q h * e (-((h : ℝ) * ((z.val : ℝ) / q))) = (q : ℂ) * (prR F q z : ℂ) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have h1 : ∀ h ∈ range q, hat F q h * e (-((h : ℝ) * ((z.val : ℝ) / q)))
      = (∑ x ∈ F, e ((h : ℝ) * ((((x : ℤ) - (z.val : ℤ) : ℤ) : ℝ) / q))) / (F.card : ℂ) := by
    intro h _
    unfold hat mean
    rw [div_mul_eq_mul_div, sum_mul]
    congr 1
    refine sum_congr rfl (fun x _ => ?_)
    rw [← e_add]
    congr 1
    push_cast
    ring
  rw [sum_congr rfl h1, ← sum_div, sum_comm]
  have h2 : ∀ x ∈ F, ∑ h ∈ range q, e ((h : ℝ) * ((((x : ℤ) - (z.val : ℤ) : ℤ) : ℝ) / q))
      = if (x : ZMod q) = z then (q : ℂ) else 0 := by
    intro x _
    rw [sum_e_div q hq]
    have h3 : (q : ℤ) ∣ (x : ℤ) - (z.val : ℤ) ↔ (x : ZMod q) = z := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [ZMod.natCast_zmod_val, sub_eq_zero]
    exact if_congr h3 rfl rfl
  rw [sum_congr rfl h2, ← sum_filter, sum_const, nsmul_eq_mul]
  unfold prR
  push_cast
  ring

lemma class_close (F : Finset ℕ) (hF : F.Nonempty) (q : ℕ) [NeZero q] (z : ZMod q) :
    |(q : ℝ) * prR F q z - 1| ≤ ∑ h ∈ range q, ‖hat F q h‖ - 1 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hc : (F.card : ℂ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
  have h0 : hat F q 0 = 1 := by
    unfold hat mean
    simp [e_zero, hc]
  have h0m : 0 ∈ range q := mem_range.mpr hq
  have hinv := class_inversion F q z
  rw [← add_sum_erase _ _ h0m] at hinv
  have e0 : e (-(((0 : ℕ) : ℝ) * ((z.val : ℝ) / q))) = 1 := by simp [e_zero]
  rw [h0, e0, one_mul] at hinv
  have h1 : (((q : ℝ) * prR F q z - 1 : ℝ) : ℂ)
      = ∑ h ∈ (range q).erase 0, hat F q h * e (-((h : ℝ) * ((z.val : ℝ) / q))) := by
    push_cast
    rw [← hinv]
    ring
  rw [← Real.norm_eq_abs, ← Complex.norm_real, h1]
  rw [← add_sum_erase _ _ h0m, h0, norm_one, add_sub_cancel_left]
  refine le_trans (norm_sum_le _ _) (le_of_eq (sum_congr rfl (fun h _ => ?_)))
  rw [norm_mul, norm_e, mul_one]

/-- the lower ball with independent top digits -/
lemma class_ext (θ : ℕ → ℝ) (r s : ℝ) (p q m N : ℕ) [NeZero q] (hp : 0 < p) (hmN : m ≤ N)
    (hbase : (ball θ r p m).Nonempty) (hJ : ∀ j ∈ Ioc m N, (J θ s p j).Nonempty) (z : ZMod q) :
    |(q : ℝ) * prR (ThreePrimesAllBlocksM54.ext θ s p (ball θ r p m) m (N - m)) q z - 1|
      ≤ ∑ h ∈ range q, ∏ j ∈ Ioc m N, ‖fac θ s p q h j‖ - 1 := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hmi : m + (N - m) = N := by omega
  set X := ThreePrimesAllBlocksM54.ext θ s p (ball θ r p m) m (N - m) with hX
  have hXne : X.Nonempty := ext_nonempty hbase (N - m) (by rwa [hmi])
  refine le_trans (class_close X hXne q z) ?_
  have h0m : 0 ∈ range q := mem_range.mpr hq
  have hXc : (X.card : ℂ) ≠ 0 := by exact_mod_cast hXne.card_pos.ne'
  have hX0 : hat X q 0 = 1 := by
    unfold hat mean
    simp [e_zero, hXc]
  have hf0 : ∏ j ∈ Ioc m N, ‖fac θ s p q 0 j‖ = 1 := by
    refine prod_eq_one (fun j hj => ?_)
    have hc : ((J θ s p j).card : ℂ) ≠ 0 := by exact_mod_cast (hJ j hj).card_pos.ne'
    have : fac θ s p q 0 j = 1 := by
      unfold fac mean
      simp [e_zero, hc]
    rw [this, norm_one]
  rw [← add_sum_erase _ _ h0m, ← add_sum_erase (range q)
    (fun h => ∏ j ∈ Ioc m N, ‖fac θ s p q h j‖) h0m, hX0, norm_one, hf0]
  refine sub_le_sub_right (add_le_add le_rfl (sum_le_sum (fun h _ => ?_))) 1
  rw [hX, hat_ext hp (ball_lt hp m), hmi, norm_mul, norm_prod]
  refine mul_le_of_le_one_left (prod_nonneg (fun _ _ => norm_nonneg _)) ?_
  exact norm_mean_le_one _ _

/-! ### The ball between two sets with independent digits -/

lemma nd_add_le (a d : ℝ) : nd (a + d) ≤ nd a + |d| := by
  refine le_trans (nd_le (a + d) (round a)) ?_
  have e1 : a + d - (round a : ℝ) = (a - round a) + d := by ring
  rw [e1]
  exact abs_add_le _ _

lemma sandwich (θ : ℕ → ℝ) (r ε : ℝ) (p m : ℕ) (hp : 0 < p)
    (hε : ∀ j, m < j → 1 / (T p j : ℝ) ≤ ε) (i : ℕ) :
    ThreePrimesAllBlocksM54.ext θ (r - ε) p (ball θ r p m) m i ⊆ ball θ r p (m + i)
      ∧ ball θ r p (m + i) ⊆ ThreePrimesAllBlocksM54.ext θ (r + ε) p (ball θ r p m) m i := by
  induction i with
  | zero => exact ⟨Subset.refl _, Subset.refl _⟩
  | succ i ih =>
    have hTn : 0 < T p (m + i + 1) := T_pos hp
    have hTr : (0 : ℝ) < T p (m + i + 1) := by exact_mod_cast hTn
    have hQr : (0 : ℝ) < Q p (m + i + 1) := by exact_mod_cast Q_pos hp
    have hshift : ∀ y ∈ ball θ r p (m + i), ∀ t : ℕ,
        |((y : ℝ) / Q p (m + i + 1)) / T p (m + i + 1)| ≤ ε
          ∧ (((t : ℝ) + (y : ℝ) / Q p (m + i + 1)) / T p (m + i + 1) - θ (m + i + 1))
            = (((t : ℝ) + 0) / T p (m + i + 1) - θ (m + i + 1))
              + ((y : ℝ) / Q p (m + i + 1)) / T p (m + i + 1) := by
      intro y hy t
      have hylt : y < Q p (m + i + 1) := ball_lt hp (m + i) y hy
      have h1 : (y : ℝ) / Q p (m + i + 1) ≤ 1 := by
        rw [div_le_one hQr]
        exact_mod_cast hylt.le
      have h2 : (0 : ℝ) ≤ (y : ℝ) / Q p (m + i + 1) := by positivity
      refine ⟨?_, by ring⟩
      rw [abs_of_nonneg (div_nonneg h2 hTr.le)]
      exact le_trans (div_le_div_of_nonneg_right h1 hTr.le) (hε _ (by omega))
    constructor
    · intro x hx
      rw [ThreePrimesAllBlocksM54.ext, mem_image] at hx
      obtain ⟨⟨y, t⟩, hyt, rfl⟩ := hx
      rw [mem_product] at hyt
      obtain ⟨hy, ht⟩ := hyt
      have hy' := ih.1 hy
      rw [J, Win, mem_filter] at ht
      rw [show m + (i + 1) = m + i + 1 from rfl, ball, mem_image]
      refine ⟨(y, t), ?_, rfl⟩
      rw [mem_filter, mem_product]
      refine ⟨⟨hy', ht.1⟩, ?_⟩
      rw [H, Win, mem_filter]
      refine ⟨ht.1, ?_⟩
      obtain ⟨h1, h2⟩ := hshift y hy' t
      rw [h2]
      refine lt_of_le_of_lt (nd_add_le _ _) ?_
      have := ht.2
      linarith
    · intro x hx
      rw [show m + (i + 1) = m + i + 1 from rfl, ball, mem_image] at hx
      obtain ⟨⟨y, t⟩, hyt, rfl⟩ := hx
      rw [mem_filter, mem_product] at hyt
      obtain ⟨⟨hy, ht⟩, hH⟩ := hyt
      rw [ThreePrimesAllBlocksM54.ext, mem_image]
      refine ⟨(y, t), ?_, rfl⟩
      rw [mem_product]
      refine ⟨ih.2 hy, ?_⟩
      rw [J, Win, mem_filter]
      refine ⟨ht, ?_⟩
      rw [H, Win, mem_filter] at hH
      obtain ⟨h1, h2⟩ := hshift y hy t
      have h3 := hH.2
      rw [h2] at h3
      have h4 := nd_add_le ((((t : ℝ) + 0) / T p (m + i + 1) - θ (m + i + 1))
        + ((y : ℝ) / Q p (m + i + 1)) / T p (m + i + 1))
        (-(((y : ℝ) / Q p (m + i + 1)) / T p (m + i + 1)))
      rw [add_neg_cancel_right, abs_neg] at h4
      linarith

/-- the two numbers of digits differ by a factor near `1` -/
lemma card_ratio (θ : ℕ → ℝ) (r ε : ℝ) (p j : ℕ) (hp : 0 < p) (hr0 : 0 < r) (hε0 : 0 ≤ ε)
    (h3 : 3 * ε ≤ r) (hhalf : r + ε < 1 / 2) (hεj : 1 / (T p j : ℝ) ≤ ε)
    (hbig : 2 ≤ (r - ε) * (T p j : ℝ)) :
    ((J θ (r + ε) p j).card : ℝ) ≤ (J θ (r - ε) p j).card * (1 + 6 * ε / r) := by
  have hTr : (0 : ℝ) < T p j := by exact_mod_cast T_pos hp
  have hTn : 0 < T p j := T_pos hp
  have h1 := (card_Win_bounds (N := T p j) (r := r + ε) (θ := θ j) (s := 0) hTn hhalf
    (by nlinarith)).2
  have h2 := (card_Win_bounds (N := T p j) (r := r - ε) (θ := θ j) (s := 0) hTn (by linarith)
    (by linarith)).1
  have hT1 : 1 ≤ ε * (T p j : ℝ) := by
    rw [div_le_iff₀ hTr] at hεj
    exact hεj
  have hrT : 2 ≤ r * (T p j : ℝ) := by
    have : 0 ≤ ε * (T p j : ℝ) := by positivity
    nlinarith
  unfold J
  set A := ((Win (T p j) (r + ε) (θ j) 0).card : ℝ) with hA
  set B := ((Win (T p j) (r - ε) (θ j) 0).card : ℝ) with hB
  set t := (T p j : ℝ) with ht
  -- `A ≤ B + 4 ε t + 2` and `B ≥ 2 (r - ε) t - 1 ≥ r t`
  have hBlow : r * t ≤ B := by
    have h4 : 3 * (ε * t) ≤ r * t := by
      have := mul_le_mul_of_nonneg_right h3 hTr.le
      linarith
    have h5 : (r - ε) * t = r * t - ε * t := by ring
    have h6 : 2 * (r - ε) * t = 2 * ((r - ε) * t) := by ring
    nlinarith
  have hAB : A ≤ B + 6 * (ε * t) := by
    have e1 : 2 * (r + ε) * t = 2 * (r - ε) * t + 4 * (ε * t) := by ring
    linarith
  have h7 : 6 * (ε * t) ≤ B * (6 * ε / r) := by
    have h8 := mul_le_mul_of_nonneg_right hBlow (div_nonneg (by linarith : 0 ≤ 6 * ε) hr0.le)
    have e2 : r * t * (6 * ε / r) = 6 * (ε * t) := by
      have : r ≠ 0 := hr0.ne'
      field_simp
    linarith
  have e3 : B * (1 + 6 * ε / r) = B + B * (6 * ε / r) := by ring
  linarith

/-! ### Every class of the ball -/

/-- the number of elements of `F` in the class `z` -/
def cls (F : Finset ℕ) (q : ℕ) (z : ZMod q) : ℕ := (F.filter (fun x : ℕ => (x : ZMod q) = z)).card

lemma cls_eq (F : Finset ℕ) (q : ℕ) (z : ZMod q) (hF : F.Nonempty) :
    (cls F q z : ℝ) = prR F q z * F.card := by
  have : (F.card : ℝ) ≠ 0 := by exact_mod_cast hF.card_pos.ne'
  unfold cls prR
  field_simp

lemma cls_mono {F G : Finset ℕ} (h : F ⊆ G) (q : ℕ) (z : ZMod q) : cls F q z ≤ cls G q z :=
  card_le_card (filter_subset_filter _ h)

/-- **Every residue class of the ball, with explicit relative error.** -/
theorem pointwise_count (θ : ℕ → ℝ) (r ρ : ℝ) (p q m N L P : ℕ) [NeZero q] (hp : 2 ≤ p)
    (hr0 : 0 < r) (hρ : 0 ≤ ρ) (hcop : Nat.Coprime p q) (hL : 1 ≤ L) (hqL : q ≤ p ^ L)
    (hP : 1 ≤ P) (hroom : m ^ 2 + 2 * P * (L + 2 * N) ≤ N ^ 2) (hbase : (ball θ r p m).Nonempty)
    (h3 : 3 * (1 / (T p (m + 1) : ℝ)) ≤ r) (hhalf : r + 1 / (T p (m + 1) : ℝ) < 1 / 2)
    (hT : ∀ j ∈ Ioc m N, 3 ≤ r * (T p j : ℝ))
    (hfac : ∀ j ∈ Ioc m N, ∀ s : ℝ, r - 1 / (T p (m + 1) : ℝ) ≤ s →
      s ≤ r + 1 / (T p (m + 1) : ℝ) → ∀ x : ℝ, 1 / (2 * (T p j : ℝ)) ≤ nd x →
        ‖mean (J θ s p j) x‖ ≤ ρ)
    (z : ZMod q) :
    |(q : ℝ) * cls (ball θ r p N) q z / (ball θ r p N).card - 1|
      ≤ exp (40 * ρ ^ (2 * P - 2) / r ^ 2 * N / (2 * P : ℕ)
          + 6 * N * (1 / (T p (m + 1) : ℝ)) / r) - 1 := by
  have hp0 : 0 < p := by omega
  have hmN : m ≤ N := (Nat.pow_le_pow_iff_left two_ne_zero).mp
    (le_trans (Nat.le_add_right _ _) hroom)
  have hmi : m + (N - m) = N := by omega
  set ε : ℝ := 1 / (T p (m + 1) : ℝ) with hε
  have hε0 : 0 ≤ ε := by positivity
  have hεj : ∀ j, m < j → 1 / (T p j : ℝ) ≤ ε := by
    intro j hj
    have h1 : T p (m + 1) ≤ T p j := Nat.pow_le_pow_right hp0 (by omega)
    have h2 : (0 : ℝ) < T p (m + 1) := by exact_mod_cast T_pos hp0
    exact one_div_le_one_div_of_le h2 (by exact_mod_cast h1)
  have hbigm : ∀ j ∈ Ioc m N, 2 ≤ (r - ε) * (T p j : ℝ) := by
    intro j hj
    have h1 := hT j hj
    have h2 : 0 ≤ (r - 3 * ε) * (T p j : ℝ) := mul_nonneg (by linarith) (Nat.cast_nonneg _)
    nlinarith
  -- the two radii
  have hrad : ∀ s : ℝ, r - ε ≤ s → s ≤ r + ε →
      0 < s ∧ s < 1 / 2 ∧ (∀ j ∈ Ioc m N, 2 ≤ s * (T p j : ℝ)) := by
    intro s h1 h2
    refine ⟨by linarith, by linarith, fun j hj => ?_⟩
    exact le_trans (hbigm j hj) (mul_le_mul_of_nonneg_right h1 (Nat.cast_nonneg _))
  have hJne : ∀ s : ℝ, r - ε ≤ s → s ≤ r + ε → ∀ j ∈ Ioc m N, (J θ s p j).Nonempty := by
    intro s h1 h2 j hj
    obtain ⟨_, hs2, hsT⟩ := hrad s h1 h2
    have h4 := (card_Win_bounds (N := T p j) (r := s) (θ := θ j) (s := 0) (T_pos hp0) hs2
      (by linarith [hsT j hj])).1
    rw [← card_pos, J]
    have h5 := hsT j hj
    have : (0 : ℝ) < (Win (T p j) s (θ j) 0).card := by nlinarith
    exact_mod_cast this
  set K : ℕ := 2 * P with hK
  set κ : ℝ := 40 * ρ ^ (2 * P - 2) / r ^ 2 with hκ
  have hκ0 : 0 ≤ κ := div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hρ _)) (sq_nonneg _)
  -- the groups
  set a : ℕ → ℕ := fun t => gA m L t with ha
  set b : ℕ → ℕ := fun t => gA m L (t + 1) with hb
  have hmono := gA_mono m L hL
  have hm_le : ∀ t, m ≤ gA m L t := fun t => hmono (Nat.zero_le t)
  have hbig : ∀ t < 2 * P, q ≤ W p (a t) (b t + 1) := by
    intro t _
    rw [ha, hb]
    simp only
    rw [W_eq p _ _ (gA_lt m L t hL).le]
    refine le_trans hqL (Nat.pow_le_pow_right hp0 ?_)
    have := gA_step m L t hL
    omega
  have hnN : ∑ t ∈ range (2 * P), (b t - a t) ≤ N := by
    rw [ha, hb]
    simp only
    rw [sum_range_tsub hmono]
    exact le_trans (Nat.sub_le _ _) (gA_bound m L N (2 * P) hL hroom (2 * P) le_rfl).1
  have hsum : ∀ s : ℝ, r - ε ≤ s → s ≤ r + ε →
      ∑ h ∈ range q, ∏ j ∈ Ioc m N, ‖fac θ s p q h j‖ ≤ exp (κ * N / (2 * P : ℕ)) := by
    intro s h1 h2
    obtain ⟨hs0, hs2, hsT⟩ := hrad s h1 h2
    have h4 := holder_sup θ s ρ p q m N hp0 hs0 hs2 hρ hcop P hP a b
      (fun t _ => gA_lt m L t hL)
      (fun t ht => ⟨hm_le t, (gA_bound m L N (2 * P) hL hroom (t + 1) (by omega)).1⟩)
      (fun u _ t _ hut => hmono (by omega)) hbig
      (fun j hj => le_trans one_le_two (hsT j hj))
      (fun j hj => hfac j hj s h1 h2)
    refine le_trans h4 ?_
    set κs : ℝ := 10 * ρ ^ (2 * P - 2) / s ^ 2 with hκs
    have hκs0 : 0 ≤ κs := div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hρ _)) (sq_nonneg _)
    have hκle : κs ≤ κ := by
      have h5 : r / 2 ≤ s := by linarith
      have h6 : (r / 2) ^ 2 ≤ s ^ 2 := pow_le_pow_left₀ (by linarith) h5 2
      have h7 : κs ≤ 10 * ρ ^ (2 * P - 2) / (r / 2) ^ 2 :=
        div_le_div_of_nonneg_left (mul_nonneg (by norm_num) (pow_nonneg hρ _))
          (by positivity) h6
      refine le_trans h7 (le_of_eq ?_)
      rw [hκ]
      ring
    have hKr : (0 : ℝ) < (2 * P : ℕ) := by exact_mod_cast (show 0 < 2 * P by omega)
    have h8 : (0 : ℝ) < 1 + κs := by linarith
    rw [rpow_def_of_pos h8]
    refine exp_le_exp.mpr ?_
    have h9 : log (1 + κs) ≤ κ := by
      have := log_le_sub_one_of_pos h8
      linarith
    have h10 : ((∑ t ∈ range (2 * P), (b t - a t) : ℕ) : ℝ) / (2 * P : ℕ)
        ≤ (N : ℝ) / (2 * P : ℕ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast hnN) hKr.le
    have h11 := mul_le_mul h9 h10 (div_nonneg (Nat.cast_nonneg _) hKr.le) hκ0
    rwa [mul_div_assoc]
  set η : ℝ := exp (κ * N / (2 * P : ℕ)) - 1 with hη
  have hη0 : 0 ≤ η := by
    have : (1 : ℝ) ≤ exp (κ * N / (2 * P : ℕ)) :=
      one_le_exp (div_nonneg (mul_nonneg hκ0 (Nat.cast_nonneg _)) (Nat.cast_nonneg _))
    linarith
  set Xm := ThreePrimesAllBlocksM54.ext θ (r - ε) p (ball θ r p m) m (N - m) with hXm
  set Xp := ThreePrimesAllBlocksM54.ext θ (r + ε) p (ball θ r p m) m (N - m) with hXp
  set A := ball θ r p N with hA
  have hsw := sandwich θ r ε p m hp0 hεj (N - m)
  rw [hmi, ← hXm, ← hXp, ← hA] at hsw
  have hXmne : Xm.Nonempty := ext_nonempty hbase (N - m)
    (by rw [hmi]; exact hJne _ le_rfl (by linarith))
  have hXpne : Xp.Nonempty := ext_nonempty hbase (N - m)
    (by rw [hmi]; exact hJne _ (by linarith) le_rfl)
  have hAne : A.Nonempty := hXmne.mono hsw.1
  have hm1 : |(q : ℝ) * prR Xm q z - 1| ≤ η := by
    have h1 := class_ext θ r (r - ε) p q m N hp0 hmN hbase (hJne _ le_rfl (by linarith)) z
    exact le_trans h1 (sub_le_sub_right (hsum _ le_rfl (by linarith)) 1)
  have hp1 : |(q : ℝ) * prR Xp q z - 1| ≤ η := by
    have h1 := class_ext θ r (r + ε) p q m N hp0 hmN hbase (hJne _ (by linarith) le_rfl) z
    exact le_trans h1 (sub_le_sub_right (hsum _ (by linarith) le_rfl) 1)
  -- the ratio of the cardinalities
  set R : ℝ := exp (6 * N * ε / r) with hR
  have hR1 : 1 ≤ R := one_le_exp (div_nonneg (by positivity) hr0.le)
  have hcardR : (Xp.card : ℝ) ≤ R * Xm.card := by
    have h1 : (Xm.card : ℝ) = (ball θ r p m).card * ∏ j ∈ Ioc m N, ((J θ (r - ε) p j).card : ℝ) := by
      rw [hXm, card_ext hp0 (ball_lt hp0 m), hmi]
      push_cast
      rfl
    have h2 : (Xp.card : ℝ) = (ball θ r p m).card * ∏ j ∈ Ioc m N, ((J θ (r + ε) p j).card : ℝ) := by
      rw [hXp, card_ext hp0 (ball_lt hp0 m), hmi]
      push_cast
      rfl
    have h4 : ∏ j ∈ Ioc m N, ((J θ (r + ε) p j).card : ℝ)
        ≤ (∏ j ∈ Ioc m N, ((J θ (r - ε) p j).card : ℝ)) * (1 + 6 * ε / r) ^ (N - m) := by
      have h5 : (Ioc m N).card = N - m := Nat.card_Ioc m N
      rw [← h5, ← prod_const, ← prod_mul_distrib]
      refine prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun j hj => ?_)
      exact card_ratio θ r ε p j hp0 hr0 hε0 h3 hhalf (hεj j (mem_Ioc.mp hj).1) (hbigm j hj)
    have h6 : (1 + 6 * ε / r) ^ (N - m) ≤ R := by
      have h7 : (0 : ℝ) ≤ 6 * ε / r := div_nonneg (by linarith) hr0.le
      have h8 : 1 + 6 * ε / r ≤ exp (6 * ε / r) := by
        have := add_one_le_exp (6 * ε / r)
        linarith
      refine le_trans (pow_le_pow_left₀ (by linarith) h8 _) ?_
      rw [← exp_nat_mul, hR]
      refine exp_le_exp.mpr ?_
      have h9 : ((N - m : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N m
      have := mul_le_mul_of_nonneg_right h9 h7
      have e1 : (N : ℝ) * (6 * ε / r) = 6 * N * ε / r := by ring
      linarith
    rw [h1, h2]
    have h10 := mul_le_mul_of_nonneg_left h6
      (prod_nonneg (s := Ioc m N) (f := fun j => ((J θ (r - ε) p j).card : ℝ))
        (fun _ _ => Nat.cast_nonneg _))
    have h11 := mul_le_mul_of_nonneg_left (le_trans h4 h10)
      (Nat.cast_nonneg (α := ℝ) (ball θ r p m).card)
    refine le_trans h11 (le_of_eq (by ring))
  -- the two sides
  have hAc : (0 : ℝ) < A.card := by exact_mod_cast hAne.card_pos
  have hXmc : (0 : ℝ) < Xm.card := by exact_mod_cast hXmne.card_pos
  have hXpc : (0 : ℝ) < Xp.card := by exact_mod_cast hXpne.card_pos
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg _
  have hmA : (Xm.card : ℝ) ≤ A.card := by exact_mod_cast card_le_card hsw.1
  have hAp : (A.card : ℝ) ≤ Xp.card := by exact_mod_cast card_le_card hsw.2
  set V : ℝ := (q : ℝ) * cls A q z / A.card with hV
  have hup : V ≤ (1 + η) * R := by
    rw [hV, div_le_iff₀ hAc]
    have h1 : (cls A q z : ℝ) ≤ prR Xp q z * Xp.card := by
      rw [← cls_eq Xp q z hXpne]
      exact_mod_cast cls_mono hsw.2 q z
    have h2 : (q : ℝ) * prR Xp q z ≤ 1 + η := by
      have := (abs_le.mp hp1).2
      linarith
    calc (q : ℝ) * cls A q z ≤ q * (prR Xp q z * Xp.card) := mul_le_mul_of_nonneg_left h1 hq0
      _ = (q * prR Xp q z) * Xp.card := by ring
      _ ≤ (1 + η) * Xp.card := mul_le_mul_of_nonneg_right h2 hXpc.le
      _ ≤ (1 + η) * (R * A.card) := mul_le_mul_of_nonneg_left
          (le_trans hcardR (mul_le_mul_of_nonneg_left hmA (by linarith))) (by linarith)
      _ = (1 + η) * R * A.card := by ring
  have hlow : 1 - η ≤ V * R := by
    have h1 : prR Xm q z * Xm.card ≤ (cls A q z : ℝ) := by
      rw [← cls_eq Xm q z hXmne]
      exact_mod_cast cls_mono hsw.1 q z
    have h2 : 1 - η ≤ (q : ℝ) * prR Xm q z := by
      have := (abs_le.mp hm1).1
      linarith
    have h4 : (1 - η) * Xm.card ≤ q * cls A q z := by
      calc (1 - η) * Xm.card ≤ (q * prR Xm q z) * Xm.card :=
            mul_le_mul_of_nonneg_right h2 hXmc.le
        _ = q * (prR Xm q z * Xm.card) := by ring
        _ ≤ q * cls A q z := mul_le_mul_of_nonneg_left h1 hq0
    have h5 : (A.card : ℝ) ≤ R * Xm.card := le_trans hAp hcardR
    have hV0 : 0 ≤ V := div_nonneg (mul_nonneg hq0 (Nat.cast_nonneg _)) hAc.le
    have h6 : (q : ℝ) * cls A q z = V * A.card := by
      rw [hV]
      field_simp
    have h7 : (1 - η) * Xm.card ≤ V * R * Xm.card := by
      have := mul_le_mul_of_nonneg_left h5 hV0
      have e1 : V * (R * Xm.card) = V * R * Xm.card := by ring
      linarith
    exact le_of_mul_le_mul_right h7 hXmc
  have hfin : exp (κ * N / (2 * P : ℕ) + 6 * N * ε / r) = (1 + η) * R := by
    rw [exp_add, hR, hη]
    ring
  rw [hfin, abs_le]
  have hR0 : 0 < R := lt_of_lt_of_le one_pos hR1
  refine ⟨?_, by linarith⟩
  -- `1 - (1 - η) / R ≤ (1 + η) R - 1`
  have h1 : 2 * R ≤ (1 + η) * R * R + (1 - η) := by
    have h2 : 0 ≤ (R - 1) ^ 2 := sq_nonneg _
    have h3' : 0 ≤ η * (R - 1) * (R + 1) :=
      mul_nonneg (mul_nonneg hη0 (by linarith)) (by linarith)
    nlinarith
  have h4 : (2 - (1 + η) * R) * R ≤ V * R := by
    have e1 : (2 - (1 + η) * R) * R = 2 * R - (1 + η) * R * R := by ring
    linarith
  have h5 := le_of_mul_le_mul_right h4 hR0
  linarith

/-! ### Ranges of moduli -/

/-- a family of targets with a block factor `ρ` for all radii from `s0` on -/
structure Family (r s0 ρ : ℝ) (p : ℕ) (Θ : (ℕ → ℝ) → Prop) : Prop where
  two_le : 2 ≤ p
  s0_pos : 0 < s0
  s0_lt : s0 < r
  lt_half : r < 1 / 2
  rho_pos : 0 < ρ
  rho_lt : ρ < 1
  nonempty : ∀ θ, Θ θ → ∀ n, (ball θ r p n).Nonempty
  factor : ∀ θ, Θ θ → ∀ s, s0 ≤ s → s < 1 / 2 → ∀ j, 2 ≤ s * (T p j : ℝ) → ∀ x : ℝ,
    1 / (2 * (T p j : ℝ)) ≤ nd x → ‖mean (J θ s p j) x‖ ≤ ρ

namespace Family

variable {r s0 ρ : ℝ} {p : ℕ} {Θ : (ℕ → ℝ) → Prop} (F : Family r s0 ρ p Θ)
include F

lemma r_pos : 0 < r := lt_trans F.s0_pos F.s0_lt

lemma one_lt_p : (1 : ℝ) < p := by
  have := F.two_le
  exact_mod_cast (show 1 < p by omega)

/-- all side conditions for large `m` -/
lemma large : ∀ᶠ m : ℕ in atTop,
    3 * (1 / (T p (m + 1) : ℝ)) ≤ r ∧ r + 1 / (T p (m + 1) : ℝ) < 1 / 2
      ∧ s0 ≤ r - 1 / (T p (m + 1) : ℝ) ∧ (∀ j, m < j → 3 ≤ r * (T p j : ℝ)) := by
  have hr0 := F.r_pos
  have h1 := F.one_lt_p
  have hp0r : (0 : ℝ) < p := lt_trans one_pos h1
  set δ := min (r / 3) (min ((1 / 2 - r) / 2) (r - s0)) with hδ
  have hδ0 : 0 < δ := lt_min (by linarith)
    (lt_min (by linarith [F.lt_half]) (by linarith [F.s0_lt]))
  have h2 := (tendsto_pow_atTop_atTop_of_one_lt h1).eventually_ge_atTop (max (1 / δ) (3 / r))
  filter_upwards [h2] with m hm
  have h3 : ∀ j, m < j → (p : ℝ) ^ m ≤ (T p j : ℝ) := by
    intro j hj
    have : p ^ m ≤ T p j := Nat.pow_le_pow_right (by have := F.two_le; omega) (by omega)
    exact_mod_cast this
  have h4 : 1 / (T p (m + 1) : ℝ) ≤ δ := by
    have h5 : 1 / δ ≤ (T p (m + 1) : ℝ) :=
      le_trans (le_trans (le_max_left _ _) hm) (h3 _ (Nat.lt_succ_self m))
    have h6 := one_div_le_one_div_of_le (one_div_pos.mpr hδ0) h5
    rwa [one_div_one_div] at h6
  have hd1 : δ ≤ r / 3 := min_le_left _ _
  have hd2 : δ ≤ (1 / 2 - r) / 2 := le_trans (min_le_right _ _) (min_le_left _ _)
  have hd3 : δ ≤ r - s0 := le_trans (min_le_right _ _) (min_le_right _ _)
  refine ⟨by linarith, by linarith [F.lt_half], by linarith, fun j hj => ?_⟩
  have h7 : 3 / r ≤ (T p j : ℝ) := le_trans (le_trans (le_max_right _ _) hm) (h3 j hj)
  rw [div_le_iff₀ hr0] at h7
  linarith

/-- the finite theorem, for `m` large -/
lemma count : ∃ j0 : ℕ, ∀ θ, Θ θ → ∀ (N m L P q : ℕ) [NeZero q], Nat.Coprime p q → j0 ≤ m →
    1 ≤ L → q ≤ p ^ L → 1 ≤ P → m ^ 2 + 2 * P * (L + 2 * N) ≤ N ^ 2 → ∀ z : ZMod q,
      |(q : ℝ) * cls (ball θ r p N) q z / (ball θ r p N).card - 1|
        ≤ exp (40 * ρ ^ (2 * P - 2) / r ^ 2 * N / (2 * P : ℕ)
            + 6 * N * (1 / (T p (m + 1) : ℝ)) / r) - 1 := by
  obtain ⟨j0, hj0⟩ := eventually_atTop.mp F.large
  refine ⟨j0, fun θ hθ N m L P q _ hcop hm hL hqL hP hroom z => ?_⟩
  obtain ⟨h1, h2, h3, h4⟩ := hj0 m hm
  refine pointwise_count θ r ρ p q m N L P F.two_le F.r_pos F.rho_pos.le hcop hL hqL hP hroom
    (F.nonempty θ hθ m) h1 h2 (fun j hj => h4 j (mem_Ioc.mp hj).1) ?_ z
  intro j hj s hs1 hs2 x hx
  have hs0 : s0 ≤ s := le_trans h3 hs1
  refine F.factor θ hθ s hs0 (lt_of_le_of_lt hs2 h2) j ?_ x hx
  have h5 := h4 j (mem_Ioc.mp hj).1
  have h6 : 2 * r / 3 ≤ s := by linarith
  have := mul_le_mul_of_nonneg_right h6 (Nat.cast_nonneg (α := ℝ) (T p j))
  linarith

omit F in
/-- the error of the sandwich is exponentially small in `m` -/
lemma tail (N m : ℕ) : 6 * (N : ℝ) * (1 / (T p (m + 1) : ℝ)) / r
    ≤ 6 / r * (N : ℝ) * ((p : ℝ)⁻¹) ^ (2 * m + 1) := by
  have h1 : (1 : ℝ) / (T p (m + 1) : ℝ) = ((p : ℝ)⁻¹) ^ (2 * m + 1) := by
    have : T p (m + 1) = p ^ (2 * m + 1) := by
      unfold T
      congr 1
    rw [this, one_div, inv_pow]
    push_cast
    rfl
  rw [h1]
  exact le_of_eq (by ring)

end Family

/-- **A modulus `p^(c N^2)` with small `c`.**  Every class has at most `e^(η N)` times its share,
and at least `2 - e^(η N)` times. -/
theorem pointwise_comparable {r s0 ρ : ℝ} {p : ℕ} {Θ : (ℕ → ℝ) → Prop}
    (F : Family r s0 ρ p Θ) (η : ℝ) (hη : 0 < η) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ N : ℕ in atTop, ∀ θ, Θ θ → ∀ (q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ c * (N : ℝ) ^ 2 → ∀ z : ZMod q,
        |(q : ℝ) * cls (ball θ r p N) q z / (ball θ r p N).card - 1| ≤ exp (η * N) - 1 := by
  have hr0 := F.r_pos
  have hp1 := F.one_lt_p
  have hp0r : (0 : ℝ) < p := lt_trans one_pos hp1
  -- a fixed number of groups
  have hdec : Tendsto (fun P : ℕ => 40 / r ^ 2 * ρ ^ (2 * P - 2)) atTop (𝓝 0) := by
    have h1 : Tendsto (fun P : ℕ => 2 * P - 2) atTop atTop :=
      tendsto_atTop_atTop.mpr (fun n => ⟨n + 2, fun P hP => by omega⟩)
    have h2 := ((tendsto_pow_atTop_nhds_zero_of_lt_one F.rho_pos.le F.rho_lt).comp h1).const_mul
      (40 / r ^ 2)
    rwa [mul_zero] at h2
  obtain ⟨P, hPsmall, hP1⟩ := ((hdec.eventually_le_const (show 0 < η / 2 by linarith)).and
    (eventually_ge_atTop 1)).exists
  set c : ℝ := 1 / (16 * P) with hc
  have hPr : (1 : ℝ) ≤ P := by exact_mod_cast hP1
  have hPr0 : (0 : ℝ) < P := lt_of_lt_of_le one_pos hPr
  have hc0 : 0 < c := one_div_pos.mpr (by linarith)
  refine ⟨c, hc0, ?_⟩
  obtain ⟨j0, hcount⟩ := F.count
  have hsmall : ∀ᶠ m : ℕ in atTop, 6 / r * ((p : ℝ)⁻¹) ^ m ≤ η / 2 := by
    have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (inv_nonneg.mpr hp0r.le)
      (inv_lt_one_of_one_lt₀ hp1)).const_mul (6 / r)
    rw [mul_zero] at h
    exact h.eventually_le_const (by linarith)
  obtain ⟨k0, hk0⟩ := eventually_atTop.mp hsmall
  filter_upwards [eventually_ge_atTop (max (2 * j0) (max (2 * k0) (32 * P + 32)))]
    with N hN θ hθ q _ hcop hq z
  have hNj : 2 * j0 ≤ N := le_trans (le_max_left _ _) hN
  have hNk : 2 * k0 ≤ N := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN
  have hNP : 32 * P + 32 ≤ N := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN
  set m := (N + 1) / 2 with hm
  obtain ⟨L, hL1, hqL, hLle⟩ := moduli_length p q F.two_le
  have hroom : m ^ 2 + 2 * P * (L + 2 * N) ≤ N ^ 2 := by
    have hNr : 32 * (P : ℝ) + 32 ≤ N := by exact_mod_cast hNP
    have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
    have hmr : (m : ℝ) ≤ 5 * N / 8 := by
      have h1 : 2 * m ≤ N + 1 := by omega
      have h2 : 2 * (m : ℝ) ≤ N + 1 := by exact_mod_cast h1
      linarith
    have h1 : (m : ℝ) ^ 2 ≤ 25 * (N : ℝ) ^ 2 / 64 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg m) hmr 2
      nlinarith
    have hLN : (L : ℝ) + 2 * N ≤ c * (N : ℝ) ^ 2 + (2 * N + 1) := by linarith
    have h2 : 2 * (P : ℝ) * ((L : ℝ) + 2 * N)
        ≤ 2 * (P : ℝ) * (c * (N : ℝ) ^ 2 + (2 * N + 1)) :=
      mul_le_mul_of_nonneg_left hLN (by linarith)
    have e1 : 2 * (P : ℝ) * (c * (N : ℝ) ^ 2 + (2 * N + 1))
        = (N : ℝ) ^ 2 / 8 + (4 * (P : ℝ) * N + 2 * P) := by
      rw [hc]
      field_simp
      ring
    have h3 : 4 * (P : ℝ) * N + 2 * P ≤ (N : ℝ) ^ 2 / 4 := by
      have h4 := mul_le_mul_of_nonneg_right hNr hN0
      have h5 : (32 * (P : ℝ) + 32) * N = 8 * (4 * (P : ℝ) * N) + 32 * N := by ring
      have h6 : (N : ℝ) * N = (N : ℝ) ^ 2 := by ring
      nlinarith
    have h7 : (m : ℝ) ^ 2 + 2 * (P : ℝ) * ((L : ℝ) + 2 * N) ≤ (N : ℝ) ^ 2 := by
      nlinarith
    exact_mod_cast h7
  have h := hcount θ hθ N m L P q hcop (by omega) hL1 hqL hP1 hroom z
  refine le_trans h (sub_le_sub_right (exp_le_exp.mpr ?_) 1)
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg _
  have h1 : 40 * ρ ^ (2 * P - 2) / r ^ 2 * N / (2 * P : ℕ) ≤ η / 2 * N := by
    have e1 : 40 * ρ ^ (2 * P - 2) / r ^ 2 = 40 / r ^ 2 * ρ ^ (2 * P - 2) := by ring
    rw [e1]
    have h2 : 40 / r ^ 2 * ρ ^ (2 * P - 2) * N / (2 * P : ℕ)
        ≤ 40 / r ^ 2 * ρ ^ (2 * P - 2) * N := by
      refine div_le_self (mul_nonneg (mul_nonneg (div_nonneg (by norm_num) (sq_nonneg _))
        (pow_nonneg F.rho_pos.le _)) hN0) ?_
      exact_mod_cast (show 1 ≤ 2 * P by omega)
    exact le_trans h2 (mul_le_mul_of_nonneg_right hPsmall hN0)
  have h3 : 6 * (N : ℝ) * (1 / (T p (m + 1) : ℝ)) / r ≤ η / 2 * N := by
    refine le_trans (Family.tail N m) ?_
    have h4 := hk0 m (by omega)
    have h5 : ((p : ℝ)⁻¹) ^ (2 * m + 1) ≤ ((p : ℝ)⁻¹) ^ m :=
      pow_le_pow_of_le_one (inv_nonneg.mpr hp0r.le) (inv_lt_one_of_one_lt₀ hp1).le (by omega)
    have h6 : 6 / r * ((p : ℝ)⁻¹) ^ (2 * m + 1) ≤ η / 2 :=
      le_trans (mul_le_mul_of_nonneg_left h5 (div_nonneg (by norm_num) hr0.le)) h4
    have := mul_le_mul_of_nonneg_right h6 hN0
    have e2 : 6 / r * (N : ℝ) * ((p : ℝ)⁻¹) ^ (2 * m + 1)
        = 6 / r * ((p : ℝ)⁻¹) ^ (2 * m + 1) * N := by ring
    linarith
  linarith

/-- **Moduli up to `p^(c N^2 / log N)`**: every class gets its share, uniformly. -/
theorem pointwise_limit {r s0 ρ : ℝ} {p : ℕ} {Θ : (ℕ → ℝ) → Prop}
    (F : Family r s0 ρ p Θ) (c : ℝ) (hc0 : 0 < c) (hc : c < log (1 / ρ)) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ θ, Θ θ → ∀ (q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ c * (N : ℝ) ^ 2 / log N → ∀ z : ZMod q,
        |(q : ℝ) * cls (ball θ r p N) q z / (ball θ r p N).card - 1| ≤ ε := by
  have hr0 := F.r_pos
  have hp1 := F.one_lt_p
  have hp0r : (0 : ℝ) < p := lt_trans one_pos hp1
  have hρ0 := F.rho_pos
  have hρ1 := F.rho_lt
  set lam := log (1 / ρ) with hlam
  have hlam0 : 0 < lam := log_pos (by rw [lt_div_iff₀ hρ0]; linarith [F.rho_lt])
  -- `γ` with `1/lam < γ < 1/c`
  set γ := (1 / lam + 1 / c) / 2 with hγ
  have hlt : 1 / lam < 1 / c := one_div_lt_one_div_of_lt hc0 hc
  have hγ0 : 0 < γ := by
    have : 0 < 1 / lam := one_div_pos.mpr hlam0
    rw [hγ]
    linarith
  have hγc : γ * c < 1 := by
    have h1 : γ < 1 / c := by
      rw [hγ]
      linarith
    rwa [lt_div_iff₀ hc0] at h1
  have hγl : 1 < γ * lam := by
    have h1 : 1 / lam < γ := by
      rw [hγ]
      linarith
    rwa [div_lt_iff₀ hlam0] at h1
  set η := √((1 - γ * c) / 2) with hη
  have hη0 : 0 < η := Real.sqrt_pos.mpr (by linarith)
  have hη2 : η ^ 2 = (1 - γ * c) / 2 := Real.sq_sqrt (by linarith)
  set A : ℝ := 40 / (r ^ 2 * ρ ^ 2) with hA
  have hA0 : 0 < A := div_pos (by norm_num) (mul_pos (pow_pos hr0 _) (pow_pos hρ0 _))
  -- the bound for the exponent
  set τ := min (1 / 2) (ε / 4) with hτ
  have hτ0 : 0 < τ := lt_min (by norm_num) (by linarith)
  obtain ⟨j0, hcount⟩ := F.count
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hβk : ∀ᶠ N : ℕ in atTop, 6 / r * ((N : ℝ) * ((p : ℝ)⁻¹) ^ ⌈η * (N : ℝ)⌉₊) ≤ τ := by
    -- `N p^(-η N) → 0`
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (η * log p)
      (mul_pos hη0 (log_pos hp1))).comp hcast
    have h2 := h.const_mul (6 / r)
    rw [mul_zero] at h2
    filter_upwards [h2.eventually_le_const hτ0] with N hN
    simp only [Function.comp, rpow_one] at hN
    refine le_trans (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      (div_nonneg (by norm_num) hr0.le)) hN
    rw [← rpow_natCast, rpow_def_of_pos (inv_pos.mpr hp0r), log_inv]
    refine exp_le_exp.mpr ?_
    have h3 := mul_le_mul_of_nonneg_left (Nat.le_ceil (η * (N : ℝ))) (log_pos hp1).le
    have e1 : -log p * (⌈η * (N : ℝ)⌉₊ : ℝ) = -(log p * (⌈η * (N : ℝ)⌉₊ : ℝ)) := by ring
    have e2 : -(η * log p) * (N : ℝ) = -(log p * (η * N)) := by ring
    linarith
  have hηN : Tendsto (fun N : ℕ => η * (N : ℝ)) atTop atTop := hcast.const_mul_atTop hη0
  have hlogN : Tendsto (fun N : ℕ => γ / 2 * log N) atTop atTop :=
    (tendsto_log_atTop.comp hcast).const_mul_atTop (by linarith)
  have hsmall : ∀ᶠ N : ℕ in atTop, log N ≤ η ^ 2 / (6 * γ) * N := by
    have hk : (0 : ℝ) < η ^ 2 / (6 * γ) := div_pos (pow_pos hη0 _) (by linarith)
    have h := (isLittleO_log_id_atTop.comp_tendsto hcast).bound hk
    filter_upwards [h, eventually_ge_atTop 1] with N hN h1
    simp only [Function.comp, id, Real.norm_eq_abs] at hN
    rw [Nat.abs_cast] at hN
    exact le_trans (le_abs_self _) hN
  have hdec : ∀ᶠ N : ℕ in atTop, A * exp (2 * lam) * (N : ℝ) ^ (-(γ * lam - 1)) ≤ τ := by
    have h := ((tendsto_rpow_neg_atTop (show 0 < γ * lam - 1 by linarith)).comp
      hcast).const_mul (A * exp (2 * lam))
    rw [mul_zero] at h
    exact h.eventually_le_const hτ0
  filter_upwards [eventually_ge_atTop 2, hηN.eventually_ge_atTop (j0 : ℝ),
    hlogN.eventually_ge_atTop 2, hsmall, hcast.eventually_ge_atTop ((4 * η + 2) / η ^ 2), hdec,
    hβk] with N hN2 hNη hNlog hNsmall hNbig hNdec hNβ θ hθ q _ hcop hq z
  have hNr : (2 : ℝ) ≤ N := by exact_mod_cast hN2
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0r : (0 : ℝ) < N := by linarith
  have hlog0 : 0 < log N := log_pos (by linarith)
  set m := ⌈η * (N : ℝ)⌉₊ with hm
  have hmge : η * N ≤ (m : ℝ) := Nat.le_ceil _
  have hmj : j0 ≤ m := by
    have h1 : (j0 : ℝ) ≤ m := le_trans hNη hmge
    exact_mod_cast h1
  -- `2 P` groups with `2 P ≤ γ log N`
  set P := ⌊γ / 2 * log N⌋₊ with hPdef
  have hP1 : 1 ≤ P := Nat.le_floor (by push_cast; linarith)
  have hPle : (P : ℝ) ≤ γ / 2 * log N := Nat.floor_le (by linarith)
  have hPge : γ / 2 * log N - 1 ≤ (P : ℝ) := by
    have h1 := Nat.lt_floor_add_one (γ / 2 * log N)
    rw [← hPdef] at h1
    linarith
  obtain ⟨L, hL1, hqL, hLle⟩ := moduli_length p q F.two_le
  have hroom : m ^ 2 + 2 * P * (L + 2 * N) ≤ N ^ 2 := by
    have hmle : (m : ℝ) ≤ η * N + 1 :=
      (Nat.ceil_lt_add_one (mul_nonneg hη0.le hN0r.le)).le
    have h1 : (m : ℝ) ^ 2 ≤ (η * N + 1) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) hmle 2
    have hLN : (L : ℝ) + 2 * N ≤ c * (N : ℝ) ^ 2 / log N + (2 * N + 1) := by linarith
    have h2 : 2 * (P : ℝ) * ((L : ℝ) + 2 * N)
        ≤ γ * log N * (c * (N : ℝ) ^ 2 / log N + (2 * N + 1)) :=
      mul_le_mul (by linarith) hLN (by positivity) (mul_nonneg hγ0.le hlog0.le)
    have h3 : γ * log N * (c * (N : ℝ) ^ 2 / log N + (2 * N + 1))
        = γ * c * (N : ℝ) ^ 2 + γ * log N * (2 * N + 1) := by
      have : log N ≠ 0 := hlog0.ne'
      field_simp
    have h4 : γ * log N * (2 * N + 1) ≤ η ^ 2 * (N : ℝ) ^ 2 / 2 := by
      have h5 : γ * log N ≤ η ^ 2 * N / 6 := by
        have h6 := mul_le_mul_of_nonneg_left hNsmall hγ0.le
        have e1 : γ * (η ^ 2 / (6 * γ) * N) = η ^ 2 * N / 6 := by
          have : γ ≠ 0 := hγ0.ne'
          field_simp
        linarith
      have h7 := mul_le_mul h5 (show (2 : ℝ) * N + 1 ≤ 3 * N by linarith) (by linarith)
        (by positivity)
      have e1 : η ^ 2 * (N : ℝ) / 6 * (3 * N) = η ^ 2 * (N : ℝ) ^ 2 / 2 := by ring
      linarith
    have h8 : 2 * η * N + 1 ≤ η ^ 2 * (N : ℝ) ^ 2 / 2 := by
      have h9 : 4 * η + 2 ≤ η ^ 2 * N := by
        rw [div_le_iff₀ (pow_pos hη0 _)] at hNbig
        linarith
      have h10 := mul_le_mul_of_nonneg_right h9 hN0r.le
      have e1 : η ^ 2 * (N : ℝ) * N = η ^ 2 * (N : ℝ) ^ 2 := by ring
      linarith
    have e1 : (η * (N : ℝ) + 1) ^ 2 = η ^ 2 * (N : ℝ) ^ 2 + 2 * η * N + 1 := by ring
    have e2 : η ^ 2 * (N : ℝ) ^ 2 + η ^ 2 * (N : ℝ) ^ 2 + γ * c * (N : ℝ) ^ 2 = (N : ℝ) ^ 2 := by
      have e3 : γ * c = 1 - 2 * η ^ 2 := by linarith
      rw [e3]
      ring
    have h11 : (m : ℝ) ^ 2 + 2 * (P : ℝ) * ((L : ℝ) + 2 * N) ≤ (N : ℝ) ^ 2 := by linarith
    exact_mod_cast h11
  have h := hcount θ hθ N m L P q hcop hmj hL1 hqL hP1 hroom z
  have hPr : (1 : ℝ) ≤ ((2 * P : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * P by omega)
  have harg : 40 * ρ ^ (2 * P - 2) / r ^ 2 * N / (2 * P : ℕ) ≤ τ := by
    set κ := 40 * ρ ^ (2 * P - 2) / r ^ 2 with hκ
    have hκ0 : 0 ≤ κ := div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hρ0.le _)) (sq_nonneg _)
    have h1 : κ * N / (2 * P : ℕ) ≤ κ * N := div_le_self (mul_nonneg hκ0 hN0r.le) hPr
    have hkap : κ ≤ A * (exp (2 * lam) * (N : ℝ) ^ (-(γ * lam))) := by
      have e1 : κ = A * ρ ^ (2 * P) := by
        have e2 : 2 * P = (2 * P - 2) + 2 := by omega
        have a1 : r ≠ 0 := hr0.ne'
        have a2 : ρ ≠ 0 := hρ0.ne'
        rw [hκ, hA]
        conv_rhs => rw [e2, pow_add]
        field_simp
      rw [e1, rho_pow ρ hρ0, ← hlam, rpow_def_of_pos hN0r, ← exp_add]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA0.le
      have h2 := mul_le_mul_of_nonneg_right hPge (show 0 ≤ 2 * lam by linarith)
      have e3 : (γ / 2 * log N - 1) * (2 * lam) = log N * (γ * lam) - 2 * lam := by ring
      have e4 : log N * -(γ * lam) = -(log N * (γ * lam)) := by ring
      push_cast
      linarith
    have h2 := mul_le_mul_of_nonneg_right hkap hN0r.le
    have e5 : A * (exp (2 * lam) * (N : ℝ) ^ (-(γ * lam))) * N
        = A * exp (2 * lam) * (N : ℝ) ^ (-(γ * lam - 1)) := by
      have e6 : (N : ℝ) ^ (-(γ * lam - 1)) = (N : ℝ) ^ (-(γ * lam)) * N := by
        rw [show -(γ * lam - 1) = -(γ * lam) + 1 by ring, rpow_add hN0r, rpow_one]
      rw [e6]
      ring
    linarith
  have htail : 6 * (N : ℝ) * (1 / (T p (m + 1) : ℝ)) / r ≤ τ := by
    refine le_trans (Family.tail N m) (le_trans ?_ hNβ)
    have h5 : ((p : ℝ)⁻¹) ^ (2 * m + 1) ≤ ((p : ℝ)⁻¹) ^ m :=
      pow_le_pow_of_le_one (inv_nonneg.mpr hp0r.le) (inv_lt_one_of_one_lt₀ hp1).le (by omega)
    have h6 := mul_le_mul_of_nonneg_left h5
      (mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 6) hr0.le) hN0r.le)
    refine le_trans h6 (le_of_eq (by ring))
  refine le_trans h ?_
  have h1 : exp (40 * ρ ^ (2 * P - 2) / r ^ 2 * N / (2 * P : ℕ)
      + 6 * N * (1 / (T p (m + 1) : ℝ)) / r) ≤ exp (2 * τ) := exp_le_exp.mpr (by linarith)
  have h2 : 2 * τ ≤ 1 := by
    have : τ ≤ 1 / 2 := min_le_left _ _
    linarith
  have h3 := abs_exp_sub_one_le (x := 2 * τ) (abs_le.mpr ⟨by linarith, h2⟩)
  rw [abs_of_pos (by linarith : 0 < 2 * τ)] at h3
  have h4 := le_abs_self (exp (2 * τ) - 1)
  have h5 : τ ≤ ε / 4 := min_le_right _ _
  linarith

set_option maxHeartbeats 1000000 in
/-- **A power saving in the length gives a stretched exponential rate in every class.** -/
theorem pointwise_power {r s0 ρ : ℝ} {p : ℕ} {Θ : (ℕ → ℝ) → Prop}
    (F : Family r s0 ρ p Θ) (δ C : ℝ) (hδ : 0 < δ) (hδ1 : δ ≤ 1) (hC : 0 < C) :
    ∃ C' c' : ℝ, 0 < C' ∧ 0 < c' ∧ ∀ θ, Θ θ → ∀ (N q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ C * (N : ℝ) ^ (2 - δ) → ∀ z : ZMod q,
        |(q : ℝ) * cls (ball θ r p N) q z / (ball θ r p N).card - 1|
          ≤ C' * exp (-c' * (N : ℝ) ^ δ) := by
  have hr0 := F.r_pos
  have hp1 := F.one_lt_p
  have hp0r : (0 : ℝ) < p := lt_trans one_pos hp1
  have hρ0 := F.rho_pos
  set lam := log (1 / ρ) with hlam
  have hlam0 : 0 < lam := log_pos (by rw [lt_div_iff₀ hρ0]; linarith [F.rho_lt])
  set D := C + 3 with hD
  have hD0 : 0 < D := by linarith
  set c1 := lam / (4 * D) with hc1
  have hc10 : 0 < c1 := div_pos hlam0 (by linarith)
  set A : ℝ := 40 / (r ^ 2 * ρ ^ 2) with hA
  have hA0 : 0 < A := div_pos (by norm_num) (mul_pos (pow_pos hr0 _) (pow_pos hρ0 _))
  set c' := min (c1 / 2) (log p / 2) with hc'
  have hc'0 : 0 < c' := lt_min (by linarith) (by linarith [log_pos hp1])
  set Y := A + 6 / r with hY
  have hY0 : 0 < Y := add_pos hA0 (div_pos (by norm_num) hr0)
  obtain ⟨j0, hcount⟩ := F.count
  have hcast : Tendsto (fun N : ℕ => (N : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun N : ℕ => (N : ℝ) ^ δ) atTop atTop :=
    (tendsto_rpow_atTop hδ).comp tendsto_natCast_atTop_atTop
  have h3 : ∀ᶠ N : ℕ in atTop, (N : ℝ) * exp (-(c1 / 2) * (N : ℝ) ^ δ) ≤ 1 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (1 / δ) (c1 / 2)
      (by linarith)).comp hpow
    filter_upwards [h.eventually_le_const one_pos] with N hN
    have e1 : ((N : ℝ) ^ δ) ^ (1 / δ) = N := by
      rw [← rpow_mul (Nat.cast_nonneg N), mul_one_div_cancel hδ.ne', rpow_one]
    simpa only [Function.comp, e1] using hN
  have h4 : ∀ᶠ N : ℕ in atTop, Y * exp (-c' * (N : ℝ) ^ δ) ≤ 1 := by
    have h := tendsto_exp_neg_atTop_nhds_zero.comp (hpow.const_mul_atTop hc'0)
    filter_upwards [h.eventually_le_const (one_div_pos.mpr hY0)] with N hN
    simp only [Function.comp] at hN
    rw [le_div_iff₀ hY0, mul_comm, ← neg_mul] at hN
    exact hN
  have h5 : ∀ᶠ N : ℕ in atTop, (N : ℝ) * exp (-(log p / 2) * (N : ℝ)) ≤ 1 := by
    have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 1 (log p / 2)
      (by linarith [log_pos hp1])).comp hcast
    filter_upwards [h.eventually_le_const one_pos] with N hN
    simpa only [Function.comp, rpow_one] using hN
  obtain ⟨N0, hN0⟩ := eventually_atTop.mp ((eventually_ge_atTop (max (2 * j0) 4)).and
    ((hpow.eventually_ge_atTop (8 * D)).and (h3.and (h4.and h5))))
  set B : ℝ := (p : ℝ) ^ (C * (N0 : ℝ) ^ 2) + 1 with hB
  set C2 : ℝ := B * exp (c' * (N0 : ℝ) ^ δ) with hC2
  have hB0 : 0 < B := add_pos (rpow_pos_of_pos hp0r _) one_pos
  refine ⟨max (2 * Y) C2, c', lt_max_of_lt_left (by linarith), hc'0,
    fun θ hθ N q _ hcop hq z => ?_⟩
  have hqr : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  rcases lt_or_ge N N0 with hsmall | hbig
  · have hne := F.nonempty θ hθ N
    have hAc : (0 : ℝ) < (ball θ r p N).card := by exact_mod_cast hne.card_pos
    have hV : |(q : ℝ) * cls (ball θ r p N) q z / (ball θ r p N).card - 1| ≤ q + 1 := by
      have h1 : (cls (ball θ r p N) q z : ℝ) ≤ (ball θ r p N).card := by
        unfold cls
        exact_mod_cast card_filter_le _ _
      have h2 : (q : ℝ) * cls (ball θ r p N) q z / (ball θ r p N).card ≤ q := by
        rw [div_le_iff₀ hAc]
        exact mul_le_mul_of_nonneg_left h1 hqr.le
      have h6 : 0 ≤ (q : ℝ) * cls (ball θ r p N) q z / (ball θ r p N).card :=
        div_nonneg (mul_nonneg hqr.le (Nat.cast_nonneg _)) hAc.le
      rw [abs_le]
      constructor <;> linarith
    have hqB : (q : ℝ) + 1 ≤ B := by
      have h1 : logb p q ≤ C * (N0 : ℝ) ^ 2 := by
        refine le_trans hq (mul_le_mul_of_nonneg_left ?_ hC.le)
        rcases Nat.eq_zero_or_pos N with h | h
        · rw [h, Nat.cast_zero, zero_rpow (by linarith : (2 : ℝ) - δ ≠ 0)]
          positivity
        have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast h
        have h2 := rpow_le_rpow_of_exponent_le hN1 (show 2 - δ ≤ ((2 : ℕ) : ℝ) by
          push_cast
          linarith)
        rw [rpow_natCast] at h2
        exact le_trans h2 (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hsmall.le) 2)
      have h3' := rpow_le_rpow_of_exponent_le hp1.le h1
      rw [rpow_logb hp0r hp1.ne' hqr] at h3'
      rw [hB]
      linarith
    have h7 : 1 ≤ exp (c' * (N0 : ℝ) ^ δ) * exp (-c' * (N : ℝ) ^ δ) := by
      rw [← exp_add]
      refine one_le_exp ?_
      have h1 : (N : ℝ) ^ δ ≤ (N0 : ℝ) ^ δ :=
        rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast hsmall.le) hδ.le
      have := mul_le_mul_of_nonneg_left h1 hc'0.le
      linarith
    refine le_trans hV (le_trans hqB ?_)
    have h8 := mul_le_mul_of_nonneg_left h7 hB0.le
    have e1 : B * (exp (c' * (N0 : ℝ) ^ δ) * exp (-c' * (N : ℝ) ^ δ))
        = C2 * exp (-c' * (N : ℝ) ^ δ) := by
      rw [hC2]
      ring
    have h9 := mul_le_mul_of_nonneg_right (le_max_right (2 * Y) C2) (exp_pos (-c' * (N : ℝ) ^ δ)).le
    linarith
  obtain ⟨hNa, hNb, hNc, hNd, hNe⟩ := hN0 N hbig
  have hN4 : 4 ≤ N := le_trans (le_max_right _ _) hNa
  have hNj : 2 * j0 ≤ N := le_trans (le_max_left _ _) hNa
  have hNr : (4 : ℝ) ≤ N := by exact_mod_cast hN4
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0r : (0 : ℝ) < N := by linarith
  set m := (N + 1) / 2 with hm
  set y := (N : ℝ) ^ δ with hy
  have hy0 : 0 ≤ y := rpow_nonneg hN0r.le _
  set P := ⌊y / (4 * D)⌋₊ with hPdef
  have h4D : 0 < 4 * D := by linarith
  have hyD : 2 ≤ y / (4 * D) := by
    rw [le_div_iff₀ h4D]
    linarith
  have hP1 : 1 ≤ P := Nat.le_floor (by push_cast; linarith)
  have hPle : (P : ℝ) ≤ y / (4 * D) := Nat.floor_le (by linarith)
  have hPge : y / (8 * D) ≤ (P : ℝ) := by
    have h1 := Nat.lt_floor_add_one (y / (4 * D))
    rw [← hPdef] at h1
    have e1 : y / (8 * D) = y / (4 * D) / 2 := by
      field_simp
      ring
    rw [e1]
    linarith
  obtain ⟨L, hL1, hqL, hLle⟩ := moduli_length p q F.two_le
  have hz : (N : ℝ) ≤ (N : ℝ) ^ (2 - δ) := by
    have h := rpow_le_rpow_of_exponent_le hN1 (show (1 : ℝ) ≤ 2 - δ by linarith)
    rwa [rpow_one] at h
  have hLN : (L : ℝ) + 2 * N ≤ D * (N : ℝ) ^ (2 - δ) := by
    have e1 : D * (N : ℝ) ^ (2 - δ) = C * (N : ℝ) ^ (2 - δ) + 3 * (N : ℝ) ^ (2 - δ) := by
      rw [hD]
      ring
    linarith
  have hroom : m ^ 2 + 2 * P * (L + 2 * N) ≤ N ^ 2 := by
    have hmr : (m : ℝ) ≤ 5 * N / 8 := by
      have h1 : 2 * m ≤ N + 1 := by omega
      have h2 : 2 * (m : ℝ) ≤ N + 1 := by exact_mod_cast h1
      linarith
    have h1 : (m : ℝ) ^ 2 ≤ (N : ℝ) ^ 2 / 2 := by
      have := pow_le_pow_left₀ (Nat.cast_nonneg m) hmr 2
      nlinarith
    have h2 : 2 * (P : ℝ) * ((L : ℝ) + 2 * N) ≤ 2 * (y / (4 * D)) * (D * (N : ℝ) ^ (2 - δ)) :=
      mul_le_mul (by linarith) hLN (by positivity) (by linarith)
    have h5' : y * (N : ℝ) ^ (2 - δ) = (N : ℝ) ^ 2 := by
      rw [hy, ← rpow_add hN0r, show δ + (2 - δ) = ((2 : ℕ) : ℝ) by push_cast; ring, rpow_natCast]
    have h6 : 2 * (y / (4 * D)) * (D * (N : ℝ) ^ (2 - δ)) = (N : ℝ) ^ 2 / 2 := by
      rw [← h5']
      have : D ≠ 0 := hD0.ne'
      field_simp
      ring
    have h7 : (m : ℝ) ^ 2 + 2 * (P : ℝ) * ((L : ℝ) + 2 * N) ≤ (N : ℝ) ^ 2 := by linarith
    exact_mod_cast h7
  have h := hcount θ hθ N m L P q hcop (by omega) hL1 hqL hP1 hroom z
  have hPr : (1 : ℝ) ≤ ((2 * P : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ 2 * P by omega)
  have harg : 40 * ρ ^ (2 * P - 2) / r ^ 2 * N / (2 * P : ℕ) ≤ A * exp (-c' * y) := by
    set κ := 40 * ρ ^ (2 * P - 2) / r ^ 2 with hκ
    have hκ0 : 0 ≤ κ := div_nonneg (mul_nonneg (by norm_num) (pow_nonneg hρ0.le _)) (sq_nonneg _)
    have h1 : κ * N / (2 * P : ℕ) ≤ κ * N := div_le_self (mul_nonneg hκ0 hN0r.le) hPr
    have hkap : κ ≤ A * exp (-c1 * y) := by
      have e1 : κ = A * ρ ^ (2 * P) := by
        have e2 : 2 * P = (2 * P - 2) + 2 := by omega
        have a1 : r ≠ 0 := hr0.ne'
        have a2 : ρ ≠ 0 := hρ0.ne'
        rw [hκ, hA]
        conv_rhs => rw [e2, pow_add]
        field_simp
      rw [e1, rho_pow ρ hρ0, ← hlam]
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA0.le
      have h2 := mul_le_mul_of_nonneg_right hPge (show 0 ≤ 2 * lam by linarith)
      have e3 : y / (8 * D) * (2 * lam) = c1 * y := by
        rw [hc1]
        field_simp
        ring
      push_cast
      linarith
    have h2 := mul_le_mul_of_nonneg_right hkap hN0r.le
    set x := A * exp (-(c1 / 2) * y) with hx
    have hx0 : 0 ≤ x := mul_nonneg hA0.le (exp_pos _).le
    have e4 : A * exp (-c1 * y) * N = x * ((N : ℝ) * exp (-(c1 / 2) * y)) := by
      have e5 : exp (-c1 * y) = exp (-(c1 / 2) * y) * exp (-(c1 / 2) * y) := by
        rw [← exp_add]
        congr 1
        ring
      rw [e5, hx]
      ring
    have h6 : x * ((N : ℝ) * exp (-(c1 / 2) * y)) ≤ x := mul_le_of_le_one_right hx0 hNc
    have h7 : x ≤ A * exp (-c' * y) := by
      refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) hA0.le
      have := mul_le_mul_of_nonneg_right (min_le_left (c1 / 2) (log p / 2)) hy0
      rw [← hc'] at this
      linarith
    linarith
  have htail : 6 * (N : ℝ) * (1 / (T p (m + 1) : ℝ)) / r ≤ 6 / r * exp (-c' * y) := by
    refine le_trans (Family.tail N m) ?_
    have h1 : (p : ℝ)⁻¹ ^ (2 * m + 1) ≤ (p : ℝ)⁻¹ ^ N :=
      pow_le_pow_of_le_one (inv_nonneg.mpr hp0r.le) (inv_lt_one_of_one_lt₀ hp1).le (by omega)
    have h2 : (p : ℝ)⁻¹ ^ N = exp (-(log p / 2) * N) * exp (-(log p / 2) * N) := by
      rw [rho_pow _ (inv_pos.mpr hp0r), one_div, inv_inv, ← exp_add]
      congr 1
      ring
    have h6 : (N : ℝ) * (p : ℝ)⁻¹ ^ (2 * m + 1) ≤ exp (-(log p / 2) * N) := by
      refine le_trans (mul_le_mul_of_nonneg_left h1 hN0r.le) ?_
      rw [h2, ← mul_assoc]
      exact mul_le_of_le_one_left (exp_pos _).le hNe
    have hyN : y ≤ N := by
      have h' := rpow_le_rpow_of_exponent_le hN1 hδ1
      rwa [rpow_one] at h'
    have h7 : exp (-(log p / 2) * N) ≤ exp (-c' * y) := by
      refine exp_le_exp.mpr ?_
      have h8 := mul_le_mul (min_le_right (c1 / 2) (log p / 2)) hyN hy0
        (by linarith [log_pos hp1] : 0 ≤ log p / 2)
      rw [← hc'] at h8
      linarith
    have h9 := mul_le_mul_of_nonneg_left (le_trans h6 h7)
      (div_nonneg (by norm_num : (0 : ℝ) ≤ 6) hr0.le)
    refine le_trans (le_of_eq (by ring)) h9
  set w := Y * exp (-c' * y) with hw
  have hw0 : 0 ≤ w := mul_nonneg hY0.le (exp_pos _).le
  have hsum : 40 * ρ ^ (2 * P - 2) / r ^ 2 * N / (2 * P : ℕ)
      + 6 * N * (1 / (T p (m + 1) : ℝ)) / r ≤ w := by
    have e1 : w = A * exp (-c' * y) + 6 / r * exp (-c' * y) := by
      rw [hw, hY]
      ring
    linarith
  refine le_trans h ?_
  have h1 := exp_le_exp.mpr hsum
  have h2 := abs_exp_sub_one_le (x := w) (abs_le.mpr ⟨by linarith, hNd⟩)
  rw [abs_of_nonneg hw0] at h2
  have h6 := le_abs_self (exp w - 1)
  have h7 := mul_le_mul_of_nonneg_right (le_max_left (2 * Y) C2) (exp_pos (-c' * y)).le
  have e8 : 2 * Y * exp (-c' * y) = 2 * w := by
    rw [hw]
    ring
  linarith

/-! ### Sets of classes -/

/-- if every class of `S` has its share up to the relative error `ε`, then so has `S` -/
lemma set_count (F : Finset ℕ) (q : ℕ) [NeZero q] (S : Finset (ZMod q)) (ε : ℝ)
    (h : ∀ z ∈ S, |(q : ℝ) * cls F q z / F.card - 1| ≤ ε) :
    |(q : ℝ) * (F.filter (fun x : ℕ => (x : ZMod q) ∈ S)).card / F.card - S.card|
      ≤ ε * S.card := by
  have h1 : (F.filter (fun x : ℕ => (x : ZMod q) ∈ S)).card = ∑ z ∈ S, cls F q z := by
    have hm : Set.MapsTo (fun x : ℕ => (x : ZMod q))
        (F.filter (fun x : ℕ => (x : ZMod q) ∈ S) : Set ℕ) (S : Set (ZMod q)) := by
      intro x hx
      exact (mem_filter.mp (mem_coe.mp hx)).2
    refine (card_eq_sum_card_fiberwise hm).trans (sum_congr rfl (fun z hz => ?_))
    unfold cls
    congr 1
    ext x
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1', _⟩, h2'⟩
      exact ⟨h1', h2'⟩
    · rintro ⟨h1', h2'⟩
      exact ⟨⟨h1', h2' ▸ hz⟩, h2'⟩
  have h2 : (q : ℝ) * (F.filter (fun x : ℕ => (x : ZMod q) ∈ S)).card / F.card - S.card
      = ∑ z ∈ S, ((q : ℝ) * cls F q z / F.card - 1) := by
    rw [h1, sum_sub_distrib, sum_const, nsmul_eq_mul, mul_one, ← sum_div, ← mul_sum, Nat.cast_sum]
  rw [h2]
  refine le_trans (abs_sum_le_sum_abs _ _) (le_trans (sum_le_sum h) (le_of_eq ?_))
  rw [sum_const, nsmul_eq_mul, mul_comm]

/-! ### The two families -/

lemma family_zero (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) :
    Family r (r / 2) ((1 + cos (π * r / 8)) / 2) p (fun θ => θ = fun _ => 0) := by
  have hρ := (block_zero (r / 2) p hp (by linarith) (by linarith)).toParams
  have e1 : π * (r / 2) / 4 = π * r / 8 := by ring
  rw [e1] at hρ
  refine ⟨hp, by linarith, by linarith, hr, hρ.rho_pos, hρ.rho_lt, ?_, ?_⟩
  · intro θ hθ n
    subst hθ
    exact ⟨0, zero_mem_ball r p (by omega) hr0 n⟩
  · intro θ hθ s hs0 hs j hj x hx
    subst hθ
    have hs' : 0 < s := lt_of_lt_of_le (by linarith) hs0
    refine le_trans ((block_zero s p hp hs' hs).factor j hj x hx) ?_
    have h1 : cos (π * s / 4) ≤ cos (π * r / 8) := by
      refine cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos]) ?_
      have h2 : r / 8 ≤ s / 4 := by linarith
      have := mul_le_mul_of_nonneg_left h2 pi_pos.le
      linarith
    linarith

lemma family_targets (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr : r < 1 / 2) (hrp : 1 < 2 * r * p) :
    ∃ s0 ρ : ℝ, Family r s0 ρ p (fun _ => True) := by
  have hpr : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
  have h2p : (0 : ℝ) < 2 * p := by linarith
  set s1 : ℝ := 1 / (2 * p) with hs1
  have hs10 : 0 < s1 := one_div_pos.mpr h2p
  have hs1r : s1 < r := by
    rw [hs1, div_lt_iff₀ h2p]
    linarith
  have hr0 : 0 < r := lt_trans hs10 hs1r
  set s0 := (r + s1) / 2 with hs0
  have hs0r : s0 < r := by
    rw [hs0]
    linarith
  have hs0s : s1 < s0 := by
    rw [hs0]
    linarith
  have h1s0 : 1 < 2 * s0 * p := by
    have h1 := mul_lt_mul_of_pos_right hs0s h2p
    have e1 : s1 * (2 * p) = 1 := by
      rw [hs1]
      field_simp
    linarith
  have hs00 : 0 < s0 := lt_trans hs10 hs0s
  have hρ := (block_targets (fun _ => 0) s0 p hp (lt_trans hs0r hr) h1s0).toParams
  refine ⟨s0, (1 + cos (π * s0 / 8)) / 2, hp, hs00, hs0r, hr, hρ.rho_pos, hρ.rho_lt, ?_, ?_⟩
  · intro θ _ n
    exact ball_nonempty θ r p (by omega) hr hrp n
  · intro θ _ s hs hs2 j hj x hx
    have h1s : 1 < 2 * s * p := by
      have := mul_le_mul_of_nonneg_right hs (by linarith : (0 : ℝ) ≤ 2 * p)
      nlinarith
    refine le_trans ((block_targets θ s p hp hs2 h1s).factor j hj x hx) ?_
    have h2 : cos (π * s / 8) ≤ cos (π * s0 / 8) := by
      refine cos_le_cos_of_nonneg_of_le_pi (by positivity) (by nlinarith [pi_pos]) ?_
      have := mul_le_mul_of_nonneg_left hs pi_pos.le
      linarith
    linarith

/-- targets `0`, every `0 < r < 1/2`: there is `c > 0` such that every class of the ball gets its
share modulo every `q ≤ p^(c N^2 / log N)` prime to `p` -/
theorem pointwise_zero (r : ℝ) (p : ℕ) (hp : 2 ≤ p) (hr0 : 0 < r) (hr : r < 1 / 2) :
    ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ (q : ℕ) [NeZero q], Nat.Coprime p q →
      logb p q ≤ c * (N : ℝ) ^ 2 / log N → ∀ z : ZMod q,
        |(q : ℝ) * cls (ball (fun _ => 0) r p N) q z / (ball (fun _ => 0) r p N).card - 1| ≤ ε := by
  have F := family_zero r p hp hr0 hr
  set ρ := (1 + cos (π * r / 8)) / 2 with hρ
  have hlam : 0 < log (1 / ρ) := by
    refine log_pos ?_
    rw [lt_div_iff₀ F.rho_pos]
    linarith [F.rho_lt]
  refine ⟨log (1 / ρ) / 2, by linarith, fun ε hε => ?_⟩
  have h := pointwise_limit F (log (1 / ρ) / 2) (by linarith) (by linarith) ε hε
  filter_upwards [h] with N hN q _ hcop hq z
  exact hN _ rfl q hcop hq z

end ThreePrimesPointwiseM66
