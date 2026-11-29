import LeanCheck.ThreePrimesLossM26

/-!
# The loss: every factor (diagonal density for three bases, Section 6.5), second part

* `Phi_le`: Lemma 6.5 (b) for the later periods;
* `step_bound`: the cases (0)-(4) of the proof of Theorem 6.17;
* `loss_theorem` (Theorem 6.17) and `realised_count` (Corollary 6.18);
* `count_relation`: the counting relation.
-/

namespace ThreePrimesStepM27

open Real Filter Finset
open ThreePrimesCountsM18 (Logs)
open ThreePrimesKernelsM22
open ThreePrimesShiftsM23 (qq Buffered qq_ge qq_dvd khat)
open ThreePrimesSupportM24 (MM Qmax V0 KP mkKer V0_eq_Vf support_theorem)
open ThreePrimesWindowsM25
open ThreePrimesLossM26

/-! ### Distances on the large group -/

lemma dist0_int {N : ℕ} [NeZero N] (m : ℤ) (h : 2 * |m| < N) :
    dist0 (m : ZMod N) = |(m : ℝ)| / N := by
  have h1 : (m : ZMod N).valMinAbs = m := by
    rw [ZMod.valMinAbs_spec]
    refine ⟨rfl, ?_⟩
    rw [Set.mem_Ioc]
    have h2 := le_abs_self m
    have h3 := neg_abs_le m
    constructor <;> omega
  unfold dist0
  rw [h1, Nat.cast_natAbs, Int.cast_abs]

lemma emb_eq {q N : ℕ} [NeZero q] [NeZero N] (hq : q ∣ N) (r : ZMod q) :
    emb q N r = ((((N / q : ℕ) : ℤ) * r.valMinAbs : ℤ) : ZMod N) := by
  obtain ⟨m, hm⟩ := hq
  have hq0 : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hdiv : N / q = m := by rw [hm, Nat.mul_div_cancel_left m hq0]
  have h1 : (q : ℤ) ∣ (r.val : ℤ) - r.valMinAbs := by
    refine (ZMod.intCast_eq_intCast_iff_dvd_sub r.valMinAbs r.val q).1 ?_
    rw [ZMod.coe_valMinAbs, Int.cast_natCast, ZMod.natCast_zmod_val]
  unfold emb
  rw [hdiv, ← Int.cast_natCast (R := ZMod N) (m * r.val), ZMod.intCast_eq_intCast_iff_dvd_sub]
  obtain ⟨k, hk⟩ := h1
  refine ⟨-k, ?_⟩
  have hN : (N : ℤ) = q * m := by exact_mod_cast hm
  rw [hN]
  push_cast
  linear_combination (-(m : ℤ)) * hk

lemma dist_sum3 {N q1 q2 q3 : ℕ} [NeZero N] [NeZero q1] [NeZero q2] [NeZero q3]
    (h1 : q1 ∣ N) (h2 : q2 ∣ N) (h3 : q3 ∣ N) (a b c : ℤ)
    (hv : |(a : ℝ) / q1 + b / q2 + c / q3| < 1 / 2) :
    dist0 ((((N / q1 : ℕ) : ℤ) * a + ((N / q2 : ℕ) : ℤ) * b + ((N / q3 : ℕ) : ℤ) * c : ℤ) : ZMod N)
      = |(a : ℝ) / q1 + b / q2 + c / q3| := by
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  set m : ℤ := ((N / q1 : ℕ) : ℤ) * a + ((N / q2 : ℕ) : ℤ) * b + ((N / q3 : ℕ) : ℤ) * c with hm
  have hd : ∀ q : ℕ, q ∣ N → q ≠ 0 → (((N / q : ℕ)) : ℝ) = (N : ℝ) / q :=
    fun q hq h0 => Nat.cast_div hq (by exact_mod_cast h0)
  have e : (m : ℝ) = (N : ℝ) * ((a : ℝ) / q1 + b / q2 + c / q3) := by
    rw [hm]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
    rw [hd q1 h1 (NeZero.ne q1), hd q2 h2 (NeZero.ne q2), hd q3 h3 (NeZero.ne q3)]
    ring
  have h4 : |(m : ℝ)| = (N : ℝ) * |(a : ℝ) / q1 + b / q2 + c / q3| := by
    rw [e, abs_mul, abs_of_pos hN]
  have h5 : 2 * |m| < (N : ℤ) := by
    have h6 : 2 * |(m : ℝ)| < (N : ℝ) := by
      rw [h4]
      have := mul_lt_mul_of_pos_left hv hN
      linarith
    exact_mod_cast h6
  rw [dist0_int m h5, h4]
  field_simp

/-! ### Elementary sums -/

lemma sum2_le {α γ : Type*} [Fintype α] [Fintype γ] (I : Finset α) (k : α → ℝ) (k' : γ → ℝ)
    (hk : ∀ r, 0 ≤ k r) (hk' : ∀ s, 0 ≤ k' s) (p : α → Prop) (q : γ → Prop) [DecidablePred p]
    [DecidablePred q] {Φ : ℝ} (hΦ : 0 ≤ Φ) (h : α → γ → ℝ)
    (hh : ∀ r ∈ I, ∀ s, h r s ≤ (if p r then 1 else 0) + (if q s then 1 else 0) + Φ) :
    ∑ r ∈ I, k r * ∑ s, k' s * h r s
      ≤ (∑ r, if p r then k r else 0) * (∑ s, k' s)
        + (∑ r, k r) * (∑ s, if q s then k' s else 0) + Φ * (∑ r, k r) * (∑ s, k' s) := by
  set G : α → γ → ℝ := fun r s => (if p r then k r else 0) * k' s
    + k r * (if q s then k' s else 0) + Φ * k r * k' s with hG
  have hG0 : ∀ r s, 0 ≤ G r s := by
    intro r s
    have h1 : 0 ≤ (if p r then k r else 0) := by split_ifs <;> [exact hk r; exact le_rfl]
    have h2 : 0 ≤ (if q s then k' s else 0) := by split_ifs <;> [exact hk' s; exact le_rfl]
    exact add_nonneg (add_nonneg (mul_nonneg h1 (hk' s)) (mul_nonneg (hk r) h2))
      (mul_nonneg (mul_nonneg hΦ (hk r)) (hk' s))
  have h1 : ∑ r ∈ I, k r * ∑ s, k' s * h r s ≤ ∑ r, ∑ s, G r s := by
    refine le_trans (sum_le_sum fun r hr => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ I) fun r _ _ => sum_nonneg fun s _ => hG0 r s)
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    have h2 := mul_le_mul_of_nonneg_left (hh r hr s) (mul_nonneg (hk r) (hk' s))
    rw [← mul_assoc]
    refine le_trans h2 (le_of_eq ?_)
    simp only [hG]
    split_ifs <;> ring
  refine le_trans h1 (le_of_eq ?_)
  simp only [hG, sum_add_distrib]
  congr 1
  · congr 1
    · rw [sum_mul_sum]
    · rw [sum_mul_sum]
  · rw [mul_assoc, sum_mul_sum, mul_sum]
    refine sum_congr rfl fun r _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun s _ => by ring

lemma sum3_eq {α γ δ : Type*} [Fintype α] [Fintype γ] [Fintype δ] (a : α → ℝ) (b : γ → ℝ)
    (c : δ → ℝ) : ∑ r, ∑ s, ∑ u, a r * b s * c u = (∑ r, a r) * (∑ s, b s) * (∑ u, c u) := by
  rw [sum_mul_sum, sum_mul]
  refine sum_congr rfl fun r _ => ?_
  rw [sum_mul]
  exact sum_congr rfl fun s _ => by rw [mul_sum]

lemma sum3_le {α γ δ : Type*} [Fintype α] [Fintype γ] [Fintype δ] (I : Finset α) (k : α → ℝ)
    (k' : γ → ℝ) (k'' : δ → ℝ) (hk : ∀ r, 0 ≤ k r) (hk' : ∀ s, 0 ≤ k' s) (hk'' : ∀ u, 0 ≤ k'' u)
    (p : α → Prop) (q : γ → Prop) (z : δ → Prop) (n : α → γ → δ → Prop) [DecidablePred p]
    [DecidablePred q] [DecidablePred z] [∀ r s, DecidablePred (n r s)] {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (h : α → γ → δ → ℝ)
    (hh : ∀ r ∈ I, ∀ s u, h r s u ≤ (if p r then 1 else 0) + (if q s then 1 else 0)
      + (if z u then 1 else 0) + Φ + (if n r s u then 1 else 0)) :
    ∑ r ∈ I, k r * ∑ s, k' s * ∑ u, k'' u * h r s u
      ≤ (∑ r, if p r then k r else 0) * (∑ s, k' s) * (∑ u, k'' u)
        + (∑ r, k r) * (∑ s, if q s then k' s else 0) * (∑ u, k'' u)
        + (∑ r, k r) * (∑ s, k' s) * (∑ u, if z u then k'' u else 0)
        + Φ * (∑ r, k r) * (∑ s, k' s) * (∑ u, k'' u)
        + ∑ r, ∑ s, ∑ u, (if n r s u then k r * k' s * k'' u else 0) := by
  set G : α → γ → δ → ℝ := fun r s u => (if p r then k r else 0) * k' s * k'' u
    + k r * (if q s then k' s else 0) * k'' u + k r * k' s * (if z u then k'' u else 0)
    + (Φ * k r) * k' s * k'' u + (if n r s u then k r * k' s * k'' u else 0) with hG
  have hG0 : ∀ r s u, 0 ≤ G r s u := by
    intro r s u
    have h1 : 0 ≤ (if p r then k r else 0) := by split_ifs <;> [exact hk r; exact le_rfl]
    have h2 : 0 ≤ (if q s then k' s else 0) := by split_ifs <;> [exact hk' s; exact le_rfl]
    have h3 : 0 ≤ (if z u then k'' u else 0) := by split_ifs <;> [exact hk'' u; exact le_rfl]
    have h4 : 0 ≤ (if n r s u then k r * k' s * k'' u else 0) := by
      split_ifs <;> [exact mul_nonneg (mul_nonneg (hk r) (hk' s)) (hk'' u); exact le_rfl]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg
      (mul_nonneg (mul_nonneg h1 (hk' s)) (hk'' u))
      (mul_nonneg (mul_nonneg (hk r) h2) (hk'' u)))
      (mul_nonneg (mul_nonneg (hk r) (hk' s)) h3))
      (mul_nonneg (mul_nonneg (mul_nonneg hΦ (hk r)) (hk' s)) (hk'' u))) h4
  have h1 : ∑ r ∈ I, k r * ∑ s, k' s * ∑ u, k'' u * h r s u ≤ ∑ r, ∑ s, ∑ u, G r s u := by
    refine le_trans (sum_le_sum fun r hr => ?_)
      (sum_le_sum_of_subset_of_nonneg (subset_univ I) fun r _ _ =>
        sum_nonneg fun s _ => sum_nonneg fun u _ => hG0 r s u)
    rw [mul_sum]
    refine sum_le_sum fun s _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_le_sum fun u _ => ?_
    have h2 := mul_le_mul_of_nonneg_left (hh r hr s u)
      (mul_nonneg (mul_nonneg (hk r) (hk' s)) (hk'' u))
    have e : k r * (k' s * (k'' u * h r s u)) = k r * k' s * k'' u * h r s u := by ring
    rw [e]
    refine le_trans h2 (le_of_eq ?_)
    simp only [hG]
    split_ifs <;> ring
  refine le_trans h1 (le_of_eq ?_)
  simp only [hG, sum_add_distrib]
  rw [sum3_eq (fun r => if p r then k r else 0) k' k'',
    sum3_eq k (fun s => if q s then k' s else 0) k'',
    sum3_eq k k' (fun u => if z u then k'' u else 0), sum3_eq (fun r => Φ * k r) k' k'',
    ← mul_sum]

lemma card_small (q : ℕ) [NeZero q] (M : ℕ) :
    ((univ : Finset (ZMod q)).filter (fun r => |r.valMinAbs| ≤ (M : ℤ))).card ≤ 2 * M + 1 := by
  have h : ((univ : Finset (ZMod q)).filter (fun r => |r.valMinAbs| ≤ (M : ℤ))).card
      ≤ (Finset.Icc (-(M : ℤ)) M).card := by
    refine card_le_card_of_injOn (fun r => r.valMinAbs) (fun r hr => ?_) (fun x _ y _ hxy => ?_)
    · rw [Finset.mem_coe, mem_filter] at hr
      rw [Finset.mem_coe, Finset.mem_Icc]
      exact abs_le.1 hr.2
    · have := congrArg (fun v : ℤ => (v : ZMod q)) hxy
      simpa only [ZMod.coe_valMinAbs] using this
  rw [Int.card_Icc] at h
  omega

lemma tri_zero {N : ℕ} [NeZero N] {m : ℕ} (hm1 : 1 ≤ m) (hm : m ≤ N) :
    tri (N := N) m 0 = 1 := by
  have h : triSet (N := N) m 0 = (range m).image (fun a => (a, a)) := by
    ext ⟨a, b⟩
    simp only [triSet, mem_filter, mem_product, mem_range, mem_image, Prod.mk.injEq, sub_eq_zero]
    constructor
    · rintro ⟨⟨ha, hb⟩, hab⟩
      exact ⟨a, ha, rfl, cast_inj_of_lt (lt_of_lt_of_le ha hm) (lt_of_lt_of_le hb hm) hab⟩
    · rintro ⟨c, hc, rfl, rfl⟩
      exact ⟨⟨hc, hc⟩, rfl⟩
  unfold tri
  rw [h, card_image_of_injective _ (fun x y hxy => (Prod.mk.inj hxy).1), card_range]
  exact div_self (by exact_mod_cast (show m ≠ 0 by omega))

/-! ### The setting -/

variable (ps : Fin 3 → ℕ) [∀ i, NeZero (ps i)] (P : Logs) (R : ℝ) (B : ℕ) {C Λ : ℝ} {Ts : ℕ}
  {K : ℝ}

/-- All the fixed assumptions. -/
structure Env (C : ℝ) (Ts : ℕ) (K Λ : ℝ) : Prop where
  hps : ∀ i, 2 ≤ ps i
  hl : ∀ i, P.l i = log (ps i)
  hR0 : 0 < R
  hR : R ≤ 1 / 16
  hB : 3 / (4 * R) ≤ (B : ℝ) + 1
  S : Setup P C Ts K (2 * sstar R) (sstar R) Λ

variable {ps P R B}

lemma Env.hR2 (E : Env ps P R B C Ts K Λ) : R < 1 / 2 := lt_of_le_of_lt E.hR (by norm_num)

lemma Env.beta1 (E : Env ps P R B C Ts K Λ) : 1 ≤ 2 * sstar R := one_le_beta R E.hR0 E.hR2

/-- Facts about a late period. -/
lemma Env.late (E : Env ps P R B C Ts K Λ) {e : Per} (h : Λ ≤ lam P e) :
    5 ≤ tp P e ∧ tp P e ^ 2 ≤ (QQ ps e : ℝ) ∧ 4 * sstar R ≤ (QQ ps e : ℝ)
      ∧ 8 * (Mt P e : ℝ) ≤ (QQ ps e : ℝ) := by
  have hb := E.S.big e h
  have h5 := hb.five
  have ht2 := tp_sq P e
  have hq : exp (tp P e ^ 2) = (QQ ps e : ℝ) := by rw [ht2]; exact exp_lam ps P E.hps E.hl e
  have h25 : 25 ≤ tp P e ^ 2 := by
    have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) h5 2
    linarith
  have h1 : tp P e ^ 2 ≤ (QQ ps e : ℝ) := by
    rw [← hq]
    have := add_one_le_exp (tp P e ^ 2)
    linarith
  have htt : tp P e ≤ tp P e ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left (show 1 ≤ tp P e by linarith) (tp_nonneg P e)
    rw [mul_one] at h1
    rwa [sq]
  refine ⟨h5, h1, le_trans hb.win (le_trans htt h1), ?_⟩
  have h2 := pow_div_factorial_le_exp (tp P e ^ 2) (sq_nonneg _) 2
  rw [hq, show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]] at h2
  have h3 := Mt_le P e
  have h4 := mul_le_mul_of_nonneg_right h25 (sq_nonneg (tp P e))
  have e4 : (tp P e ^ 2) ^ 2 = tp P e ^ 2 * tp P e ^ 2 := by ring
  linarith

/-- The window of a period. -/
noncomputable def WW (E : Env ps P R B C Ts K Λ) (e : Per) : Window R (sstar R) :=
  win P R B (24 * C + 3) Λ E.hR0 E.hR2 E.hB e

lemma Env.mean (E : Env ps P R B C Ts K Λ) {e : Per} (h : Λ ≤ lam P e) :
    1 / 2 ≤ mean (WW E e) (QQ ps e) :=
  (kernel_lemma E.hR0 E.hR2 (adm_phi P R B (24 * C + 3) Λ E.hR0 E.hB e) (QQ ps e) (E.late h).2.2.1).1

/-- The kernel step of a period. -/
noncomputable def KK (E : Env ps P R B C Ts K Λ) (N : ℕ) [NeZero N] (e : Per) :
    Ker N (2 * sstar R) :=
  Kst ps P R B (24 * C + 3) Λ N E.hR0 E.hR2 E.hB e

lemma KK_eq (E : Env ps P R B C Ts K Λ) {N : ℕ} [NeZero N] {e : Per} (h : Λ ≤ lam P e)
    (hq : QQ ps e ∣ N) : KK E N e = mkKer (WW E e) hq (E.mean h) := by
  unfold KK Kst
  exact dif_pos ⟨hq, E.mean h⟩

lemma KK_w (E : Env ps P R B C Ts K Λ) {N : ℕ} [NeZero N] {e : Per} (h : Λ ≤ lam P e)
    (hq : QQ ps e ∣ N) : (KK E N e).w = kerW (WW E e) (QQ ps e) N := by
  rw [KK_eq E h hq]; rfl

lemma KK_sum (E : Env ps P R B C Ts K Λ) {N : ℕ} [NeZero N] {e : Per} (h : Λ ≤ lam P e)
    (hq : QQ ps e ∣ N) (g : ZMod N → ℝ) :
    ∑ z, (KK E N e).w z * g z
      = ∑ r : ZMod (QQ ps e), kap (WW E e) (QQ ps e) r * g (emb (QQ ps e) N r) := by
  rw [KK_w E h hq]
  have := sum_kerW (WW E e) (N := N) (q := QQ ps e) (fun z => (g z : ℂ))
  exact_mod_cast this

lemma kap_sum (E : Env ps P R B C Ts K Λ) {e : Per} (h : Λ ≤ lam P e) :
    ∑ r : ZMod (QQ ps e), kap (WW E e) (QQ ps e) r ≤ 2 * sstar R :=
  kap_total (WW E e) (QQ ps e) (E.mean h)

/-- The mass of a kernel far from `0`. -/
lemma kap_far (E : Env ps P R B C Ts K Λ) {e f : Per} (h : Λ ≤ lam P f) (hef : lam P e ≤ lam P f)
    (he : Λ ≤ lam P e) :
    ∑ r : ZMod (QQ ps f), (if (Mt P e : ℤ) < |r.valMinAbs| then kap (WW E f) (QQ ps f) r else 0)
      ≤ Ak R * exp (-(c1 R * tp P e)) := by
  have hk := (kernel_lemma E.hR0 E.hR2 (adm_phi P R B (24 * C + 3) Λ E.hR0 E.hB f) (QQ ps f)
    (E.late h).2.2.1).2.2.1 (Mt P e : ℝ) (Nat.cast_nonneg _)
  rw [← sum_filter]
  have e1 : (univ : Finset (ZMod (QQ ps f))).filter (fun r => (Mt P e : ℤ) < |r.valMinAbs|)
      = univ.filter (fun r => (Mt P e : ℝ) < |(r.valMinAbs : ℝ)|) := by
    refine filter_congr fun r _ => ?_
    rw [← Int.cast_abs]
    exact_mod_cast Iff.rfl
  rw [e1]
  refine le_trans hk (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg ?_)) (Ak_pos E.hR0).le)
  refine mul_le_mul_of_nonneg_left ?_ (c1_pos E.hR0).le
  have h1 := sqrt_le_sqrt (le_Mt P e)
  rwa [sqrt_sq (tp_nonneg P e)] at h1

/-! ### The normalized convolution of the later periods -/

noncomputable def FF (N X : ℕ) [NeZero N] : ZMod N → ℝ := tri (N := N) (2 * (N / X))

structure Sizes (N X : ℕ) : Prop where
  X16 : 16 ≤ X
  XN : X ∣ N

variable {N X : ℕ} [NeZero N]

lemma Sizes.m (h : Sizes N X) : 1 ≤ 2 * (N / X) ∧ 2 * (N / X) ≤ N := by
  have hN := Nat.pos_of_ne_zero (NeZero.ne N)
  have hX : 0 < X := by have := h.X16; omega
  have h1 : 1 ≤ N / X := Nat.div_pos (Nat.le_of_dvd hN h.XN) hX
  have h2 : N / X * X = N := Nat.div_mul_cancel h.XN
  have h3 : N / X * 2 ≤ N / X * X := Nat.mul_le_mul_left _ (by have := h.X16; omega)
  omega

lemma FF_zero (h : Sizes N X) : FF N X (0 : ZMod N) = 1 := tri_zero h.m.1 h.m.2

lemma FF_supp (h : Sizes N X) (y : ZMod N) (hy : 2 / (X : ℝ) ≤ dist0 y) : FF N X y = 0 := by
  by_contra hc
  have h1 := tri_support hc
  have hN : (0 : ℝ) < N := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hX : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by have := h.X16; omega)
  have h2 : dist0 y < ((2 * (N / X) : ℕ) : ℝ) / N := by
    unfold dist0
    exact div_lt_div_of_pos_right (by exact_mod_cast h1) hN
  have h3 : ((2 * (N / X) : ℕ) : ℝ) / N = 2 / (X : ℝ) := by
    rw [Nat.cast_mul, Nat.cast_div h.XN hX.ne']
    push_cast
    field_simp
  linarith

noncomputable def HH (E : Env ps P R B C Ts K Λ) (N X : ℕ) [NeZero N] (L : List Per)
    (y : ZMod N) : ℝ :=
  hf (FF N X) (L.map (KK E N)) y

lemma FF_pd (h : Sizes N X) : ∃ c, IsPD (FF N X) c := ⟨_, tri_isPD h.m.1⟩

lemma HH_basic (E : Env ps P R B C Ts K Λ) (h : Sizes N X) (k : Ker N (2 * sstar R))
    (L : List Per) :
    (∀ y, 0 ≤ HH E N X L y ∧ HH E N X L y ≤ 1)
      ∧ 1 ≤ ff (FF N X) k (L.map (KK E N)) ∧ ff (FF N X) k (L.map (KK E N)) ≤ 2 * sstar R
      ∧ ff (FF N X) k (L.map (KK E N)) = ∑ z, k.w z * HH E N X L z
      ∧ ∀ y, hf (FF N X) (k :: L.map (KK E N)) y
          = (ff (FF N X) k (L.map (KK E N)))⁻¹ * ∑ z, k.w z * HH E N X L (y + z) := by
  obtain ⟨c, hc⟩ := FF_pd h
  exact conv_basic hc (FF_zero h) (fun y => tri_nonneg _ y) k (L.map (KK E N))

lemma HH01 (E : Env ps P R B C Ts K Λ) (h : Sizes N X) (L : List Per) (y : ZMod N) :
    0 ≤ HH E N X L y ∧ HH E N X L y ≤ 1 :=
  (HH_basic E h (dk N _ E.beta1) L).1 y

lemma V_pos (E : Env ps P R B C Ts K Λ) (h : Sizes N X) (L : List Per) :
    1 ≤ Vf (FF N X) (L.map (KK E N)) 0 :=
  Vf_one_le (fun y => tri_nonneg _ y) (FF_zero h) _

lemma HH_zero (E : Env ps P R B C Ts K Λ) (h : Sizes N X) (L : List Per) :
    HH E N X L (0 : ZMod N) = 1 := by
  unfold HH hf
  exact div_self (lt_of_lt_of_le one_pos (V_pos E h L)).ne'

lemma HH_cons (E : Env ps P R B C Ts K Λ) (h : Sizes N X) {e : Per} (he : Λ ≤ lam P e)
    (hq : QQ ps e ∣ N) (L : List Per) (y : ZMod N) :
    HH E N X (e :: L) y
      ≤ ∑ r : ZMod (QQ ps e), kap (WW E e) (QQ ps e) r * HH E N X L (y + emb (QQ ps e) N r) := by
  obtain ⟨-, h1, -, -, h2⟩ := HH_basic E h (KK E N e) L
  have h3 : HH E N X (e :: L) y
      = (ff (FF N X) (KK E N e) (L.map (KK E N)))⁻¹ * ∑ z, (KK E N e).w z * HH E N X L (y + z) :=
    h2 y
  rw [h3, ← KK_sum E he hq (fun z => HH E N X L (y + z))]
  exact mul_le_of_le_one_left (sum_nonneg fun z _ => mul_nonneg ((KK E N e).rep.1 z)
    (HH01 E h L _).1) (inv_le_one_of_one_le₀ h1)

noncomputable def Cphi (R : ℝ) (a : ℕ) : ℝ :=
  2 * Ak R * 720 * 512 * (16 * (2 * sstar R)) ^ (a + 2) / c1 R ^ 6

/-- Lemma 6.5 (b) for the kernels of later periods. -/
lemma Phi_le (E : Env ps P R B C Ts K Λ) (h : Sizes N X) (L : List Per)
    (hL : ∀ f ∈ L, Λ ≤ lam P f ∧ QQ ps f ∣ N) (u : ℝ) (hu : 8 / (3 * (X : ℝ)) ≤ u)
    (y : ZMod N) (hy : u ≤ dist0 y) {g G : ℝ} (a : ℕ) (hg : 0 < g)
    (hG : exp (-G) ≤ 1 / (16 * (2 * sstar R)))
    (hv : ∀ j (hj : j < L.length), g * exp (G * (((j - a) / 3 : ℕ) : ℝ)) ≤ u * (QQ ps L[j] : ℝ)) :
    HH E N X L y ≤ Cphi R a / g ^ 3 := by
  have hX : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by have := h.X16; omega)
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hβ := E.beta1
  obtain ⟨c, hc⟩ := FF_pd (N := N) h
  set τ : Per → ℝ → ℝ := fun f d => Ak R * exp (-(c1 R * sqrt (d * (QQ ps f : ℝ)))) with hτ
  set Lp : List (Ker N (2 * sstar R) × (ℝ → ℝ)) := L.map (fun f => (KK E N f, τ f)) with hLp
  have hfst : Lp.map Prod.fst = L.map (KK E N) := by rw [hLp, List.map_map]; rfl
  have hlen : Lp.length = L.length := by rw [hLp, List.length_map]
  have huF : 2 / (X : ℝ) ≤ 3 * u / 4 := by
    have e : 2 / (X : ℝ) = 3 * (8 / (3 * (X : ℝ))) / 4 := by field_simp; ring
    rw [e]
    linarith
  have htail : ∀ p ∈ Lp, ∀ d : ℝ, 0 ≤ d →
      ∑ z ∈ univ.filter (fun z : ZMod N => d < dist0 z), p.1.w z ≤ p.2 d := by
    intro p hp d hd
    rw [hLp, List.mem_map] at hp
    obtain ⟨f, hf', rfl⟩ := hp
    obtain ⟨h1, h2⟩ := hL f hf'
    change ∑ z ∈ univ.filter (fun z : ZMod N => d < dist0 z), (KK E N f).w z ≤ τ f d
    rw [KK_w E h1 h2]
    exact kerW_tail E.hR0 E.hR2 (adm_phi P R B (24 * C + 3) Λ E.hR0 E.hB f) h2
      (E.late h1).2.2.1 d hd
  have hct := conv_tail hc (FF_zero h) (fun y => tri_nonneg _ y) (FF_supp h) u hu0.le huF
    (by linarith : (0 : ℝ) ≤ 2 * sstar R) Lp htail 0 y
    (by
      have e : 3 * u / 4 + u / 2 ^ (0 + 2) = u := by norm_num; ring
      rw [e]; exact hy)
  rw [hfst] at hct
  refine le_trans hct ?_
  set v : ℕ → ℝ := fun j => if hj : j < L.length then u * (QQ ps L[j] : ℝ) else 0 with hvdef
  have e1 : ∑ j ∈ range Lp.length, (2 * sstar R) ^ j
        * ((Lp.map Prod.snd).getD j (fun _ => 0)) (u / 2 ^ (0 + j + 3))
      = ∑ j ∈ range L.length, (2 * sstar R) ^ j
        * (Ak R * exp (-(c1 R * sqrt (v j / 2 ^ (j + 3))))) := by
    rw [hlen]
    refine sum_congr rfl fun j hj => ?_
    rw [mem_range] at hj
    have hj' : j < (Lp.map Prod.snd).length := by rw [List.length_map, hlen]; exact hj
    rw [List.getD_eq_getElem _ _ hj', List.getElem_map]
    simp only [hLp, List.getElem_map, hτ, hvdef, dif_pos hj, zero_add]
    rw [div_mul_eq_mul_div]
  rw [e1]
  refine tail_sum hβ (Ak_pos E.hR0).le (c1_pos E.hR0) hg hG a L.length v fun j hj => ?_
  simp only [hvdef, dif_pos hj]
  exact hv j hj

/-! ### One factor -/

noncomputable def Kd (R : ℝ) : ℝ :=
  (2 * sstar R) * Cphi R 1 + 4 * (2 * sstar R) * Ak R / c1 R ^ 2 + (2 * sstar R) ^ 2 * Cphi R 1
    + 6 * (2 * sstar R) ^ 2 * Ak R / c1 R ^ 2 + (2 * sstar R) ^ 3 * Cphi R 1
    + 120 * (2 * sstar R) ^ 2 * Ak R / c1 R ^ 4

def Bad (P : Logs) (B X : ℕ) (e : Per) : Prop :=
  BStart P B e ∨ log X - log 4 - sqrt (log X) / 2 < lam P e

lemma Cphi_nonneg (hR : 0 < R) (a : ℕ) : 0 ≤ Cphi R a := by
  have h1 := (Ak_pos hR).le
  have h2 := sstar_nonneg hR
  have h3 := c1_pos hR
  unfold Cphi
  positivity

lemma Cphi_mono (E : Env ps P R B C Ts K Λ) : Cphi R 0 ≤ Cphi R 1 := by
  have h1 := (Ak_pos E.hR0).le
  have h2 := E.beta1
  have h3 := c1_pos E.hR0
  unfold Cphi
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ?_ (by positivity)) (by positivity)
  exact pow_le_pow_right₀ (by linarith) (by omega)

lemma Kd_parts (hR : 0 < R) :
    0 ≤ (2 * sstar R) * Cphi R 1 ∧ 0 ≤ 4 * (2 * sstar R) * Ak R / c1 R ^ 2
      ∧ 0 ≤ (2 * sstar R) ^ 2 * Cphi R 1 ∧ 0 ≤ 6 * (2 * sstar R) ^ 2 * Ak R / c1 R ^ 2
      ∧ 0 ≤ (2 * sstar R) ^ 3 * Cphi R 1 ∧ 0 ≤ 120 * (2 * sstar R) ^ 2 * Ak R / c1 R ^ 4 := by
  have h1 := (Ak_pos hR).le
  have h2 := sstar_nonneg hR
  have h3 := c1_pos hR
  have h4 := Cphi_nonneg hR 1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> positivity

lemma Kd_nonneg (hR : 0 < R) : 0 ≤ Kd R := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := Kd_parts hR
  unfold Kd
  linarith

set_option maxHeartbeats 3000000 in
/-- The bound for one factor `f_i`. -/
theorem step_bound (E : Env ps P R B C Ts K Λ) (h : Sizes N X) (e : Per) (L : List Per)
    (hmem : ∀ f ∈ e :: L, Λ ≤ lam P f ∧ 4 * QQ ps f ≤ X ∧ QQ ps f ∣ N)
    (hsort : Sorted P (e :: L))
    (hcomp : ∀ f : Per, 1 ≤ f.2 → lam P e < lam P f → 4 * QQ ps f ≤ X → f ∈ L)
    [Decidable (Bad P B X e)] :
    log (ff (FF N X) (KK E N e) (L.map (KK E N)))
      ≤ Kd R / tp P e ^ 2 + log (2 * sstar R) * (if Bad P B X e then 1 else 0) := by
  classical
  obtain ⟨he, h4e, hqe⟩ := hmem e (by simp)
  obtain ⟨h5, hsqQ, hsQ, h8⟩ := E.late he
  have hβ := E.beta1
  have hβ0 : 0 ≤ 2 * sstar R := by linarith
  have hbig := E.S.big e he
  have hX : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by have := h.X16; omega)
  set t := tp P e with ht
  set q := QQ ps e with hqdef
  have hq0 : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have ht0 : 0 < t := by linarith
  obtain ⟨-, hf1, hfβ, hfsum, -⟩ := HH_basic E h (KK E N e) L
  set f := ff (FF N X) (KK E N e) (L.map (KK E N)) with hfdef
  have hlogf : log f ≤ log (2 * sstar R) := log_le_log (by linarith) hfβ
  have hlogf1 : log f ≤ f - 1 := log_le_sub_one_of_pos (by linarith)
  have hKd0 : 0 ≤ Kd R / t ^ 2 := div_nonneg (Kd_nonneg E.hR0) (sq_nonneg _)
  split_ifs with hbad
  · rw [mul_one]; linarith
  rw [mul_zero, add_zero]
  refine le_trans hlogf1 ?_
  unfold Bad at hbad
  rw [not_or, not_lt] at hbad
  obtain ⟨hnotsmall, hlow⟩ := hbad
  -- the factor as a sum over the nonzero frequencies
  set κ : ZMod q → ℝ := fun r => kap (WW E e) q r with hκ
  have hκ0 : ∀ r, 0 ≤ κ r := fun r => kap_nonneg _ _ _
  have hκs : ∑ r, κ r ≤ 2 * sstar R := kap_sum E he
  have hκz : κ 0 = 1 := kap_zero _ _ (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (E.mean he)).ne'
  have hf_eq : f - 1 = ∑ r ∈ univ.erase (0 : ZMod q), κ r * HH E N X L (emb q N r) := by
    have h1 : f = ∑ r : ZMod q, κ r * HH E N X L (emb q N r) := by
      rw [hfsum]; exact KK_sum E he hqe (HH E N X L)
    have h2 : emb q N (0 : ZMod q) = 0 := by simp [emb]
    rw [h1, ← sum_erase_add _ _ (mem_univ (0 : ZMod q)), h2, HH_zero E h L, hκz, mul_one,
      add_sub_cancel_right]
  rw [hf_eq]
  have hr1 : ∀ r : ZMod q, r ≠ 0 → (1 : ℝ) / q ≤ dist0 (emb q N r) := by
    intro r hr
    rw [dist0_emb hqe]
    refine div_le_div_of_nonneg_right ?_ hq0.le
    have h1 : r.valMinAbs ≠ 0 := fun h0 => hr (by
      have := ZMod.coe_valMinAbs r
      rw [h0, Int.cast_zero] at this
      exact this.symm)
    exact_mod_cast Int.one_le_abs h1
  have h4q : 4 * (q : ℝ) ≤ X := by exact_mod_cast h4e
  have hq4 : 4 / (X : ℝ) ≤ 1 / q := by
    rw [div_le_div_iff₀ hX hq0]
    linarith
  have h84 : 8 / (3 * (X : ℝ)) ≤ 4 / X := by
    rw [div_le_div_iff₀ (by positivity) hX]
    linarith
  -- (0) there is no later period
  rcases L with _ | ⟨e', rest⟩
  · refine le_trans (le_of_eq (sum_eq_zero fun r hr => ?_)) hKd0
    have h1 : HH E N X ([] : List Per) (emb q N r) = 0 := by
      have h2 : FF N X (emb q N r) = 0 := by
        refine FF_supp h _ (le_trans ?_ (hr1 r (mem_erase.1 hr).1))
        have : 2 / (X : ℝ) ≤ 4 / X := div_le_div_of_nonneg_right (by norm_num) hX.le
        linarith
      unfold HH hf
      simp only [List.map_nil, Vf, h2, zero_div]
    rw [h1, mul_zero]
  obtain ⟨he', h4e', hqe'⟩ := hmem e' (by simp)
  have hsort' : Sorted P (e' :: rest) := (List.pairwise_cons.1 hsort).2
  have hrest : Sorted P rest := (List.pairwise_cons.1 hsort').2
  have habove : ∀ g ∈ e' :: rest, lam P e < lam P g := (List.pairwise_cons.1 hsort).1
  have habove' : ∀ g ∈ rest, lam P e' < lam P g := (List.pairwise_cons.1 hsort').1
  have hee' : lam P e < lam P e' := habove e' (by simp)
  have htt' : t ≤ tp P e' := tp_mono P hee'.le
  have hlam : t ^ 2 = lam P e := tp_sq P e
  have hqexp : exp (lam P e) = (q : ℝ) := exp_lam ps P E.hps E.hl e
  have hQexp : ∀ g : Per, exp (lam P g) = (QQ ps g : ℝ) := fun g => exp_lam ps P E.hps E.hl g
  have hratio : ∀ g : Per, (1 : ℝ) / q * (QQ ps g : ℝ) = exp (lam P g - lam P e) := by
    intro g
    rw [exp_sub, hQexp g, hqexp]
    ring
  have hG : exp (-(1.6 * t)) ≤ 1 / (16 * (2 * sstar R)) := hbig.small
  have hmemrest : ∀ g ∈ rest, Λ ≤ lam P g ∧ QQ ps g ∣ N := fun g hg =>
    ⟨(hmem g (by simp [hg])).1, (hmem g (by simp [hg])).2.2⟩
  have hKdle : ∀ v : ℝ, v ≤ Kd R / t ^ 2 → v ≤ Kd R / tp P e ^ 2 := fun v hv => hv
  obtain ⟨p1, p2, p3, p4, p5, p6⟩ := Kd_parts (R := R) E.hR0
  have ht2 : 0 < t ^ 2 := by positivity
  have hc1 := c1_pos (R := R) E.hR0
  have hAk := (Ak_pos (R := R) E.hR0).le
  -- (1) a large gap after `e`
  by_cases hcase : lam P e + log t ≤ lam P e'
  · have hlog0 : 0 ≤ log t := log_nonneg (by linarith)
    have hPhi : ∀ r ∈ univ.erase (0 : ZMod q),
        κ r * HH E N X (e' :: rest) (emb q N r) ≤ κ r * (Cphi R 1 / t ^ 3) := by
      intro r hr
      refine mul_le_mul_of_nonneg_left ?_ (hκ0 r)
      refine Phi_le E h (e' :: rest) (fun g hg => ⟨(hmem g (List.mem_cons_of_mem _ hg)).1,
        (hmem g (List.mem_cons_of_mem _ hg)).2.2⟩) (1 / q) (le_trans h84 hq4) _
        (hr1 r (mem_erase.1 hr).1) 1 ht0 hG fun j hj => ?_
      rw [hratio]
      have key : log t + 1.6 * t * (((j - 1) / 3 : ℕ) : ℝ) ≤ lam P (e' :: rest)[j] - lam P e := by
        rcases j with _ | k
        · simp only [List.getElem_cons_zero]
          norm_num
          linarith
        · have hk : k < rest.length := by simpa using hj
          have hg := growth P hrest habove' k hk
          have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htt'
            (by norm_num : (0 : ℝ) ≤ 1.6)) (Nat.cast_nonneg (α := ℝ) (k / 3))
          simp only [List.getElem_cons_succ, Nat.add_sub_cancel]
          linarith
      have h2 := exp_le_exp.2 key
      rwa [exp_add, exp_log ht0] at h2
    refine le_trans (sum_le_sum hPhi) (le_trans (sum_le_sum_of_subset_of_nonneg
      (erase_subset _ _) fun r _ _ => mul_nonneg (hκ0 r) (div_nonneg (Cphi_nonneg E.hR0 1)
        (pow_nonneg ht0.le 3))) ?_)
    rw [← sum_mul]
    refine le_trans (mul_le_mul_of_nonneg_right hκs (div_nonneg (Cphi_nonneg E.hR0 1)
      (pow_nonneg ht0.le 3))) ?_
    have h1 : (2 * sstar R) * (Cphi R 1 / t ^ 3) ≤ (2 * sstar R) * Cphi R 1 / t ^ 2 := by
      rw [← mul_div_assoc]
      exact div_le_div_of_nonneg_left p1 ht2 (pow_le_pow_right₀ (by linarith) (by norm_num))
    refine le_trans h1 (div_le_div_of_nonneg_right ?_ ht2.le)
    unfold Kd
    linarith
  rw [not_le] at hcase
  have hlogt : log t ≤ t := le_trans (log_le_sub_one_of_pos ht0) (by linarith)
  have hch1 : e.1 ≠ e'.1 := by
    intro hi
    have := gap_one P hi hee'
    linarith
  set κ' : ZMod (QQ ps e') → ℝ := fun s => kap (WW E e') (QQ ps e') s with hκ'
  have hκ'0 : ∀ s, 0 ≤ κ' s := fun s => kap_nonneg _ _ _
  have hκ's : ∑ s, κ' s ≤ 2 * sstar R := kap_sum E he'
  have hq'0 : (0 : ℝ) < (QQ ps e' : ℝ) := by rw [← hQexp e']; exact exp_pos _
  have hqq' : (q : ℝ) ≤ (QQ ps e' : ℝ) := by
    rw [← hqexp, ← hQexp e']
    exact exp_le_exp.2 hee'.le
  have hstep1 : ∀ r : ZMod q, κ r * HH E N X (e' :: rest) (emb q N r)
      ≤ κ r * ∑ s, κ' s * HH E N X rest (emb q N r + emb (QQ ps e') N s) := fun r =>
    mul_le_mul_of_nonneg_left (HH_cons E h he' hqe' rest _) (hκ0 r)
  -- the position of `e` below the top
  have htlog : t ≤ sqrt (log X) := by
    rw [ht]
    refine sqrt_le_sqrt ?_
    rw [le_log_iff_exp_le hX, hqexp]
    linarith
  have htop : ∀ w : ℝ, w ≤ t / 2 → 4 / (X : ℝ) ≤ exp (-w) / q := by
    intro w hw
    have h1 : lam P e + log 4 + w ≤ log X := by linarith
    have h2 := exp_le_exp.2 h1
    rw [exp_add, exp_add, exp_log (by norm_num : (0 : ℝ) < 4), exp_log hX, hqexp] at h2
    rw [exp_neg, inv_eq_one_div, div_div, div_le_div_iff₀ hX (mul_pos (exp_pos _) hq0)]
    linarith
  have hM8 : 8 * (Mt P e : ℝ) ≤ q := h8
  have hM0 : (0 : ℝ) ≤ (Mt P e : ℝ) := Nat.cast_nonneg _
  have hfrac : ∀ (a : ℤ) (g : Per), lam P e ≤ lam P g → |a| ≤ (Mt P e : ℤ) →
      |(a : ℝ) / (QQ ps g : ℝ)| ≤ (Mt P e : ℝ) / q := by
    intro a g hg ha
    have hg0 : (0 : ℝ) < (QQ ps g : ℝ) := by rw [← hQexp g]; exact exp_pos _
    have hqg : (q : ℝ) ≤ (QQ ps g : ℝ) := by rw [← hqexp, ← hQexp g]; exact exp_le_exp.2 hg
    rw [abs_div, abs_of_pos hg0]
    refine div_le_div₀ hM0 ?_ hq0 hqg
    have : ((|a| : ℤ) : ℝ) ≤ ((Mt P e : ℤ) : ℝ) := by exact_mod_cast ha
    simpa [Int.cast_abs] using this
  have hMq : (Mt P e : ℝ) / q ≤ 1 / 8 := by
    rw [div_le_div_iff₀ hq0 (by norm_num)]
    linarith
  have hrv : ∀ r : ZMod q, r ≠ 0 → r.valMinAbs ≠ 0 := fun r hr h0 => hr (by
    have := ZMod.coe_valMinAbs r
    rw [h0, Int.cast_zero] at this
    exact this.symm)
  set A : ℝ := 24 * C + 3 with hA
  set x : ℝ := xx P e with hxdef
  have hx1 : 1 ≤ x := hbig.x1
  have hC0 := E.S.C0
  have hexpx : exp x = 2 + t := by
    rw [hxdef]
    unfold xx
    rw [← ht, exp_log (by linarith)]
  by_cases htight : ∃ e'' rest2, rest = e'' :: rest2 ∧ lam P e'' - lam P e ≤ A * x ^ 2
  case neg =>
    -- (2) the triple is not tight, or there is no third period
    set A0 : ℝ := 24 * C + 1 with hA0
    have hA0t : A0 * x ^ 2 ≤ t / 2 := by
      have h1 : (2 * A0) * x ^ 2 ≤ t := by
        refine hbig.mul_le (le_trans ?_ E.S.K_ge)
        rw [hA0]
        linarith
      have e1 : (2 * A0) * x ^ 2 = 2 * (A0 * x ^ 2) := by ring
      linarith
    set u2 : ℝ := exp (-(A0 * x ^ 2)) / q with hu2
    have hu2X : 4 / (X : ℝ) ≤ u2 := htop _ hA0t
    set Φ2 : ℝ := Cphi R 1 / exp (2 * x ^ 2) ^ 3 with hΦ2
    have hΦ20 : 0 ≤ Φ2 := div_nonneg (Cphi_nonneg E.hR0 1) (pow_nonneg (exp_pos _).le 3)
    have hbound : ∀ r ∈ univ.erase (0 : ZMod q), ∀ s : ZMod (QQ ps e'),
        HH E N X rest (emb q N r + emb (QQ ps e') N s)
          ≤ (if (Mt P e : ℤ) < |r.valMinAbs| then (1 : ℝ) else 0)
            + (if (Mt P e : ℤ) < |s.valMinAbs| then (1 : ℝ) else 0) + Φ2 := by
      intro r hr s
      have h01 := HH01 E h rest (emb q N r + emb (QQ ps e') N s)
      have hr0 := hrv r (mem_erase.1 hr).1
      by_cases h1 : (Mt P e : ℤ) < |r.valMinAbs|
      · rw [if_pos h1]
        have : (0 : ℝ) ≤ (if (Mt P e : ℤ) < |s.valMinAbs| then (1 : ℝ) else 0) := by
          split_ifs <;> norm_num
        linarith [h01.2]
      by_cases h2 : (Mt P e : ℤ) < |s.valMinAbs|
      · rw [if_neg h1, if_pos h2]
        linarith [h01.2]
      rw [if_neg h1, if_neg h2, zero_add, zero_add]
      rw [not_lt] at h1 h2
      set a := r.valMinAbs with ha
      set b := s.valMinAbs with hb
      have hval : |(a : ℝ) / q + b / (QQ ps e' : ℝ) + ((0 : ℤ) : ℝ) / q| < 1 / 2 := by
        rw [Int.cast_zero, zero_div, add_zero]
        refine lt_of_le_of_lt (abs_add_le _ _) ?_
        have h3 := hfrac a e le_rfl h1
        have h4 := hfrac b e' hee'.le h2
        rw [← hqdef] at h3
        linarith
      have hy : emb q N r + emb (QQ ps e') N s
          = ((((N / q : ℕ) : ℤ) * a + ((N / QQ ps e' : ℕ) : ℤ) * b
            + ((N / q : ℕ) : ℤ) * 0 : ℤ) : ZMod N) := by
        rw [emb_eq hqe r, emb_eq hqe' s, ← ha, ← hb]
        push_cast
        ring
      have hd := dist_sum3 (N := N) hqe hqe' hqe a b 0 hval
      rw [← hy, Int.cast_zero, zero_div, add_zero] at hd
      have hsepv : u2 ≤ |(a : ℝ) / q + b / (QQ ps e' : ℝ)| := by
        have hM1 : 1 ≤ (Mt P e : ℝ) := (log_Mt P hbig).1
        have hM2 : (Mt P e : ℝ) ≤ 2 * (Mt P e : ℝ) ^ 2 := by
          have h3 := mul_le_mul_of_nonneg_left hM1 hM0
          rw [mul_one, ← sq] at h3
          have := sq_nonneg (Mt P e : ℝ)
          linarith
        have hcast : ∀ z : ℤ, |z| ≤ (Mt P e : ℤ) → |(z : ℝ)| ≤ 2 * (Mt P e : ℝ) ^ 2 := by
          intro z hz
          have : ((|z| : ℤ) : ℝ) ≤ ((Mt P e : ℤ) : ℝ) := by exact_mod_cast hz
          exact le_trans (by simpa [Int.cast_abs] using this) hM2
        have hlogx : log t ≤ x ^ 2 := hbig.log_le
        have hxA : x ^ 2 ≤ A * x ^ 2 := le_mul_of_one_le_left (sq_nonneg _) (by rw [hA]; linarith)
        have hs := sep_late P E.S.C0 E.S.sep E.S.K10 E.S.KA hbig hch1 (E.S.lev e he).1
          (E.S.lev e' he').1 le_rfl hee' (show lam P e' ≤ lam P e + A * x ^ 2 by linarith) a b
          (Or.inl hr0) (hcast a h1) (hcast b h2)
        rw [← hxdef] at hs
        have e1 : (a : ℝ) / q + b / (QQ ps e' : ℝ)
            = ((a : ℝ) * exp (lam P e' - lam P e) + b) / (QQ ps e' : ℝ) := by
          rw [exp_sub, hQexp e', hqexp]
          field_simp
        rw [e1, abs_div, abs_of_pos hq'0, le_div_iff₀ hq'0]
        refine le_trans ?_ hs
        have h3 : (QQ ps e' : ℝ) ≤ q * exp (x ^ 2) := by
          rw [← hQexp e', ← hqexp, ← exp_add]
          exact exp_le_exp.2 (by linarith)
        refine le_trans (mul_le_mul_of_nonneg_left h3 (div_nonneg (exp_pos _).le hq0.le))
          (le_of_eq ?_)
        have e2 : u2 * (q * exp (x ^ 2)) = exp (-(A0 * x ^ 2)) * exp (x ^ 2) := by
          rw [hu2]; field_simp
        rw [e2, ← exp_add]
        congr 1
        rw [hA0]
        ring
      refine Phi_le E h rest hmemrest u2 (le_trans h84 hu2X) _ (le_trans hsepv (le_of_eq hd.symm))
        1 (exp_pos _) hG fun j hj => ?_
      have e3 : u2 * (QQ ps rest[j] : ℝ) = exp (lam P rest[j] - lam P e - A0 * x ^ 2) := by
        rw [hu2, sub_eq_add_neg (lam P rest[j] - lam P e), exp_add, ← hratio]
        ring
      rw [e3, ← exp_add]
      refine exp_le_exp.2 ?_
      rcases rest with _ | ⟨e'', rest2⟩
      · exact absurd hj (by simp)
      have hfar : A * x ^ 2 < lam P e'' - lam P e := by
        by_contra hc
        exact htight ⟨e'', rest2, rfl, not_lt.1 hc⟩
      have e4 : A * x ^ 2 = A0 * x ^ 2 + 2 * x ^ 2 := by rw [hA, hA0]; ring
      have he'' : lam P e < lam P e'' := habove e'' (by simp)
      rcases j with _ | k
      · simp only [List.getElem_cons_zero]
        norm_num
        linarith
      · have hk : k < rest2.length := by simpa using hj
        have hg := growth P (List.pairwise_cons.1 hrest).2 (List.pairwise_cons.1 hrest).1 k hk
        have h1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (tp_mono P he''.le) (by norm_num : (0 : ℝ) ≤ 1.6)) (Nat.cast_nonneg (α := ℝ) (k / 3))
        rw [← ht] at h1
        simp only [List.getElem_cons_succ, Nat.add_sub_cancel]
        linarith
    refine le_trans (sum_le_sum fun r _ => hstep1 r) ?_
    refine le_trans (sum2_le (univ.erase (0 : ZMod q)) κ κ' hκ0 hκ'0
      (fun r => (Mt P e : ℤ) < |r.valMinAbs|) (fun s => (Mt P e : ℤ) < |s.valMinAbs|) hΦ20 _
      hbound) ?_
    set T : ℝ := Ak R * exp (-(c1 R * t)) with hT
    have hT0 : 0 ≤ T := mul_nonneg hAk (exp_pos _).le
    have h1 : (∑ r : ZMod q, if (Mt P e : ℤ) < |r.valMinAbs| then κ r else 0) ≤ T :=
      kap_far E he le_rfl he
    have h2 : (∑ s : ZMod (QQ ps e'), if (Mt P e : ℤ) < |s.valMinAbs| then κ' s else 0) ≤ T :=
      kap_far E he' hee'.le he
    have hs0 : 0 ≤ ∑ s, κ' s := sum_nonneg fun s _ => hκ'0 s
    have hr0' : 0 ≤ ∑ r, κ r := sum_nonneg fun r _ => hκ0 r
    have hb1 := mul_le_mul h1 hκ's hs0 hT0
    have hb2 : (∑ r : ZMod q, κ r)
        * (∑ s : ZMod (QQ ps e'), if (Mt P e : ℤ) < |s.valMinAbs| then κ' s else 0)
        ≤ (2 * sstar R) * T :=
      mul_le_mul hκs h2 (sum_nonneg fun s _ => by split_ifs <;> [exact hκ'0 s; exact le_rfl]) hβ0
    have hb3 : Φ2 * (∑ r, κ r) * (∑ s, κ' s) ≤ Φ2 * (2 * sstar R) * (2 * sstar R) :=
      mul_le_mul (mul_le_mul_of_nonneg_left hκs hΦ20) hκ's hs0 (mul_nonneg hΦ20 hβ0)
    refine le_trans (add_le_add (add_le_add hb1 hb2) hb3) ?_
    have hexp2 : T ≤ 2 * Ak R / c1 R ^ 2 / t ^ 2 := by
      have h3 := exp_neg_le_pow (mul_pos hc1 ht0) 2
      rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]] at h3
      have h4 := mul_le_mul_of_nonneg_left h3 hAk
      refine le_trans h4 (le_of_eq ?_)
      rw [mul_pow]
      field_simp
    have hPhi2 : Φ2 ≤ Cphi R 1 / t ^ 2 := by
      refine div_le_div_of_nonneg_left (Cphi_nonneg E.hR0 1) ht2 ?_
      have h3 : t ^ 2 ≤ exp (2 * x ^ 2) := by
        have h4 : exp (2 * x) ≤ exp (2 * x ^ 2) := by
          refine exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ (by norm_num))
          have h5 := mul_le_mul_of_nonneg_left hx1 (show 0 ≤ x by linarith)
          rw [mul_one] at h5
          rwa [sq]
        have h6 : exp (2 * x) = (2 + t) ^ 2 := by
          rw [← hexpx, sq, ← exp_add, two_mul]
        have h7 := pow_le_pow_left₀ ht0.le (show t ≤ 2 + t by linarith) 2
        linarith
      refine le_trans h3 (le_self_pow₀ (one_le_exp (by positivity)) (by norm_num))
    have g1 := mul_le_mul_of_nonneg_right hexp2 hβ0
    have g2 := mul_le_mul_of_nonneg_left hexp2 hβ0
    have g3 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hPhi2 hβ0) hβ0
    refine le_trans (add_le_add (add_le_add g1 g2) g3) ?_
    have e5 : 2 * Ak R / c1 R ^ 2 / t ^ 2 * (2 * sstar R)
          + (2 * sstar R) * (2 * Ak R / c1 R ^ 2 / t ^ 2)
          + Cphi R 1 / t ^ 2 * (2 * sstar R) * (2 * sstar R)
        = (4 * (2 * sstar R) * Ak R / c1 R ^ 2 + (2 * sstar R) ^ 2 * Cphi R 1) / t ^ 2 := by
      ring
    rw [e5]
    refine div_le_div_of_nonneg_right ?_ ht2.le
    unfold Kd
    linarith
  case pos =>
    -- (3) a tight triple which is not small
    obtain ⟨e'', rest2, rfl, hbound⟩ := htight
    obtain ⟨he'', h4e'', hqe''⟩ := hmem e'' (by simp)
    have he'e'' : lam P e' < lam P e'' := habove' e'' (by simp)
    have hee'' : lam P e < lam P e'' := lt_trans hee' he'e''
    have hrest2 : Sorted P rest2 := (List.pairwise_cons.1 hrest).2
    have habove'' : ∀ g ∈ rest2, lam P e'' < lam P g := (List.pairwise_cons.1 hrest).1
    have hnext1 : Next P e e' := by
      refine ⟨(E.S.lev e' he').2, hee', fun g hg1 hg => ?_⟩
      by_cases h4g : 4 * QQ ps g ≤ X
      · rcases List.mem_cons.1 (hcomp g hg1 hg h4g) with h0 | h0
        · exact (congrArg (lam P) h0).ge
        · exact (habove' g h0).le
      · have h1 : (QQ ps e' : ℝ) < (QQ ps g : ℝ) := by
          exact_mod_cast (show QQ ps e' < QQ ps g by omega)
        rw [← hQexp e', ← hQexp g, exp_lt_exp] at h1
        exact h1.le
    have hnext2 : Next P e' e'' := by
      refine ⟨(E.S.lev e'' he'').2, he'e'', fun g hg1 hg => ?_⟩
      by_cases h4g : 4 * QQ ps g ≤ X
      · rcases List.mem_cons.1 (hcomp g hg1 (lt_trans hee' hg) h4g) with h0 | h0
        · rw [h0] at hg
          exact absurd hg (lt_irrefl _)
        rcases List.mem_cons.1 h0 with h1 | h1
        · exact (congrArg (lam P) h1).ge
        · exact (habove'' g h1).le
      · have h1 : (QQ ps e'' : ℝ) < (QQ ps g : ℝ) := by
          exact_mod_cast (show QQ ps e'' < QQ ps g by omega)
        rw [← hQexp e'', ← hQexp g, exp_lt_exp] at h1
        exact h1.le
    have htl : TL P A Λ (e, e', e'') := ⟨he, hnext1, hnext2, hbound⟩
    have hch := tight_chains P E.S he htl.2
    have hns : ¬ SmallT P B e e' e'' := fun hs => hnotsmall ⟨e', e'', hnext1, hnext2, hs⟩
    set κ'' : ZMod (QQ ps e'') → ℝ := fun c => kap (WW E e'') (QQ ps e'') c with hκ''
    have hκ''0 : ∀ c, 0 ≤ κ'' c := fun c => kap_nonneg _ _ _
    have hκ''s : ∑ c, κ'' c ≤ 2 * sstar R := kap_sum E he''
    set u3 : ℝ := exp (-(t / 2)) / q with hu3
    have hu3X : 4 / (X : ℝ) ≤ u3 := htop _ le_rfl
    set Φ3 : ℝ := Cphi R 0 / exp (1.1 * t) ^ 3 with hΦ3
    have hΦ30 : 0 ≤ Φ3 := div_nonneg (Cphi_nonneg E.hR0 0) (pow_nonneg (exp_pos _).le 3)
    have hmemrest2 : ∀ g ∈ rest2, Λ ≤ lam P g ∧ QQ ps g ∣ N := fun g hg =>
      hmemrest g (List.mem_cons_of_mem _ hg)
    have hthree : ∀ i : Fin 3, ∃ c : Per, c.1 = i ∧ lam P e ≤ lam P c ∧
        ∀ g ∈ rest2, lam P c < lam P g := by
      intro i
      have hfour : ∀ a b c d : Fin 3, a ≠ b → a ≠ c → b ≠ c → d = a ∨ d = b ∨ d = c := by decide
      rcases hfour _ _ _ i hch.1 hch.2.1 hch.2.2 with h0 | h0 | h0
      · exact ⟨e, h0.symm, le_rfl, fun g hg => lt_trans hee'' (habove'' g hg)⟩
      · exact ⟨e', h0.symm, hee'.le, fun g hg => lt_trans he'e'' (habove'' g hg)⟩
      · exact ⟨e'', h0.symm, hee''.le, habove''⟩
    set M : ℕ := Mt P e with hM
    have hbound3 : ∀ r ∈ univ.erase (0 : ZMod q), ∀ (s : ZMod (QQ ps e')) (c : ZMod (QQ ps e'')),
        HH E N X rest2 (emb q N r + emb (QQ ps e') N s + emb (QQ ps e'') N c)
          ≤ (if (M : ℤ) < |r.valMinAbs| then (1 : ℝ) else 0)
            + (if (M : ℤ) < |s.valMinAbs| then (1 : ℝ) else 0)
            + (if (M : ℤ) < |c.valMinAbs| then (1 : ℝ) else 0) + Φ3
            + (if InR P e e' e'' r.valMinAbs s.valMinAbs c.valMinAbs then (1 : ℝ) else 0) := by
      intro r hr s c
      have h01 := HH01 E h rest2 (emb q N r + emb (QQ ps e') N s + emb (QQ ps e'') N c)
      have hr0 := hrv r (mem_erase.1 hr).1
      have n1 : (0 : ℝ) ≤ (if (M : ℤ) < |r.valMinAbs| then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have n2 : (0 : ℝ) ≤ (if (M : ℤ) < |s.valMinAbs| then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have n3 : (0 : ℝ) ≤ (if (M : ℤ) < |c.valMinAbs| then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      have n4 : (0 : ℝ)
          ≤ (if InR P e e' e'' r.valMinAbs s.valMinAbs c.valMinAbs then (1 : ℝ) else 0) := by
        split_ifs <;> norm_num
      by_cases h1 : (M : ℤ) < |r.valMinAbs|
      · rw [if_pos h1]; linarith [h01.2]
      by_cases h2 : (M : ℤ) < |s.valMinAbs|
      · rw [if_pos h2]; linarith [h01.2]
      by_cases h3 : (M : ℤ) < |c.valMinAbs|
      · rw [if_pos h3]; linarith [h01.2]
      by_cases h4 : InR P e e' e'' r.valMinAbs s.valMinAbs c.valMinAbs
      · rw [if_pos h4]; linarith [h01.2]
      rw [if_neg h1, if_neg h2, if_neg h3, if_neg h4]
      simp only [zero_add, add_zero]
      rw [not_lt] at h1 h2 h3
      set a := r.valMinAbs with ha
      set b := s.valMinAbs with hb
      set d := c.valMinAbs with hd
      have hval : |(a : ℝ) / q + b / (QQ ps e' : ℝ) + d / (QQ ps e'' : ℝ)| < 1 / 2 := by
        refine lt_of_le_of_lt (le_trans (abs_add_le _ _)
          (add_le_add (abs_add_le _ _) le_rfl)) ?_
        have h5' := hfrac a e le_rfl h1
        have h6 := hfrac b e' hee'.le h2
        have h7 := hfrac d e'' hee''.le h3
        rw [← hqdef] at h5'
        linarith
      have hy : emb q N r + emb (QQ ps e') N s + emb (QQ ps e'') N c
          = ((((N / q : ℕ) : ℤ) * a + ((N / QQ ps e' : ℕ) : ℤ) * b
            + ((N / QQ ps e'' : ℕ) : ℤ) * d : ℤ) : ZMod N) := by
        rw [emb_eq hqe r, emb_eq hqe' s, emb_eq hqe'' c, ← ha, ← hb, ← hd]
        push_cast
        ring
      have hdist := dist_sum3 (N := N) hqe hqe' hqe'' a b d hval
      rw [← hy] at hdist
      have hlower : u3 ≤ |(a : ℝ) / q + b / (QQ ps e' : ℝ) + d / (QQ ps e'' : ℝ)| := by
        have hnn : ¬ Near P e e' e'' a b d := fun hn => h4 ⟨hn, h1, h2, h3⟩
        have h5' : exp (-t / 2) ≤ |(a : ℝ) + b * exp (-(lam P e' - lam P e))
            + d * exp (-(lam P e'' - lam P e))| := by
          by_contra hc
          exact hnn ⟨hr0, by rw [← ht]; exact not_le.1 hc⟩
        have e1 : (a : ℝ) / q + b / (QQ ps e' : ℝ) + d / (QQ ps e'' : ℝ)
            = ((a : ℝ) + b * exp (-(lam P e' - lam P e))
              + d * exp (-(lam P e'' - lam P e))) / q := by
          rw [neg_sub, neg_sub, exp_sub, exp_sub, hQexp e', hQexp e'', hqexp]
          field_simp
        rw [e1, abs_div, abs_of_pos hq0, hu3, ← neg_div]
        exact div_le_div_of_nonneg_right h5' hq0.le
      refine Phi_le E h rest2 hmemrest2 u3 (le_trans h84 hu3X) _
        (le_trans hlower (le_of_eq hdist.symm)) 0 (exp_pos _) hG fun j hj => ?_
      have e3 : u3 * (QQ ps rest2[j] : ℝ) = exp (lam P rest2[j] - lam P e - t / 2) := by
        rw [hu3, sub_eq_add_neg (lam P rest2[j] - lam P e), exp_add, ← hratio]
        ring
      rw [e3, ← exp_add]
      refine exp_le_exp.2 ?_
      have hg := growth3 P (e := e) hrest2 hthree j hj
      rw [← ht] at hg
      rw [Nat.sub_zero]
      have e4 : 1.6 * t * (((j / 3 : ℕ) : ℝ) + 1)
          = 1.6 * t * ((j / 3 : ℕ) : ℝ) + 1.1 * t + t / 2 := by ring
      linarith
    -- the near-resonant frequencies carry a factor at the heavy period
    set ε : ℝ := Ak R * exp (-(c1 R * t)) with hε
    have hε0 : 0 ≤ ε := mul_nonneg hAk (exp_pos _).le
    have hheavy : ∃ i : Fin 3, ∀ (r : ZMod q) (s : ZMod (QQ ps e')) (c : ZMod (QQ ps e'')),
        InR P e e' e'' r.valMinAbs s.valMinAbs c.valMinAbs →
          (i = 0 → κ r ≤ ε ∧ |r.valMinAbs| ≤ (M : ℤ))
          ∧ (i = 1 → κ' s ≤ ε ∧ |s.valMinAbs| ≤ (M : ℤ))
          ∧ (i = 2 → κ'' c ≤ ε ∧ |c.valMinAbs| ≤ (M : ℤ)) := by
      by_cases hex : ∃ a b d : ℤ, InR P e e' e'' a b d
      swap
      · exact ⟨0, fun r s c hin => absurd ⟨_, _, _, hin⟩ hex⟩
      obtain ⟨a0, b0, d0, h0⟩ := hex
      have hh : HasHeavy P B (e, e', e'') := heavy_exists P E.S he htl.2 hns h0
      obtain ⟨i, W, hW, hphi⟩ := phi_heavy P R B E.S htl hh
      have hW3 : 3 / (4 * R) ≤ (W : ℝ) := le_trans E.hB (by exact_mod_cast hW.1)
      have hsmallker : ∀ (g : Per), Λ ≤ lam P g → lam P e ≤ lam P g →
          phi P R B A Λ g = wW R W → ∀ v : ZMod (QQ ps g), (W : ℤ) ∣ v.valMinAbs →
          v.valMinAbs ≠ 0 → |v.valMinAbs| ≤ (M : ℤ) → kap (WW E g) (QQ ps g) v ≤ ε := by
        intro g hg heg hfg v hdvd hv0 hvM
        have hv : v ≠ 0 := fun hc => hv0 (by rw [hc, ZMod.valMinAbs_zero])
        have h4v : 4 * |v.valMinAbs| ≤ (QQ ps g : ℤ) := by
          have h1 : (q : ℝ) ≤ (QQ ps g : ℝ) := by
            rw [← hqexp, ← hQexp g]; exact exp_le_exp.2 heg
          have h2 : 4 * (M : ℝ) ≤ (QQ ps g : ℝ) := by linarith
          have h3 : 4 * (M : ℤ) ≤ (QQ ps g : ℤ) := by exact_mod_cast h2
          omega
        have hk := (kernel_lemma E.hR0 E.hR2 (adm_phi P R B A Λ E.hR0 E.hB g) (QQ ps g)
          (E.late hg).2.2.1).2.2.2 W hW3 hfg v hdvd hv h4v
        refine le_trans hk (mul_le_mul_of_nonneg_left (exp_le_exp.2 (neg_le_neg
          (mul_le_mul_of_nonneg_left ?_ hc1.le))) hAk)
        have h1 : t ^ 2 ≤ (QQ ps g : ℝ) := by
          refine le_trans hsqQ ?_
          rw [← hqexp, ← hQexp g]
          exact exp_le_exp.2 heg
        have h2 := sqrt_le_sqrt h1
        rwa [sqrt_sq ht0.le] at h2
      refine ⟨i, fun r s c hin => ?_⟩
      have hent := hW.2 _ _ _ hin
      refine ⟨fun hi => ?_, fun hi => ?_, fun hi => ?_⟩
      · rw [hi] at hent hphi
        exact ⟨hsmallker e he le_rfl hphi r hent.1 hent.2 hin.2.1, hin.2.1⟩
      · rw [hi] at hent hphi
        exact ⟨hsmallker e' he' hee'.le hphi s hent.1 hent.2 hin.2.2.1, hin.2.2.1⟩
      · rw [hi] at hent hphi
        exact ⟨hsmallker e'' he'' hee''.le hphi c hent.1 hent.2 hin.2.2.2, hin.2.2.2⟩
    have hnearsum : ∑ r : ZMod q, ∑ s : ZMod (QQ ps e'), ∑ c : ZMod (QQ ps e''),
        (if InR P e e' e'' r.valMinAbs s.valMinAbs c.valMinAbs then κ r * κ' s * κ'' c else 0)
        ≤ (2 * (M : ℝ) + 1) * ε * (2 * sstar R) * (2 * sstar R) := by
      obtain ⟨i, hi⟩ := hheavy
      have hcount : ∀ (g : ℕ) [NeZero g], (∑ v : ZMod g,
          (if |v.valMinAbs| ≤ (M : ℤ) then ε else 0)) ≤ (2 * (M : ℝ) + 1) * ε := by
        intro g _
        rw [← sum_filter, sum_const, nsmul_eq_mul]
        refine mul_le_mul_of_nonneg_right ?_ hε0
        exact_mod_cast card_small g M
      have hind0 : ∀ (g : ℕ) [NeZero g] (v : ZMod g),
          0 ≤ (if |v.valMinAbs| ≤ (M : ℤ) then ε else 0) := by
        intro g _ v
        split_ifs <;> [exact hε0; exact le_rfl]
      have hmain : ∀ (a1 : ZMod q → ℝ) (a2 : ZMod (QQ ps e') → ℝ) (a3 : ZMod (QQ ps e'') → ℝ),
          (∀ r, 0 ≤ a1 r) → (∀ s, 0 ≤ a2 s) → (∀ c, 0 ≤ a3 c) →
          (∀ r s c, InR P e e' e'' r.valMinAbs s.valMinAbs c.valMinAbs →
            κ r * κ' s * κ'' c ≤ a1 r * a2 s * a3 c) →
          ∑ r : ZMod q, ∑ s : ZMod (QQ ps e'), ∑ c : ZMod (QQ ps e''),
            (if InR P e e' e'' r.valMinAbs s.valMinAbs c.valMinAbs then κ r * κ' s * κ'' c else 0)
            ≤ (∑ r, a1 r) * (∑ s, a2 s) * (∑ c, a3 c) := by
        intro a1 a2 a3 h1 h2 h3 hle
        rw [← sum3_eq]
        refine sum_le_sum fun r _ => sum_le_sum fun s _ => sum_le_sum fun c _ => ?_
        split_ifs with hin
        · exact hle r s c hin
        · exact mul_nonneg (mul_nonneg (h1 r) (h2 s)) (h3 c)
      have hM1 : 0 ≤ (2 * (M : ℝ) + 1) * ε := mul_nonneg (by positivity) hε0
      have hs0 : 0 ≤ ∑ r, κ r := sum_nonneg fun r _ => hκ0 r
      have hs1 : 0 ≤ ∑ s, κ' s := sum_nonneg fun s _ => hκ'0 s
      have hs2 : 0 ≤ ∑ c, κ'' c := sum_nonneg fun c _ => hκ''0 c
      have h3 : i = 0 ∨ i = 1 ∨ i = 2 := by
        have : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
        exact this i
      rcases h3 with h0 | h0 | h0
      · refine le_trans (hmain (fun r => if |r.valMinAbs| ≤ (M : ℤ) then ε else 0) κ' κ''
          (hind0 q) hκ'0 hκ''0 fun r s c hin => ?_) ?_
        · obtain ⟨hk, hs⟩ := (hi r s c hin).1 h0
          rw [if_pos hs]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hk (hκ'0 s)) (hκ''0 c)
        · exact mul_le_mul (mul_le_mul (hcount q) hκ's hs1 hM1) hκ''s hs2
            (mul_nonneg hM1 hβ0)
      · refine le_trans (hmain κ (fun s => if |s.valMinAbs| ≤ (M : ℤ) then ε else 0) κ''
          hκ0 (hind0 (QQ ps e')) hκ''0 fun r s c hin => ?_) ?_
        · obtain ⟨hk, hs⟩ := (hi r s c hin).2.1 h0
          rw [if_pos hs]
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hk (hκ0 r)) (hκ''0 c)
        · have h4 := mul_le_mul (mul_le_mul hκs (hcount (QQ ps e'))
            (sum_nonneg fun s _ => hind0 (QQ ps e') s) hβ0) hκ''s hs2 (mul_nonneg hβ0 hM1)
          refine le_trans h4 (le_of_eq (by ring))
      · refine le_trans (hmain κ κ' (fun c => if |c.valMinAbs| ≤ (M : ℤ) then ε else 0)
          hκ0 hκ'0 (hind0 (QQ ps e'')) fun r s c hin => ?_) ?_
        · obtain ⟨hk, hs⟩ := (hi r s c hin).2.2 h0
          rw [if_pos hs]
          exact mul_le_mul_of_nonneg_left hk (mul_nonneg (hκ0 r) (hκ'0 s))
        · have h4 := mul_le_mul (mul_le_mul hκs hκ's hs1 hβ0) (hcount (QQ ps e''))
            (sum_nonneg fun c _ => hind0 (QQ ps e'') c) (mul_nonneg hβ0 hβ0)
          refine le_trans h4 (le_of_eq (by ring))
    have hstep2 : ∀ r : ZMod q, κ r * HH E N X (e' :: e'' :: rest2) (emb q N r)
        ≤ κ r * ∑ s, κ' s * ∑ c, κ'' c
            * HH E N X rest2 (emb q N r + emb (QQ ps e') N s + emb (QQ ps e'') N c) := by
      intro r
      refine le_trans (hstep1 r) (mul_le_mul_of_nonneg_left (sum_le_sum fun s _ => ?_) (hκ0 r))
      exact mul_le_mul_of_nonneg_left (HH_cons E h he'' hqe'' rest2 _) (hκ'0 s)
    refine le_trans (sum_le_sum fun r _ => hstep2 r) ?_
    refine le_trans (sum3_le (univ.erase (0 : ZMod q)) κ κ' κ'' hκ0 hκ'0 hκ''0
      (fun r => (M : ℤ) < |r.valMinAbs|) (fun s => (M : ℤ) < |s.valMinAbs|)
      (fun c => (M : ℤ) < |c.valMinAbs|)
      (fun r s c => InR P e e' e'' r.valMinAbs s.valMinAbs c.valMinAbs) hΦ30 _ hbound3) ?_
    have h1 : (∑ r : ZMod q, if (M : ℤ) < |r.valMinAbs| then κ r else 0) ≤ ε :=
      kap_far E he le_rfl he
    have h2 : (∑ s : ZMod (QQ ps e'), if (M : ℤ) < |s.valMinAbs| then κ' s else 0) ≤ ε :=
      kap_far E he' hee'.le he
    have h3 : (∑ c : ZMod (QQ ps e''), if (M : ℤ) < |c.valMinAbs| then κ'' c else 0) ≤ ε :=
      kap_far E he'' hee''.le he
    have hs0 : 0 ≤ ∑ r, κ r := sum_nonneg fun r _ => hκ0 r
    have hs1 : 0 ≤ ∑ s, κ' s := sum_nonneg fun s _ => hκ'0 s
    have hs2 : 0 ≤ ∑ c, κ'' c := sum_nonneg fun c _ => hκ''0 c
    have i1 : 0 ≤ ∑ r : ZMod q, if (M : ℤ) < |r.valMinAbs| then κ r else 0 :=
      sum_nonneg fun r _ => by split_ifs <;> [exact hκ0 r; exact le_rfl]
    have i2 : 0 ≤ ∑ s : ZMod (QQ ps e'), if (M : ℤ) < |s.valMinAbs| then κ' s else 0 :=
      sum_nonneg fun s _ => by split_ifs <;> [exact hκ'0 s; exact le_rfl]
    have i3 : 0 ≤ ∑ c : ZMod (QQ ps e''), if (M : ℤ) < |c.valMinAbs| then κ'' c else 0 :=
      sum_nonneg fun c _ => by split_ifs <;> [exact hκ''0 c; exact le_rfl]
    have b1 := mul_le_mul (mul_le_mul h1 hκ's hs1 hε0) hκ''s hs2 (mul_nonneg hε0 hβ0)
    have b2 := mul_le_mul (mul_le_mul hκs h2 i2 hβ0) hκ''s hs2 (mul_nonneg hβ0 hε0)
    have b3 := mul_le_mul (mul_le_mul hκs hκ's hs1 hβ0) h3 i3 (mul_nonneg hβ0 hβ0)
    have b4 := mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hκs hΦ30) hκ's hs1
      (mul_nonneg hΦ30 hβ0)) hκ''s hs2 (mul_nonneg (mul_nonneg hΦ30 hβ0) hβ0)
    refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add b1 b2) b3) b4) hnearsum) ?_
    have hexp2 : ε ≤ 2 * Ak R / c1 R ^ 2 / t ^ 2 := by
      have h3' := exp_neg_le_pow (mul_pos hc1 ht0) 2
      rw [show ((Nat.factorial 2 : ℕ) : ℝ) = 2 by norm_num [Nat.factorial]] at h3'
      refine le_trans (mul_le_mul_of_nonneg_left h3' hAk) (le_of_eq ?_)
      rw [mul_pow]
      field_simp
    have hexp4 : (2 * (M : ℝ) + 1) * ε ≤ 120 * Ak R / c1 R ^ 4 / t ^ 2 := by
      have h3' := exp_neg_le_pow (mul_pos hc1 ht0) 4
      rw [show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial]] at h3'
      have hM2 : 2 * (M : ℝ) + 1 ≤ 5 * t ^ 2 := by
        have h4 := Mt_le P e
        rw [← ht, ← hM] at h4
        have h5' := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 5) h5 2
        linarith
      have h6 := mul_le_mul hM2 (mul_le_mul_of_nonneg_left h3' hAk) hε0 (by positivity)
      refine le_trans h6 (le_of_eq ?_)
      rw [mul_pow]
      field_simp
      ring
    have hPhi3 : Φ3 ≤ Cphi R 1 / t ^ 2 := by
      refine le_trans (div_le_div_of_nonneg_right (Cphi_mono E) (pow_nonneg (exp_pos _).le 3)) ?_
      refine div_le_div_of_nonneg_left (Cphi_nonneg E.hR0 1) ht2 ?_
      have h3' : t ≤ exp (1.1 * t) := by
        have := add_one_le_exp (1.1 * t)
        linarith
      exact le_trans (pow_le_pow_right₀ (by linarith) (by norm_num : 2 ≤ 3))
        (pow_le_pow_left₀ ht0.le h3' 3)
    have g1 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp2 hβ0) hβ0
    have g2 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp2 hβ0) hβ0
    have g3 := mul_le_mul_of_nonneg_left hexp2 (mul_nonneg hβ0 hβ0)
    have g4 := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hPhi3 hβ0) hβ0) hβ0
    have g5 := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hexp4 hβ0) hβ0
    refine le_trans (add_le_add (add_le_add (add_le_add (add_le_add g1 g2) g3) g4) g5) ?_
    have e5 : 2 * Ak R / c1 R ^ 2 / t ^ 2 * (2 * sstar R) * (2 * sstar R)
          + (2 * sstar R) * (2 * Ak R / c1 R ^ 2 / t ^ 2) * (2 * sstar R)
          + (2 * sstar R) * (2 * sstar R) * (2 * Ak R / c1 R ^ 2 / t ^ 2)
          + Cphi R 1 / t ^ 2 * (2 * sstar R) * (2 * sstar R) * (2 * sstar R)
          + 120 * Ak R / c1 R ^ 4 / t ^ 2 * (2 * sstar R) * (2 * sstar R)
        = (6 * (2 * sstar R) ^ 2 * Ak R / c1 R ^ 2 + (2 * sstar R) ^ 3 * Cphi R 1
          + 120 * (2 * sstar R) ^ 2 * Ak R / c1 R ^ 4) / t ^ 2 := by
      ring
    rw [e5]
    refine div_le_div_of_nonneg_right ?_ ht2.le
    unfold Kd
    linarith

/-! ### All factors -/

open Classical in
lemma chain_bound (E : Env ps P R B C Ts K Λ) (h : Sizes N X) (L : List Per)
    (hmem : ∀ f ∈ L, Λ ≤ lam P f ∧ 4 * QQ ps f ≤ X ∧ QQ ps f ∣ N) (hsort : Sorted P L)
    (hcomp : ∀ e ∈ L, ∀ f : Per, 1 ≤ f.2 → lam P e < lam P f → 4 * QQ ps f ≤ X → f ∈ L) :
    log (Vf (FF N X) (L.map (KK E N)) 0)
      ≤ (L.map (fun e => Kd R / tp P e ^ 2)).sum
        + log (2 * sstar R) * (L.countP (fun e => decide (Bad P B X e)) : ℝ) := by
  induction L with
  | nil =>
    simp only [List.map_nil, Vf, FF_zero h, log_one, List.sum_nil, List.countP_nil,
      Nat.cast_zero, mul_zero, add_zero, le_refl]
  | cons e L ih =>
    have hsort' := (List.pairwise_cons.1 hsort).2
    have habove := (List.pairwise_cons.1 hsort).1
    have hcomp' : ∀ f : Per, 1 ≤ f.2 → lam P e < lam P f → 4 * QQ ps f ≤ X → f ∈ L := by
      intro f h1 h2 h3
      rcases List.mem_cons.1 (hcomp e (by simp) f h1 h2 h3) with h0 | h0
      · rw [h0] at h2
        exact absurd h2 (lt_irrefl _)
      · exact h0
    have hrec := ih (fun f hf => hmem f (List.mem_cons_of_mem _ hf)) hsort' (fun a ha f h1 h2 h3 => by
      rcases List.mem_cons.1 (hcomp a (List.mem_cons_of_mem _ ha) f h1 h2 h3) with h0 | h0
      · rw [h0] at h2
        exact absurd h2 (not_lt.2 (habove a ha).le)
      · exact h0)
    have hstep := step_bound E h e L hmem hsort hcomp'
    have h1 := V_pos E h L
    have h2 := V_pos E h (e :: L)
    have e1 : Vf (FF N X) ((e :: L).map (KK E N)) 0
        = ff (FF N X) (KK E N e) (L.map (KK E N)) * Vf (FF N X) (L.map (KK E N)) 0 := by
      unfold ff
      rw [List.map_cons]
      exact (div_mul_cancel₀ _ (lt_of_lt_of_le one_pos h1).ne').symm
    have hff : 1 ≤ ff (FF N X) (KK E N e) (L.map (KK E N)) := (HH_basic E h (KK E N e) L).2.1
    rw [e1, log_mul (by linarith) (by linarith), List.map_cons, List.sum_cons, List.countP_cons]
    have e2 : ((L.countP (fun e => decide (Bad P B X e))
          + (if decide (Bad P B X e) = true then 1 else 0) : ℕ) : ℝ)
        = (L.countP (fun e => decide (Bad P B X e)) : ℝ) + (if Bad P B X e then 1 else 0) := by
      rw [Nat.cast_add]
      congr 1
      by_cases hb : Bad P B X e
      · rw [if_pos (by simpa using hb), if_pos hb, Nat.cast_one]
      · rw [if_neg (by simpa using hb), if_neg hb, Nat.cast_zero]
    rw [e2, mul_add]
    linarith

/-! ### Theorem 6.17 -/

/-- The seed level of the chain `i`: the largest level with `log` of the period below `Λ`. -/
noncomputable def seed (P : Logs) (Λ : ℝ) (i : Fin 3) : ℕ := ⌈sqrt (Λ / P.l i)⌉₊ - 1

lemma seed_iff (hΛ : 0 < Λ) (i : Fin 3) (m : ℕ) : seed P Λ i < m ↔ Λ ≤ lam P (i, m) := by
  have hl := l_pos' P i
  have hs : 0 < sqrt (Λ / P.l i) := sqrt_pos.2 (div_pos hΛ hl)
  have h1 : 0 < ⌈sqrt (Λ / P.l i)⌉₊ := Nat.ceil_pos.2 hs
  have h2 : seed P Λ i < m ↔ ⌈sqrt (Λ / P.l i)⌉₊ ≤ m := by unfold seed; omega
  rw [h2, Nat.ceil_le, sqrt_le_left (Nat.cast_nonneg _), div_le_iff₀ hl]
  rfl

noncomputable def retEmb (P : Logs) (Λ : ℝ) : (_ : Fin 3) × ℕ ↪ Per where
  toFun s := (s.1, seed P Λ s.1 + s.2 + 1)
  inj' := by
    rintro ⟨i, j⟩ ⟨i', j'⟩ hab
    obtain ⟨h1, h2⟩ := Prod.mk.inj hab
    dsimp only at h1 h2
    subst h1
    have : j = j' := by omega
    subst this
    rfl

lemma retEmb_apply (Λ : ℝ) (i : Fin 3) (j : ℕ) :
    retEmb P Λ ⟨i, j⟩ = (i, seed P Λ i + j + 1) := rfl

noncomputable def retained (ps : Fin 3 → ℕ) (P : Logs) (R Λ : ℝ) (X : ℕ) : Finset Per :=
  (univ.sigma (fun i => range (MM R ps i X - seed P Λ i))).map (retEmb P Λ)

lemma mem_retained {R Λ : ℝ} {X : ℕ} {e : Per} :
    e ∈ retained ps P R Λ X ↔ seed P Λ e.1 < e.2 ∧ e.2 ≤ MM R ps e.1 X := by
  unfold retained
  rw [Finset.mem_map]
  constructor
  · rintro ⟨⟨i, j⟩, hj, rfl⟩
    rw [mem_sigma, mem_range] at hj
    rw [retEmb_apply]
    dsimp only at hj ⊢
    omega
  · rintro ⟨h1, h2⟩
    refine ⟨⟨e.1, e.2 - seed P Λ e.1 - 1⟩, ?_, ?_⟩
    · rw [mem_sigma, mem_range]
      exact ⟨mem_univ _, by dsimp only; omega⟩
    · rw [retEmb_apply]
      exact Prod.ext rfl (by dsimp only; omega)

open Classical in
/-- `N_B(X)`: the number of `B`-small consecutive triples whose first period is at most `X`. -/
noncomputable def NB (ps : Fin 3 → ℕ) (P : Logs) (B X : ℕ) : ℕ :=
  ((univ ×ˢ range (X + 1) : Finset Per).filter
    (fun e => 1 ≤ e.2 ∧ QQ ps e ≤ X ∧ BStart P B e)).card

lemma l_le_two (i : Fin 3) : P.l i ≤ P.l 2 := by
  have h1 := P.h01
  have h2 := P.h12
  fin_cases i
  · exact (lt_trans h1 h2).le
  · exact h2.le
  · exact le_rfl

lemma level_of_lam {m T : ℕ} {i : Fin 3} (h : (T : ℝ) ^ 2 * P.l 2 ≤ lam P (i, m)) : T ≤ m := by
  unfold lam at h
  dsimp only at h
  have h1 : (T : ℝ) ^ 2 * P.l i ≤ (m : ℝ) ^ 2 * P.l i :=
    le_trans (mul_le_mul_of_nonneg_left (l_le_two i) (sq_nonneg _)) h
  have h2 := le_of_mul_le_mul_right h1 (l_pos' P i)
  have h3 := le_of_pow_le_pow_left₀ two_ne_zero (Nat.cast_nonneg _) h2
  exact_mod_cast h3

/-- The assumptions can be met, with seed levels as large as the support theorem needs. -/
lemma exists_env (hps : ∀ i, 2 ≤ ps i) (hl : ∀ i, P.l i = log (ps i)) (hsep : SepG P)
    (hR0 : 0 < R) (hR : R ≤ 1 / 16) (hB : 3 / (4 * R) ≤ (B : ℝ) + 1) :
    ∃ C : ℝ, ∃ Ts : ℕ, ∃ K Λ : ℝ, Env ps P R B C Ts K Λ ∧ 0 < Λ
      ∧ ∀ i, 16 * sstar R ≤ 2 ^ seed P Λ i := by
  obtain ⟨C, hC, Ts, hs⟩ := hsep
  set K : ℝ := 100 * (C + 1) + 10 * (24 * C + 3) with hK
  have hβ : 0 < 2 * sstar R := by
    have := one_le_beta R hR0 (lt_of_le_of_lt hR (by norm_num))
    linarith
  obtain ⟨t0, ht0⟩ := eventually_atTop.1 (eventually_big K (2 * sstar R) (sstar R) hβ)
  set T1 : ℕ := ⌈16 * sstar R⌉₊ with hT1
  set T : ℕ := Ts + T1 + 2 with hT
  set Λ : ℝ := max (t0 ^ 2) ((T : ℝ) ^ 2 * P.l 2) with hΛ
  have hTpos : (0 : ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hΛpos : 0 < Λ := lt_of_lt_of_le (mul_pos (pow_pos hTpos 2) (l_pos' P 2)) (le_max_right _ _)
  have hlev : ∀ e : Per, Λ ≤ lam P e → T ≤ e.2 := fun e he =>
    level_of_lam (i := e.1) (le_trans (le_max_right _ _) he)
  refine ⟨C, Ts, K, Λ, ⟨hps, hl, hR0, hR, hB, ⟨hC, hs, le_rfl, ?_, ?_⟩⟩, hΛpos, ?_⟩
  · intro e he
    refine ht0 _ ?_
    have h1 : t0 ^ 2 ≤ lam P e := le_trans (le_max_left _ _) he
    have h2 := sqrt_le_sqrt h1
    rw [sqrt_sq_eq_abs] at h2
    exact le_trans (le_abs_self _) h2
  · intro e he
    have := hlev e he
    omega
  · intro i
    have h1 : T1 ≤ seed P Λ i := by
      have h2 : (T : ℝ) ≤ sqrt (Λ / P.l i) := by
        refine le_sqrt_of_sq_le ?_
        rw [le_div_iff₀ (l_pos' P i)]
        exact le_trans (mul_le_mul_of_nonneg_left (l_le_two i) (sq_nonneg _)) (le_max_right _ _)
      have h3 : T ≤ ⌈sqrt (Λ / P.l i)⌉₊ := by
        have := le_trans h2 (Nat.le_ceil _)
        exact_mod_cast this
      unfold seed
      omega
    have h4 : (16 * sstar R) ≤ (T1 : ℝ) := Nat.le_ceil _
    have h5 : T1 ≤ 2 ^ seed P Λ i := le_trans h1 (Nat.lt_two_pow_self).le
    refine le_trans h4 ?_
    exact_mod_cast h5

/-- **Theorem 6.17.** `exp L_X ≤ C β_R ^ N_B(X)` for every large buffered `X`. -/
theorem loss_theorem (hps : ∀ i, 2 ≤ ps i) (hl : ∀ i, P.l i = log (ps i)) (hsep : SepG P)
    (hR0 : 0 < R) (hR : R ≤ 1 / 16) (hB : 3 / (4 * R) ≤ (B : ℝ) + 1) :
    ∃ (W : Fin 3 → ℕ → Window R (sstar R)) (m0 : Fin 3 → ℕ),
      (∀ i, 16 * sstar R ≤ 2 ^ m0 i) ∧
      ∃ CR : ℝ, ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X → Buffered R ps X →
        ∀ (N : ℕ) [NeZero N], X ∣ N → (∀ i, qq (ps i) (MM R ps i X) ∣ N) →
          V0 ps W m0 N X ≤ exp CR * (2 * sstar R) ^ NB ps P B X := by
  classical
  obtain ⟨C, Ts, K, Λ, E, hΛ, hseed⟩ := exists_env (R := R) (B := B) hps hl hsep hR0 hR hB
  set CR : ℝ := 6 * Kd R / 0.64 + 3 * log (2 * sstar R) with hCR
  refine ⟨fun i m => WW E (i, m), seed P Λ, hseed, CR, ⌈exp 16⌉₊ + 16,
    fun X hX hbuf N _ hXN hqN => ?_⟩
  have hsz : Sizes N X := ⟨le_trans (Nat.le_add_left _ _) hX, hXN⟩
  have hXr : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by have := hsz.X16; omega)
  have hlogX : 16 ≤ log X := by
    rw [le_log_iff_exp_le hXr]
    refine le_trans (Nat.le_ceil _) ?_
    exact_mod_cast le_trans (Nat.le_add_right _ _) hX
  have hR1 : R ≤ 1 := le_trans hR (by norm_num)
  set S := retained ps P R Λ X with hS
  -- facts about the retained periods
  have hret : ∀ e ∈ S, Λ ≤ lam P e ∧ 4 * QQ ps e ≤ X ∧ QQ ps e ∣ N ∧ 1 ≤ e.2 := by
    intro e he
    rw [hS, mem_retained] at he
    obtain ⟨h1, h2⟩ := he
    have h3 : Λ ≤ lam P e := (seed_iff (P := P) hΛ e.1 e.2).1 h1
    have hMne : MM R ps e.1 X ≠ 0 := by omega
    have hMP : (qq (ps e.1) (MM R ps e.1 X) : ℝ) * R ≤ X :=
      Nat.findGreatest_of_ne_zero (P := fun m => (qq (ps e.1) m : ℝ) * R ≤ X)
        (n := ⌈(X : ℝ) / R⌉₊) rfl hMne
    have h4 : qq (ps e.1) e.2 ≤ qq (ps e.1) (MM R ps e.1 X) :=
      Nat.le_of_dvd (Nat.pos_of_ne_zero (NeZero.ne _)) (qq_dvd _ h2)
    have h5 : (qq (ps e.1) e.2 : ℝ) * R ≤ X :=
      le_trans (mul_le_mul_of_nonneg_right (by exact_mod_cast h4) hR0.le) hMP
    refine ⟨h3, ?_, (qq_dvd _ h2).trans (hqN e.1), by omega⟩
    unfold QQ
    by_contra hc
    exact hbuf e.1 e.2 ⟨by exact_mod_cast not_le.1 hc, h5⟩
  have hin : ∀ f : Per, Λ ≤ lam P f → 4 * QQ ps f ≤ X → f ∈ S := by
    intro f h1 h2
    rw [hS, mem_retained]
    have h3 : (qq (ps f.1) f.2 : ℝ) ≤ X := by
      have : qq (ps f.1) f.2 ≤ X := by unfold QQ at h2; omega
      exact_mod_cast this
    have h4 : (qq (ps f.1) f.2 : ℝ) * R ≤ X :=
      le_trans (mul_le_of_le_one_right (Nat.cast_nonneg _) hR1) h3
    refine ⟨(seed_iff (P := P) hΛ f.1 f.2).2 h1,
      Nat.le_findGreatest (P := fun m => (qq (ps f.1) m : ℝ) * R ≤ X) ?_ h4⟩
    have h5 : f.2 ≤ qq (ps f.1) f.2 :=
      le_trans (Nat.lt_two_pow_self).le (qq_ge _ _ (hps f.1))
    have h6 : (f.2 : ℝ) ≤ (X : ℝ) / R := by
      have h7 : (f.2 : ℝ) ≤ X := le_trans (by exact_mod_cast h5) h3
      refine le_trans h7 ?_
      rw [le_div_iff₀ hR0]
      exact mul_le_of_le_one_right hXr.le hR1
    exact_mod_cast le_trans h6 (Nat.le_ceil _)
  -- the increasing list of the retained periods
  set le : Per → Per → Bool := fun a b => decide (lam P a ≤ lam P b) with hle
  set L := S.toList.mergeSort le with hL
  have hperm : L.Perm S.toList := List.mergeSort_perm _ _
  have hmemL : ∀ e, e ∈ L ↔ e ∈ S := fun e => by rw [hperm.mem_iff, mem_toList]
  have hnd : L.Nodup := hperm.nodup_iff.2 S.nodup_toList
  have hpw : L.Pairwise (fun a b => le a b = true) :=
    List.pairwise_mergeSort
      (fun a b c h1 h2 => by
        simp only [hle, decide_eq_true_eq] at h1 h2 ⊢; exact le_trans h1 h2)
      (fun a b => by
        simp only [hle, Bool.or_eq_true, decide_eq_true_eq]; exact le_total _ _) _
  have hsorted : Sorted P L := by
    refine (hpw.and hnd).imp_of_mem fun {a b} ha _ hab => ?_
    obtain ⟨h1, h2⟩ := hab
    simp only [hle, decide_eq_true_eq] at h1
    exact lt_of_le_of_ne h1 fun heq => h2 (lam_inj P (hret a ((hmemL a).1 ha)).2.2.2 heq)
  have hchain := chain_bound E hsz L
    (fun f hf => ⟨(hret f ((hmemL f).1 hf)).1, (hret f ((hmemL f).1 hf)).2.1,
      (hret f ((hmemL f).1 hf)).2.2.1⟩) hsorted
    (fun e he f _ h2 h3 => (hmemL f).2 (hin f (le_trans (hret e ((hmemL e).1 he)).1 h2.le) h3))
  -- `V0` is the value of the convolution
  have hV : V0 ps (fun i m => WW E (i, m)) (seed P Λ) N X = Vf (FF N X) (L.map (KK E N)) 0 := by
    refine V0_eq_Vf ps (fun i m => WW E (i, m)) (seed P Λ) hsz.m.1 (L.map (KK E N)) fun z => ?_
    rw [List.map_map, (hperm.map _).prod_eq, Finset.prod_map_toList]
    rw [hS]
    unfold retained KP
    rw [prod_map, prod_sigma]
    refine prod_congr rfl fun i _ => prod_congr rfl fun j hj => ?_
    have hmem : ((i, seed P Λ i + j + 1) : Per) ∈ S := by
      rw [hS, mem_retained]
      rw [mem_range] at hj
      dsimp only
      omega
    obtain ⟨h1, -, h3, -⟩ := hret _ hmem
    change (KK E N (i, seed P Λ i + j + 1)).k z = _
    rw [KK_eq E h1 h3]
    change kk (WW E (i, seed P Λ i + j + 1)) (QQ ps (i, seed P Λ i + j + 1))
      (ZMod.castHom h3 (ZMod (QQ ps (i, seed P Λ i + j + 1))) z) = _
    unfold khat
    congr 1
    rw [ZMod.castHom_apply, Int.cast_natCast, ZMod.natCast_val]
    rfl
  -- the summable terms
  have hsum : (L.map (fun e => Kd R / tp P e ^ 2)).sum ≤ 6 * Kd R / 0.64 := by
    rw [(hperm.map _).sum_eq, Finset.sum_map_toList, hS]
    unfold retained
    rw [sum_map, sum_sigma]
    have hKd := Kd_nonneg (R := R) hR0
    have hone : ∀ i : Fin 3, ∑ j ∈ range (MM R ps i X - seed P Λ i),
        Kd R / tp P (i, seed P Λ i + j + 1) ^ 2 ≤ 2 * Kd R / 0.64 := by
      intro i
      have h1 : ∀ j, Kd R / tp P (i, seed P Λ i + j + 1) ^ 2
          ≤ Kd R / 0.64 * (1 / ((seed P Λ i + j + 1 : ℕ) : ℝ) ^ 2) := by
        intro j
        have hm : (0 : ℝ) < ((seed P Λ i + j + 1 : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_pos _
        have h2 : (0.64 : ℝ) * ((seed P Λ i + j + 1 : ℕ) : ℝ) ^ 2
            ≤ tp P (i, seed P Λ i + j + 1) ^ 2 := by
          rw [tp_sq]
          unfold lam
          dsimp only
          have := mul_le_mul_of_nonneg_left (ThreePrimesCountsM18.l_ge P i)
            (sq_nonneg ((seed P Λ i + j + 1 : ℕ) : ℝ))
          have h3 := sq_nonneg ((seed P Λ i + j + 1 : ℕ) : ℝ)
          linarith
        rw [div_mul_div_comm, mul_one]
        exact div_le_div_of_nonneg_left hKd (by positivity) h2
      refine le_trans (sum_le_sum fun j _ => h1 j) ?_
      rw [← mul_sum]
      have h4 : ∑ j ∈ range (MM R ps i X - seed P Λ i),
          (1 : ℝ) / ((seed P Λ i + j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
        rw [← sum_image (f := fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2)
          (g := fun j => seed P Λ i + j + 1) (fun a _ b _ hab => by
            have : seed P Λ i + a + 1 = seed P Λ i + b + 1 := hab
            omega)]
        refine le_trans (sum_le_hasSum _ (fun k _ => by positivity) hasSum_zeta_two) ?_
        have h5 := pi_lt_d2
        have h6 := pow_le_pow_left₀ pi_pos.le h5.le 2
        have h7 : (3.15 : ℝ) ^ 2 ≤ 12 := by norm_num
        linarith
      refine le_trans (mul_le_mul_of_nonneg_left h4 (div_nonneg hKd (by norm_num)))
        (le_of_eq (by ring))
    refine le_trans (sum_le_sum fun i _ => hone i) (le_of_eq ?_)
    rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  -- the exceptional periods
  have hcount : L.countP (fun e => decide (Bad P B X e)) ≤ NB ps P B X + 3 := by
    rw [hperm.countP_eq]
    have e1 : S.toList.countP (fun e => decide (Bad P B X e))
        = (S.filter (fun e => Bad P B X e)).card := by
      rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (S.nodup_toList.filter _),
        List.toFinset_filter, toList_toFinset]
      simp only [decide_eq_true_eq]
    rw [e1]
    have hsub : S.filter (fun e => Bad P B X e) ⊆ S.filter (fun e => BStart P B e)
        ∪ S.filter (fun e => log X - log 4 - sqrt (log X) / 2 < lam P e) := by
      intro e he
      rw [mem_filter] at he
      rw [mem_union, mem_filter, mem_filter]
      rcases he.2 with h1 | h1
      · exact Or.inl ⟨he.1, h1⟩
      · exact Or.inr ⟨he.1, h1⟩
    refine le_trans (card_le_card hsub) (le_trans (card_union_le _ _) (add_le_add ?_ ?_))
    · unfold NB
      refine card_le_card fun e he => ?_
      rw [mem_filter] at he
      obtain ⟨-, h2, -, h4⟩ := hret e he.1
      have h5 : QQ ps e ≤ X := by omega
      have h6 : e.2 ≤ QQ ps e := le_trans (Nat.lt_two_pow_self).le (qq_ge _ _ (hps e.1))
      rw [mem_filter, mem_product, mem_range]
      exact ⟨⟨mem_univ _, by omega⟩, h4, h5, he.2⟩
    · have h1 : (S.filter (fun e => log X - log 4 - sqrt (log X) / 2 < lam P e)).card
          ≤ (univ : Finset (Fin 3)).card := by
        refine card_le_card_of_injOn Prod.fst (fun _ _ => mem_univ _) fun a ha b hb hab => ?_
        rw [Finset.mem_coe, mem_filter] at ha hb
        have hlog4 : log 4 < 1.4 := by
          have h2 : log 4 = 2 * log 2 := by
            rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]; push_cast; ring
          have := log_two_lt_d9
          linarith
        have hsq : sqrt (log X) ≤ log X / 4 := by
          rw [sqrt_le_left (by linarith)]
          have h2 := mul_le_mul_of_nonneg_right hlogX (show 0 ≤ log X by linarith)
          have e2 : (log X / 4) ^ 2 = log X * log X / 16 := by ring
          linarith
        have no : ∀ x y : Per, x ∈ S → y ∈ S → log X - log 4 - sqrt (log X) / 2 < lam P x →
            x.1 = y.1 → lam P x < lam P y → False := by
          intro x y hx hy hxl hxy hlt
          have h2 := gap_one P hxy hlt
          have h3 : log X / 4 ≤ lam P x := by linarith
          have h4 : sqrt (log X) / 2 ≤ tp P x := by
            have h5 := sqrt_le_sqrt h3
            rw [sqrt_div (by linarith),
              show sqrt 4 = 2 by
                rw [show (4 : ℝ) = 2 ^ 2 by norm_num, sqrt_sq (by norm_num)]] at h5
            exact h5
          have h6 : lam P y ≤ log X - log 4 := by
            obtain ⟨-, h7, -, -⟩ := hret y hy
            have h8 : 4 * (QQ ps y : ℝ) ≤ X := by exact_mod_cast h7
            rw [← exp_lam ps P hps hl y] at h8
            have h9 := log_le_log (by positivity) h8
            rw [log_mul (by norm_num) (exp_pos _).ne', log_exp] at h9
            linarith
          have h10 : 0 < sqrt (log X) := sqrt_pos.2 (by linarith)
          linarith
        rcases lt_trichotomy (lam P a) (lam P b) with h2 | h2 | h2
        · exact (no a b ha.1 hb.1 ha.2 hab h2).elim
        · exact lam_inj P (hret a ha.1).2.2.2 h2
        · exact (no b a hb.1 ha.1 hb.2 hab.symm h2).elim
      simpa using h1
  have hlogβ : 0 ≤ log (2 * sstar R) := log_nonneg E.beta1
  have hfinal : log (Vf (FF N X) (L.map (KK E N)) 0)
      ≤ CR + log (2 * sstar R) * (NB ps P B X : ℝ) := by
    have h1 : (L.countP (fun e => decide (Bad P B X e)) : ℝ) ≤ (NB ps P B X : ℝ) + 3 := by
      exact_mod_cast hcount
    have h2 := mul_le_mul_of_nonneg_left h1 hlogβ
    rw [mul_add] at h2
    rw [hCR]
    linarith
  have hVpos : 0 < Vf (FF N X) (L.map (KK E N)) 0 := lt_of_lt_of_le one_pos (V_pos E hsz L)
  have hβpos : 0 < 2 * sstar R := lt_of_lt_of_le one_pos E.beta1
  rw [hV]
  have h3 := exp_le_exp.2 hfinal
  rw [exp_log hVpos, exp_add, mul_comm (log (2 * sstar R)), exp_nat_mul, exp_log hβpos] at h3
  exact h3

/-! ### Corollary 6.18 -/

/-- **Corollary 6.18.** At least `c X² β_R ^ (-N_B(X))` pairs of shifts are realised. -/
theorem realised_count (hps : ∀ i, 2 ≤ ps i) (hl : ∀ i, P.l i = log (ps i)) (hsep : SepG P)
    (hR0 : 0 < R) (hR : R ≤ 1 / 16) (hB : 3 / (4 * R) ≤ (B : ℝ) + 1) :
    ∃ c : ℝ, 0 < c ∧ ∃ X0 : ℕ, ∀ X : ℕ, X0 ≤ X → Buffered R ps X →
      ∃ (S : Finset (Fin 2 → ℤ)) (u : (Fin 2 → ℤ) → ℤ),
        c * (X : ℝ) ^ 2 ≤ (2 * sstar R) ^ NB ps P B X * S.card ∧
        (∀ w ∈ S, ∀ i, |w i| ≤ 2 * (X : ℤ)) ∧ (∀ w ∈ S, |u w| ≤ (X : ℤ)) ∧
        (∀ w ∈ S, TwoPrimesEffective.Small (ps 0) (2 * R) (u w)) ∧
        (∀ w ∈ S, ∀ i : Fin 2, TwoPrimesEffective.Small (ps i.succ) (2 * R) (u w - w i)) := by
  obtain ⟨W, m0, hseed, CR, X1, hloss⟩ :=
    loss_theorem (ps := ps) (P := P) (R := R) (B := B) hps hl hsep hR0 hR hB
  obtain ⟨K, hK, X2, hsupp⟩ := support_theorem ps W m0 hps hR0 hR hseed
  refine ⟨(K * exp CR)⁻¹, inv_pos.2 (mul_pos hK (exp_pos _)), max X1 (max X2 1),
    fun X hX hbuf => ?_⟩
  have hX1 : X1 ≤ X := le_trans (le_max_left _ _) hX
  have hX2 : X2 ≤ X := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hX
  have hXpos : 0 < X := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hX
  set N : ℕ := X * (2 * (X + 1 + Qmax R ps X)) * ∏ i, qq (ps i) (MM R ps i X) with hN
  have hNpos : 0 < N := by
    rw [hN]
    refine Nat.mul_pos (Nat.mul_pos hXpos (by omega)) (prod_pos fun i _ => ?_)
    exact Nat.pos_of_ne_zero (NeZero.ne _)
  haveI : NeZero N := ⟨hNpos.ne'⟩
  have h1 : X ∣ N := (Nat.dvd_mul_right _ _).trans (Nat.dvd_mul_right _ _)
  have h2 : 2 * (X + 1 + Qmax R ps X) ∣ N :=
    (Nat.dvd_mul_left _ _).trans (Nat.dvd_mul_right _ _)
  have h3 : ∀ i, qq (ps i) (MM R ps i X) ∣ N := fun i =>
    (dvd_prod_of_mem (fun i => qq (ps i) (MM R ps i X)) (mem_univ i)).trans (Nat.dvd_mul_left _ _)
  obtain ⟨S, u, hcard, hw, hu, hs0, hs1⟩ := hsupp X hX2 hbuf N h1 h2 h3
  refine ⟨S, u, ?_, hw, hu, hs0, hs1⟩
  have h4 := hloss X hX1 hbuf N h1 h3
  have h5 : (X : ℝ) ^ 2 ≤ K * (exp CR * (2 * sstar R) ^ NB ps P B X) * S.card :=
    le_trans hcard (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h4 hK.le)
      (Nat.cast_nonneg _))
  rw [inv_mul_le_iff₀ (mul_pos hK (exp_pos _))]
  refine le_trans h5 (le_of_eq (by ring))

/-! ### Relation (5.3) -/

/-- **The counting relation.** `N_B(X) ≤ C_B (2 sqrt (log X)) + O(1)`, counted over level vectors. -/
theorem count_relation (hps : ∀ i, 2 ≤ ps i) (hl : ∀ i, P.l i = log (ps i)) (B T : ℕ) :
    ∃ C : ℕ, ∀ X : ℕ, 1 ≤ X → ∃ S : Finset (Fin 3 → ℕ),
      (∀ z ∈ S, ThreePrimesCountsM18.Late T z ∧ ThreePrimesCountsM18.Small P B z
        ∧ (z 0 : ℝ) ≤ 2 * sqrt (log X))
      ∧ NB ps P B X ≤ S.card + C := by
  classical
  obtain ⟨T3, h3⟩ := ThreePrimesIndepM20.three_chains P B
  obtain ⟨T4, K4, h4⟩ := ThreePrimesCountsM18.tight P B
  set Tm : ℕ := max T (max T3 T4) + 1 with hTm
  set Λ : ℝ := max ((Tm : ℝ) ^ 2 * P.l 2) (((K4 : ℝ) + 1) ^ 2) with hΛ
  set N0 : ℕ := ⌈sqrt (Λ / 0.69)⌉₊ + 1 with hN0
  refine ⟨3 * N0, fun X hX => ?_⟩
  have hXr : (0 : ℝ) < X := by exact_mod_cast hX
  have hlogX : 0 ≤ log X := log_nonneg (by exact_mod_cast hX)
  set A := ((univ ×ˢ range (X + 1) : Finset Per).filter
    (fun e => 1 ≤ e.2 ∧ QQ ps e ≤ X ∧ BStart P B e)) with hA
  set Q : Per → (Fin 3 → ℕ) → Prop := fun e z =>
    (ThreePrimesCountsM18.Late T z ∧ ThreePrimesCountsM18.Small P B z
      ∧ (z 0 : ℝ) ≤ 2 * sqrt (log X)) ∧ z e.1 = e.2 ∧ ∀ i, lam P e ≤ lam P (i, z i) with hQ
  have hex : ∀ e ∈ A, Λ ≤ lam P e → ∃ z, Q e z := by
    intro e he hΛe
    rw [hA, mem_filter] at he
    obtain ⟨-, -, hqX, e2, e3, hn2, hn3, a, b, c, hnear, ha, hb, hc⟩ := he
    have h12 := hn2.2.1
    have h23 := hn3.2.1
    have hlev : ∀ g : Per, lam P e ≤ lam P g → Tm ≤ g.2 := fun g hg =>
      level_of_lam (P := P) (i := g.1) (le_trans (le_max_left _ _) (le_trans hΛe hg))
    have l1 := hlev e le_rfl
    have l2 := hlev e2 h12.le
    have l3 := hlev e3 (lt_trans h12 h23).le
    have hnear' := hnear.2
    rw [tp_eq] at hnear'
    have hdist := h3 e.1 e2.1 e3.1 e.2 e2.2 e3.2 a b c (by omega) (by omega) (by omega) h12 h23
      hnear.1 ha hb hc hnear'
    set g : Fin 3 → Fin 3 := ![e.1, e2.1, e3.1] with hg
    have hginj : Function.Injective g := by
      obtain ⟨d1, d2, d3⟩ := hdist
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [hg] at hij ⊢ <;>
        first
        | exact d1 hij | exact d1 hij.symm | exact d2 hij | exact d2 hij.symm
        | exact d3 hij | exact d3 hij.symm
    set σ : Equiv.Perm (Fin 3) := Equiv.ofBijective g (Finite.injective_iff_bijective.1 hginj)
      with hσ
    set tri3 : Fin 3 → Per := ![e, e2, e3] with htri
    have hfst : ∀ k, (tri3 k).1 = σ k := by
      intro k
      rw [hσ, Equiv.ofBijective_apply, htri, hg]
      fin_cases k <;> rfl
    set z : Fin 3 → ℕ := fun i => (tri3 (σ.symm i)).2 with hz
    have hper : ∀ k, ((σ k, z (σ k)) : Per) = tri3 k := by
      intro k
      refine Prod.ext (hfst k).symm ?_
      simp only [hz, Equiv.symm_apply_apply]
    have hLam : ∀ k, ThreePrimesCountsM18.Lam P z (σ k) = lam P (tri3 k) := by
      intro k
      rw [← hper k]
      rfl
    have hLate : ∀ T' : ℕ, T' ≤ Tm → ThreePrimesCountsM18.Late T' z := by
      intro T' hT' i
      have h5 : lam P e ≤ lam P (tri3 (σ.symm i)) := by
        generalize σ.symm i = k
        fin_cases k
        · exact le_rfl
        · exact h12.le
        · exact (lt_trans h12 h23).le
      exact le_trans hT' (hlev _ h5)
    have hres : ThreePrimesCountsM18.Res P B z σ a b c := by
      refine ⟨?_, ?_, hnear.1, ha, hb, hc, ?_⟩
      · rw [hLam 0, hLam 1]; exact h12
      · rw [hLam 1, hLam 2]; exact h23
      · unfold ThreePrimesCountsM18.XX ThreePrimesCountsM18.YY ThreePrimesCountsM18.tt
        rw [hLam 0, hLam 1, hLam 2]
        exact hnear.2
    obtain ⟨-, -, -, hY⟩ := h4 z σ a b c (hLate T4 (by omega)) hres
    unfold ThreePrimesCountsM18.YY ThreePrimesCountsM18.tt at hY
    rw [hLam 0, hLam 2] at hY
    change lam P e3 - lam P e ≤ K4 * log (tp P e) at hY
    have htK : (K4 : ℝ) + 1 ≤ tp P e := by
      have h5 : ((K4 : ℝ) + 1) ^ 2 ≤ lam P e := le_trans (le_max_right _ _) hΛe
      have h6 := sqrt_le_sqrt h5
      rwa [sqrt_sq (by positivity)] at h6
    have ht1 : 1 ≤ tp P e := by
      have : (0 : ℝ) ≤ K4 := Nat.cast_nonneg _
      linarith
    have hKlog : (K4 : ℝ) * log (tp P e) ≤ lam P e := by
      have h5 : log (tp P e) ≤ tp P e :=
        le_trans (log_le_sub_one_of_pos (by linarith)) (by linarith)
      have h6 := mul_le_mul_of_nonneg_left h5 (Nat.cast_nonneg (α := ℝ) K4)
      have h7 := mul_le_mul_of_nonneg_right (show (K4 : ℝ) ≤ tp P e by linarith) (tp_nonneg P e)
      rw [← sq, tp_sq] at h7
      linarith
    have hlamX : lam P e ≤ log X := by
      rw [le_log_iff_exp_le hXr, exp_lam ps P hps hl e]
      exact_mod_cast hqX
    refine ⟨z, ⟨hLate T (by omega), ⟨σ, a, b, c, hres⟩, ?_⟩, ?_, ?_⟩
    · have h5 : lam P (tri3 (σ.symm 0)) ≤ lam P e3 := by
        generalize σ.symm 0 = k
        fin_cases k
        · exact (lt_trans h12 h23).le
        · exact h23.le
        · exact le_rfl
      have h6 : (tri3 (σ.symm 0)).1 = 0 := by rw [hfst, Equiv.apply_symm_apply]
      have h7 : lam P (tri3 (σ.symm 0)) = (z 0 : ℝ) ^ 2 * P.l 0 := by
        unfold lam
        rw [h6]
      have h8 : (z 0 : ℝ) ^ 2 * 0.69 ≤ 2 * log X := by
        have h9 := mul_le_mul_of_nonneg_left (ThreePrimesCountsM18.l_ge P 0) (sq_nonneg (z 0 : ℝ))
        linarith
      have h10 : (z 0 : ℝ) ^ 2 ≤ (2 * sqrt (log X)) ^ 2 := by
        rw [mul_pow, sq_sqrt hlogX]
        linarith
      exact le_of_pow_le_pow_left₀ two_ne_zero (mul_nonneg (by norm_num) (sqrt_nonneg _)) h10
    · have h6 : σ 0 = e.1 := (hfst 0).symm
      rw [← h6]
      simp only [hz, Equiv.symm_apply_apply]
      rfl
    · intro i
      have h5 := hper (σ.symm i)
      rw [Equiv.apply_symm_apply] at h5
      rw [h5]
      generalize σ.symm i = k
      fin_cases k
      · exact le_rfl
      · exact h12.le
      · exact (lt_trans h12 h23).le
  set zf : Per → (Fin 3 → ℕ) := fun e => if h : ∃ z, Q e z then Classical.choose h else 0 with hzf
  set Alate := A.filter (fun e => Λ ≤ lam P e) with hAlate
  have hzfQ : ∀ e ∈ Alate, Q e (zf e) := by
    intro e he
    rw [hAlate, mem_filter] at he
    have h5 := hex e he.1 he.2
    simp only [hzf, dif_pos h5]
    exact Classical.choose_spec h5
  have hinj : Set.InjOn zf (Alate : Set Per) := by
    intro a ha b hb hab
    have qa := hzfQ a ha
    have qb := hzfQ b hb
    have hA1 : 1 ≤ a.2 := by
      rw [Finset.mem_coe, hAlate, mem_filter, hA, mem_filter] at ha
      exact ha.1.2.1
    have e1 : ((a.1, zf a a.1) : Per) = a := Prod.ext rfl qa.2.1
    have e2 : ((b.1, zf b b.1) : Per) = b := Prod.ext rfl qb.2.1
    have h5 : lam P a ≤ lam P b := by
      have := qa.2.2 b.1
      rwa [hab, e2] at this
    have h6 : lam P b ≤ lam P a := by
      have := qb.2.2 a.1
      rwa [← hab, e1] at this
    exact lam_inj P hA1 (le_antisymm h5 h6)
  refine ⟨Alate.image zf, fun z hz => ?_, ?_⟩
  · obtain ⟨e, he, rfl⟩ := mem_image.1 hz
    exact (hzfQ e he).1
  · rw [card_image_of_injOn hinj]
    unfold NB
    rw [← hA, ← card_filter_add_card_filter_not (s := A) (fun e => Λ ≤ lam P e), ← hAlate]
    refine add_le_add le_rfl ?_
    have h5 : A.filter (fun e => ¬ Λ ≤ lam P e) ⊆ (univ ×ˢ range N0 : Finset Per) := by
      intro e he
      rw [mem_filter, not_le] at he
      rw [mem_product, mem_range]
      refine ⟨mem_univ _, ?_⟩
      have h6 : (e.2 : ℝ) ≤ sqrt (Λ / 0.69) := by
        refine le_sqrt_of_sq_le ?_
        rw [le_div_iff₀ (by norm_num)]
        have h7 := mul_le_mul_of_nonneg_left (ThreePrimesCountsM18.l_ge P e.1)
          (sq_nonneg (e.2 : ℝ))
        have h8 := he.2
        unfold lam at h8
        linarith
      have h9 : e.2 ≤ ⌈sqrt (Λ / 0.69)⌉₊ := by
        have := le_trans h6 (Nat.le_ceil _)
        exact_mod_cast this
      omega
    refine le_trans (card_le_card h5) (le_of_eq ?_)
    rw [card_product, card_univ, Fintype.card_fin, card_range]

end ThreePrimesStepM27
