import Mathlib

/-!
# Windows, kernels and the normalized convolution (diagonal density for three bases, Sections 6.2-6.3)

Everything takes place on the finite cyclic group `ZMod N`, `N` a common multiple of all the
moduli, so that all measures are finite sums.

* `IsMeas F`: `F` is the Fourier transform of a non-negative measure;
* `IsPD f c`: `f` is the inverse transform of the non-negative coefficients `c`;
* `tri m`: the triangle function, an autocorrelation of an interval;
* `Window R s`: the properties of the windows of Section 6.2 that Section 6.3 uses;
* the kernel of a window and the formal parts of Lemma 6.4;
* Lemma 6.5 (`conv_basic`, `conv_tail`).
-/

namespace ThreePrimesKernelsM22

open Finset Complex

variable {N : ℕ} [NeZero N]

/-! ### Characters -/

noncomputable def ee (x : ZMod N) : ℂ := ZMod.stdAddChar x

lemma ee_add (x y : ZMod N) : ee (x + y) = ee x * ee y := AddChar.map_add_eq_mul _ _ _

lemma ee_zero : ee (0 : ZMod N) = 1 := AddChar.map_zero_eq_one _

lemma ee_conj (x : ZMod N) : (starRingEnd ℂ) (ee x) = ee (-x) :=
  (AddChar.map_neg_eq_conj (ZMod.stdAddChar (N := N)) x).symm

lemma ee_norm (x : ZMod N) : ‖ee x‖ = 1 := AddChar.norm_apply _ _

lemma ee_re_le (x : ZMod N) : (ee x).re ≤ 1 := by
  have h := re_le_norm (ee x)
  rwa [ee_norm] at h

lemma sum_ee (b : ZMod N) : ∑ x : ZMod N, ee (x * b) = if b = 0 then (N : ℂ) else 0 := by
  have h := AddChar.sum_mulShift b (ZMod.isPrimitive_stdAddChar N)
  rw [ZMod.card] at h
  unfold ee
  rw [h]
  split_ifs <;> simp

lemma ee_int (j : ℤ) : ee (j : ZMod N) = exp (2 * Real.pi * I * j / N) :=
  ZMod.stdAddChar_coe j

/-- The squared modulus of a character sum as a double sum. -/
lemma normSq_sum_ee {ι : Type*} (s : Finset ι) (w : ι → ℝ) (v : ι → ZMod N) :
    ((‖∑ a ∈ s, (w a : ℂ) * ee (v a)‖ ^ 2 : ℝ) : ℂ)
      = ∑ a ∈ s, ∑ b ∈ s, (w a : ℂ) * (w b : ℂ) * ee (v a - v b) := by
  have h : ((‖∑ a ∈ s, (w a : ℂ) * ee (v a)‖ ^ 2 : ℝ) : ℂ)
      = (∑ a ∈ s, (w a : ℂ) * ee (v a))
        * (starRingEnd ℂ) (∑ b ∈ s, (w b : ℂ) * ee (v b)) := by
    rw [mul_conj, normSq_eq_norm_sq]
  rw [h, map_sum, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
  rw [map_mul, conj_ofReal, ee_conj, sub_eq_add_neg, ee_add]
  ring

/-! ### Transforms of non-negative measures -/

/-- `F` is the Fourier transform of the non-negative measure `a`. -/
def Rep (F a : ZMod N → ℝ) : Prop :=
  (∀ y, 0 ≤ a y) ∧ ∀ h, (F h : ℂ) = ∑ y, (a y : ℂ) * ee (h * y)

def IsMeas (F : ZMod N → ℝ) : Prop := ∃ a, Rep F a

lemma IsMeas.one : IsMeas (fun _ : ZMod N => (1:ℝ)) := by
  refine ⟨fun y => if y = 0 then 1 else 0, fun y => ?_, fun h => ?_⟩
  · show (0:ℝ) ≤ if y = 0 then 1 else 0
    split_ifs <;> norm_num
  · rw [Finset.sum_eq_single (0 : ZMod N)]
    · simp [ee_zero]
    · intro y _ hy; simp [hy]
    · simp

lemma IsMeas.mul {F G : ZMod N → ℝ} (hF : IsMeas F) (hG : IsMeas G) :
    IsMeas (fun h => F h * G h) := by
  obtain ⟨a, ha, hFa⟩ := hF
  obtain ⟨b, hb, hGb⟩ := hG
  refine ⟨fun y => ∑ z, a z * b (y - z), fun y => Finset.sum_nonneg fun z _ =>
    mul_nonneg (ha z) (hb _), fun h => ?_⟩
  push_cast
  rw [hFa, hGb, Finset.sum_mul_sum]
  simp only [Finset.sum_mul]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  refine Fintype.sum_equiv (Equiv.addRight z) _ _ (fun w => ?_)
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [mul_add, ee_add]
  ring

lemma IsMeas.prod {ι : Type*} (s : Finset ι) (F : ι → ZMod N → ℝ) (hF : ∀ i ∈ s, IsMeas (F i)) :
    IsMeas (fun h => ∏ i ∈ s, F i h) := by
  classical
  induction s using Finset.induction with
  | empty => simpa using IsMeas.one
  | insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hF i (Finset.mem_insert_self _ _)).mul
      (ih fun j hj => hF j (Finset.mem_insert_of_mem hj))

lemma Rep.total {F a : ZMod N → ℝ} (h : Rep F a) : F 0 = ∑ y, a y := by
  have h0 := h.2 0
  simp only [zero_mul, ee_zero, mul_one] at h0
  exact_mod_cast h0

lemma Rep.le_zero {F a : ZMod N → ℝ} (h : Rep F a) (k : ZMod N) : F k ≤ F 0 := by
  have hk := congrArg re (h.2 k)
  rw [ofReal_re, re_sum] at hk
  rw [h.total, hk]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [re_ofReal_mul]
  exact mul_le_of_le_one_right (h.1 y) (ee_re_le _)

/-! ### Functions with non-negative Fourier coefficients -/

def IsPD (f c : ZMod N → ℝ) : Prop :=
  (∀ h, 0 ≤ c h) ∧ ∀ y, (f y : ℂ) = (N : ℂ)⁻¹ * ∑ h, (c h : ℂ) * ee (h * y)

lemma IsPD.value_zero {f c : ZMod N → ℝ} (h : IsPD f c) : f 0 = (N : ℝ)⁻¹ * ∑ k, c k := by
  have h0 := h.2 0
  simp only [mul_zero, ee_zero, mul_one] at h0
  apply ofReal_injective
  push_cast
  exact h0

lemma IsPD.re_eq {f c : ZMod N → ℝ} (h : IsPD f c) (y : ZMod N) :
    f y = (N : ℝ)⁻¹ * ∑ k, c k * (ee (k * y)).re := by
  have h0 := congrArg re (h.2 y)
  have e : (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [ofReal_re, e, re_ofReal_mul, re_sum] at h0
  rw [h0]
  congr 1
  exact Finset.sum_congr rfl fun k _ => re_ofReal_mul _ _

lemma IsPD.le_zero {f c : ZMod N → ℝ} (h : IsPD f c) (y : ZMod N) : f y ≤ f 0 := by
  rw [h.re_eq y, h.value_zero]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_) (inv_nonneg.mpr
    (Nat.cast_nonneg _))
  exact mul_le_of_le_one_right (h.1 k) (ee_re_le _)

/-- Pairing a function with non-negative coefficients against a measure, with a shift. -/
lemma IsPD.pair {f c F a : ZMod N → ℝ} (hf : IsPD f c) (ha : Rep F a) (s : ZMod N) :
    ((∑ y, a y * f (y - s) : ℝ) : ℂ) = (N : ℂ)⁻¹ * ∑ h, (c h : ℂ) * (F h : ℂ) * ee (-(h * s)) := by
  have e : ∀ y, ((a y : ℂ) * (f (y - s) : ℂ))
      = (N : ℂ)⁻¹ * ∑ h, (c h : ℂ) * ((a y : ℂ) * ee (h * y)) * ee (-(h * s)) := by
    intro y
    rw [hf.2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    have e' : h * (y - s) = h * y + -(h * s) := by ring
    rw [e', ee_add]
    ring
  push_cast
  rw [Finset.sum_congr rfl fun y _ => e y, ← Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [ha.2 h, Finset.mul_sum, Finset.sum_mul]

lemma IsPD.pair_real {f c F a : ZMod N → ℝ} (hf : IsPD f c) (ha : Rep F a) :
    ∑ y, a y * f y = (N : ℝ)⁻¹ * ∑ h, c h * F h := by
  have h := hf.pair ha 0
  simp only [sub_zero, mul_zero, neg_zero, ee_zero, mul_one] at h
  apply ofReal_injective
  push_cast at h ⊢
  exact h

/-- Shifting does not increase the pairing when the transform of the measure is non-negative. -/
lemma IsPD.pair_shift_le {f c F a : ZMod N → ℝ} (hf : IsPD f c) (ha : Rep F a)
    (hF : ∀ h, 0 ≤ F h) (s : ZMod N) : ∑ y, a y * f (y - s) ≤ ∑ y, a y * f y := by
  have h := congrArg re (hf.pair ha s)
  have e : (N : ℂ)⁻¹ = (((N : ℝ)⁻¹ : ℝ) : ℂ) := by push_cast; rfl
  rw [ofReal_re, e, re_ofReal_mul, re_sum] at h
  rw [h, hf.pair_real ha]
  refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => ?_)
    (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [← ofReal_mul, re_ofReal_mul]
  exact mul_le_of_le_one_right (mul_nonneg (hf.1 k) (hF k)) (ee_re_le _)

/-! ### Distance to the nearest multiple and the triangle function -/

lemma natAbs_valMinAbs_le_int (x : ℤ) :
    ((x : ZMod N).valMinAbs).natAbs ≤ x.natAbs := by
  set v := (x : ZMod N).valMinAbs with hv
  have hc : ((v : ℤ) : ZMod N) = (x : ZMod N) := ZMod.coe_valMinAbs _
  have hd : (N : ℤ) ∣ x - v := (ZMod.intCast_eq_intCast_iff_dvd_sub v x N).mp hc
  have hr := ZMod.valMinAbs_mem_Ioc (x : ZMod N)
  rw [← hv, Set.mem_Ioc] at hr
  by_contra hcon
  have h1 : (x - v).natAbs < N := by omega
  have h2 : x - v = 0 := by
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    simpa using h1
  have h3 : x = v := by omega
  exact hcon (by rw [h3])

/-- The circle distance of `y` from `0`. -/
noncomputable def dist0 (y : ZMod N) : ℝ := (y.valMinAbs.natAbs : ℝ) / N

lemma dist0_le_int (x k : ℤ) (h : (k : ZMod N) = (x : ZMod N)) :
    ((x : ZMod N).valMinAbs).natAbs ≤ k.natAbs := by
  rw [← h]
  exact natAbs_valMinAbs_le_int k

lemma natAbs_valMinAbs_add_le (y z : ZMod N) :
    (y + z).valMinAbs.natAbs ≤ y.valMinAbs.natAbs + z.valMinAbs.natAbs := by
  have h := dist0_le_int (N := N) ((y + z).valMinAbs) (y.valMinAbs + z.valMinAbs)
    (by simp)
  rw [ZMod.coe_valMinAbs] at h
  exact le_trans h (Int.natAbs_add_le _ _)

lemma natAbs_valMinAbs_neg (y : ZMod N) : (-y).valMinAbs.natAbs = y.valMinAbs.natAbs := by
  have key : ∀ w : ZMod N, (-w).valMinAbs.natAbs ≤ w.valMinAbs.natAbs := by
    intro w
    have h := dist0_le_int (N := N) ((-w).valMinAbs) (-w.valMinAbs)
      (by simp)
    rw [ZMod.coe_valMinAbs, Int.natAbs_neg] at h
    exact h
  refine le_antisymm (key y) ?_
  have h := key (-y)
  rwa [neg_neg] at h

/-- Triangle inequality for the circle distance. -/
lemma dist0_sub_le (y z : ZMod N) : dist0 y - dist0 z ≤ dist0 (y + z) := by
  have h := natAbs_valMinAbs_add_le (y + z) (-z)
  rw [add_neg_cancel_right, natAbs_valMinAbs_neg] at h
  have h' : (y.valMinAbs.natAbs : ℝ) ≤ (y + z).valMinAbs.natAbs + z.valMinAbs.natAbs := by
    exact_mod_cast h
  unfold dist0
  rw [← sub_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg _)

/-- The pairs below `m` with difference `y`. -/
def triSet (m : ℕ) (y : ZMod N) : Finset (ℕ × ℕ) :=
  (range m ×ˢ range m).filter (fun p => (p.1 : ZMod N) - p.2 = y)

noncomputable def tri (m : ℕ) (y : ZMod N) : ℝ := ((triSet m y).card : ℝ) / m

lemma tri_nonneg (m : ℕ) (y : ZMod N) : 0 ≤ tri m y := by unfold tri; positivity

lemma cast_inj_of_lt {a b : ℕ} (ha : a < N) (hb : b < N) (h : (a : ZMod N) = b) : a = b := by
  have := congrArg ZMod.val h
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at this

lemma tri_le_one {m : ℕ} (hm : m ≤ N) (y : ZMod N) : tri m y ≤ 1 := by
  unfold tri
  refine div_le_one_of_le₀ ?_ (Nat.cast_nonneg _)
  have h : (triSet m y).card ≤ (range m).card := by
    refine Finset.card_le_card_of_injOn Prod.fst (fun p hp => ?_) (fun p hp q hq h => ?_)
    · rw [Finset.mem_coe, triSet, Finset.mem_filter, Finset.mem_product] at hp
      exact hp.1.1
    · rw [Finset.mem_coe, triSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
        Finset.mem_range] at hp hq
      have h2 : (p.2 : ZMod N) = q.2 := by
        have a := hp.2
        have b := hq.2
        rw [h] at a
        linear_combination b - a
      exact Prod.ext h (cast_inj_of_lt (lt_of_lt_of_le hp.1.2 hm) (lt_of_lt_of_le hq.1.2 hm) h2)
  rw [Finset.card_range] at h
  exact_mod_cast h

lemma tri_isPD {m : ℕ} (hm : 1 ≤ m) :
    IsPD (tri (N := N) m)
      (fun h => ‖∑ a ∈ range m, ((1:ℝ) : ℂ) * ee (h * (a : ZMod N))‖ ^ 2 / m) := by
  refine ⟨fun h => by positivity, fun y => ?_⟩
  have hm0 : (m : ℂ) ≠ 0 := by exact_mod_cast (show m ≠ 0 by omega)
  have hN0 : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have e : ∀ h : ZMod N, ((‖∑ a ∈ range m, ((1:ℝ) : ℂ) * ee (h * (a : ZMod N))‖ ^ 2 / m : ℝ) : ℂ)
      * ee (h * y)
      = (m : ℂ)⁻¹ * ∑ a ∈ range m, ∑ b ∈ range m, ee (h * ((a : ZMod N) - (b : ZMod N) + y)) := by
    intro h
    rw [ofReal_div, normSq_sum_ee (range m) (fun _ => 1) (fun a => h * (a : ZMod N)),
      div_eq_inv_mul, mul_assoc, Finset.sum_mul, ofReal_natCast]
    congr 1
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [ofReal_one, one_mul, one_mul, ← ee_add]
    congr 1
    ring
  rw [Finset.sum_congr rfl fun h _ => e h, ← Finset.mul_sum]
  have swap : ∑ h : ZMod N, ∑ a ∈ range m, ∑ b ∈ range m, ee (h * ((a : ZMod N) - (b : ZMod N) + y))
      = ∑ a ∈ range m, ∑ b ∈ range m, (if (b : ZMod N) - (a : ZMod N) = y then (N:ℂ) else 0) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [sum_ee]
    have iff : (a : ZMod N) - (b : ZMod N) + y = 0 ↔ (b : ZMod N) - (a : ZMod N) = y := by
      constructor
      · intro h; linear_combination -h
      · intro h; linear_combination -h
    simp only [iff]
  have count : ∑ a ∈ range m, ∑ b ∈ range m, (if (b : ZMod N) - (a : ZMod N) = y then (N:ℂ) else 0)
      = ((triSet m y).card : ℂ) * N := by
    rw [Finset.sum_comm, ← Finset.sum_product' (range m) (range m)
      (fun b a => if (b : ZMod N) - (a : ZMod N) = y then (N:ℂ) else 0), ← Finset.sum_filter]
    rw [Finset.sum_const, nsmul_eq_mul]
    rfl
  rw [swap, count]
  unfold tri
  push_cast
  field_simp

lemma tri_support {m : ℕ} {y : ZMod N} (h : tri m y ≠ 0) : y.valMinAbs.natAbs < m := by
  have hc : (triSet m y).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro h0
    apply h
    unfold tri
    rw [h0, Finset.card_empty, Nat.cast_zero, zero_div]
  obtain ⟨p, hp⟩ := hc
  rw [triSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp
  have h1 := natAbs_valMinAbs_le_int (N := N) ((p.1 : ℤ) - p.2)
  have e : (((p.1 : ℤ) - p.2 : ℤ) : ZMod N) = y := by push_cast; exact hp.2
  rw [e] at h1
  omega

lemma tri_ge_half {m : ℕ} (hm : 1 ≤ m) {y : ZMod N} (h : 2 * y.valMinAbs.natAbs ≤ m) :
    1 / 2 ≤ tri m y := by
  set v := y.valMinAbs with hv
  have hy : ((v : ℤ) : ZMod N) = y := ZMod.coe_valMinAbs _
  have card : m - v.natAbs ≤ (triSet m y).card := by
    have key : (range (m - v.natAbs)).card ≤ (triSet m y).card := by
      refine Finset.card_le_card_of_injOn
        (fun k => if 0 ≤ v then (k + v.natAbs, k) else (k, k + v.natAbs)) (fun k hk => ?_)
        (fun k _ k' _ hkk => ?_)
      · rw [Finset.mem_coe, Finset.mem_range] at hk
        rw [Finset.mem_coe, triSet, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
          Finset.mem_range]
        dsimp only
        split_ifs with h0
        · refine ⟨⟨by omega, by omega⟩, ?_⟩
          have e : (v.natAbs : ℤ) = v := Int.natAbs_of_nonneg h0
          rw [← hy]
          have e' := congrArg (fun z : ℤ => (z : ZMod N)) e
          simp only [Int.cast_natCast] at e'
          push_cast
          rw [e']
          ring
        · refine ⟨⟨by omega, by omega⟩, ?_⟩
          have e : (v.natAbs : ℤ) = -v := Int.ofNat_natAbs_of_nonpos (by omega)
          rw [← hy]
          have e' := congrArg (fun z : ℤ => (z : ZMod N)) e
          simp only [Int.cast_natCast, Int.cast_neg] at e'
          push_cast
          rw [e']
          ring
      · simp only at hkk
        split_ifs at hkk with h0
        · exact (Prod.ext_iff.mp hkk).2
        · exact (Prod.ext_iff.mp hkk).1
    rwa [Finset.card_range] at key
  unfold tri
  have hm0 : (0:ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  rw [le_div_iff₀ hm0]
  have h2 : m ≤ 2 * (triSet m y).card := by omega
  have h3 : (m:ℝ) ≤ 2 * ((triSet m y).card : ℝ) := by exact_mod_cast h2
  linarith

/-! ### Windows and their kernels -/

/-- The properties of the windows of Section 6.2 which Section 6.3 uses. -/
structure Window (R s : ℝ) where
  φ : ℝ → ℝ
  nonneg : ∀ t, 0 ≤ φ t
  anti : ∀ t t', |t| ≤ |t'| → φ t' ≤ φ t
  supp : ∀ t, φ t ≠ 0 → |t| < R
  le : ∀ t, φ t ≤ s
  riemann : ∀ (q : ℕ) [NeZero q],
    |(∑ x : ZMod q, φ (x.valMinAbs.natAbs / q)) / q - 1| ≤ 2 * s / q

variable {R s : ℝ} (W : Window R s)

/-- The weight of residue `x` modulo `q`. -/
noncomputable def wt (q : ℕ) (x : ZMod q) : ℝ := W.φ (x.valMinAbs.natAbs / q)

lemma wt_nonneg (q : ℕ) (x : ZMod q) : 0 ≤ wt W q x := W.nonneg _

lemma wt_le (q : ℕ) (x : ZMod q) : wt W q x ≤ s := W.le _

noncomputable def mean (q : ℕ) [NeZero q] : ℝ := (∑ x : ZMod q, wt W q x) / q

lemma mean_near (q : ℕ) [NeZero q] : |mean W q - 1| ≤ 2 * s / q := W.riemann q

lemma s_nonneg (W : Window R s) : 0 ≤ s := le_trans (W.nonneg 0) (W.le 0)

lemma phi_zero_pos : 0 < W.φ 0 := by
  obtain ⟨q, hq⟩ := exists_nat_gt (2 * s)
  have hs := s_nonneg W
  have hq0 : 0 < q := by
    have : (0:ℝ) < q := by linarith
    exact_mod_cast this
  haveI : NeZero q := ⟨hq0.ne'⟩
  have hqr : (0:ℝ) < q := by exact_mod_cast hq0
  have h := (abs_le.mp (mean_near W q)).1
  have h1 : 2 * s / q < 1 := by rw [div_lt_one hqr]; exact hq
  have h2 : 0 < mean W q := by linarith
  have h3 : mean W q ≤ W.φ 0 := by
    unfold mean
    rw [div_le_iff₀ hqr]
    have h4 : ∑ x : ZMod q, wt W q x ≤ ∑ _x : ZMod q, W.φ 0 :=
      Finset.sum_le_sum fun x _ => W.anti 0 _ (by rw [abs_zero]; exact abs_nonneg _)
    rw [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul] at h4
    linarith
  linarith

/-- The Fourier transform of the kernel: the normalized autocorrelation of the window. -/
noncomputable def kk (q : ℕ) [NeZero q] (h : ZMod q) : ℝ :=
  (∑ x : ZMod q, wt W q x * wt W q (x + h)) / (q * mean W q ^ 2)

/-- The kernel. -/
noncomputable def kap (q : ℕ) [NeZero q] (r : ZMod q) : ℝ :=
  ‖∑ x : ZMod q, (wt W q x : ℂ) * ee (r * x)‖ ^ 2 / (q * mean W q) ^ 2

lemma kk_nonneg (q : ℕ) [NeZero q] (h : ZMod q) : 0 ≤ kk W q h :=
  div_nonneg (Finset.sum_nonneg fun x _ => mul_nonneg (wt_nonneg _ _ _) (wt_nonneg _ _ _))
    (mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _))

lemma kap_nonneg (q : ℕ) [NeZero q] (r : ZMod q) : 0 ≤ kap W q r :=
  div_nonneg (sq_nonneg _) (sq_nonneg _)

lemma kk_eq_sum (q : ℕ) [NeZero q] (h : ZMod q) :
    (kk W q h : ℂ) = ∑ r : ZMod q, (kap W q r : ℂ) * ee (r * h) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have main : ∑ r : ZMod q, ((‖∑ x : ZMod q, (wt W q x : ℂ) * ee (r * x)‖ ^ 2 : ℝ) : ℂ) * ee (r * h)
      = (q : ℂ) * ∑ x : ZMod q, (wt W q x : ℂ) * (wt W q (x + h) : ℂ) := by
    have e : ∀ r : ZMod q, ((‖∑ x : ZMod q, (wt W q x : ℂ) * ee (r * x)‖ ^ 2 : ℝ) : ℂ) * ee (r * h)
        = ∑ x : ZMod q, ∑ y : ZMod q, (wt W q x : ℂ) * (wt W q y : ℂ) * ee (r * (x - y + h)) := by
      intro r
      rw [normSq_sum_ee Finset.univ (fun x => wt W q x) (fun x => r * x), Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [mul_assoc, ← ee_add]
      congr 2
      ring
    rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single (x + h)]
    · rw [← Finset.mul_sum, sum_ee]
      have : x - (x + h) + h = 0 := by ring
      rw [if_pos this]
      ring
    · intro y _ hy
      rw [← Finset.mul_sum, sum_ee, if_neg, mul_zero]
      intro h0
      apply hy
      linear_combination -h0
    · simp
  have e2 : ∀ r : ZMod q, (kap W q r : ℂ) * ee (r * h)
      = (((q * mean W q) ^ 2 : ℝ) : ℂ)⁻¹
        * (((‖∑ x : ZMod q, (wt W q x : ℂ) * ee (r * x)‖ ^ 2 : ℝ) : ℂ) * ee (r * h)) := by
    intro r
    unfold kap
    rw [ofReal_div, div_eq_inv_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun r _ => e2 r, ← Finset.mul_sum, main]
  unfold kk
  push_cast
  field_simp

lemma kap_zero (q : ℕ) [NeZero q] (hm : mean W q ≠ 0) : kap W q 0 = 1 := by
  have hq0 : (q : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have e : ∑ x : ZMod q, (wt W q x : ℂ) * ee ((0 : ZMod q) * x) = ((q * mean W q : ℝ) : ℂ) := by
    have h1 : q * mean W q = ∑ x : ZMod q, wt W q x := by unfold mean; field_simp
    rw [h1, ofReal_sum]
    exact Finset.sum_congr rfl fun x _ => by rw [zero_mul, ee_zero, mul_one]
  unfold kap
  rw [e, norm_real, Real.norm_eq_abs, sq_abs]
  exact div_self (pow_ne_zero 2 (mul_ne_zero hq0 hm))

/-- The total mass of the kernel. -/
lemma kap_total (q : ℕ) [NeZero q] (hm : 1 / 2 ≤ mean W q) :
    ∑ r : ZMod q, kap W q r ≤ 2 * s := by
  have hs := s_nonneg W
  have hq0 : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  have hm0 : 0 < mean W q := lt_of_lt_of_le (by norm_num) hm
  have h := kk_eq_sum W q 0
  simp only [mul_zero, ee_zero, mul_one] at h
  have h' : kk W q 0 = ∑ r : ZMod q, kap W q r := by exact_mod_cast h
  rw [← h']
  unfold kk
  rw [div_le_iff₀ (mul_pos hq0 (pow_pos hm0 2))]
  have h1 : ∑ x : ZMod q, wt W q x * wt W q (x + 0) ≤ ∑ x : ZMod q, s * wt W q x := by
    refine Finset.sum_le_sum fun x _ => ?_
    rw [add_zero]
    exact mul_le_mul_of_nonneg_right (wt_le _ _ _) (wt_nonneg _ _ _)
  have h2 : ∑ x : ZMod q, wt W q x = q * mean W q := by unfold mean; field_simp
  rw [← Finset.mul_sum, h2] at h1
  have h3 : s * (q * mean W q) ≤ 2 * s * (q * mean W q ^ 2) := by
    have h4 := mul_le_mul_of_nonneg_left hm
      (show 0 ≤ 2 * s * (q * mean W q) by positivity)
    have e1 : 2 * s * (q * mean W q) * (1 / 2) = s * (q * mean W q) := by ring
    have e2 : 2 * s * (q * mean W q) * mean W q = 2 * s * (q * mean W q ^ 2) := by ring
    linarith
  exact le_trans h1 h3

/-! ### A kernel on the large group -/

/-- The embedding of `ZMod q` into `ZMod N` for `q ∣ N`. -/
def emb (q N : ℕ) (r : ZMod q) : ZMod N := ((N / q * r.val : ℕ) : ZMod N)

lemma ee_emb {q : ℕ} [NeZero q] (hq : q ∣ N) (h : ZMod N) (r : ZMod q) :
    ee (h * emb q N r) = ee (ZMod.castHom hq (ZMod q) h * r) := by
  have hN : (N : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne N)
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  have e1 : h * emb q N r = (((h.val : ℤ) * ((N / q : ℕ) : ℤ) * (r.val : ℤ) : ℤ) : ZMod N) := by
    unfold emb
    simp only [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, ZMod.natCast_zmod_val]
    ring
  have e2 : ZMod.castHom hq (ZMod q) h * r = (((h.val : ℤ) * (r.val : ℤ) : ℤ) : ZMod q) := by
    push_cast
    rw [ZMod.natCast_zmod_val]
    congr 1
    conv_lhs => rw [← ZMod.natCast_zmod_val h]
    rw [map_natCast]
  rw [e1, e2, ee_int, ee_int]
  congr 1
  have hdiv : (((N / q : ℕ)) : ℂ) = (N:ℂ) / q := by
    exact Nat.cast_div hq hq0
  simp only [Int.cast_mul, Int.cast_natCast]
  rw [hdiv]
  field_simp

/-- A measure on `ZMod N` (the weights of a kernel) with its transform. -/
noncomputable def kerW (q N : ℕ) [NeZero q] (z : ZMod N) : ℝ :=
  ∑ r : ZMod q, if emb q N r = z then kap W q r else 0

lemma kerW_nonneg (q N : ℕ) [NeZero q] (z : ZMod N) : 0 ≤ kerW W q N z :=
  Finset.sum_nonneg fun r _ => by
    split_ifs
    · exact kap_nonneg _ _ _
    · exact le_rfl

lemma sum_kerW {q : ℕ} [NeZero q] (g : ZMod N → ℂ) :
    ∑ z : ZMod N, (kerW W q N z : ℂ) * g z = ∑ r : ZMod q, (kap W q r : ℂ) * g (emb q N r) := by
  unfold kerW
  simp only [ofReal_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single (emb q N r)]
  · rw [if_pos rfl]
  · intro z _ hz
    rw [if_neg (Ne.symm hz)]
    simp
  · simp

/-- The kernel of a window at the modulus `q` is a measure with a non-negative transform. -/
lemma rep_kernel {q : ℕ} [NeZero q] (hq : q ∣ N) :
    Rep (fun h : ZMod N => kk W q (ZMod.castHom hq (ZMod q) h)) (kerW W q N) := by
  refine ⟨kerW_nonneg W q N, fun h => ?_⟩
  rw [sum_kerW W (fun z => ee (h * z)), kk_eq_sum]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [ee_emb hq, mul_comm r]

/-! ### Lemma 6.5: the normalized convolution -/

/-- Convolution with the weights `w`. -/
noncomputable def Top (w V : ZMod N → ℝ) (y : ZMod N) : ℝ := ∑ z, w z * V (y + z)

lemma Top_isPD {w k V c : ZMod N → ℝ} (hw : Rep k w) (hk : ∀ h, 0 ≤ k h) (hV : IsPD V c) :
    IsPD (Top w V) (fun h => c h * k h) := by
  refine ⟨fun h => mul_nonneg (hV.1 h) (hk h), fun y => ?_⟩
  unfold Top
  push_cast
  have e : ∀ z, (w z : ℂ) * (V (y + z) : ℂ)
      = (N:ℂ)⁻¹ * ∑ h, (c h : ℂ) * ((w z : ℂ) * ee (h * z)) * ee (h * y) := by
    intro z
    rw [hV.2, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [mul_add, ee_add]
    ring
  rw [Finset.sum_congr rfl fun z _ => e z, ← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [hw.2 h, Finset.mul_sum, Finset.sum_mul]

/-- A kernel step: weights `w ≥ 0` with non-negative transform `k`, with an atom at least `1`
at `0` and total mass at most `β`. -/
structure Ker (N : ℕ) [NeZero N] (β : ℝ) where
  w : ZMod N → ℝ
  k : ZMod N → ℝ
  rep : Rep k w
  k_nonneg : ∀ h, 0 ≤ k h
  atom : 1 ≤ w 0
  total : ∑ z, w z ≤ β

variable {β : ℝ}

/-- `V_i`: the convolution of the kernels in the list with `F`. -/
noncomputable def Vf (F : ZMod N → ℝ) : List (Ker N β) → ZMod N → ℝ
  | [] => F
  | K :: L => Top K.w (Vf F L)

noncomputable def coef (c : ZMod N → ℝ) : List (Ker N β) → ZMod N → ℝ
  | [] => c
  | K :: L => fun h => coef c L h * K.k h

lemma Vf_isPD {F c : ZMod N → ℝ} (hF : IsPD F c) (L : List (Ker N β)) :
    IsPD (Vf F L) (coef c L) := by
  induction L with
  | nil => exact hF
  | cons K L ih => exact Top_isPD K.rep K.k_nonneg ih

lemma Vf_nonneg {F : ZMod N → ℝ} (hF : ∀ y, 0 ≤ F y) (L : List (Ker N β)) (y : ZMod N) :
    0 ≤ Vf F L y := by
  induction L generalizing y with
  | nil => exact hF y
  | cons K L ih => exact Finset.sum_nonneg fun z _ => mul_nonneg (K.rep.1 z) (ih _)

lemma Vf_one_le {F : ZMod N → ℝ} (hF : ∀ y, 0 ≤ F y) (hF0 : F 0 = 1) (L : List (Ker N β)) :
    1 ≤ Vf F L 0 := by
  induction L with
  | nil => exact hF0.ge
  | cons K L ih =>
    have h1 : K.w 0 * Vf F L (0 + 0) ≤ Top K.w (Vf F L) 0 :=
      Finset.single_le_sum (f := fun z => K.w z * Vf F L (0 + z))
        (fun z _ => mul_nonneg (K.rep.1 z) (Vf_nonneg hF L _)) (Finset.mem_univ 0)
    rw [add_zero] at h1
    exact le_trans (one_le_mul_of_one_le_of_one_le K.atom ih) h1

/-- `h_i = V_i / V_i(0)`. -/
noncomputable def hf (F : ZMod N → ℝ) (L : List (Ker N β)) (y : ZMod N) : ℝ :=
  Vf F L y / Vf F L 0

/-- `f_i = V_{i-1}(0) / V_i(0)`. -/
noncomputable def ff (F : ZMod N → ℝ) (K : Ker N β) (L : List (Ker N β)) : ℝ :=
  Vf F (K :: L) 0 / Vf F L 0

/-- **Lemma 6.5 (a).** -/
theorem conv_basic {F c : ZMod N → ℝ} (hF : IsPD F c) (hF0 : F 0 = 1) (hFn : ∀ y, 0 ≤ F y)
    (K : Ker N β) (L : List (Ker N β)) :
    (∀ y, 0 ≤ hf F L y ∧ hf F L y ≤ 1) ∧ 1 ≤ ff F K L ∧ ff F K L ≤ β ∧
    ff F K L = ∑ z, K.w z * hf F L z ∧
    ∀ y, hf F (K :: L) y = (ff F K L)⁻¹ * ∑ z, K.w z * hf F L (y + z) := by
  have hpos : ∀ L : List (Ker N β), 0 < Vf F L 0 :=
    fun L => lt_of_lt_of_le one_pos (Vf_one_le hFn hF0 L)
  have h01 : ∀ y, 0 ≤ hf F L y ∧ hf F L y ≤ 1 := by
    intro y
    refine ⟨div_nonneg (Vf_nonneg hFn L y) (hpos L).le, ?_⟩
    rw [hf, div_le_one (hpos L)]
    exact (Vf_isPD hF L).le_zero y
  have hsum : ∀ y, ∑ z, K.w z * hf F L (y + z) = Vf F (K :: L) y / Vf F L 0 := by
    intro y
    unfold hf
    simp only [Vf, Top, Finset.sum_div, mul_div_assoc]
  have hff : ff F K L = ∑ z, K.w z * hf F L z := by
    have h := hsum 0
    simp only [zero_add] at h
    exact h.symm
  have h1 : 1 ≤ ff F K L := by
    rw [ff, le_div_iff₀ (hpos L), one_mul]
    have h2 : K.w 0 * Vf F L (0 + 0) ≤ Top K.w (Vf F L) 0 :=
      Finset.single_le_sum (f := fun z => K.w z * Vf F L (0 + z))
        (fun z _ => mul_nonneg (K.rep.1 z) (Vf_nonneg hFn L _)) (Finset.mem_univ 0)
    rw [add_zero] at h2
    exact le_trans (le_mul_of_one_le_left (hpos L).le K.atom) h2
  refine ⟨h01, h1, ?_, hff, fun y => ?_⟩
  · rw [hff]
    refine le_trans (Finset.sum_le_sum fun z _ => ?_) K.total
    exact mul_le_of_le_one_right (K.rep.1 z) (h01 z).2
  · rw [hsum, ff, hf]
    have a := (hpos L).ne'
    have b := (hpos (K :: L)).ne'
    field_simp

/-- **Lemma 6.5 (b).** `τ j` bounds the mass of the `j`-th kernel far from `0`. -/
theorem conv_tail {F c : ZMod N → ℝ} (hF : IsPD F c) (hF0 : F 0 = 1) (hFn : ∀ y, 0 ≤ F y)
    {δF : ℝ} (hsupp : ∀ y : ZMod N, δF ≤ dist0 y → F y = 0) (u : ℝ) (hu : 0 ≤ u)
    (huF : δF ≤ 3 * u / 4) (hβ : 0 ≤ β) :
    ∀ (L : List (Ker N β × (ℝ → ℝ))),
      (∀ p ∈ L, ∀ d : ℝ, 0 ≤ d →
        ∑ z ∈ univ.filter (fun z : ZMod N => d < dist0 z), p.1.w z ≤ p.2 d) →
      ∀ (k : ℕ) (y : ZMod N), 3 * u / 4 + u / 2 ^ (k + 2) ≤ dist0 y →
        hf F (L.map Prod.fst) y
          ≤ ∑ j ∈ range L.length, β ^ j * ((L.map Prod.snd).getD j (fun _ => 0))
              (u / 2 ^ (k + j + 3)) := by
  intro L
  induction L with
  | nil =>
    intro _ k y hy
    have h0 : F y = 0 := by
      refine hsupp y (le_trans huF (le_trans ?_ hy))
      have : 0 ≤ u / 2 ^ (k + 2) := div_nonneg hu (by positivity)
      linarith
    simp only [List.map_nil, List.length_nil, range_zero, sum_empty]
    unfold hf
    simp only [Vf, h0, zero_div, le_refl]
  | cons p L ih =>
    intro htail k y hy
    have hτ := htail p (by simp)
    have hrec := ih (fun q hq => htail q (List.mem_cons_of_mem _ hq)) (k + 1)
    set L' := L.map Prod.fst with hL'
    have base := conv_basic hF hF0 hFn p.1 L'
    obtain ⟨h01, hf1, -, -, hrecur⟩ := base
    set S : ℝ := ∑ j ∈ range L.length, β ^ j * ((L.map Prod.snd).getD j (fun _ => 0))
        (u / 2 ^ (k + 1 + j + 3)) with hS
    set d : ℝ := u / 2 ^ (k + 3) with hd
    have hd0 : 0 ≤ d := div_nonneg hu (by positivity)
    have h01' : ∀ w : ZMod N, 0 ≤ hf F L' w ∧ hf F L' w ≤ 1 := h01
    have hS0 : 0 ≤ S := by
      by_cases hex : ∃ w : ZMod N, 3 * u / 4 + u / 2 ^ (k + 1 + 2) ≤ dist0 w
      · obtain ⟨w, hw⟩ := hex
        exact le_trans (h01' w).1 (hrec w hw)
      · refine Finset.sum_nonneg fun j hj => mul_nonneg (pow_nonneg hβ _) ?_
        have hjl : j < (L.map Prod.snd).length := by
          rw [List.length_map]; exact Finset.mem_range.mp hj
        rw [List.getD_eq_getElem _ _ hjl, List.getElem_map]
        have hmem : L[j]'(Finset.mem_range.mp hj) ∈ p :: L :=
          List.mem_cons_of_mem _ (List.getElem_mem _)
        have h := htail _ hmem (u / 2 ^ (k + 1 + j + 3)) (div_nonneg hu (by positivity))
        exact le_trans (Finset.sum_nonneg fun z _ => (L[j]'(Finset.mem_range.mp hj)).1.rep.1 z) h
    have step : ∀ z : ZMod N, p.1.w z * hf F L' (y + z)
        ≤ (if d < dist0 z then p.1.w z else 0) + p.1.w z * S := by
      intro z
      have hw := p.1.rep.1 z
      split_ifs with h
      · have h1 : p.1.w z * hf F L' (y + z) ≤ p.1.w z := mul_le_of_le_one_right hw (h01' _).2
        have h2 : 0 ≤ p.1.w z * S := mul_nonneg hw hS0
        linarith
      · rw [zero_add]
        refine mul_le_mul_of_nonneg_left (hrec _ ?_) hw
        have h1 := dist0_sub_le y z
        have h2 := not_lt.mp h
        have e2 : u / 2 ^ (k + 2) = d + d := by
          rw [hd, show k + 3 = (k + 2) + 1 by ring, pow_succ]; ring
        change 3 * u / 4 + d ≤ _
        linarith
    have hsum : ∑ z, p.1.w z * hf F L' (y + z) ≤ p.2 d + β * S := by
      refine le_trans (Finset.sum_le_sum fun z _ => step z) ?_
      rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_mul]
      exact add_le_add (hτ d hd0) (mul_le_mul_of_nonneg_right p.1.total hS0)
    have hnn : 0 ≤ ∑ z, p.1.w z * hf F L' (y + z) :=
      Finset.sum_nonneg fun z _ => mul_nonneg (p.1.rep.1 z) (h01' _).1
    have hle : hf F (p.1 :: L') y ≤ p.2 d + β * S := by
      rw [hrecur y]
      refine le_trans ?_ hsum
      exact mul_le_of_le_one_left hnn (inv_le_one_of_one_le₀ hf1)
    rw [List.map_cons, ← hL']
    refine le_trans hle (le_of_eq ?_)
    rw [List.length_cons, Finset.sum_range_succ', add_comm]
    congr 1
    · rw [hS, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [List.map_cons, List.getD_cons_succ, show k + (j + 1) + 3 = k + 1 + j + 3 by ring,
        pow_succ]
      ring
    · rw [pow_zero, one_mul, List.map_cons, List.getD_cons_zero]

end ThreePrimesKernelsM22
