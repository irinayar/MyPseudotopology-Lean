import LeanCheck.ThreePrimesKernelsM22
import LeanCheck.TwoPrimesEffective

/-!
# From weights to a set of shifts (diagonal density for three bases, Section 6.3)

Contents: the weights of one chain, the averaged transfer (Lemma 6.6, `transfer`), the masses
(Lemma 6.7, `mass_lower`), buffered `X` (Lemma 6.8, `exists_buffered`) and the finite support
theorem (Theorem 6.9, `support_theorem`).

The windows are taken as data satisfying `Window R s`; that the windows of Section 6.2 do so is not
proved here.
-/

namespace ThreePrimesShiftsM23

open Finset Complex ThreePrimesKernelsM22

variable {R s : ℝ}

/-! ### Periodic functions -/

/-- `f` depends only on the residue modulo `q`. -/
def Per (q : ℕ) (f : ℤ → ℝ) : Prop := ∀ z z' : ℤ, (z : ZMod q) = z' → f z = f z'

/-- The sum over one period. -/
noncomputable def PS (q : ℕ) [NeZero q] (f : ℤ → ℝ) : ℝ := ∑ y : ZMod q, f (y.val : ℤ)

lemma val_int_cast {q : ℕ} [NeZero q] (y : ZMod q) : (((y.val : ℕ) : ℤ) : ZMod q) = y := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

lemma per_val {q : ℕ} [NeZero q] {f : ℤ → ℝ} (hf : Per q f) (z : ℤ) :
    f z = f (((z : ZMod q).val : ℕ) : ℤ) :=
  hf _ _ (val_int_cast (z : ZMod q)).symm

lemma PS_shift {q : ℕ} [NeZero q] {f : ℤ → ℝ} (hf : Per q f) (a : ℤ) :
    PS q (fun z => f (z + a)) = PS q f := by
  unfold PS
  refine Fintype.sum_equiv (Equiv.addRight (a : ZMod q)) _ _ (fun y => ?_)
  refine hf _ _ ?_
  rw [Int.cast_add, val_int_cast, val_int_cast, Equiv.coe_addRight]

lemma PS_eq_range (q : ℕ) [NeZero q] (f : ℤ → ℝ) : PS q f = ∑ x ∈ range q, f (x : ℤ) := by
  unfold PS
  refine Finset.sum_bij' (fun y _ => y.val) (fun x _ => (x : ZMod q)) (fun y _ => ?_)
    (fun x _ => Finset.mem_univ _) (fun y _ => ?_) (fun x hx => ?_) (fun y _ => rfl)
  · exact Finset.mem_range.mpr (ZMod.val_lt y)
  · exact ZMod.natCast_zmod_val y
  · exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hx)

lemma sum_range_mul (f : ℕ → ℝ) (q k : ℕ) :
    ∑ x ∈ range (q * k), f x = ∑ u ∈ range q, ∑ j ∈ range k, f (u + j * q) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun u _ => ?_
    congr 1
    ring

/-- A sum over `q * k` consecutive integers of a `q`-periodic function. -/
lemma sum_blocks {q : ℕ} [NeZero q] {f : ℤ → ℝ} (hf : Per q f) (a : ℤ) (k : ℕ) :
    ∑ x ∈ range (q * k), f ((x : ℤ) + a) = k * PS q f := by
  rw [sum_range_mul (fun x => f ((x : ℤ) + a)), Finset.sum_comm]
  have e : ∀ j ∈ range k, ∑ u ∈ range q, f (((u + j * q : ℕ) : ℤ) + a) = PS q f := by
    intro j _
    have h : ∀ u ∈ range q, f (((u + j * q : ℕ) : ℤ) + a) = f ((u : ℤ) + a) := by
      intro u _
      refine hf _ _ ?_
      push_cast
      rw [ZMod.natCast_self, mul_zero, add_zero]
    rw [Finset.sum_congr rfl h, ← PS_eq_range q (fun z => f (z + a)), PS_shift hf]
  rw [Finset.sum_congr rfl e, Finset.sum_const, Finset.card_range, nsmul_eq_mul]

lemma sum_le_blocks {q : ℕ} [NeZero q] {f : ℤ → ℝ} (hf : Per q f) (h0 : ∀ z, 0 ≤ f z) (a : ℤ)
    (L : ℕ) : ∑ x ∈ range L, f ((x : ℤ) + a) ≤ ((L : ℝ) + q) / q * PS q f := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  set k := L / q + 1 with hk
  have hsub : range L ⊆ range (q * k) := by
    refine Finset.range_mono ?_
    have := Nat.lt_mul_div_succ L hq
    rw [hk]; omega
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => h0 _)) ?_
  rw [sum_blocks hf]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun y _ => h0 _)
  rw [le_div_iff₀ hqr]
  have h1 : k * q ≤ L + q := by
    have := Nat.div_mul_le_self L q
    rw [hk, Nat.succ_mul]; omega
  exact_mod_cast h1

lemma blocks_le_sum {q : ℕ} [NeZero q] {f : ℤ → ℝ} (hf : Per q f) (h0 : ∀ z, 0 ≤ f z)
    (L : ℕ) : ((L : ℝ) - q) / q * PS q f ≤ ∑ x ∈ range L, f (x : ℤ) := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  have hqr : (0:ℝ) < q := by exact_mod_cast hq
  set k := L / q with hk
  have hsub : range (q * k) ⊆ range L := Finset.range_mono (by rw [hk]; exact Nat.mul_div_le L q)
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun x _ _ => h0 _))
  have h := sum_blocks hf 0 k
  simp only [add_zero] at h
  rw [h]
  refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun y _ => h0 _)
  rw [div_le_iff₀ hqr]
  have h1 : L ≤ k * q + q := by
    have := Nat.lt_mul_div_succ L hq
    rw [hk, mul_comm]; rw [Nat.mul_succ] at this; omega
  have h2 : (L:ℝ) ≤ k * q + q := by exact_mod_cast h1
  linarith

/-! ### The windows on the integers and their total variation -/

/-- The window of modulus `q`, as a function on the integers. -/
noncomputable def AA (W : Window R s) (q : ℕ) (z : ℤ) : ℝ := wt W q (z : ZMod q)

lemma AA_per (W : Window R s) (q : ℕ) : Per q (AA W q) := fun z z' h => by
  unfold AA; rw [h]

lemma AA_nonneg (W : Window R s) (q : ℕ) (z : ℤ) : 0 ≤ AA W q z := wt_nonneg _ _ _

lemma natAbs_valMinAbs_of_small {q : ℕ} [NeZero q] {z : ℤ} (hz : 2 * z.natAbs ≤ q) :
    (z : ZMod q).valMinAbs.natAbs = z.natAbs := by
  set v := (z : ZMod q).valMinAbs with hv
  have h1 := natAbs_valMinAbs_le_int (N := q) z
  rw [← hv] at h1
  have hc : ((v : ℤ) : ZMod q) = (z : ZMod q) := ZMod.coe_valMinAbs _
  have hd : (q : ℤ) ∣ z - v := (ZMod.intCast_eq_intCast_iff_dvd_sub v z q).mp hc
  by_contra hne
  have h2 : (z - v).natAbs < q := by omega
  have h3 : z - v = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd (by simpa using h2)
  have : z = v := by omega
  exact hne (by rw [this])

lemma AA_small (W : Window R s) {q : ℕ} [NeZero q] {z : ℤ} (hz : 2 * z.natAbs ≤ q) :
    AA W q z = W.φ ((z.natAbs : ℝ) / q) := by
  unfold AA wt
  rw [natAbs_valMinAbs_of_small hz]

lemma AA_mono (W : Window R s) {q : ℕ} [NeZero q] {z z' : ℤ} (hz : 2 * z.natAbs ≤ q)
    (hz' : 2 * z'.natAbs ≤ q) (h : z.natAbs ≤ z'.natAbs) : AA W q z' ≤ AA W q z := by
  rw [AA_small W hz, AA_small W hz']
  refine W.anti _ _ ?_
  rw [abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (Nat.cast_nonneg _)

/-- The total variation of a window is at most `2 s`. -/
lemma total_variation (W : Window R s) (q : ℕ) [NeZero q] :
    ∑ x ∈ range q, |AA W q ((x:ℤ) + 1) - AA W q x| ≤ 2 * s := by
  have hq : 0 < q := Nat.pos_of_ne_zero (NeZero.ne q)
  set h : ℕ := q / 2 with hh
  have hper : Per q (fun z => |AA W q (z + 1) - AA W q z|) := by
    intro z z' e
    have e1 : AA W q (z + 1) = AA W q (z' + 1) := AA_per W q _ _ (by push_cast; rw [e])
    show |_ - _| = |_ - _|
    rw [e1, AA_per W q z z' e]
  have shift : ∑ x ∈ range q, |AA W q ((x:ℤ) + 1) - AA W q x|
      = ∑ x ∈ range q, |AA W q ((x:ℤ) - h + 1) - AA W q ((x:ℤ) - h)| := by
    rw [← PS_eq_range q (fun z => |AA W q (z + 1) - AA W q z|),
      ← PS_eq_range q (fun z => |AA W q (z - h + 1) - AA W q (z - h)|)]
    have h2 := PS_shift hper (-(h:ℤ))
    simp only [← sub_eq_add_neg] at h2
    exact h2.symm
  rw [shift]
  have split : q = h + (q - h) := by omega
  have e0 : ∑ x ∈ range q, |AA W q ((x:ℤ) - h + 1) - AA W q ((x:ℤ) - h)|
      = ∑ x ∈ range h, |AA W q ((x:ℤ) - h + 1) - AA W q ((x:ℤ) - h)|
        + ∑ x ∈ range (q - h), |AA W q ((x:ℤ) + 1) - AA W q (x:ℤ)| := by
    conv_lhs => rw [split]
    rw [Finset.sum_range_add]
    rw [← split]
    congr 1
    refine Finset.sum_congr rfl fun x _ => ?_
    have e : (((h + x : ℕ)) : ℤ) - h = x := by push_cast; ring
    rw [e]
  have e1 : ∑ x ∈ range h, |AA W q ((x:ℤ) - h + 1) - AA W q ((x:ℤ) - h)|
      = AA W q 0 - AA W q (-(h:ℤ)) := by
    have each : ∀ x ∈ range h, |AA W q ((x:ℤ) - h + 1) - AA W q ((x:ℤ) - h)|
        = (fun k : ℕ => AA W q ((k:ℤ) - h)) (x + 1) - (fun k : ℕ => AA W q ((k:ℤ) - h)) x := by
      intro x hx
      rw [Finset.mem_range] at hx
      have hm := AA_mono W (q := q) (z := (x:ℤ) - h + 1) (z' := (x:ℤ) - h) (by omega) (by omega)
        (by omega)
      rw [abs_of_nonneg (by linarith)]
      simp only
      have e : (((x + 1 : ℕ)) : ℤ) - h = (x:ℤ) - h + 1 := by push_cast; ring
      rw [e]
    rw [Finset.sum_congr rfl each, Finset.sum_range_sub (fun k : ℕ => AA W q ((k:ℤ) - h))]
    simp
  have e2 : ∑ x ∈ range (q - h), |AA W q ((x:ℤ) + 1) - AA W q (x:ℤ)|
      = AA W q 0 - AA W q (-(h:ℤ)) := by
    have hwrap : AA W q (((q - h : ℕ)) : ℤ) = AA W q (-(h:ℤ)) := by
      refine AA_per W q _ _ ?_
      have e : (((q - h : ℕ)) : ℤ) = (q:ℤ) + -(h:ℤ) := by omega
      rw [e, Int.cast_add, Int.cast_natCast, ZMod.natCast_self, zero_add]
    have each : ∀ x ∈ range (q - h), |AA W q ((x:ℤ) + 1) - AA W q (x:ℤ)|
        = (fun k : ℕ => AA W q (k:ℤ)) x - (fun k : ℕ => AA W q (k:ℤ)) (x + 1) := by
      intro x hx
      rw [Finset.mem_range] at hx
      have hle : AA W q ((x:ℤ) + 1) ≤ AA W q (x:ℤ) := by
        by_cases hc : 2 * (x + 1) ≤ q
        · exact AA_mono W (by omega) (by omega) (by omega)
        · have hx1 : x + 1 = q - h := by omega
          have hxh : x = h := by omega
          have e : AA W q ((x:ℤ) + 1) = AA W q (-(h:ℤ)) := by
            rw [← hwrap]
            congr 1
            omega
          rw [e, hxh]
          have h1 := AA_mono W (q := q) (z := (h:ℤ)) (z' := -(h:ℤ)) (by omega) (by omega) (by omega)
          exact h1
      rw [abs_sub_comm, abs_of_nonneg (by linarith)]
      simp only
      push_cast
      ring
    rw [Finset.sum_congr rfl each, Finset.sum_range_sub' (fun k : ℕ => AA W q (k:ℤ))]
    simp only [Nat.cast_zero]
    rw [hwrap]
  rw [e0, e1, e2]
  have h1 : AA W q 0 ≤ s := wt_le _ _ _
  have h2 := AA_nonneg W q (-(h:ℤ))
  linarith

/-- Sums over equally spaced points differ by at most the total variation. -/
lemma spaced_sums (W : Window R s) (q α : ℕ) [NeZero q] [NeZero (q * α)] {u v : ℕ}
    (hu : u ≤ v) (hv : v ≤ q) :
    |∑ k ∈ range α, AA W (q * α) ((v + k * q : ℕ) : ℤ)
      - ∑ k ∈ range α, AA W (q * α) ((u + k * q : ℕ) : ℤ)| ≤ 2 * s := by
  set F : ℕ → ℝ := fun x => AA W (q * α) (x : ℤ) with hF
  have tele : ∀ k : ℕ, F (v + k * q) - F (u + k * q)
      = ∑ j ∈ Finset.Ico u v, (F (j + 1 + k * q) - F (j + k * q)) := by
    intro k
    rw [Finset.sum_Ico_eq_sum_range]
    have e : ∀ i ∈ range (v - u), F (u + i + 1 + k * q) - F (u + i + k * q)
        = (fun i => F (u + i + k * q)) (i + 1) - (fun i => F (u + i + k * q)) i := by
      intro i _
      simp only
      rw [show u + i + 1 + k * q = u + (i + 1) + k * q by ring]
    rw [Finset.sum_congr rfl e, Finset.sum_range_sub (fun i => F (u + i + k * q))]
    rw [show u + (v - u) + k * q = v + k * q by omega, Nat.add_zero]
  rw [← Finset.sum_sub_distrib]
  show |∑ k ∈ range α, (F (v + k * q) - F (u + k * q))| ≤ 2 * s
  have bound : ∀ k ∈ range α, |F (v + k * q) - F (u + k * q)|
      ≤ ∑ j ∈ range q, |F (j + k * q + 1) - F (j + k * q)| := by
    intro k _
    rw [tele k]
    refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
    have e : ∀ j ∈ Finset.Ico u v, |F (j + 1 + k * q) - F (j + k * q)|
        = |F (j + k * q + 1) - F (j + k * q)| := by
      intro j _
      rw [show j + 1 + k * q = j + k * q + 1 by ring]
    rw [Finset.sum_congr rfl e]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) (fun _ _ _ => abs_nonneg _)
    rw [Finset.mem_Ico] at hj
    exact Finset.mem_range.mpr (lt_of_lt_of_le hj.2 hv)
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (le_trans (Finset.sum_le_sum bound) ?_)
  rw [Finset.sum_comm]
  have h := sum_range_mul (fun x => |F (x + 1) - F x|) q α
  rw [← h]
  have tv := total_variation W (q * α)
  have e : ∀ x : ℕ, F (x + 1) = AA W (q * α) ((x:ℤ) + 1) := by
    intro x; simp only [hF]; push_cast; rfl
  refine le_trans (le_of_eq (Finset.sum_congr rfl fun x _ => ?_)) tv
  rw [e x]

/-! ### The weights of one chain -/

/-- The period of level `m`. -/
def qq (p m : ℕ) : ℕ := p ^ (m ^ 2)

instance (p m : ℕ) [NeZero p] : NeZero (qq p m) := ⟨pow_ne_zero _ (NeZero.ne p)⟩

lemma qq_dvd (p : ℕ) {m m' : ℕ} (h : m ≤ m') : qq p m ∣ qq p m' :=
  pow_dvd_pow _ (Nat.pow_le_pow_left h 2)

lemma qq_ge (p m : ℕ) (hp : 2 ≤ p) : 2 ^ m ≤ qq p m := by
  unfold qq
  exact le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_self_pow two_ne_zero m))
    (Nat.pow_le_pow_left hp _)

/-- The translations of the first `n` levels above the seed. -/
def Th (p m0 : ℕ) : ℕ → Type
  | 0 => Unit
  | n + 1 => Th p m0 n × ZMod (qq p (m0 + n))

noncomputable instance thFintype (p m0 : ℕ) [NeZero p] : ∀ n, Fintype (Th p m0 n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 =>
    haveI := thFintype p m0 n
    inferInstanceAs (Fintype (Th p m0 n × ZMod (qq p (m0 + n))))

instance thNonempty (p m0 : ℕ) : ∀ n, Nonempty (Th p m0 n)
  | 0 => inferInstanceAs (Nonempty Unit)
  | n + 1 =>
    haveI := thNonempty p m0 n
    inferInstanceAs (Nonempty (Th p m0 n × ZMod (qq p (m0 + n))))

variable (p : ℕ) [NeZero p] (W : ℕ → Window R s) (m0 : ℕ)

/-- The weight `g_m` with `m = m0 + n`. -/
noncomputable def G : ∀ n, Th p m0 n → ℤ → ℝ
  | 0, _, z => ∏ k ∈ Finset.Icc 1 m0, AA (W k) (qq p k) z
  | n + 1, θ, z => G n θ.1 (z - (θ.2.val : ℤ)) * AA (W (m0 + n + 1)) (qq p (m0 + n + 1)) z

lemma G_nonneg : ∀ n (θ : Th p m0 n) (z : ℤ), 0 ≤ G p W m0 n θ z
  | 0, _, _ => Finset.prod_nonneg fun _ _ => AA_nonneg _ _ _
  | n + 1, θ, _ => mul_nonneg (G_nonneg n θ.1 _) (AA_nonneg _ _ _)

lemma cast_down {a b : ℕ} (h : a ∣ b) {z z' : ℤ} (e : (z : ZMod b) = z') :
    (z : ZMod a) = z' := by
  have := congrArg (ZMod.castHom h (ZMod a)) e
  rwa [map_intCast, map_intCast] at this

lemma G_per : ∀ n (θ : Th p m0 n), Per (qq p (m0 + n)) (G p W m0 n θ)
  | 0, _ => fun z z' e => by
    refine Finset.prod_congr rfl fun k hk => ?_
    rw [Finset.mem_Icc] at hk
    exact AA_per _ _ _ _ (cast_down (qq_dvd p (by omega)) e)
  | n + 1, θ => fun z z' e => by
    have e' : (z : ZMod (qq p (m0 + n))) = z' := cast_down (qq_dvd p (by omega)) e
    have h1 := G_per n θ.1 (z - (θ.2.val : ℤ)) (z' - (θ.2.val : ℤ))
      (by rw [Int.cast_sub, Int.cast_sub, e'])
    have h2 := AA_per (W (m0 + n + 1)) (qq p (m0 + n + 1)) z z' e
    show _ * _ = _ * _
    rw [h1, h2]

/-- `S_m`. -/
noncomputable def SS (n : ℕ) (θ : Th p m0 n) : ℝ := PS (qq p (m0 + n)) (G p W m0 n θ)

/-- The mean of the window of level `m0 + n`. -/
noncomputable def mm (n : ℕ) : ℝ := mean (W (m0 + n)) (qq p (m0 + n))

/-- The deterministic normalizers. -/
noncomputable def ZZ : ℕ → ℝ
  | 0 => SS p W m0 0 ()
  | n + 1 => (qq p (m0 + n + 1) : ℝ) / qq p (m0 + n) * mm p W m0 (n + 1) * ZZ n

/-- The autocorrelation of `g_m`. -/
noncomputable def CC (n : ℕ) (θ : Th p m0 n) (h : ℤ) : ℝ :=
  PS (qq p (m0 + n)) (fun z => G p W m0 n θ z * G p W m0 n θ (z + h))

/-- The Fourier coefficients of the measure `μ_m`. -/
noncomputable def cc (n : ℕ) (θ : Th p m0 n) (h : ℤ) : ℝ :=
  qq p (m0 + n) * CC p W m0 n θ h / ZZ p W m0 n ^ 2

/-- The Fourier coefficients of the kernel of level `k`. -/
noncomputable def khat (k : ℕ) (h : ℤ) : ℝ := kk (W k) (qq p k) (h : ZMod (qq p k))

lemma per_prod {q : ℕ} {f : ℤ → ℝ} (hf : Per q f) (h : ℤ) : Per q (fun z => f z * f (z + h)) := by
  intro z z' e
  show _ * _ = _ * _
  rw [hf z z' e, hf (z + h) (z' + h) (by rw [Int.cast_add, Int.cast_add, e])]

lemma sum_CC (n : ℕ) (θ : Th p m0 n) (h : ℤ) :
    ∑ t : ZMod (qq p (m0 + n)), CC p W m0 (n + 1) (θ, t) h
      = CC p W m0 n θ h * PS (qq p (m0 + n + 1)) (fun z =>
          AA (W (m0 + n + 1)) (qq p (m0 + n + 1)) z
            * AA (W (m0 + n + 1)) (qq p (m0 + n + 1)) (z + h)) := by
  set g := G p W m0 n θ with hg
  set A := AA (W (m0 + n + 1)) (qq p (m0 + n + 1)) with hA
  have hgper : Per (qq p (m0 + n)) g := G_per p W m0 n θ
  have inner : ∀ z : ℤ, ∑ t : ZMod (qq p (m0 + n)), g (z - (t.val:ℤ)) * g (z + h - (t.val:ℤ))
      = CC p W m0 n θ h := by
    intro z
    have hF := per_prod hgper h
    unfold CC PS
    rw [← hg]
    refine Fintype.sum_equiv (Equiv.subLeft (z : ZMod (qq p (m0 + n)))) _ _ (fun t => ?_)
    have e1 : g (z - (t.val:ℤ)) = g (((z : ZMod (qq p (m0+n))) - t).val : ℤ) :=
      hgper _ _ (by rw [Int.cast_sub, val_int_cast, val_int_cast])
    have e2 : g (z + h - (t.val:ℤ)) = g ((((z : ZMod (qq p (m0+n))) - t).val : ℤ) + h) :=
      hgper _ _ (by
        rw [Int.cast_sub, Int.cast_add, Int.cast_add, val_int_cast, val_int_cast]; ring)
    rw [e1, e2]
    rfl
  have expand : ∀ t : ZMod (qq p (m0 + n)), CC p W m0 (n + 1) (θ, t) h
      = ∑ y : ZMod (qq p (m0 + n + 1)),
          (g ((y.val:ℤ) - (t.val:ℤ)) * g ((y.val:ℤ) + h - (t.val:ℤ)))
            * (A y.val * A ((y.val:ℤ) + h)) := by
    intro t
    unfold CC PS
    refine Finset.sum_congr rfl fun y _ => ?_
    show (g ((y.val:ℤ) - (t.val:ℤ)) * A y.val)
      * (g ((y.val:ℤ) + h - (t.val:ℤ)) * A ((y.val:ℤ) + h)) = _
    ring
  rw [Finset.sum_congr rfl fun t _ => expand t, Finset.sum_comm]
  unfold PS
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← Finset.sum_mul, inner]

lemma autocorr_AA (V : Window R s) (q : ℕ) [NeZero q] (h : ℤ) :
    PS q (fun z => AA V q z * AA V q (z + h))
      = ∑ x : ZMod q, wt V q x * wt V q (x + (h : ZMod q)) := by
  unfold PS AA
  refine Finset.sum_congr rfl fun x _ => ?_
  beta_reduce
  rw [Int.cast_add, val_int_cast]

/-- **Lemma 6.6 (averaged transfer).** -/
lemma transfer (n : ℕ) (θ : Th p m0 n) (h : ℤ) (hZ : ZZ p W m0 n ≠ 0)
    (hm : mm p W m0 (n + 1) ≠ 0) :
    (∑ t : ZMod (qq p (m0 + n)), cc p W m0 (n + 1) (θ, t) h) / qq p (m0 + n)
      = cc p W m0 n θ h * khat p W (m0 + n + 1) h := by
  have h1 : (qq p (m0 + n) : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (qq p (m0 + n)))
  have h2 : (qq p (m0 + n + 1) : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (qq p (m0 + n + 1)))
  have hs := sum_CC p W m0 n θ h
  rw [autocorr_AA] at hs
  have hm' : mean (W (m0 + n + 1)) (qq p (m0 + n + 1)) ≠ 0 := hm
  have e : ∑ t : ZMod (qq p (m0 + n)), cc p W m0 (n + 1) (θ, t) h
      = (qq p (m0 + n + 1) : ℝ) / ZZ p W m0 (n + 1) ^ 2
        * ∑ t : ZMod (qq p (m0 + n)), CC p W m0 (n + 1) (θ, t) h := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold cc
    show (qq p (m0 + n + 1) : ℝ) * _ / _ = _
    ring
  rw [e, hs]
  unfold cc khat kk
  have eZ : ZZ p W m0 (n + 1)
      = (qq p (m0 + n + 1) : ℝ) / qq p (m0 + n) * mean (W (m0 + n + 1)) (qq p (m0 + n + 1))
        * ZZ p W m0 n := rfl
  rw [eZ]
  field_simp

/-- The average over the translations. -/
noncomputable def av (n : ℕ) (f : Th p m0 n → ℝ) : ℝ := (∑ θ, f θ) / Fintype.card (Th p m0 n)

lemma av_succ (n : ℕ) (f : Th p m0 (n + 1) → ℝ) :
    av p m0 (n + 1) f
      = av p m0 n (fun θ => (∑ t : ZMod (qq p (m0 + n)), f (θ, t)) / qq p (m0 + n)) := by
  unfold av
  have e1 : ∑ θ : Th p m0 (n + 1), f θ
      = ∑ θ : Th p m0 n, ∑ t : ZMod (qq p (m0 + n)), f (θ, t) :=
    Fintype.sum_prod_type (f := fun x : Th p m0 n × ZMod (qq p (m0 + n)) => f x)
  have e2 : Fintype.card (Th p m0 (n + 1)) = Fintype.card (Th p m0 n) * qq p (m0 + n) := by
    have : Fintype.card (Th p m0 (n + 1))
        = Fintype.card (Th p m0 n × ZMod (qq p (m0 + n))) := by
      exact Fintype.card_congr (Equiv.refl _)
    rw [this, Fintype.card_prod, ZMod.card]
  rw [e1, e2, Nat.cast_mul, ← Finset.sum_div, div_div, mul_comm (qq p (m0 + n) : ℝ)]

lemma av_cc (h : ℤ) (n : ℕ) (hZ : ∀ j < n, ZZ p W m0 j ≠ 0)
    (hm : ∀ j < n, mm p W m0 (j + 1) ≠ 0) :
    av p m0 n (fun θ => cc p W m0 n θ h)
      = cc p W m0 0 () h * ∏ j ∈ range n, khat p W (m0 + j + 1) h := by
  induction n with
  | zero =>
    unfold av
    have e : ∑ θ : Th p m0 0, cc p W m0 0 θ h = cc p W m0 0 () h := by
      haveI : Subsingleton (Th p m0 0) := inferInstanceAs (Subsingleton Unit)
      exact Fintype.sum_subsingleton _ (() : Th p m0 0)
    have c1 : Fintype.card (Th p m0 0) = 1 := by
      rw [Fintype.card_eq_one_iff]
      exact ⟨(() : Th p m0 0), fun θ => rfl⟩
    rw [e, c1, Finset.range_zero, Finset.prod_empty]
    simp
  | succ n ih =>
    rw [av_succ]
    have e : ∀ θ : Th p m0 n,
        (∑ t : ZMod (qq p (m0 + n)), cc p W m0 (n + 1) (θ, t) h) / qq p (m0 + n)
          = cc p W m0 n θ h * khat p W (m0 + n + 1) h :=
      fun θ => transfer p W m0 n θ h (hZ n (Nat.lt_succ_self _)) (hm n (Nat.lt_succ_self _))
    have e2 : av p m0 n (fun θ => (∑ t : ZMod (qq p (m0 + n)), cc p W m0 (n + 1) (θ, t) h)
          / qq p (m0 + n))
        = av p m0 n (fun θ => cc p W m0 n θ h) * khat p W (m0 + n + 1) h := by
      unfold av
      rw [Finset.sum_congr rfl fun θ _ => e θ, ← Finset.sum_mul]
      ring
    rw [e2, ih (fun j hj => hZ j (Nat.lt_succ_of_lt hj)) (fun j hj => hm j (Nat.lt_succ_of_lt hj)),
      Finset.prod_range_succ, mul_assoc]

/-! ### Lemma 6.7: the masses -/

variable (hp : 2 ≤ p) (hseed : 16 * s ≤ 2 ^ m0)

include hp hseed in
lemma mm_half (n : ℕ) : 1 / 2 ≤ mm p W m0 n := by
  have h := (abs_le.mp (mean_near (W (m0 + n)) (qq p (m0 + n)))).1
  have hs := s_nonneg (W 0)
  have hqr : (0:ℝ) < qq p (m0 + n) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (qq p (m0 + n)))
  have h1 : (2:ℝ) ^ m0 ≤ qq p (m0 + n) := by
    have h2 : 2 ^ m0 ≤ qq p (m0 + n) :=
      le_trans (Nat.pow_le_pow_right (by norm_num) (Nat.le_add_right _ _)) (qq_ge p _ hp)
    exact_mod_cast h2
  have h3 : 2 * s / qq p (m0 + n) ≤ 1 / 2 := by
    rw [div_le_iff₀ hqr]; linarith
  unfold mm
  linarith

lemma SS_zero_pos : 0 < SS p W m0 0 () := by
  have h0 : 0 < G p W m0 0 () ((((0 : ZMod (qq p (m0 + 0))).val : ℕ)) : ℤ) := by
    rw [ZMod.val_zero]
    refine Finset.prod_pos fun k _ => ?_
    unfold AA wt
    rw [Nat.cast_zero, Int.cast_zero, ZMod.valMinAbs_zero]
    simpa using phi_zero_pos (W k)
  unfold SS PS
  exact lt_of_lt_of_le h0 (Finset.single_le_sum
    (f := fun y : ZMod (qq p (m0 + 0)) => G p W m0 0 () (y.val : ℤ))
    (fun y _ => G_nonneg _ _ _ _ _ _) (Finset.mem_univ 0))

include hp in
lemma mass_step (n : ℕ) (θ : Th p m0 n) (t : ZMod (qq p (m0 + n))) :
    |SS p W m0 (n + 1) (θ, t)
      - (qq p (m0 + n + 1) : ℝ) / qq p (m0 + n) * mm p W m0 (n + 1) * SS p W m0 n θ|
      ≤ 2 * s * SS p W m0 n θ := by
  obtain ⟨q, hq⟩ : ∃ q, q = qq p (m0 + n) := ⟨_, rfl⟩
  set α : ℕ := p ^ ((m0 + n + 1) ^ 2 - (m0 + n) ^ 2) with hα
  have hqα : qq p (m0 + n + 1) = q * α := by
    rw [hq, hα]; unfold qq
    rw [← pow_add]
    congr 1
    have : (m0 + n) ^ 2 ≤ (m0 + n + 1) ^ 2 := Nat.pow_le_pow_left (Nat.le_succ _) 2
    omega
  haveI : NeZero q := by rw [hq]; infer_instance
  haveI : NeZero (q * α) := by rw [← hqα]; infer_instance
  have hq0 : (q:ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne q)
  set g := G p W m0 n θ with hg
  have hgper : Per q g := by rw [hq]; exact G_per p W m0 n θ
  set V := W (m0 + n + 1) with hV
  set I : ℕ → ℝ := fun u => ∑ k ∈ range α, AA V (q * α) ((u + k * q : ℕ) : ℤ) with hI
  -- the two masses as sums over residues of the smaller modulus
  have hS' : SS p W m0 (n + 1) (θ, t) = ∑ u ∈ range q, g ((u:ℤ) - (t.val:ℤ)) * I u := by
    have e : SS p W m0 (n + 1) (θ, t)
        = ∑ x ∈ range (q * α), g ((x:ℤ) - (t.val:ℤ)) * AA V (q * α) (x:ℤ) := by
      have h1 : SS p W m0 (n + 1) (θ, t) = PS (qq p (m0 + n + 1))
          (fun z => g (z - (t.val:ℤ)) * AA V (qq p (m0 + n + 1)) z) := rfl
      rw [h1, PS_eq_range]
      exact Finset.sum_congr (by rw [hqα]) (fun x _ => by rw [hqα])
    rw [e, sum_range_mul (fun x => g ((x:ℤ) - (t.val:ℤ)) * AA V (q * α) (x:ℤ))]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [hI]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    have e1 : g (((u + k * q : ℕ) : ℤ) - (t.val:ℤ)) = g ((u:ℤ) - (t.val:ℤ)) := by
      refine hgper _ _ ?_
      push_cast
      rw [ZMod.natCast_self, mul_zero, add_zero]
    rw [e1]
  have hS : SS p W m0 n θ = ∑ u ∈ range q, g ((u:ℤ) - (t.val:ℤ)) := by
    have h1 : SS p W m0 n θ = PS q g := by subst hq; rfl
    rw [h1, ← PS_shift hgper (-(t.val:ℤ)), PS_eq_range]
    exact Finset.sum_congr rfl fun u _ => by rw [← sub_eq_add_neg]
  have hItot : ∑ u ∈ range q, I u = (q:ℝ) * ((α:ℝ) * mm p W m0 (n + 1)) := by
    have h1 : ∑ u ∈ range q, I u = ∑ x ∈ range (q * α), AA V (q * α) (x:ℤ) :=
      (sum_range_mul (fun x => AA V (q * α) (x:ℤ)) q α).symm
    have h2 : ∑ x ∈ range (q * α), AA V (q * α) (x:ℤ) = ((q * α : ℕ) : ℝ) * mean V (q * α) := by
      rw [← PS_eq_range]
      have h3 : PS (q * α) (AA V (q * α)) = ∑ y : ZMod (q * α), wt V (q * α) y := by
        unfold PS AA
        exact Finset.sum_congr rfl fun y _ => by rw [val_int_cast]
      have h4 : ((q * α : ℕ) : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne (q * α))
      rw [h3]; unfold mean; field_simp
    have h5 : mm p W m0 (n + 1) = mean V (q * α) := by
      have : ∀ N N' : ℕ, ∀ [NeZero N] [NeZero N'], N = N' → mean V N = mean V N' := by
        intro N N' _ _ h; subst h; rfl
      exact this _ _ hqα
    rw [h1, h2, h5]; push_cast; ring
  have hIclose : ∀ u ∈ range q, |I u - (α:ℝ) * mm p W m0 (n + 1)| ≤ 2 * s := by
    intro u hu
    rw [Finset.mem_range] at hu
    have hpair : ∀ a ∈ range q, ∀ b ∈ range q, |I a - I b| ≤ 2 * s := by
      intro a ha b hb
      rw [Finset.mem_range] at ha hb
      rcases le_total a b with h | h
      · rw [abs_sub_comm]; exact spaced_sums V q α h hb.le
      · exact spaced_sums V q α h ha.le
    have e : (q:ℝ) * (I u - (α:ℝ) * mm p W m0 (n + 1)) = ∑ v ∈ range q, (I u - I v) := by
      rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul, hItot]
      ring
    have h1 : |(q:ℝ) * (I u - (α:ℝ) * mm p W m0 (n + 1))| ≤ (q:ℝ) * (2 * s) := by
      rw [e]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      have h2 := Finset.sum_le_sum fun v hv => hpair u (Finset.mem_range.mpr hu) v hv
      rwa [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
    have hqpos : (0:ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [abs_mul, abs_of_pos hqpos] at h1
    exact le_of_mul_le_mul_left h1 hqpos
  have hαr : (qq p (m0 + n + 1) : ℝ) / qq p (m0 + n) = α := by
    rw [hqα, ← hq]; push_cast; field_simp
  rw [hαr, hS', hS, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun u hu => ?_
  have hg0 : 0 ≤ g ((u:ℤ) - (t.val:ℤ)) := G_nonneg _ _ _ _ _ _
  have e : g ((u:ℤ) - (t.val:ℤ)) * I u - (α:ℝ) * mm p W m0 (n + 1) * g ((u:ℤ) - (t.val:ℤ))
      = g ((u:ℤ) - (t.val:ℤ)) * (I u - (α:ℝ) * mm p W m0 (n + 1)) := by ring
  rw [e, abs_mul, abs_of_nonneg hg0, mul_comm (2 * s)]
  exact mul_le_mul_of_nonneg_left (hIclose u hu) hg0

include hp hseed in
/-- **Lemma 6.7 (masses).** -/
lemma mass_lower : ∀ n (θ : Th p m0 n),
    0 < ZZ p W m0 n ∧ ZZ p W m0 n * (1 / 2 + 8 * s / 2 ^ (m0 + n)) ≤ SS p W m0 n θ := by
  intro n
  have hs := s_nonneg (W 0)
  induction n with
  | zero =>
    intro θ
    have e : θ = () := rfl
    have hZ : ZZ p W m0 0 = SS p W m0 0 () := rfl
    refine ⟨hZ ▸ SS_zero_pos p W m0, ?_⟩
    rw [e, hZ, Nat.add_zero]
    refine mul_le_of_le_one_right (SS_zero_pos p W m0).le ?_
    have h1 : 8 * s / 2 ^ m0 ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  | succ n ih =>
    intro θ
    obtain ⟨θ', t⟩ := θ
    obtain ⟨hZ, hS⟩ := ih θ'
    have hm := mm_half p W m0 hp hseed (n + 1)
    have hmpos : 0 < mm p W m0 (n + 1) := lt_of_lt_of_le (by norm_num) hm
    set α : ℝ := (qq p (m0 + n + 1) : ℝ) / qq p (m0 + n) with hα
    have hq0 : (0:ℝ) < qq p (m0 + n) := by
      exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (qq p (m0 + n)))
    have hαge : (2:ℝ) ^ (m0 + n + 1) ≤ α := by
      rw [hα, le_div_iff₀ hq0]
      have h1 : 2 ^ (m0 + n + 1) * qq p (m0 + n) ≤ qq p (m0 + n + 1) := by
        unfold qq
        have h2 : (m0 + n + 1) ^ 2 = (2 * (m0 + n) + 1) + (m0 + n) ^ 2 := by ring
        rw [h2, pow_add p]
        refine Nat.mul_le_mul_right _ (le_trans (Nat.pow_le_pow_right (by norm_num) ?_)
          (Nat.pow_le_pow_left hp _))
        omega
      exact_mod_cast h1
    have hαpos : 0 < α := lt_of_lt_of_le (by positivity) hαge
    have hZ' : ZZ p W m0 (n + 1) = α * mm p W m0 (n + 1) * ZZ p W m0 n := rfl
    refine ⟨by rw [hZ']; exact mul_pos (mul_pos hαpos hmpos) hZ, ?_⟩
    have hstep := mass_step p W m0 hp n θ' t
    rw [← hα] at hstep
    have h1 := (abs_le.mp hstep).1
    set S := SS p W m0 n θ' with hSdef
    have hS0 : 0 ≤ S := by
      refine le_trans (mul_nonneg hZ.le ?_) hS
      have : 0 ≤ 8 * s / 2 ^ (m0 + n) := by positivity
      linarith
    set δ : ℝ := 8 * s / 2 ^ (m0 + n) with hδ
    have hδ0 : 0 ≤ δ := by positivity
    have hδ12 : δ ≤ 1 / 2 := by
      rw [hδ, div_le_iff₀ (by positivity)]
      have h2 : (2:ℝ) ^ m0 ≤ 2 ^ (m0 + n) := pow_le_pow_right₀ (by norm_num) (Nat.le_add_right _ _)
      linarith
    have hnext : 8 * s / 2 ^ (m0 + (n + 1)) = δ / 2 := by
      rw [hδ, show m0 + (n + 1) = (m0 + n) + 1 by ring, pow_succ]; ring
    rw [hnext, hZ']
    -- the error of one step is small compared with `α * mm`
    have herr : 2 * s ≤ α * mm p W m0 (n + 1) * (δ / 4) := by
      have h2 : (2:ℝ) ^ (m0 + n + 1) * (1/2) ≤ α * mm p W m0 (n + 1) :=
        mul_le_mul hαge hm (by norm_num) hαpos.le
      have h3 := mul_le_mul_of_nonneg_right h2 (show 0 ≤ δ / 4 by positivity)
      have e : (2:ℝ) ^ (m0 + n + 1) * (1/2) * (δ / 4) = 2 * s := by
        rw [hδ, pow_succ]; field_simp; ring
      linarith
    have h4 : α * mm p W m0 (n + 1) * (1 - δ / 4) * S ≤ SS p W m0 (n + 1) (θ', t) := by
      have h5 := mul_le_mul_of_nonneg_right herr hS0
      have e : α * mm p W m0 (n + 1) * (1 - δ / 4) * S
          = α * mm p W m0 (n + 1) * S - α * mm p W m0 (n + 1) * (δ / 4) * S := by ring
      linarith
    refine le_trans ?_ h4
    have h6 : (1 / 2 + δ / 2) ≤ (1 - δ / 4) * (1 / 2 + δ) := by
      have e : (1 - δ / 4) * (1 / 2 + δ) = 1 / 2 + δ - δ / 8 - δ ^ 2 / 4 := by ring
      have h7 : δ ^ 2 ≤ δ * (1/2) := by
        rw [sq]; exact mul_le_mul_of_nonneg_left hδ12 hδ0
      linarith
    have h8 : ZZ p W m0 n * (1 / 2 + δ / 2) ≤ (1 - δ / 4) * S := by
      have h9 := mul_le_mul_of_nonneg_left h6 hZ.le
      have h10 := mul_le_mul_of_nonneg_left hS (show 0 ≤ 1 - δ / 4 by linarith)
      have e : ZZ p W m0 n * ((1 - δ / 4) * (1 / 2 + δ))
          = (1 - δ / 4) * (ZZ p W m0 n * (1 / 2 + δ)) := by ring
      linarith
    have h11 := mul_le_mul_of_nonneg_left h8 (mul_pos hαpos hmpos).le
    have e1 : α * mm p W m0 (n + 1) * ZZ p W m0 n * (1 / 2 + δ / 2)
        = α * mm p W m0 (n + 1) * (ZZ p W m0 n * (1 / 2 + δ / 2)) := by ring
    have e2 : α * mm p W m0 (n + 1) * (1 - δ / 4) * S
        = α * mm p W m0 (n + 1) * ((1 - δ / 4) * S) := by ring
    linarith

/-! ### Lemma 6.8: buffered `X` -/

/-- No period lies in `(X/4, X/R]`. -/
def Buffered (R : ℝ) (ps : Fin 3 → ℕ) (X : ℕ) : Prop :=
  ∀ i m, ¬ ((X:ℝ) < 4 * qq (ps i) m ∧ (qq (ps i) m : ℝ) * R ≤ X)

open Real Filter Topology in
/-- **Lemma 6.8.** -/
theorem exists_buffered (R : ℝ) (hR : 0 < R) (hR1 : R ≤ 1) (ps : Fin 3 → ℕ) (hps : ∀ i, 2 ≤ ps i) :
    ∃ Y0 : ℕ, ∀ Y : ℕ, Y0 ≤ Y →
      ∃ X : ℕ, Buffered R ps X ∧ Real.sqrt Y ≤ X ∧ X ≤ Y := by
  set C : ℕ := ⌈4 / R⌉₊ + 1 with hC
  have hC4 : 4 / R < (C:ℝ) := by
    have h := Nat.le_ceil (4 / R)
    rw [hC]; push_cast; linarith
  have hC1 : (1:ℝ) < C := by
    have h1 : (4:ℝ) ≤ 4 / R := by
      rw [le_div_iff₀ hR]; linarith
    linarith
  have hCpos : (0:ℝ) < C := lt_trans one_pos hC1
  have hlogC : 0 < Real.log C := Real.log_pos hC1
  set D : ℝ := 4 * Real.log C with hD
  have hDpos : 0 < D := by positivity
  have hl2 : (0.69:ℝ) ≤ Real.log 2 := by
    have := Real.log_two_gt_d9; linarith
  -- eventual conditions in `L = log Y`
  have hev : ∀ᶠ Y : ℕ in atTop, (16:ℝ) ≤ Y ∧ 20 * D + 20 ≤ Real.sqrt (Real.log Y) ∧
      -Real.log R ≤ Real.log Y := by
    have hlog : Tendsto (fun Y : ℕ => Real.log Y) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (16:ℝ)),
      (Real.tendsto_sqrt_atTop.comp hlog).eventually (eventually_ge_atTop (20 * D + 20)),
      hlog.eventually (eventually_ge_atTop (-Real.log R))] with Y a b c
    exact ⟨a, b, c⟩
  obtain ⟨Y0, hY0⟩ := eventually_atTop.mp hev
  refine ⟨Y0, fun Y hY => ?_⟩
  obtain ⟨h16, hsq, hlogR⟩ := hY0 Y hY
  have hYpos : (0:ℝ) < Y := by linarith
  set L : ℝ := Real.log Y with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  set t : ℝ := Real.sqrt L with ht
  have ht2 : t ^ 2 = L := Real.sq_sqrt hL0
  have ht0 : 0 ≤ t := Real.sqrt_nonneg _
  set a : ℕ := ⌈Real.sqrt Y⌉₊ with ha
  have hsY4 : (4:ℝ) ≤ Real.sqrt Y := by
    have h1 : Real.sqrt 16 ≤ Real.sqrt Y := Real.sqrt_le_sqrt h16
    have h2 : Real.sqrt 16 = 4 := by
      rw [show (16:ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    linarith
  have haL : Real.sqrt Y ≤ a := Nat.le_ceil _
  have haU : (a:ℝ) ≤ 2 * Real.sqrt Y := by
    have := Nat.ceil_lt_add_one (Real.sqrt_nonneg (Y:ℝ))
    rw [← ha] at this; linarith
  set K : ℕ := ⌊L / D⌋₊ with hK
  set X : ℕ → ℕ := fun k => a * C ^ k with hX
  -- all candidates are at most `Y`
  have hXY : ∀ k < K, X k ≤ Y := by
    intro k hk
    have hkL : (k:ℝ) * D ≤ L := by
      have h1 : (k:ℝ) ≤ L / D := by
        have h2 : (k:ℝ) ≤ (K:ℝ) := by exact_mod_cast hk.le
        exact le_trans h2 (Nat.floor_le (div_nonneg hL0 hDpos.le))
      rwa [le_div_iff₀ hDpos] at h1
    have hCk : (C:ℝ) ^ k ≤ Real.sqrt (Real.sqrt Y) := by
      have h1 : Real.log ((C:ℝ) ^ k) ≤ Real.log (Real.sqrt (Real.sqrt Y)) := by
        rw [Real.log_pow, Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hYpos.le, ← hL]
        have e : (k:ℝ) * D = 4 * ((k:ℝ) * Real.log C) := by rw [hD]; ring
        linarith
      exact (Real.log_le_log_iff (pow_pos hCpos _)
        (Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hYpos))).mp h1
    have h2 : 2 * Real.sqrt (Real.sqrt Y) ≤ Real.sqrt Y := by
      have h3 : (2:ℝ) ≤ Real.sqrt (Real.sqrt Y) := by
        have h4 := Real.sqrt_le_sqrt hsY4
        have h5 : Real.sqrt 4 = 2 := by
          rw [show (4:ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        linarith
      have h6 := mul_le_mul_of_nonneg_right h3 (Real.sqrt_nonneg (Real.sqrt Y))
      rwa [Real.mul_self_sqrt (Real.sqrt_nonneg _)] at h6
    have h7 : (X k : ℝ) ≤ Y := by
      have e : (X k : ℝ) = a * (C:ℝ) ^ k := by simp only [hX]; push_cast; ring
      rw [e]
      have h8 := mul_le_mul haU hCk (pow_nonneg hCpos.le _) (by positivity)
      have h9 : 2 * Real.sqrt Y * Real.sqrt (Real.sqrt Y)
          = Real.sqrt Y * (2 * Real.sqrt (Real.sqrt Y)) := by ring
      have h10 := mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg (Y:ℝ))
      rw [Real.mul_self_sqrt hYpos.le] at h10
      linarith
    exact_mod_cast h7
  -- if no candidate is buffered, the candidates inject into the periods
  by_contra hcon
  push Not at hcon
  have hbad : ∀ k < K, ∃ i m, ((X k : ℝ) < 4 * qq (ps i) m ∧ (qq (ps i) m : ℝ) * R ≤ X k) := by
    intro k hk
    have h1 : Real.sqrt Y ≤ X k := by
      have h2 : a ≤ X k := Nat.le_mul_of_pos_right _ (pow_pos (by rw [hC]; omega) _)
      exact le_trans haL (by exact_mod_cast h2)
    by_contra h
    push Not at h
    refine absurd (hXY k hk) (not_le.mpr (hcon (X k) (fun i m hc => ?_) h1))
    exact absurd hc.2 (not_le.mpr (h i m hc.1))
  set M : ℕ := ⌊3 * t⌋₊ with hM
  have hlevel : ∀ k < K, ∀ i m, (qq (ps i) m : ℝ) * R ≤ X k → m ≤ M := by
    intro k hk i m h
    have h1 : (qq (ps i) m : ℝ) * R ≤ Y := le_trans h (by exact_mod_cast hXY k hk)
    have h2 : (2:ℝ) ^ (m ^ 2) * R ≤ Y := by
      refine le_trans (mul_le_mul_of_nonneg_right ?_ hR.le) h1
      have : 2 ^ (m ^ 2) ≤ qq (ps i) m := Nat.pow_le_pow_left (hps i) _
      exact_mod_cast this
    have h3 := Real.log_le_log (by positivity) h2
    rw [Real.log_mul (by positivity) hR.ne', Real.log_pow, ← hL] at h3
    have h4 : ((m:ℝ)) ^ 2 * 0.69 ≤ 2 * L := by
      have h5 : ((m ^ 2 : ℕ) : ℝ) * 0.69 ≤ ((m ^ 2 : ℕ) : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hl2 (Nat.cast_nonneg _)
      push_cast at h5 h3
      linarith
    have h6 : (m:ℝ) ≤ 3 * t := by
      have h7 : (m:ℝ) ^ 2 ≤ (3 * t) ^ 2 := by
        rw [mul_pow, ht2]; linarith
      exact (sq_le_sq₀ (Nat.cast_nonneg _) (by positivity)).mp h7
    exact Nat.le_floor h6
  choose! fi fm hf using hbad
  have hinj : Set.InjOn (fun k => (fi k, fm k)) (range K) := by
    intro k hk k' hk' h
    rw [Finset.coe_range, Set.mem_Iio] at hk hk'
    obtain ⟨e1, e2⟩ := Prod.ext_iff.mp h
    simp only at e1 e2
    have a1 := hf k hk
    have a2 := hf k' hk'
    rw [e1, e2] at a1
    set Q : ℝ := (qq (ps (fi k')) (fm k') : ℝ) with hQ
    have sep : ∀ i j : ℕ, i < j → Q * R ≤ X i → (X j : ℝ) < 4 * Q → False := by
      intro i j hij h1 h2
      have h3 : X i * C ≤ X j := by
        have h4 : C ^ i * C ≤ C ^ j := by
          rw [← pow_succ]; exact Nat.pow_le_pow_right (by rw [hC]; omega) hij
        simp only [hX]
        rw [mul_assoc]; exact Nat.mul_le_mul_left _ h4
      have h5 : (X i : ℝ) * C ≤ X j := by exact_mod_cast h3
      have h6 : 4 < R * C := by
        rw [div_lt_iff₀ hR] at hC4; linarith
      have h7 : Q * R * C ≤ X i * C := mul_le_mul_of_nonneg_right h1 hCpos.le
      have hQ0 : 0 < Q := by
        rw [hQ]
        exact_mod_cast (show 0 < qq (ps (fi k')) (fm k') from
          pow_pos (by have := hps (fi k'); omega) _)
      have h8 : Q * 4 < Q * (R * C) := mul_lt_mul_of_pos_left h6 hQ0
      have e : Q * (R * C) = Q * R * C := by ring
      linarith
    rcases lt_trichotomy k k' with h' | h' | h'
    · exact (sep k k' h' a1.2 a2.1).elim
    · exact h'
    · exact (sep k' k h' a2.2 a1.1).elim
  have hmaps : ∀ k ∈ range K, (fi k, fm k) ∈ (Finset.univ : Finset (Fin 3)) ×ˢ range (M + 1) := by
    intro k hk
    rw [Finset.mem_range] at hk
    rw [Finset.mem_product, Finset.mem_range]
    exact ⟨Finset.mem_univ _, Nat.lt_succ_of_le (hlevel k hk _ _ (hf k hk).2)⟩
  have hcard := Finset.card_le_card_of_injOn (fun k => (fi k, fm k)) hmaps hinj
  rw [Finset.card_range, Finset.card_product, Finset.card_univ, Fintype.card_fin,
    Finset.card_range] at hcard
  -- but `K` is much larger than the number of periods
  have h1 : (K:ℝ) ≤ 3 * ((M:ℝ) + 1) := by exact_mod_cast hcard
  have h2 : (M:ℝ) ≤ 3 * t := Nat.floor_le (by positivity)
  have h3 : L / D < (K:ℝ) + 1 := Nat.lt_floor_add_one _
  have h4 : L < D * (9 * t + 4) := by
    rw [div_lt_iff₀ hDpos] at h3
    have h5 : ((K:ℝ) + 1) * D ≤ (9 * t + 4) * D :=
      mul_le_mul_of_nonneg_right (by linarith) hDpos.le
    linarith
  have h6 : (20 * D + 20) * t ≤ L := by
    rw [← ht2, sq]; exact mul_le_mul_of_nonneg_right hsq ht0
  have h7 : 20 ≤ t := le_trans (by linarith) hsq
  have h8 : D * 20 ≤ D * t := mul_le_mul_of_nonneg_left h7 hDpos.le
  have e : D * (9 * t + 4) = 9 * (D * t) + 4 * D := by ring
  have e2 : (20 * D + 20) * t = 20 * (D * t) + 20 * t := by ring
  linarith

end ThreePrimesShiftsM23
