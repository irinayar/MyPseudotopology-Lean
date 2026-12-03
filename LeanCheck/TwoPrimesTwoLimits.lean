import Mathlib
import LeanCheck.TwoPrimesTwoSpread

/-!
# TwoPrimes: the limit points of the truncations at the ratio 2 are spread out

For coprime `2 ≤ p < q` let `x p q n m` be the class modulo 1 of `u / p ^ n`, where `u q ^ m = 1`
modulo `p ^ n`, and let `limitSet p q I` be the set of limits of `x p q n m` along sequences of pairs
with `n, m → ∞` for which `n log p - m log q` tends to a point of `I`.

* `not_subset_arc`: for `η > 0`, `I = [-log p - η, log q + η]` and `d ≥ 1`, the set `d • limitSet p q I`
  is not contained in a closed arc of length less than `1 / (q + 1)`.
* `limitSet_infinite`: `limitSet p q J` is infinite for every compact interval `J` of positive length.
-/

namespace TwoPrimesTwoLimits

open Filter Topology Set

/-- The class of `u / p ^ n`, with `u` the inverse of `q ^ m` modulo `p ^ n`. -/
noncomputable def x (p q n m : ℕ) : UnitAddCircle :=
  ((((((q ^ m : ℕ) : ZMod (p ^ n))⁻¹).val : ℝ) / (p : ℝ) ^ n : ℝ) : UnitAddCircle)

/-- `n log p - m log q`. -/
noncomputable def δ (p q n m : ℕ) : ℝ := n * Real.log p - m * Real.log q

/-- The limits of `x p q n m` along pairs with `n, m → ∞` and `δ` tending to a point of `I`. -/
def limitSet (p q : ℕ) (I : Set ℝ) : Set UnitAddCircle :=
  {y | ∃ n m : ℕ → ℕ, Tendsto n atTop atTop ∧ Tendsto m atTop atTop ∧
    (∃ t ∈ I, Tendsto (fun k => δ p q (n k) (m k)) atTop (𝓝 t)) ∧
    Tendsto (fun k => x p q (n k) (m k)) atTop (𝓝 y)}

lemma coe_eq_coe_iff (a b : ℝ) : (a : UnitAddCircle) = (b : UnitAddCircle) ↔ ∃ k : ℤ, a - b = k := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub, AddCircle.coe_eq_zero_iff]
  constructor
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [← hk]; simp⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, by rw [hk]; simp⟩

lemma nsmul_coe (d : ℕ) (r : ℝ) : d • (r : UnitAddCircle) = (((d : ℝ) * r : ℝ) : UnitAddCircle) := by
  rw [← AddCircle.coe_nsmul, nsmul_eq_mul]

/-- Any inverse of `q ^ m` modulo `p ^ n` gives `x p q n m`. -/
lemma x_eq {p q n m : ℕ} (hp : 2 ≤ p) (hco : Nat.Coprime p q) {u : ℤ}
    (hu : (p : ℤ) ^ n ∣ u * (q : ℤ) ^ m - 1) :
    x p q n m = (((u : ℝ) / (p : ℝ) ^ n : ℝ) : UnitAddCircle) := by
  have hpn : p ^ n ≠ 0 := pow_ne_zero _ (by omega)
  have : NeZero (p ^ n) := ⟨hpn⟩
  set v : ℕ := (((q ^ m : ℕ) : ZMod (p ^ n))⁻¹).val with hv
  have h1 : ((u : ZMod (p ^ n))) * ((q ^ m : ℕ) : ZMod (p ^ n)) = 1 := by
    have h2 : ((u * (q : ℤ) ^ m - 1 : ℤ) : ZMod (p ^ n)) = 0 := by
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      exact hu
    push_cast at h2 ⊢
    exact sub_eq_zero.1 h2
  have h3 : ((q ^ m : ℕ) : ZMod (p ^ n)) * (((q ^ m : ℕ) : ZMod (p ^ n))⁻¹) = 1 :=
    ZMod.coe_mul_inv_eq_one _ ((hco.symm.pow m n))
  have h4 : (v : ZMod (p ^ n)) = (u : ZMod (p ^ n)) := by
    rw [hv, ZMod.natCast_zmod_val]
    calc (((q ^ m : ℕ) : ZMod (p ^ n))⁻¹)
        = ((u : ZMod (p ^ n)) * ((q ^ m : ℕ) : ZMod (p ^ n))) *
            (((q ^ m : ℕ) : ZMod (p ^ n))⁻¹) := by rw [h1, one_mul]
      _ = (u : ZMod (p ^ n)) := by rw [mul_assoc, h3, mul_one]
  have h5 : ((p ^ n : ℕ) : ℤ) ∣ (v : ℤ) - u := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    rw [h4, sub_self]
  obtain ⟨k, hk⟩ := h5
  unfold x
  rw [← hv, coe_eq_coe_iff]
  refine ⟨k, ?_⟩
  have hpR : (p : ℝ) ^ n ≠ 0 := pow_ne_zero _ (by exact_mod_cast (show p ≠ 0 by omega))
  have hkR : (v : ℝ) - (u : ℝ) = (p : ℝ) ^ n * k := by exact_mod_cast hk
  rw [div_sub_div_same, hkR, mul_div_cancel_left₀ _ hpR]

lemma exists_inverse {p q : ℕ} (hco : Nat.Coprime p q) (n m : ℕ) :
    ∃ u : ℤ, (p : ℤ) ^ n ∣ u * (q : ℤ) ^ m - 1 := by
  have h : IsCoprime ((p : ℤ) ^ n) ((q : ℤ) ^ m) :=
    (Nat.isCoprime_iff_coprime.2 hco).pow
  obtain ⟨a, b, hab⟩ := h
  exact ⟨b, ⟨-a, by linear_combination hab⟩⟩

/-- Passing from `(n + a, m + b)` to `(n, m)` multiplies by `p ^ a q ^ b`. -/
lemma x_shift {p q : ℕ} (hp : 2 ≤ p) (hco : Nat.Coprime p q) (n m a b : ℕ) :
    x p q n m = (p ^ a * q ^ b) • x p q (n + a) (m + b) := by
  obtain ⟨u, hu⟩ := exists_inverse hco (n + a) (m + b)
  have hu' : (p : ℤ) ^ n ∣ (u * (q : ℤ) ^ b) * (q : ℤ) ^ m - 1 := by
    have h1 : (p : ℤ) ^ n ∣ u * (q : ℤ) ^ (m + b) - 1 :=
      dvd_trans (pow_dvd_pow _ (Nat.le_add_right n a)) hu
    have e : (u * (q : ℤ) ^ b) * (q : ℤ) ^ m = u * (q : ℤ) ^ (m + b) := by rw [pow_add]; ring
    rwa [e]
  rw [x_eq hp hco hu', x_eq hp hco hu, nsmul_coe]
  congr 1
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  push_cast
  rw [pow_add]
  field_simp

lemma δ_shift (p q n m a b : ℕ) :
    δ p q (n + a) (m + b) = δ p q n m + (a * Real.log p - b * Real.log q) := by
  unfold δ; push_cast; ring

theorem not_subset_arc (p q d : ℕ) (hp : 2 ≤ p) (hpq : p < q) (hco : Nat.Coprime p q) (hd : 1 ≤ d)
    (η : ℝ) (hη : 0 < η) (c L : ℝ) (hL : L * ((q : ℝ) + 1) < 1) :
    ¬ (fun y => d • y) '' limitSet p q (Icc (-Real.log p - η) (Real.log q + η))
        ⊆ (fun z : ℝ => (z : UnitAddCircle)) '' Icc c (c + L) := by
  intro hsub
  have hq : 2 ≤ q := by omega
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  set I : Set ℝ := Icc (-Real.log p - η) (Real.log q + η) with hI
  -- a slightly longer open arc
  set e : ℝ := (1 / ((q : ℝ) + 1) - L) / 3 with he
  have hLlt : L < 1 / ((q : ℝ) + 1) := by rwa [lt_div_iff₀ hq1]
  have he0 : 0 < e := by rw [he]; linarith
  set A : Set UnitAddCircle := (fun z : ℝ => (z : UnitAddCircle)) '' Ioo (c - e) (c + L + e) with hA
  have hAopen : IsOpen A := QuotientAddGroup.isOpenMap_coe _ isOpen_Ioo
  have harc : (fun z : ℝ => (z : UnitAddCircle)) '' Icc c (c + L) ⊆ A :=
    image_mono fun z hz => ⟨by linarith [hz.1], by linarith [hz.2]⟩
  have hlong : (L + 2 * e) * ((q : ℝ) + 1) < 1 := by
    rw [← lt_div_iff₀ hq1, he]; linarith
  -- all late pairs with `δ` in `I` are in the open arc
  have hall : ∃ N0 : ℕ, ∀ n m : ℕ, N0 ≤ n → N0 ≤ m → δ p q n m ∈ I → d • x p q n m ∈ A := by
    by_contra h
    push Not at h
    choose n m hn hm hδ hx using h
    have hcpt : IsCompact (I ×ˢ (univ : Set UnitAddCircle)) := isCompact_Icc.prod isCompact_univ
    obtain ⟨⟨t, y⟩, ⟨ht, -⟩, φ, hφ, hlim⟩ :=
      hcpt.tendsto_subseq (x := fun k => (δ p q (n k) (m k), x p q (n k) (m k)))
        fun k => ⟨hδ k, mem_univ _⟩
    have hn' : Tendsto (fun k => n (φ k)) atTop atTop :=
      tendsto_atTop_mono (fun k => le_trans (hφ.id_le k) (hn (φ k))) tendsto_id
    have hm' : Tendsto (fun k => m (φ k)) atTop atTop :=
      tendsto_atTop_mono (fun k => le_trans (hφ.id_le k) (hm (φ k))) tendsto_id
    have hy : y ∈ limitSet p q I :=
      ⟨fun k => n (φ k), fun k => m (φ k), hn', hm',
        ⟨t, ht, (continuous_fst.tendsto _).comp hlim⟩, (continuous_snd.tendsto _).comp hlim⟩
    have hdy : d • y ∈ A := harc (hsub ⟨y, hy, rfl⟩)
    have hlimx : Tendsto (fun k => d • x p q (n (φ k)) (m (φ k))) atTop (𝓝 (d • y)) :=
      ((continuous_nsmul d).tendsto y).comp ((continuous_snd.tendsto _).comp hlim)
    obtain ⟨k, hk⟩ := (hlimx.eventually (hAopen.mem_nhds hdy)).exists
    exact hx (φ k) hk
  obtain ⟨N0, hN0⟩ := hall
  -- exponents `a, b ≥ 1` with `a log p` close to `b log q`
  obtain ⟨a, b, ha, hb, hab⟩ : ∃ a b : ℕ, 1 ≤ a ∧ 1 ≤ b ∧
      |(a : ℝ) * Real.log p - b * Real.log q| ≤ η := by
    set ξ : ℝ := Real.log p / Real.log q with hξ
    have hξ0 : 0 < ξ := div_pos hlp hlq
    obtain ⟨M, hM⟩ := exists_nat_gt (max (1 / ξ) (Real.log q / η))
    have hM1 : 1 / ξ < M := lt_of_le_of_lt (le_max_left _ _) hM
    have hM2 : Real.log q / η < M := lt_of_le_of_lt (le_max_right _ _) hM
    have hMpos : 0 < M := by
      have : (0 : ℝ) < M := lt_trans (div_pos one_pos hξ0) hM1
      exact_mod_cast this
    obtain ⟨k, hk0, -, hk⟩ := Real.exists_nat_abs_mul_sub_round_le ξ hMpos
    have hM10 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hsmall1 : 1 / ((M : ℝ) + 1) < ξ := by
      rw [div_lt_iff₀ hM10]
      have := (div_lt_iff₀ hξ0).1 hM1
      nlinarith
    have hsmall2 : 1 / ((M : ℝ) + 1) * Real.log q ≤ η := by
      rw [div_mul_eq_mul_div, one_mul, div_le_iff₀ hM10]
      have := (div_lt_iff₀ hη).1 hM2
      nlinarith
    have hkR : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    have hround : 0 < round ((k : ℝ) * ξ) := by
      by_contra h
      have h0 : ((round ((k : ℝ) * ξ) : ℤ) : ℝ) ≤ 0 := by exact_mod_cast not_lt.1 h
      have h1 := (abs_le.1 hk).2
      have h2 : ξ ≤ (k : ℝ) * ξ := le_mul_of_one_le_left hξ0.le hkR
      linarith
    refine ⟨k, (round ((k : ℝ) * ξ)).toNat, hk0, by omega, ?_⟩
    have hcast : (((round ((k : ℝ) * ξ)).toNat : ℕ) : ℝ) = (round ((k : ℝ) * ξ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hround.le
    have e1 : (k : ℝ) * Real.log p - (round ((k : ℝ) * ξ) : ℝ) * Real.log q
        = ((k : ℝ) * ξ - round ((k : ℝ) * ξ)) * Real.log q := by
      rw [hξ]
      have := hlq.ne'
      field_simp
    rw [hcast, e1, abs_mul, abs_of_pos hlq]
    exact le_trans (mul_le_mul_of_nonneg_right hk hlq.le) hsmall2
  have hab2 : 2 ≤ p ^ a * q ^ b := by
    have h1 : p ≤ p ^ a := Nat.le_self_pow (by omega) p
    have h2 : 0 < q ^ b := pow_pos (by omega) _
    exact le_trans (le_trans hp h1) (Nat.le_mul_of_pos_right _ h2)
  -- a height at which the arithmetic step applies
  set K : ℕ := N0 + a + b with hK
  set N : ℕ := p ^ K + q ^ K + p * (d * (p ^ a * q ^ b - 1)) with hNdef
  have hN1 : 1 ≤ N := by
    have : 0 < p ^ K := pow_pos (by omega) _
    omega
  have hdM : p * (d * (p ^ a * q ^ b - 1)) ≤ N * N := by
    have h1 : N ≤ N * N := Nat.le_mul_of_pos_right _ hN1
    omega
  obtain ⟨V, hNV, -, ⟨u, hu⟩, hnot⟩ :=
    TwoPrimesTwoSpread.two_points_not_in_arc p q N (N * N) d a b hp hpq hco hN1 le_rfl hd hab2 hdM
      (c - e) (L + 2 * e) hlong
  set n := Nat.log p V with hn
  set m := Nat.log q V with hm
  have hV0 : V ≠ 0 := by omega
  have hnK : K ≤ n := Nat.le_log_of_pow_le (by omega) (by omega)
  have hmK : K ≤ m := Nat.le_log_of_pow_le (by omega) (by omega)
  have hVR : (0 : ℝ) < V := by exact_mod_cast Nat.pos_of_ne_zero hV0
  -- at an integer height the two exponents are balanced
  have bal : ∀ r : ℕ, 2 ≤ r → (Nat.log r V : ℝ) * Real.log r ≤ Real.log V ∧
      Real.log V < (Nat.log r V : ℝ) * Real.log r + Real.log r := by
    intro r hr
    have hrR : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
    have h1 : ((r : ℝ)) ^ Nat.log r V ≤ V := by exact_mod_cast Nat.pow_log_le_self r hV0
    have h2 : (V : ℝ) < (r : ℝ) ^ (Nat.log r V + 1) := by
      exact_mod_cast Nat.lt_pow_succ_log_self (by omega : 1 < r) V
    constructor
    · have := Real.log_le_log (pow_pos hrR _) h1
      rwa [Real.log_pow] at this
    · have := Real.log_lt_log hVR h2
      rw [Real.log_pow] at this
      push_cast at this
      linarith
  have hδ1 : -Real.log p < δ p q n m ∧ δ p q n m < Real.log q := by
    have h1 := bal p hp
    have h2 := bal q hq
    rw [← hn] at h1
    rw [← hm] at h2
    unfold δ
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hmemI : δ p q n m ∈ I := ⟨by linarith [hδ1.1], by linarith [hδ1.2]⟩
  have han : a ≤ n := by omega
  have hbm : b ≤ m := by omega
  have hna : (n - a) + a = n := by omega
  have hmb : (m - b) + b = m := by omega
  have hmemI' : δ p q (n - a) (m - b) ∈ I := by
    have h1 := δ_shift p q (n - a) (m - b) a b
    rw [hna, hmb] at h1
    have h2 := abs_le.1 hab
    exact ⟨by linarith [hδ1.1, h2.2], by linarith [hδ1.2, h2.1]⟩
  have hx1 : d • x p q n m ∈ A := hN0 n m (by omega) (by omega) hmemI
  have hx2 : d • x p q (n - a) (m - b) ∈ A := hN0 _ _ (by omega) (by omega) hmemI'
  have hxu : x p q n m = (((u : ℝ) / (p : ℝ) ^ n : ℝ) : UnitAddCircle) := x_eq hp hco hu
  have hxs : x p q (n - a) (m - b)
      = ((((p : ℝ) ^ a * (q : ℝ) ^ b * u) / (p : ℝ) ^ n : ℝ) : UnitAddCircle) := by
    rw [x_shift hp hco (n - a) (m - b) a b, hna, hmb, hxu, nsmul_coe]
    congr 1
    push_cast
    ring
  have key : ∀ r : ℝ, d • ((r : ℝ) : UnitAddCircle) ∈ A →
      ∃ k : ℤ, c - e ≤ (d : ℝ) * r - k ∧ (d : ℝ) * r - k ≤ c - e + (L + 2 * e) := by
    intro r hr
    rw [nsmul_coe, hA] at hr
    obtain ⟨z, hz, hzr⟩ := hr
    obtain ⟨k, hk⟩ := (coe_eq_coe_iff _ _).1 hzr.symm
    have hzk : (d : ℝ) * r - k = z := by linarith
    exact ⟨k, by rw [hzk]; linarith [hz.1], by rw [hzk]; linarith [hz.2]⟩
  rw [hxu] at hx1
  rw [hxs] at hx2
  obtain ⟨k₁, h1, h2⟩ := key _ hx1
  obtain ⟨k₂, h3, h4⟩ := key _ hx2
  refine hnot u hu ⟨k₁, k₂, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rwa [mul_div_assoc]
  · rwa [mul_div_assoc]
  · rwa [mul_div_assoc]
  · rwa [mul_div_assoc]

/-- Finitely many points of the circle have a common multiplier which brings them all near `0`. -/
lemma exists_common_multiplier (S : Finset UnitAddCircle) {r : ℝ} (hr : 0 < r) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ y ∈ S, ‖d • y‖ < r := by
  obtain ⟨z, -, φ, hφ, hlim⟩ := (isCompact_univ (X := S → UnitAddCircle)).tendsto_subseq
    (x := fun k : ℕ => fun y : S => k • (y : UnitAddCircle)) fun _ => mem_univ _
  have hc := hlim.cauchySeq
  rw [Metric.cauchySeq_iff] at hc
  obtain ⟨K, hK⟩ := hc r hr
  have hlt : φ K < φ (K + 1) := hφ (Nat.lt_succ_self K)
  refine ⟨φ (K + 1) - φ K, by omega, fun y hy => ?_⟩
  have h1 := hK (K + 1) (Nat.le_succ K) K le_rfl
  have h2 := (dist_pi_lt_iff hr).1 h1 ⟨y, hy⟩
  simp only [Function.comp] at h2
  rw [dist_eq_norm] at h2
  rw [sub_nsmul (y : UnitAddCircle) hlt.le, ← sub_eq_add_neg]
  exact h2

theorem limitSet_infinite (p q : ℕ) (hp : 2 ≤ p) (hpq : p < q) (hco : Nat.Coprime p q)
    (α β : ℝ) (hαβ : α < β) : (limitSet p q (Icc α β)).Infinite := by
  intro hfin
  have hq : 2 ≤ q := by omega
  have hlp : 0 < Real.log p := Real.log_pos (by exact_mod_cast (show 1 < p by omega))
  have hlq : 0 < Real.log q := Real.log_pos (by exact_mod_cast (show 1 < q by omega))
  have hq1 : (0 : ℝ) < (q : ℝ) + 1 := by positivity
  set I : Set ℝ := Icc (-Real.log p - 1) (Real.log q + 1) with hI
  -- a nonzero difference `a0 log p - b0 log q` smaller than the length of the interval
  obtain ⟨a0, b0, ha0, hne, hlt⟩ : ∃ a0 b0 : ℕ, 1 ≤ a0 ∧
      (a0 : ℝ) * Real.log p - b0 * Real.log q ≠ 0 ∧
      |(a0 : ℝ) * Real.log p - b0 * Real.log q| < β - α := by
    set ξ : ℝ := Real.log p / Real.log q with hξ
    have hξ0 : 0 < ξ := div_pos hlp hlq
    obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (Real.log q / (β - α)))
    have hM1 : (1 : ℝ) < M := lt_of_le_of_lt (le_max_left _ _) hM
    have hM2 : Real.log q / (β - α) < M := lt_of_le_of_lt (le_max_right _ _) hM
    have hMpos : 0 < M := by
      have : (0 : ℝ) < M := lt_trans one_pos hM1
      exact_mod_cast this
    obtain ⟨k, hk0, -, hk⟩ := Real.exists_nat_abs_mul_sub_round_le ξ hMpos
    have hM10 : (0 : ℝ) < (M : ℝ) + 1 := by positivity
    have hsmall : 1 / ((M : ℝ) + 1) * Real.log q < β - α := by
      have h0 : (0 : ℝ) < β - α := by linarith
      rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ hM10]
      have := (div_lt_iff₀ h0).1 hM2
      nlinarith
    have hround : 0 ≤ round ((k : ℝ) * ξ) := by
      rw [round_eq]
      exact Int.floor_nonneg.2 (by positivity)
    have hcast : (((round ((k : ℝ) * ξ)).toNat : ℕ) : ℝ) = (round ((k : ℝ) * ξ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hround
    have e1 : (k : ℝ) * Real.log p - (round ((k : ℝ) * ξ) : ℝ) * Real.log q
        = ((k : ℝ) * ξ - round ((k : ℝ) * ξ)) * Real.log q := by
      rw [hξ]
      have := hlq.ne'
      field_simp
    refine ⟨k, (round ((k : ℝ) * ξ)).toNat, hk0, ?_, ?_⟩
    · intro h
      set j := (round ((k : ℝ) * ξ)).toNat with hj
      have h1 : Real.log ((p : ℝ) ^ k) = Real.log ((q : ℝ) ^ j) := by
        rw [Real.log_pow, Real.log_pow]; linarith
      have h2 : (p : ℝ) ^ k = (q : ℝ) ^ j :=
        Real.log_injOn_pos (mem_Ioi.2 (pow_pos (by exact_mod_cast (show 0 < p by omega)) _))
          (mem_Ioi.2 (pow_pos (by exact_mod_cast (show 0 < q by omega)) _)) h1
      have h3 : p ^ k = q ^ j := by exact_mod_cast h2
      have h4 : Nat.Coprime (p ^ k) (q ^ j) := hco.pow k j
      rw [← h3, Nat.coprime_self] at h4
      have h5 : p ≤ p ^ k := Nat.le_self_pow (by omega) p
      omega
    · rw [hcast, e1, abs_mul, abs_of_pos hlq]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk hlq.le) hsmall
  -- every `t` in `I` is moved into the interval by exponents from a fixed finite box
  set ε : ℝ := (a0 : ℝ) * Real.log p - b0 * Real.log q with hε
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ t ∈ I, ∃ a ≤ R, ∃ b ≤ R,
      t + ((a : ℝ) * Real.log p - b * Real.log q) ∈ Icc α β := by
    obtain ⟨C, hC⟩ := exists_nat_gt ((|α| + |β| + Real.log p + Real.log q + 1) /
      min (Real.log p) (Real.log q))
    have hmin : 0 < min (Real.log p) (Real.log q) := lt_min hlp hlq
    have hCmin : |α| + |β| + Real.log p + Real.log q + 1 < C * min (Real.log p) (Real.log q) :=
      (div_lt_iff₀ hmin).1 hC
    have hCp : |α| + |β| + Real.log p + Real.log q + 1 < C * Real.log p :=
      lt_of_lt_of_le hCmin (mul_le_mul_of_nonneg_left (min_le_left _ _) (Nat.cast_nonneg _))
    have hCq : |α| + |β| + Real.log p + Real.log q + 1 < C * Real.log q :=
      lt_of_lt_of_le hCmin (mul_le_mul_of_nonneg_left (min_le_right _ _) (Nat.cast_nonneg _))
    have hε0 : 0 < |ε| := abs_pos.2 hne
    obtain ⟨T, hT⟩ := exists_nat_gt ((2 * (C * Real.log p + C * Real.log q)) / |ε|)
    have hT' : 2 * (C * Real.log p + C * Real.log q) < T * |ε| := (div_lt_iff₀ hε0).1 hT
    refine ⟨C + T * a0 + T * b0, fun t ht => ?_⟩
    have htlo := ht.1
    have hthi := ht.2
    have hα1 := neg_abs_le α
    have hα2 := le_abs_self α
    have hβ1 := neg_abs_le β
    have hβ2 := le_abs_self β
    have hCp0 : 0 ≤ (C : ℝ) * Real.log p := mul_nonneg (Nat.cast_nonneg _) hlp.le
    have hCq0 : 0 ≤ (C : ℝ) * Real.log q := mul_nonneg (Nat.cast_nonneg _) hlq.le
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · -- go up by `C` steps of `log p`, then down by steps of `|ε|`
      set s : ℝ := t + C * Real.log p with hs
      have hsβ : β < s := by
        have := abs_nonneg α
        linarith
      have habs : |ε| = -ε := abs_of_neg hneg
      have hex : ∃ k : ℕ, s + k * ε ≤ β := by
        refine ⟨T, ?_⟩
        have h1 : s + T * ε = s - T * |ε| := by rw [habs]; ring
        have := abs_nonneg α
        have := abs_nonneg β
        rw [h1]
        linarith
      classical
      set k := Nat.find hex with hk
      have hk1 : s + k * ε ≤ β := Nat.find_spec hex
      have hkT : k ≤ T := by
        refine Nat.find_min' hex ?_
        have h1 : s + T * ε = s - T * |ε| := by rw [habs]; ring
        have := abs_nonneg α
        have := abs_nonneg β
        rw [h1]
        linarith
      have hk0 : k ≠ 0 := by
        intro h
        rw [h] at hk1
        simp only [Nat.cast_zero, zero_mul, add_zero] at hk1
        linarith
      have hkprev : β < s + ((k - 1 : ℕ) : ℝ) * ε :=
        not_le.1 (Nat.find_min hex (show k - 1 < Nat.find hex by omega))
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hkprev
      refine ⟨C + k * a0, ?_, k * b0, ?_, ?_, ?_⟩
      · have := Nat.mul_le_mul_right a0 hkT; omega
      · have := Nat.mul_le_mul_right b0 hkT; omega
      · have e : t + (((C + k * a0 : ℕ) : ℝ) * Real.log p - ((k * b0 : ℕ) : ℝ) * Real.log q)
            = s + k * ε := by
          rw [hs, hε]; push_cast; ring
        rw [e]
        have h1 : -ε < β - α := by rwa [habs] at hlt
        linarith
      · have e : t + (((C + k * a0 : ℕ) : ℝ) * Real.log p - ((k * b0 : ℕ) : ℝ) * Real.log q)
            = s + k * ε := by
          rw [hs, hε]; push_cast; ring
        rw [e]; exact hk1
    · -- go down by `C` steps of `log q`, then up by steps of `ε`
      set s : ℝ := t - C * Real.log q with hs
      have hsα : s < α := by
        have := abs_nonneg β
        linarith
      have habs : |ε| = ε := abs_of_pos hpos
      have hex : ∃ k : ℕ, α ≤ s + k * ε := by
        refine ⟨T, ?_⟩
        have := abs_nonneg α
        have := abs_nonneg β
        rw [← habs]
        linarith
      classical
      set k := Nat.find hex with hk
      have hk1 : α ≤ s + k * ε := Nat.find_spec hex
      have hkT : k ≤ T := by
        refine Nat.find_min' hex ?_
        have := abs_nonneg α
        have := abs_nonneg β
        rw [← habs]
        linarith
      have hk0 : k ≠ 0 := by
        intro h
        rw [h] at hk1
        simp only [Nat.cast_zero, zero_mul, add_zero] at hk1
        linarith
      have hkprev : s + ((k - 1 : ℕ) : ℝ) * ε < α :=
        not_le.1 (Nat.find_min hex (show k - 1 < Nat.find hex by omega))
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hkprev
      refine ⟨k * a0, ?_, C + k * b0, ?_, ?_, ?_⟩
      · have := Nat.mul_le_mul_right a0 hkT; omega
      · have := Nat.mul_le_mul_right b0 hkT; omega
      · have e : t + (((k * a0 : ℕ) : ℝ) * Real.log p - ((C + k * b0 : ℕ) : ℝ) * Real.log q)
            = s + k * ε := by
          rw [hs, hε]; push_cast; ring
        rw [e]; exact hk1
      · have e : t + (((k * a0 : ℕ) : ℝ) * Real.log p - ((C + k * b0 : ℕ) : ℝ) * Real.log q)
            = s + k * ε := by
          rw [hs, hε]; push_cast; ring
        rw [e]
        have h1 : ε < β - α := by rwa [habs] at hlt
        linarith
  -- so the limit set over `I` is finite
  have hIfin : (limitSet p q I).Finite := by
    have hsub : limitSet p q I ⊆ ⋃ a ∈ Iic R, ⋃ b ∈ Iic R,
        (fun z => (p ^ a * q ^ b) • z) '' limitSet p q (Icc α β) := by
      rintro y ⟨n, m, hn, hm, ⟨t, ht, htlim⟩, hxlim⟩
      obtain ⟨a, haR, b, hbR, hmem⟩ := hR t ht
      obtain ⟨w, -, φ, hφ, hwlim⟩ := (isCompact_univ (X := UnitAddCircle)).tendsto_subseq
        (x := fun k => x p q (n k + a) (m k + b)) fun _ => mem_univ _
      have hφ' := hφ.tendsto_atTop
      have hw : w ∈ limitSet p q (Icc α β) := by
        refine ⟨fun k => n (φ k) + a, fun k => m (φ k) + b,
          tendsto_atTop_mono (fun k => Nat.le_add_right _ _) (hn.comp hφ'),
          tendsto_atTop_mono (fun k => Nat.le_add_right _ _) (hm.comp hφ'),
          ⟨_, hmem, ?_⟩, hwlim⟩
        simp only [δ_shift]
        exact (htlim.comp hφ').add_const _
      have hyw : y = (p ^ a * q ^ b) • w := by
        have h1 : Tendsto (fun k => x p q (n (φ k)) (m (φ k))) atTop (𝓝 ((p ^ a * q ^ b) • w)) := by
          have h2 : (fun k => x p q (n (φ k)) (m (φ k)))
              = fun k => (p ^ a * q ^ b) • x p q (n (φ k) + a) (m (φ k) + b) :=
            funext fun k => x_shift hp hco _ _ a b
          rw [h2]
          exact ((continuous_nsmul _).tendsto w).comp hwlim
        exact tendsto_nhds_unique (hxlim.comp hφ') h1
      simp only [mem_iUnion, mem_Iic, mem_image]
      exact ⟨a, haR, b, hbR, w, hw, hyw.symm⟩
    refine Set.Finite.subset ?_ hsub
    exact (finite_Iic R).biUnion fun a _ => (finite_Iic R).biUnion fun b _ => hfin.image _
  -- which contradicts the statement on short arcs
  set r : ℝ := 1 / (2 * ((q : ℝ) + 1)) with hr
  have hr0 : 0 < r := by rw [hr]; positivity
  obtain ⟨d, hd, hsmall⟩ := exists_common_multiplier hIfin.toFinset hr0
  obtain ⟨M, hM0, hMr, hM⟩ : ∃ M : ℝ, 0 ≤ M ∧ M < r ∧ ∀ y ∈ hIfin.toFinset, ‖d • y‖ ≤ M := by
    rcases hIfin.toFinset.eq_empty_or_nonempty with h | h
    · exact ⟨0, le_rfl, hr0, fun y hy => by rw [h] at hy; simp at hy⟩
    · obtain ⟨y0, hy0, hmax⟩ := hIfin.toFinset.exists_max_image (fun y => ‖d • y‖) h
      exact ⟨‖d • y0‖, norm_nonneg _, hsmall y0 hy0, hmax⟩
  have hlen : (2 * M) * ((q : ℝ) + 1) < 1 := by
    have h1 : r * (2 * ((q : ℝ) + 1)) = 1 := by rw [hr]; field_simp
    have h2 := mul_lt_mul_of_pos_right hMr (by positivity : (0 : ℝ) < 2 * ((q : ℝ) + 1))
    rw [h1] at h2
    linarith
  refine not_subset_arc p q d hp hpq hco hd 1 one_pos (-M) (2 * M) hlen ?_
  rintro z ⟨y, hy, rfl⟩
  have h1 := hM y (hIfin.mem_toFinset.2 hy)
  obtain ⟨s, hs⟩ : ∃ s : ℝ, (s : UnitAddCircle) = d • y := QuotientAddGroup.mk_surjective _
  rw [← hs, UnitAddCircle.norm_eq] at h1
  have h2 := abs_le.1 h1
  refine ⟨s - round s, ⟨h2.1, by linarith [h2.2]⟩, ?_⟩
  show (((s - round s : ℝ)) : UnitAddCircle) = d • y
  rw [← hs, coe_eq_coe_iff]
  exact ⟨-round s, by push_cast; ring⟩

end TwoPrimesTwoLimits
