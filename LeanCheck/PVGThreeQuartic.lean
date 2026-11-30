import LeanCheck.PVGThreeDensity

/-!
# PVGthree: sequences at the quartic boundary

* `card_conic_le`: the equation `x^2 = D y^2 + C` has at most `4C + 2` solutions with `H ≤ y < 2H`.
* `rig_iff_quartic`: if `L_k = α^2 k^4 + a k^2 + b` for all large `k`, then `δ_k = 2^(-L_k)` is rigid
  exactly when `2α` does not divide `a`.

The case `L_k = k^4 + k^2` of the sufficiency, with the method of counting solutions band by band, is due to
a hand proof by ChatGPT. Sequences are indexed from `0` in Lean; the polynomial is evaluated at `k + 1`.
-/

open Filter Topology Set
open scoped Pointwise

namespace PVG
namespace Three
open Two Q95 Lac

/-! ## Solutions of `x^2 = D y^2 + C` in a dyadic band -/

lemma card_conic_le (D C H : ℕ) (hD : 1 ≤ D) (hC : 1 ≤ C) (_hH : 1 ≤ H)
    [DecidablePred fun y => ∃ x, x ^ 2 = D * y ^ 2 + C] :
    ((Finset.Ico H (2 * H)).filter fun y => ∃ x, x ^ 2 = D * y ^ 2 + C).card ≤ 4 * C + 2 := by
  generalize hS : (Finset.Ico H (2 * H)).filter (fun y => ∃ x, x ^ 2 = D * y ^ 2 + C) = S
  have hmem : ∀ y ∈ S, (H ≤ y ∧ y < 2 * H) ∧ ∃ x, x ^ 2 = D * y ^ 2 + C := by
    intro y hy
    rw [← hS] at hy
    simp only [Finset.mem_filter, Finset.mem_Ico] at hy
    exact hy
  obtain ⟨x, hxdef⟩ : ∃ x : ℕ → ℕ, x = fun y => Nat.sqrt (D * y ^ 2 + C) := ⟨_, rfl⟩
  obtain ⟨f, hfdef⟩ : ∃ f : ℕ → ℕ, f = fun y => 4 * H ^ 2 * x y / y := ⟨_, rfl⟩
  have hx : ∀ y ∈ S, x y ^ 2 = D * y ^ 2 + C := by
    intro y hy
    obtain ⟨w, hw⟩ := (hmem y hy).2
    rw [hxdef]
    dsimp only
    rw [← hw, Nat.sqrt_eq']
  have step : ∀ y1 ∈ S, ∀ y2 ∈ S, y1 < y2 → f y2 < f y1 ∧ f y1 ≤ f y2 + (4 * C + 1) := by
    intro y1 h1 y2 h2 h12
    have m1 := (hmem y1 h1).1
    have m2 := (hmem y2 h2).1
    have e1 := hx y1 h1
    have e2 := hx y2 h2
    have hy1 : 0 < y1 := by omega
    have hy2 : 0 < y2 := by omega
    have hxy1 : y1 ≤ x y1 := by
      refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
      rw [e1]
      exact le_trans (Nat.le_mul_of_pos_left _ hD) (Nat.le_add_right _ _)
    have hxy2 : y2 ≤ x y2 := by
      refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
      rw [e2]
      exact le_trans (Nat.le_mul_of_pos_left _ hD) (Nat.le_add_right _ _)
    have hsq : y1 ^ 2 < y2 ^ 2 := Nat.pow_lt_pow_left h12 two_ne_zero
    have key : (x y1 * y2) ^ 2 + C * y1 ^ 2 = (x y2 * y1) ^ 2 + C * y2 ^ 2 := by
      rw [mul_pow, mul_pow, e1, e2]
      ring
    have hlt : x y2 * y1 < x y1 * y2 := by
      refine (Nat.pow_lt_pow_iff_left two_ne_zero).1 ?_
      have : C * y1 ^ 2 < C * y2 ^ 2 := Nat.mul_lt_mul_of_pos_left hsq hC
      omega
    obtain ⟨Δ, hΔ⟩ := Nat.exists_eq_add_of_lt hlt
    have hΔ1 : x y1 * y2 = x y2 * y1 + (Δ + 1) := by omega
    have hsum : 2 * (y1 * y2) ≤ x y1 * y2 + x y2 * y1 := by
      have h3 : y1 * y2 ≤ x y1 * y2 := Nat.mul_le_mul_right _ hxy1
      have h4 : y2 * y1 ≤ x y2 * y1 := Nat.mul_le_mul_right _ hxy2
      rw [Nat.mul_comm y2 y1] at h4
      omega
    have hΔC : Δ + 1 ≤ C := by
      have h3 : (Δ + 1) * (x y1 * y2 + x y2 * y1) + C * y1 ^ 2 = C * y2 ^ 2 := by
        have h4 : (x y1 * y2) ^ 2 = (x y2 * y1) ^ 2 + (Δ + 1) * (x y1 * y2 + x y2 * y1) := by
          rw [hΔ1]
          ring
        omega
      have h5 : (Δ + 1) * (2 * (y1 * y2)) ≤ C * y2 ^ 2 :=
        le_trans (Nat.mul_le_mul_left _ hsum) (by omega)
      have h6 : ((Δ + 1) * (2 * y1)) * y2 ≤ (C * y2) * y2 := by
        calc ((Δ + 1) * (2 * y1)) * y2 = (Δ + 1) * (2 * (y1 * y2)) := by ring
          _ ≤ C * y2 ^ 2 := h5
          _ = (C * y2) * y2 := by ring
      have h7 : (Δ + 1) * (2 * y1) ≤ C * y2 := Nat.le_of_mul_le_mul_right h6 hy2
      have h8 : C * y2 ≤ C * (2 * y1) := Nat.mul_le_mul_left _ (by omega)
      exact Nat.le_of_mul_le_mul_right (h7.trans h8) (by omega)
    have hprod : y1 * y2 ≤ 4 * H ^ 2 := by
      have h3 : y1 * y2 ≤ (2 * H) * (2 * H) := Nat.mul_le_mul (by omega) (by omega)
      have e : (2 * H) * (2 * H) = 4 * H ^ 2 := by ring
      omega
    have hprod' : H ^ 2 ≤ y1 * y2 := by
      rw [pow_two]
      exact Nat.mul_le_mul m1.1 m2.1
    have f1 : f y1 * y1 ≤ 4 * H ^ 2 * x y1 := by
      rw [hfdef]
      exact Nat.div_mul_le_self _ _
    have f2 : f y2 * y2 ≤ 4 * H ^ 2 * x y2 := by
      rw [hfdef]
      exact Nat.div_mul_le_self _ _
    have f2' : 4 * H ^ 2 * x y2 < (f y2 + 1) * y2 := by
      rw [hfdef]
      exact Nat.lt_div_mul_add hy2 |>.trans_eq (by ring)
    constructor
    · have h3 : (f y2 + 1) * y1 ≤ 4 * H ^ 2 * x y1 := by
        refine Nat.le_of_mul_le_mul_right ?_ hy2
        calc (f y2 + 1) * y1 * y2 = f y2 * y2 * y1 + y1 * y2 := by ring
          _ ≤ 4 * H ^ 2 * x y2 * y1 + 4 * H ^ 2 := Nat.add_le_add (Nat.mul_le_mul_right _ f2) hprod
          _ = 4 * H ^ 2 * (x y2 * y1 + 1) := by ring
          _ ≤ 4 * H ^ 2 * (x y1 * y2) := Nat.mul_le_mul_left _ (by omega)
          _ = 4 * H ^ 2 * x y1 * y2 := by ring
      have h4 : f y2 + 1 ≤ f y1 := by
        rw [hfdef]
        rw [hfdef] at h3
        exact (Nat.le_div_iff_mul_le hy1).2 h3
      omega
    · have h3 : f y1 * (y1 * y2) ≤ (f y2 + (4 * C + 1)) * (y1 * y2) := by
        have h4 : 4 * H ^ 2 * (Δ + 1) ≤ 4 * C * (y1 * y2) := by
          calc 4 * H ^ 2 * (Δ + 1) ≤ 4 * (y1 * y2) * C :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ hprod') hΔC
            _ = 4 * C * (y1 * y2) := by ring
        calc f y1 * (y1 * y2) = f y1 * y1 * y2 := by ring
          _ ≤ 4 * H ^ 2 * x y1 * y2 := Nat.mul_le_mul_right _ f1
          _ = 4 * H ^ 2 * (x y1 * y2) := by ring
          _ = 4 * H ^ 2 * x y2 * y1 + 4 * H ^ 2 * (Δ + 1) := by rw [hΔ1]; ring
          _ ≤ (f y2 + 1) * y2 * y1 + 4 * C * (y1 * y2) :=
              Nat.add_le_add (Nat.mul_le_mul_right _ f2'.le) h4
          _ = (f y2 + (4 * C + 1)) * (y1 * y2) := by ring
      exact Nat.le_of_mul_le_mul_right h3 (Nat.mul_pos hy1 hy2)
  rcases S.eq_empty_or_nonempty with h0 | hne
  · rw [h0]
    simp
  · have hmax := S.max'_mem hne
    have hrange : ∀ y ∈ S, f y ∈ Finset.Icc (f (S.max' hne)) (f (S.max' hne) + (4 * C + 1)) := by
      intro y hy
      rcases (S.le_max' y hy).lt_or_eq with h | h
      · have := step y hy _ hmax h
        exact Finset.mem_Icc.2 ⟨this.1.le, this.2⟩
      · rw [h]
        exact Finset.mem_Icc.2 ⟨le_rfl, Nat.le_add_right _ _⟩
    have hinj : Set.InjOn f S := by
      intro y1 h1 y2 h2 h
      rcases lt_trichotomy y1 y2 with h3 | h3 | h3
      · have := (step y1 h1 y2 h2 h3).1
        omega
      · exact h3
      · have := (step y2 h2 y1 h1 h3).1
        omega
    have := Finset.card_le_card_of_injOn f (fun y hy => hrange y hy) hinj
    rw [Nat.card_Icc] at this
    omega

/-! ## The criterion -/

open Classical in
theorem rig_iff_quartic (L : ℕ → ℕ) (hL : StrictMono L) (α : ℕ) (hα : 1 ≤ α) (a b : ℤ) (k0 : ℕ)
    (hk : ∀ k, k0 ≤ k → (L k : ℤ) = (α : ℤ) ^ 2 * ((k : ℤ) + 1) ^ 4 + a * ((k : ℤ) + 1) ^ 2 + b) :
    Rig (dyseq L) ↔ ¬ (2 * (α : ℤ)) ∣ a := by
  obtain ⟨β, hβ⟩ : ∃ β : ℤ, β = a / (2 * (α : ℤ)) := ⟨_, rfl⟩
  obtain ⟨γ, hγ⟩ : ∃ γ : ℤ, γ = a % (2 * (α : ℤ)) := ⟨_, rfl⟩
  have h2α : (0 : ℤ) < 2 * (α : ℤ) := by omega
  have hγ0 : 0 ≤ γ := hγ ▸ Int.emod_nonneg a h2α.ne'
  have hγ1 : γ < 2 * (α : ℤ) := hγ ▸ Int.emod_lt_of_pos a h2α
  have ha : a = 2 * (α : ℤ) * β + γ := by rw [hβ, hγ, Int.mul_ediv_add_emod]
  have hform : ∀ k, k0 ≤ k → (L k : ℤ) =
      ((α : ℤ) * ((k : ℤ) + 1) ^ 2 + β) ^ 2 + (γ * ((k : ℤ) + 1) ^ 2 + (b - β ^ 2)) := by
    intro k hkk
    rw [hk k hkk, ha]
    ring
  -- gaps are unbounded
  have hgaps : ∀ G : ℕ, ∃ k, L k + G ≤ L (k + 1) := by
    obtain ⟨K1, hK1⟩ : ∃ K1, K1 = k0 + 2 * a.natAbs + 2 * b.natAbs + 1 := ⟨_, rfl⟩
    refine gaps_unbounded_of_pow L (2 + K1 ^ 4) fun k => ?_
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    have hLpos : 1 ≤ L k := le_trans h0 hL.le_apply
    rcases lt_or_ge k K1 with h | h
    · refine le_trans (Nat.pow_le_pow_left h.le 4) ?_
      exact le_trans (Nat.le_mul_of_pos_right _ hLpos) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    · have h1 : k ^ 4 ≤ 2 * L k := by
        have e := hk k (by omega)
        obtain ⟨y, hy⟩ : ∃ y : ℤ, y = (k : ℤ) + 1 := ⟨_, rfl⟩
        rw [← hy] at e
        have hy1 : 2 * |a| + 2 * |b| + 1 ≤ y := by
          rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs, hy]
          omega
        have hy0 : 1 ≤ y := by omega
        have hysq : y ≤ y ^ 2 := by nlinarith
        have h2 : (2 * |a| + 2 * |b|) * y ^ 2 ≤ y ^ 4 := by
          have h3 : 2 * |a| + 2 * |b| ≤ y ^ 2 := by omega
          have h4 := mul_le_mul_of_nonneg_right h3 (sq_nonneg y)
          have e4 : y ^ 2 * y ^ 2 = y ^ 4 := by ring
          omega
        have h5 : -(|a| * y ^ 2) ≤ a * y ^ 2 := by
          have := mul_le_mul_of_nonneg_right (neg_abs_le a) (sq_nonneg y)
          rwa [neg_mul] at this
        have h6 : -(|b| * y ^ 2) ≤ b := by
          have h7 : |b| * 1 ≤ |b| * y ^ 2 := mul_le_mul_of_nonneg_left (by omega) (abs_nonneg b)
          have h8 := neg_abs_le b
          omega
        have h9 : y ^ 4 ≤ (α : ℤ) ^ 2 * y ^ 4 := by
          have h10 : (1 : ℤ) ≤ (α : ℤ) ^ 2 := by
            have : (1 : ℤ) ≤ (α : ℤ) := by omega
            nlinarith
          have := mul_le_mul_of_nonneg_right h10 (by positivity : (0 : ℤ) ≤ y ^ 4)
          rwa [one_mul] at this
        have e11 : (2 * |a| + 2 * |b|) * y ^ 2 = 2 * (|a| * y ^ 2) + 2 * (|b| * y ^ 2) := by ring
        have h12 : y ^ 4 ≤ 2 * (L k : ℤ) := by omega
        have h13 : (k : ℤ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ (Int.natCast_nonneg k) (by omega) 4
        exact_mod_cast h13.trans h12
      exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  constructor
  · intro hrig hdvd
    have hγz : γ = 0 := by rw [hγ]; exact Int.emod_eq_zero_of_dvd hdvd
    refine not_rig_of_infinite_shifted_squares L hL hgaps (β ^ 2 - b) ?_ hrig
    refine Set.Infinite.mono (s := Set.Ici k0) (fun k hkk => ?_) (Set.Ici_infinite k0)
    refine ⟨((α : ℤ) * ((k : ℤ) + 1) ^ 2 + β).natAbs, ?_⟩
    rw [hform k hkk, Int.natAbs_sq, hγz]
    ring
  intro hndvd
  have hγpos : 1 ≤ γ := by
    rcases hγ0.lt_or_eq with h | h
    · omega
    · exact absurd (Int.dvd_of_emod_eq_zero (by rw [← hγ, ← h])) hndvd
  -- the shape of `L_k` for large `k`
  obtain ⟨Y, hY⟩ : ∃ Y, Y = k0 + 2 * β.natAbs + (b - β ^ 2).natAbs + 2 := ⟨_, rfl⟩
  have hbig : ∀ k, Y ≤ k → ∃ c e : ℕ, L k = c ^ 2 + e ∧ k ≤ e ∧ e + k ≤ 2 * c ∧
      (c : ℤ) = (α : ℤ) * ((k : ℤ) + 1) ^ 2 + β ∧ (e : ℤ) = γ * ((k : ℤ) + 1) ^ 2 + (b - β ^ 2) := by
    intro k hkk
    obtain ⟨y, hy⟩ : ∃ y : ℤ, y = (k : ℤ) + 1 := ⟨_, rfl⟩
    obtain ⟨d, hd⟩ : ∃ d : ℤ, d = b - β ^ 2 := ⟨_, rfl⟩
    have hyY : 2 * (β.natAbs : ℤ) + (d.natAbs : ℤ) + 2 ≤ y := by
      rw [hd, hy]
      omega
    have hysq : 2 * y ≤ y ^ 2 := by nlinarith
    have h1 : y ^ 2 ≤ γ * y ^ 2 := by
      have := mul_le_mul_of_nonneg_right hγpos (sq_nonneg y)
      rwa [one_mul] at this
    have h2 : y ^ 2 ≤ (α : ℤ) * y ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (α : ℤ)) (sq_nonneg y)
      rwa [one_mul] at this
    have h3 : y ^ 2 ≤ (2 * (α : ℤ) - γ) * y ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ 2 * (α : ℤ) - γ) (sq_nonneg y)
      rwa [one_mul] at this
    have e3 : (2 * (α : ℤ) - γ) * y ^ 2 = 2 * ((α : ℤ) * y ^ 2) - γ * y ^ 2 := by ring
    have hc0 : 0 ≤ (α : ℤ) * y ^ 2 + β := by omega
    have he0 : 0 ≤ γ * y ^ 2 + d := by omega
    obtain ⟨c, hc⟩ := Int.eq_ofNat_of_zero_le hc0
    obtain ⟨e, he⟩ := Int.eq_ofNat_of_zero_le he0
    refine ⟨c, e, ?_, by omega, by omega, by rw [← hy]; exact hc.symm, by rw [← hy, ← hd]; exact he.symm⟩
    have h4 := hform k (by omega)
    rw [← hy, ← hd, hc, he] at h4
    exact_mod_cast h4
  have hsqrt : ∀ k c e : ℕ, L k = c ^ 2 + e → e + k ≤ 2 * c → Nat.sqrt (L k) = c := by
    intro k c e h1 h2
    refine (Nat.eq_sqrt'.2 ⟨by omega, ?_⟩).symm
    have e1 : (c + 1) ^ 2 = c ^ 2 + 2 * c + 1 := by ring
    omega
  have hlow : Tendsto (fun k => L k - Nat.sqrt (L k) ^ 2) atTop atTop := by
    refine tendsto_atTop.2 fun B => eventually_atTop.2 ⟨Y + B, fun k hkk => ?_⟩
    obtain ⟨c, e, h1, h2, h3, -, -⟩ := hbig k (by omega)
    rw [hsqrt k c e h1 h3]
    omega
  have hup : Tendsto (fun k => (Nat.sqrt (L k) + 1) ^ 2 - L k) atTop atTop := by
    refine tendsto_atTop.2 fun B => eventually_atTop.2 ⟨Y + B, fun k hkk => ?_⟩
    obtain ⟨c, e, h1, h2, h3, -, -⟩ := hbig k (by omega)
    rw [hsqrt k c e h1 h3]
    have e1 : (c + 1) ^ 2 = c ^ 2 + 2 * c + 1 := by ring
    omega
  -- the counting
  have hbudget : ∀ Z N0 : ℕ, ∃ N, N0 ≤ N ∧ 1 ≤ N ∧
      ∑ z ∈ Finset.Icc 1 Z, ((Finset.Ioc (N / 2) N).filter fun n => b < (z : ℤ) ∧ DensBad L z n).card
        ≤ 1 * N := by
    intro Z N0
    obtain ⟨C1, hC1, htau⟩ := card_divisors_pow_le 64 (by omega)
    obtain ⟨c0, hc0⟩ : ∃ c0, c0 = (1 + β.natAbs) ^ 2 + Z + b.natAbs := ⟨_, rfl⟩
    obtain ⟨c1, hc1⟩ : ∃ c1, c1 = 4 * c0 + 2 := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = 16 * (α ^ 2 + a.natAbs + b.natAbs) := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W, W = (2 * Z) ^ 64 * (C1 * A) := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = N0 + Y + 2 * Z * c1 + W + Z + 2 := ⟨_, rfl⟩
    have ht1 : 1 ≤ t := by omega
    have htY : Y ≤ t ^ 7 := le_trans (by omega) (Nat.le_self_pow (by norm_num) t)
    have htN : N0 ≤ t ^ 8 := le_trans (by omega) (Nat.le_self_pow (by norm_num) t)
    refine ⟨t ^ 8, htN, Nat.one_le_pow _ _ ht1, ?_⟩
    obtain ⟨T, hT⟩ : ∃ T, T = (Finset.range (t ^ 7) ×ˢ Finset.Icc 1 Z).sup
        (fun p => (L p.1 - p.2).divisors.card) := ⟨_, rfl⟩
    have hLtop : L (t ^ 7) ≤ A * t ^ 28 := by
      have e := hk (t ^ 7) (by omega)
      obtain ⟨y, hy⟩ : ∃ y : ℤ, y = ((t ^ 7 : ℕ) : ℤ) + 1 := ⟨_, rfl⟩
      rw [← hy] at e
      have hy1 : 1 ≤ y := by
        rw [hy]
        omega
      have hy2 : y ≤ 2 * ((t : ℤ) ^ 7) := by
        have : (1 : ℤ) ≤ (t : ℤ) ^ 7 := one_le_pow₀ (by exact_mod_cast ht1)
        rw [hy]
        push_cast
        omega
      have h1 : y ^ 4 ≤ 16 * (t : ℤ) ^ 28 := by
        have := pow_le_pow_left₀ (by omega : (0 : ℤ) ≤ y) hy2 4
        have e1 : (2 * ((t : ℤ) ^ 7)) ^ 4 = 16 * (t : ℤ) ^ 28 := by ring
        omega
      have h2 : y ^ 2 ≤ y ^ 4 := pow_le_pow_right₀ hy1 (by norm_num)
      have h3 : (1 : ℤ) ≤ y ^ 4 := one_le_pow₀ hy1
      have h4 : a * y ^ 2 ≤ (a.natAbs : ℤ) * y ^ 4 := by
        refine le_trans (mul_le_mul_of_nonneg_right (Int.le_natAbs (a := a)) (sq_nonneg y)) ?_
        exact mul_le_mul_of_nonneg_left h2 (Int.natCast_nonneg _)
      have h5 : b ≤ (b.natAbs : ℤ) * y ^ 4 := by
        refine le_trans (Int.le_natAbs (a := b)) ?_
        exact le_mul_of_one_le_right (Int.natCast_nonneg _) h3
      have h6 : (L (t ^ 7) : ℤ) ≤ ((α : ℤ) ^ 2 + (a.natAbs : ℤ) + (b.natAbs : ℤ)) * y ^ 4 := by
        rw [e, add_mul, add_mul]
        omega
      have h7 : (L (t ^ 7) : ℤ) ≤ ((α : ℤ) ^ 2 + (a.natAbs : ℤ) + (b.natAbs : ℤ)) * (16 * (t : ℤ) ^ 28) :=
        h6.trans (mul_le_mul_of_nonneg_left h1 (by positivity))
      have h8 : (L (t ^ 7) : ℤ) ≤ (A : ℤ) * (t : ℤ) ^ 28 := by
        refine h7.trans (le_of_eq ?_)
        rw [hA]
        push_cast
        ring
      exact_mod_cast h8
    have hTpow : T ^ 64 ≤ C1 * (A * t ^ 28) := by
      rcases (Finset.range (t ^ 7) ×ˢ Finset.Icc 1 Z).eq_empty_or_nonempty with he | hne
      · rw [hT, he, Finset.sup_empty, bot_eq_zero, zero_pow (by omega)]
        exact Nat.zero_le _
      · obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup _ hne (fun p => (L p.1 - p.2).divisors.card)
        rw [hT, hpe]
        rcases Nat.eq_zero_or_pos (L p.1 - p.2) with h0 | h0
        · rw [h0, Nat.divisors_zero, Finset.card_empty, zero_pow (by omega)]
          exact Nat.zero_le _
        · refine (htau _ h0.ne').trans (Nat.mul_le_mul_left C1 ?_)
          have h1 := Finset.mem_range.1 (Finset.mem_product.1 hp).1
          have h2 : L p.1 ≤ L (t ^ 7) := hL.monotone h1.le
          omega
    have hZT : 2 * Z * T ≤ t := by
      refine (Nat.pow_le_pow_iff_left (by norm_num : 64 ≠ 0)).1 ?_
      calc (2 * Z * T) ^ 64 = (2 * Z) ^ 64 * T ^ 64 := mul_pow _ _ _
        _ ≤ (2 * Z) ^ 64 * (C1 * (A * t ^ 28)) := Nat.mul_le_mul_left _ hTpow
        _ = W * t ^ 28 := by rw [hW]; ring
        _ ≤ t ^ 36 * t ^ 28 :=
            Nat.mul_le_mul_right _ (le_trans (by omega : W ≤ t) (Nat.le_self_pow (by norm_num) t))
        _ = t ^ 64 := by rw [← pow_add]
    have hper : ∀ z ∈ Finset.Icc 1 Z,
        ((Finset.Ioc (t ^ 8 / 2) (t ^ 8)).filter fun n => b < (z : ℤ) ∧ DensBad L z n).card
          ≤ t ^ 7 * T + t ^ 7 * c1 := by
      intro z hz
      have hz' := Finset.mem_Icc.1 hz
      by_cases hbz : b < (z : ℤ)
      swap
      · rw [Finset.filter_false_of_mem (fun n _ h => hbz h.1), Finset.card_empty]
        exact Nat.zero_le _
      obtain ⟨Dj, hDj⟩ : ∃ Dj : ℕ → ℕ, Dj = fun j => 2 * α * j - γ.toNat := ⟨_, rfl⟩
      obtain ⟨Cj, hCj⟩ : ∃ Cj : ℕ → ℕ, Cj = fun j : ℕ => (((j : ℤ) + β) ^ 2 + ((z : ℤ) - b)).toNat := ⟨_, rfl⟩
      have hDge : ∀ j, 1 ≤ j → j ≤ Dj j := by
        intro j hj
        have h1 : γ.toNat + 1 ≤ 2 * α := by omega
        have h2 : 2 * α * 1 ≤ 2 * α * j := Nat.mul_le_mul_left _ hj
        have h3 : 2 * 1 * (j - 1) ≤ 2 * α * (j - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hα)
        have h4 : 2 * α * j = 2 * α * (j - 1) + 2 * α := by
          rw [← Nat.mul_succ, show (j - 1).succ = j by omega]
        rw [hDj]
        dsimp only
        omega
      have hCpos : ∀ j, 1 ≤ Cj j := by
        intro j
        have h1 := sq_nonneg ((j : ℤ) + β)
        rw [hCj]
        dsimp only
        omega
      have hCle : ∀ j, 1 ≤ j → Cj j ≤ c0 * j ^ 2 := by
        intro j hj
        have hj2 : (1 : ℤ) ≤ (j : ℤ) ^ 2 := one_le_pow₀ (by exact_mod_cast hj)
        have h1 : ((j : ℤ) + β) ^ 2 ≤ ((1 + (β.natAbs : ℤ)) * (j : ℤ)) ^ 2 := by
          refine sq_le_sq' ?_ ?_
          · have h2 : -(β.natAbs : ℤ) ≤ β := by omega
            have h3 : (β.natAbs : ℤ) * 1 ≤ (β.natAbs : ℤ) * (j : ℤ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (Int.natCast_nonneg _)
            rw [add_mul, one_mul]
            omega
          · have h2 : β ≤ (β.natAbs : ℤ) := Int.le_natAbs
            have h3 : (β.natAbs : ℤ) * 1 ≤ (β.natAbs : ℤ) * (j : ℤ) :=
              mul_le_mul_of_nonneg_left (by exact_mod_cast hj) (Int.natCast_nonneg _)
            rw [add_mul, one_mul]
            omega
        have h4 : (z : ℤ) - b ≤ ((Z : ℤ) + (b.natAbs : ℤ)) * (j : ℤ) ^ 2 := by
          refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hj2)
          omega
        have h5 : ((j : ℤ) + β) ^ 2 + ((z : ℤ) - b) ≤ (c0 : ℤ) * (j : ℤ) ^ 2 := by
          have e : (c0 : ℤ) * (j : ℤ) ^ 2 =
              ((1 + (β.natAbs : ℤ)) * (j : ℤ)) ^ 2 + ((Z : ℤ) + (b.natAbs : ℤ)) * (j : ℤ) ^ 2 := by
            rw [hc0]
            push_cast
            ring
          rw [e]
          exact add_le_add h1 h4
        rw [hCj]
        dsimp only
        refine Int.toNat_le.2 ?_
        push_cast
        exact h5
      let E1 : Finset ℕ := (Finset.range (t ^ 7)).biUnion fun k =>
        (Finset.Icc 1 (t ^ 8)).filter fun n => ∃ M, n < M ∧ M ^ 2 = n ^ 2 + (L k - z)
      let E2 : Finset ℕ := (Finset.range t).biUnion fun r => (Finset.Icc 1 (t ^ 2)).biUnion fun j =>
        ((Finset.Ico (2 ^ r * t ^ 7) (2 * (2 ^ r * t ^ 7))).filter
          fun y => ∃ x, x ^ 2 = Dj j * y ^ 2 + Cj j).image fun y => Nat.sqrt (Dj j * y ^ 2 + Cj j)
      have hsub : ((Finset.Ioc (t ^ 8 / 2) (t ^ 8)).filter fun n => b < (z : ℤ) ∧ DensBad L z n) ⊆ E1 ∪ E2 := by
        intro n hn
        obtain ⟨hnI, -, k, M, hnM, he⟩ := Finset.mem_filter.1 hn
        have hnI' := Finset.mem_Ioc.1 hnI
        have hsqM : n ^ 2 < M ^ 2 := Nat.pow_lt_pow_left hnM two_ne_zero
        rcases lt_or_ge k (t ^ 7) with hks | hkl
        · refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hks,
            Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hnI'.2⟩, M, hnM, by omega⟩⟩)
        · obtain ⟨c, e, h1, h2, h3, h4, h5⟩ := hbig k (le_trans htY hkl)
          have hZt : Z < t ^ 7 := lt_of_lt_of_le (by omega : Z < t) (Nat.le_self_pow (by norm_num) t)
          have hcM : c < M := by
            by_contra hcon
            have : M ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (not_lt.1 hcon) 2
            omega
          obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hcM)
          obtain ⟨J, hJ⟩ : ∃ J, J = j + 1 := ⟨_, rfl⟩
          have hM : M = c + J := by omega
          have hJ1 : 1 ≤ J := by omega
          have hn2 : n ^ 2 = Dj J * (k + 1) ^ 2 + Cj J := by
            have hDz : ((Dj J : ℕ) : ℤ) = 2 * (α : ℤ) * (J : ℤ) - γ := by
              have h6 := hDge J hJ1
              have h7 : γ.toNat ≤ 2 * α * J := by
                rw [hDj] at h6
                dsimp only at h6
                omega
              rw [hDj]
              dsimp only
              rw [Nat.cast_sub h7, Int.toNat_of_nonneg hγ0]
              push_cast
              ring
            have hCz : ((Cj J : ℕ) : ℤ) = ((J : ℤ) + β) ^ 2 + ((z : ℤ) - b) := by
              rw [hCj]
              dsimp only
              have := sq_nonneg ((J : ℤ) + β)
              exact Int.toNat_of_nonneg (by omega)
            have heZ : (M : ℤ) ^ 2 + (z : ℤ) = (c : ℤ) ^ 2 + (e : ℤ) + (n : ℤ) ^ 2 := by
              have h8 : M ^ 2 + z = c ^ 2 + e + n ^ 2 := by omega
              exact_mod_cast h8
            have : (n : ℤ) ^ 2 = (Dj J : ℤ) * ((k : ℤ) + 1) ^ 2 + (Cj J : ℤ) := by
              rw [hDz, hCz]
              have h9 : (M : ℤ) = (c : ℤ) + (J : ℤ) := by exact_mod_cast hM
              rw [h9, h4, h5] at heZ
              linear_combination -heZ
            exact_mod_cast this
          have hDJ := hDge J hJ1
          have hylt : k + 1 < n := by
            refine (Nat.pow_lt_pow_iff_left two_ne_zero).1 ?_
            have h6 : (k + 1) ^ 2 ≤ Dj J * (k + 1) ^ 2 := Nat.le_mul_of_pos_left _ (le_trans hJ1 hDJ)
            have h7 := hCpos J
            omega
          obtain ⟨q, hq⟩ : ∃ q, q = (k + 1) / t ^ 7 := ⟨_, rfl⟩
          have ht7 : 0 < t ^ 7 := Nat.pow_pos ht1
          have hq1 : 1 ≤ q := by
            rw [hq]
            exact (Nat.le_div_iff_mul_le ht7).2 (by omega)
          obtain ⟨r, hr⟩ : ∃ r, r = Nat.log 2 q := ⟨_, rfl⟩
          have hr1 : 2 ^ r ≤ q := hr ▸ Nat.pow_log_le_self 2 (by omega)
          have hr2 : q < 2 ^ (r + 1) := hr ▸ Nat.lt_pow_succ_log_self (by norm_num) q
          have e8 : t ^ 8 = t * t ^ 7 := by rw [pow_succ']
          have hqt : q < t := by
            rw [hq]
            exact (Nat.div_lt_iff_lt_mul ht7).2 (by omega)
          have hrt : r < t := lt_of_lt_of_le Nat.lt_two_pow_self (le_trans hr1 hqt.le)
          have hylo : 2 ^ r * t ^ 7 ≤ k + 1 := by
            refine le_trans (Nat.mul_le_mul_right _ hr1) ?_
            rw [hq]
            exact Nat.div_mul_le_self _ _
          have hyhi : k + 1 < 2 * (2 ^ r * t ^ 7) := by
            have h6 : (k + 1) / t ^ 7 < 2 ^ (r + 1) := hq ▸ hr2
            have h7 := (Nat.div_lt_iff_lt_mul ht7).1 h6
            have e7 : 2 ^ (r + 1) * t ^ 7 = 2 * (2 ^ r * t ^ 7) := by ring
            omega
          have hJt : J ≤ t ^ 2 := by
            have h6 : J * (t ^ 7) ^ 2 ≤ Dj J * (k + 1) ^ 2 :=
              Nat.mul_le_mul hDJ (Nat.pow_le_pow_left (by omega) 2)
            have h7 : n ^ 2 ≤ (t ^ 8) ^ 2 := Nat.pow_le_pow_left hnI'.2 2
            have h8 : J * (t ^ 7) ^ 2 ≤ t ^ 2 * (t ^ 7) ^ 2 := by
              have e9 : (t ^ 8) ^ 2 = t ^ 2 * (t ^ 7) ^ 2 := by ring
              omega
            exact Nat.le_of_mul_le_mul_right h8 (Nat.pow_pos ht7)
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨r, Finset.mem_range.2 hrt,
            Finset.mem_biUnion.2 ⟨J, Finset.mem_Icc.2 ⟨hJ1, hJt⟩, Finset.mem_image.2 ⟨k + 1, ?_, ?_⟩⟩⟩)
          · simp only [Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨hylo, hyhi⟩, n, hn2⟩
          · rw [← hn2, Nat.sqrt_eq']
      have hE1 : E1.card ≤ t ^ 7 * T := by
        refine Finset.card_biUnion_le.trans ?_
        have : ∀ k ∈ Finset.range (t ^ 7), ((Finset.Icc 1 (t ^ 8)).filter
            fun n => ∃ M, n < M ∧ M ^ 2 = n ^ 2 + (L k - z)).card ≤ T := by
          intro k hkk
          refine (card_sqdiff_le (t ^ 8) (L k - z)).trans ?_
          rw [hT]
          exact Finset.le_sup (f := fun p : ℕ × ℕ => (L p.1 - p.2).divisors.card)
            (Finset.mem_product.2 ⟨hkk, hz⟩ : (k, z) ∈ Finset.range (t ^ 7) ×ˢ Finset.Icc 1 Z)
        simpa using Finset.sum_le_card_nsmul (Finset.range (t ^ 7)) _ T this
      have hE2 : E2.card ≤ t ^ 7 * c1 := by
        have hj : ∀ r ∈ Finset.range t, ∀ j ∈ Finset.Icc 1 (t ^ 2),
            (((Finset.Ico (2 ^ r * t ^ 7) (2 * (2 ^ r * t ^ 7))).filter
              fun y => ∃ x, x ^ 2 = Dj j * y ^ 2 + Cj j).image
                fun y => Nat.sqrt (Dj j * y ^ 2 + Cj j)).card ≤ c1 * t ^ 4 := by
          intro r _ j hj
          have hj' := Finset.mem_Icc.1 hj
          have hconic : ((Finset.Ico (2 ^ r * t ^ 7) (2 * (2 ^ r * t ^ 7))).filter
              fun y => ∃ x, x ^ 2 = Dj j * y ^ 2 + Cj j).card ≤ 4 * Cj j + 2 := by
            have := card_conic_le (Dj j) (Cj j) (2 ^ r * t ^ 7)
              (le_trans hj'.1 (hDge j hj'.1)) (hCpos j)
              (Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos ht1))
            convert this
          refine Finset.card_image_le.trans (hconic.trans ?_)
          have h1 := hCle j hj'.1
          have h2 : j ^ 2 ≤ t ^ 4 := by
            have := Nat.pow_le_pow_left hj'.2 2
            have e : (t ^ 2) ^ 2 = t ^ 4 := by ring
            omega
          have h3 : c0 * j ^ 2 ≤ c0 * t ^ 4 := Nat.mul_le_mul_left _ h2
          have h4 : 1 ≤ t ^ 4 := Nat.one_le_pow _ _ ht1
          have e : c1 * t ^ 4 = 4 * (c0 * t ^ 4) + 2 * t ^ 4 := by rw [hc1]; ring
          omega
        have hr : ∀ r ∈ Finset.range t, ((Finset.Icc 1 (t ^ 2)).biUnion fun j =>
            ((Finset.Ico (2 ^ r * t ^ 7) (2 * (2 ^ r * t ^ 7))).filter
              fun y => ∃ x, x ^ 2 = Dj j * y ^ 2 + Cj j).image
                fun y => Nat.sqrt (Dj j * y ^ 2 + Cj j)).card ≤ t ^ 2 * (c1 * t ^ 4) := by
          intro r hrr
          refine Finset.card_biUnion_le.trans ?_
          simpa using Finset.sum_le_card_nsmul (Finset.Icc 1 (t ^ 2)) _ _ (hj r hrr)
        refine Finset.card_biUnion_le.trans ?_
        have := Finset.sum_le_card_nsmul (Finset.range t) _ _ hr
        refine this.trans (le_of_eq ?_)
        rw [Finset.card_range, smul_eq_mul]
        ring
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add hE1 hE2))
    have hsum := Finset.sum_le_card_nsmul (Finset.Icc 1 Z) _ _ hper
    rw [Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel] at hsum
    refine hsum.trans ?_
    have h1 : Z * (T + c1) ≤ t := by
      have h2 : 2 * Z * c1 ≤ t := by omega
      have e : 2 * (Z * (T + c1)) = 2 * Z * T + 2 * Z * c1 := by ring
      omega
    calc Z * (t ^ 7 * T + t ^ 7 * c1) = t ^ 7 * (Z * (T + c1)) := by ring
      _ ≤ t ^ 7 * t := Nat.mul_le_mul_left _ h1
      _ = 1 * t ^ 8 := by rw [one_mul, ← pow_succ]
  refine rig_of_classes L hL (dyadic_of_square_distance L hlow hup) 1 fun h => ?_
  obtain ⟨p0, hp0⟩ := finite_incidence (fun z n => b < (z : ℤ) ∧ DensBad L z n) 1 hbudget
  refine ⟨p0 + b.natAbs + 1, fun _ => 0, fun P hP _ _ N0 => ?_⟩
  have hF : ∀ z ∈ (P ×ˢ Finset.Icc 1 h).image (fun q => q.1 + q.2), p0 < z := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
    have := hP q.1 hq1
    have := (Finset.mem_Icc.1 hq2).1
    omega
  obtain ⟨n, hn, hgood⟩ := hp0 _ hF (N0 + 1)
  refine ⟨n - 1, by omega, fun p hp k m q hnm heq hlo hhi => ?_⟩
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at heq
  have hmem : p + (L k - q) ∈ (P ×ˢ Finset.Icc 1 h).image (fun q => q.1 + q.2) :=
    Finset.mem_image.2 ⟨(p, L k - q), Finset.mem_product.2 ⟨hp, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, rfl⟩
  refine hgood _ hmem ⟨?_, k, m + 1, by omega, by omega⟩
  have := hP p hp
  omega

/-- The case `L_k = k^4 + k^2` (here the polynomial is evaluated at `k + 1`). -/
theorem rig_quartic_one : Rig (dyseq fun k => (k + 1) ^ 4 + (k + 1) ^ 2) := by
  have hmono : StrictMono (fun k : ℕ => (k + 1) ^ 4 + (k + 1) ^ 2) := fun x y h =>
    Nat.add_lt_add (Nat.pow_lt_pow_left (by omega) (by norm_num)) (Nat.pow_lt_pow_left (by omega) (by norm_num))
  refine (rig_iff_quartic _ hmono 1 le_rfl 1 0 0 (fun k _ => ?_)).2 (by omega)
  push_cast
  ring

/-- `L_k = k^4 + 2k^2` is not rigid: `L_k + 1` is a square. -/
theorem not_rig_quartic_two : ¬ Rig (dyseq fun k => (k + 1) ^ 4 + 2 * (k + 1) ^ 2) := by
  have hmono : StrictMono (fun k : ℕ => (k + 1) ^ 4 + 2 * (k + 1) ^ 2) := fun x y h =>
    Nat.add_lt_add (Nat.pow_lt_pow_left (by omega) (by norm_num))
      (Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left (by omega) (by norm_num)) (by norm_num))
  intro hr
  refine (rig_iff_quartic _ hmono 1 le_rfl 2 0 0 (fun k _ => ?_)).1 hr (by omega)
  push_cast
  ring

end Three
end PVG
