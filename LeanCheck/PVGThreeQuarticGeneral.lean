import LeanCheck.PVGThreeQuartic

/-!
# PVGthree: quartic exponents with a square leading coefficient

* `rig_iff_quartic_general`: if `L_k = (α k^2 + β k + γ)^2 + g k^2 + u k + v` for all large `k`, with
  `0 ≤ g < 2α`, then `δ_k = 2^(-L_k)` is rigid exactly when `0 < g`, or `g = 0` and `0 < u`.

Sequences are indexed from `0` in Lean; the polynomial is evaluated at `k + 1`.
-/

open Filter Topology Set
open scoped Pointwise

namespace PVG
namespace Three
open Two Q95 Lac

/-- A real number whose multiples by all powers of `2^w` stay close to integers is an integer. -/
lemma eq_intCast_of_dint_pow_le (w : ℕ) (hw : 1 ≤ w) (x : ℝ) (h :∀ i, dint (x * 2 ^ (w * i)) ≤ ((2 : ℝ) ^ (w + 2))⁻¹) :
    ∃ m : ℤ, x = m := by
  obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = ((2 : ℝ) ^ (w + 2))⁻¹ := ⟨_, rfl⟩
  have hd : ∀ t : ℝ, dint t = |t - round t| := by
    intro t
    unfold dint
    rw [AddCircle.norm_eq]
    simp
  obtain ⟨d, hdd⟩ : ∃ d : ℕ → ℝ, d = fun i => x * 2 ^ (w * i) - round (x * 2 ^ (w * i)) := ⟨_, rfl⟩
  have hb : ∀ i, |d i| ≤ ε := by
    intro i
    rw [hdd, hε]
    dsimp only
    rw [← hd]
    exact h i
  have hεw : ε * 2 ^ w = 1 / 4 := by
    rw [hε, pow_add]
    field_simp
    norm_num
  have hε4 : ε ≤ 1 / 4 := by
    have h1 : ε * 1 ≤ ε * 2 ^ w :=
      mul_le_mul_of_nonneg_left (one_le_pow₀ one_le_two) (by rw [hε]; positivity)
    linarith
  have hrec : ∀ i, d (i + 1) = 2 ^ w * d i := by
    intro i
    obtain ⟨z, hz⟩ : ∃ z : ℤ, z = 2 ^ w * round (x * 2 ^ (w * i)) - round (x * 2 ^ (w * (i + 1))) := ⟨_, rfl⟩
    have e : d (i + 1) - 2 ^ w * d i = (z : ℝ) := by
      rw [hdd, hz]
      dsimp only
      push_cast
      rw [Nat.mul_succ, pow_add]
      ring
    have h1 : |(z : ℝ)| < 1 := by
      rw [← e]
      refine lt_of_le_of_lt (abs_sub _ _) ?_
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ w)]
      have h2 : (2 : ℝ) ^ w * |d i| ≤ 2 ^ w * ε := mul_le_mul_of_nonneg_left (hb i) (by positivity)
      have h3 := hb (i + 1)
      rw [mul_comm (2 ^ w : ℝ) ε, hεw] at h2
      linarith
    have h4 : z = 0 := by
      have : |z| < 1 := by exact_mod_cast h1
      exact Int.abs_lt_one_iff.1 this
    rw [h4, Int.cast_zero] at e
    linarith
  have hpow : ∀ i, d i = (2 ^ w) ^ i * d 0 := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      rw [hrec, ih, pow_succ]
      ring
  have hd0 : d 0 = 0 := by
    by_contra hne
    have h2w : (1 : ℝ) < 2 ^ w := one_lt_pow₀ one_lt_two (by omega)
    obtain ⟨i, hi⟩ := pow_unbounded_of_one_lt (ε / |d 0|) h2w
    have h1 := hb i
    rw [hpow, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (2 ^ w) ^ i)] at h1
    rw [div_lt_iff₀ (abs_pos.2 hne)] at hi
    linarith
  refine ⟨round x, ?_⟩
  rw [hdd] at hd0
  simp only [mul_zero, pow_zero, mul_one] at hd0
  linarith

/-! ## The criterion -/

set_option maxHeartbeats 2000000 in
open Classical in
theorem rig_iff_quartic_general (L : ℕ → ℕ) (hL : StrictMono L) (α : ℕ) (hα : 1 ≤ α) (β γ g u v : ℤ)
    (hg0 : 0 ≤ g) (hg1 : g < 2 * (α : ℤ)) (k0 : ℕ)
    (hk : ∀ k, k0 ≤ k → (L k : ℤ) = ((α : ℤ) * ((k : ℤ) + 1) ^ 2 + β * ((k : ℤ) + 1) + γ) ^ 2
      + (g * ((k : ℤ) + 1) ^ 2 + u * ((k : ℤ) + 1) + v)) :
    Rig (dyseq L) ↔ (0 < g ∨ (g = 0 ∧ 0 < u)) := by
  obtain ⟨S, hS⟩ : ∃ S : ℕ, S = β.natAbs + γ.natAbs + g.natAbs + u.natAbs + v.natAbs := ⟨_, rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℕ, Y = k0 + 8 * S + 8 := ⟨_, rfl⟩
  have hβS : -(S : ℤ) ≤ β ∧ β ≤ S := by omega
  have hγS : -(S : ℤ) ≤ γ ∧ γ ≤ S := by omega
  have huS : -(S : ℤ) ≤ u ∧ u ≤ S := by omega
  have hvS : -(S : ℤ) ≤ v ∧ v ≤ S := by omega
  -- size of `P(k+1)`
  have hP : ∀ k, Y ≤ k → ((k : ℤ) + 1) ^ 2 ≤ 2 * ((α : ℤ) * ((k : ℤ) + 1) ^ 2 + β * ((k : ℤ) + 1) + γ) ∧
      (4 * (S : ℤ) + 4) * ((k : ℤ) + 1) ≤ ((k : ℤ) + 1) ^ 2 := by
    intro k hkk
    obtain ⟨y, hy⟩ : ∃ y : ℤ, y = (k : ℤ) + 1 := ⟨_, rfl⟩
    rw [← hy]
    have hyY : 8 * (S : ℤ) + 8 ≤ y := by
      rw [hy]
      omega
    have h1 : (4 * (S : ℤ) + 4) * y ≤ y ^ 2 := by
      rw [pow_two]
      exact mul_le_mul_of_nonneg_right (by omega) (by omega)
    refine ⟨?_, h1⟩
    have h2 : y ^ 2 ≤ (α : ℤ) * y ^ 2 := by
      have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ (α : ℤ)) (sq_nonneg y)
      rwa [one_mul] at this
    have h3 : -((S : ℤ) * y) ≤ β * y := by
      have := mul_le_mul_of_nonneg_right hβS.1 (by omega : (0 : ℤ) ≤ y)
      rwa [neg_mul] at this
    have h4 : (S : ℤ) * 1 ≤ (S : ℤ) * y := mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
    have e : (4 * (S : ℤ) + 4) * y = 4 * ((S : ℤ) * y) + 4 * y := by ring
    omega
  -- gaps are unbounded
  have hgaps : ∀ G : ℕ, ∃ k, L k + G ≤ L (k + 1) := by
    refine gaps_unbounded_of_pow L (8 + Y ^ 4) fun k => ?_
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · simp [h0]
    have hLpos : 1 ≤ L k := le_trans h0 hL.le_apply
    rcases lt_or_ge k Y with h | h
    · refine le_trans (Nat.pow_le_pow_left h.le 4) ?_
      exact le_trans (Nat.le_mul_of_pos_right _ hLpos) (Nat.mul_le_mul_right _ (Nat.le_add_left _ _))
    · have h1 : k ^ 4 ≤ 8 * L k := by
        have e := hk k (by omega)
        obtain ⟨hc, hy2⟩ := hP k h
        obtain ⟨y, hy⟩ : ∃ y : ℤ, y = (k : ℤ) + 1 := ⟨_, rfl⟩
        rw [← hy] at e hc hy2
        obtain ⟨c, hcd⟩ : ∃ c : ℤ, c = (α : ℤ) * y ^ 2 + β * y + γ := ⟨_, rfl⟩
        rw [← hcd] at e hc
        have hyS : 8 * (S : ℤ) + 8 ≤ y := by
          rw [hy]
          omega
        have h2 : (y ^ 2) ^ 2 ≤ (2 * c) ^ 2 := pow_le_pow_left₀ (sq_nonneg y) hc 2
        have h3 : -((S : ℤ) * y) ≤ u * y := by
          have := mul_le_mul_of_nonneg_right huS.1 (by omega : (0 : ℤ) ≤ y)
          rwa [neg_mul] at this
        have h4 : (S : ℤ) * 1 ≤ (S : ℤ) * y := mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
        have h5 : 0 ≤ g * y ^ 2 := mul_nonneg hg0 (sq_nonneg y)
        have h6 : 16 * ((S : ℤ) * y) ≤ (y ^ 2) ^ 2 := by
          have h7 : 16 * (S : ℤ) ≤ y ^ 2 * y := by
            have h8 : y ≤ y ^ 2 := by nlinarith
            have h9 : y ^ 2 * 1 ≤ y ^ 2 * y := mul_le_mul_of_nonneg_left (by omega) (sq_nonneg y)
            have h10 : y ^ 2 ≤ y ^ 2 * y := by omega
            have h11 : (8 * (S : ℤ) + 8) * 2 ≤ y ^ 2 := by
              rw [pow_two]
              exact mul_le_mul hyS (by omega) (by omega) (by omega)
            omega
          have := mul_le_mul_of_nonneg_right h7 (by omega : (0 : ℤ) ≤ y)
          have e1 : 16 * (S : ℤ) * y = 16 * ((S : ℤ) * y) := by ring
          have e2 : y ^ 2 * y * y = (y ^ 2) ^ 2 := by ring
          omega
        have e4 : (2 * c) ^ 2 = 4 * c ^ 2 := by ring
        have h12 : (y ^ 2) ^ 2 ≤ 8 * (L k : ℤ) := by omega
        have h13 : (k : ℤ) ^ 4 ≤ (y ^ 2) ^ 2 := by
          have e5 : (y ^ 2) ^ 2 = y ^ 4 := by ring
          rw [e5]
          exact pow_le_pow_left₀ (Int.natCast_nonneg k) (by omega) 4
        exact_mod_cast h13.trans h12
      exact h1.trans (Nat.mul_le_mul_right _ (Nat.le_add_right _ _))
  -- the countable case
  have hneg : g = 0 → u < 0 → ¬ Rig (dyseq L) := by
    intro hg hu hrig
    obtain ⟨w, hw⟩ : ∃ w : ℕ, (w : ℤ) = -u := ⟨(-u).toNat, Int.toNat_of_nonneg (by omega)⟩
    have hw1 : 1 ≤ w := by omega
    have hcount : Set.Countable {a | InA (dyseq L) sT a} := by
      have hc : Set.Countable (Set.range fun x : ℤ × ℕ => ((x.1 : ℝ) / 2 ^ x.2)) := Set.countable_range _
      refine hc.mono fun a ha => ?_
      obtain ⟨K1, hK1⟩ := eventually_atTop.1 (ha (((2 : ℝ) ^ (w + 2))⁻¹) (by positivity))
      obtain ⟨K, hK⟩ : ∃ K : ℕ, K = K1 + Y + v.natAbs := ⟨_, rfl⟩
      obtain ⟨E, hE⟩ : ∃ E : ℕ, (E : ℤ) = (w : ℤ) * ((K : ℤ) + 1) - v := by
        refine ⟨((w : ℤ) * ((K : ℤ) + 1) - v).toNat, Int.toNat_of_nonneg ?_⟩
        have h1 : (1 : ℤ) * ((K : ℤ) + 1) ≤ (w : ℤ) * ((K : ℤ) + 1) :=
          mul_le_mul_of_nonneg_right (by omega) (by omega)
        omega
      have key : ∀ i, dint (a * 2 ^ E * 2 ^ (w * i)) ≤ ((2 : ℝ) ^ (w + 2))⁻¹ := by
        intro i
        have hki : K1 ≤ K + i := by omega
        obtain ⟨hc1, hc2⟩ := hP (K + i) (by omega)
        obtain ⟨c, hcd⟩ : ∃ c : ℕ, (c : ℤ) =
            (α : ℤ) * (((K + i : ℕ) : ℤ) + 1) ^ 2 + β * (((K + i : ℕ) : ℤ) + 1) + γ := by
          refine ⟨_, Int.toNat_of_nonneg ?_⟩
          have := sq_nonneg (((K + i : ℕ) : ℤ) + 1)
          omega
        have hc1' : 1 ≤ c := by
          have h1 : (1 : ℤ) ≤ (((K + i : ℕ) : ℤ) + 1) ^ 2 := one_le_pow₀ (by omega)
          omega
        have hLc : L (K + i) + (E + w * i) = c ^ 2 := by
          have e := hk (K + i) (by omega)
          rw [← hcd, hg] at e
          have : (L (K + i) : ℤ) + ((E : ℤ) + (w : ℤ) * (i : ℤ)) = (c : ℤ) ^ 2 := by
            rw [e, hE, hw]
            push_cast
            ring
          exact_mod_cast this
        have h := hK1 (K + i) hki (c - 1)
        have hsT : sT (c - 1) = (2 : ℝ) ^ (c ^ 2) := by
          have : c - 1 + 1 = c := by omega
          show (2 : ℝ) ^ ((c - 1 + 1) ^ 2) = _
          rw [this]
        have e : a * dyseq L (K + i) * sT (c - 1) = a * 2 ^ E * 2 ^ (w * i) := by
          rw [hsT, ← hLc, pow_add, pow_add]
          unfold dyseq
          field_simp
        rwa [e] at h
      obtain ⟨m, hm⟩ := eq_intCast_of_dint_pow_le w hw1 (a * 2 ^ E) key
      refine ⟨(m, E), ?_⟩
      dsimp only
      rw [← hm]
      field_simp
    obtain ⟨G, hG⟩ := (rig_iff_bounded_of_countable L hL hcount).1 hrig
    obtain ⟨k, hk'⟩ := hgaps (G + 1)
    have := hG k
    omega
  constructor
  · intro hrig
    rcases hg0.lt_or_eq with h | hg
    · exact Or.inl h
    refine Or.inr ⟨hg.symm, ?_⟩
    rcases lt_trichotomy u 0 with hu | hu | hu
    · exact absurd hrig (hneg hg.symm hu)
    · refine absurd hrig (not_rig_of_infinite_shifted_squares L hL hgaps (-v) ?_)
      refine Set.Infinite.mono (s := Set.Ici k0) (fun k hkk => ?_) (Set.Ici_infinite k0)
      refine ⟨((α : ℤ) * ((k : ℤ) + 1) ^ 2 + β * ((k : ℤ) + 1) + γ).natAbs, ?_⟩
      rw [hk k hkk, Int.natAbs_sq, ← hg, hu]
      ring
    · exact hu
  intro hpos
  have hcase : 1 ≤ g ∨ (g = 0 ∧ 1 ≤ u) := by omega
  -- the shape of `L_k` for large `k`
  have hbig : ∀ k, Y ≤ k → ∃ c e : ℕ, L k = c ^ 2 + e ∧ k ≤ e + S ∧ e + k ≤ 2 * c ∧
      (c : ℤ) = (α : ℤ) * ((k : ℤ) + 1) ^ 2 + β * ((k : ℤ) + 1) + γ ∧
      (e : ℤ) = g * ((k : ℤ) + 1) ^ 2 + u * ((k : ℤ) + 1) + v := by
    intro k hkk
    obtain ⟨hc, hy2⟩ := hP k hkk
    obtain ⟨y, hy⟩ : ∃ y : ℤ, y = (k : ℤ) + 1 := ⟨_, rfl⟩
    have hyS : 8 * (S : ℤ) + 8 ≤ y := by
      rw [hy]
      omega
    rw [← hy] at hc hy2
    have huy : -((S : ℤ) * y) ≤ u * y ∧ u * y ≤ (S : ℤ) * y := by
      refine ⟨?_, mul_le_mul_of_nonneg_right huS.2 (by omega)⟩
      have := mul_le_mul_of_nonneg_right huS.1 (by omega : (0 : ℤ) ≤ y)
      rwa [neg_mul] at this
    have hby : -((S : ℤ) * y) ≤ β * y := by
      have := mul_le_mul_of_nonneg_right hβS.1 (by omega : (0 : ℤ) ≤ y)
      rwa [neg_mul] at this
    have h4 : (S : ℤ) * 1 ≤ (S : ℤ) * y := mul_le_mul_of_nonneg_left (by omega) (Int.natCast_nonneg _)
    have e1 : (4 * (S : ℤ) + 4) * y = 4 * ((S : ℤ) * y) + 4 * y := by ring
    have hge : y ≤ g * y ^ 2 + u * y + v + (S : ℤ) := by
      rcases hcase with h | ⟨h, h'⟩
      · have h5 : y ^ 2 ≤ g * y ^ 2 := by
          have := mul_le_mul_of_nonneg_right h (sq_nonneg y)
          rwa [one_mul] at this
        omega
      · rw [h, zero_mul, zero_add]
        have h5 : y ≤ u * y := by
          have := mul_le_mul_of_nonneg_right h' (by omega : (0 : ℤ) ≤ y)
          rwa [one_mul] at this
        omega
    have hDge : g * y ^ 2 + u * y + v + y ≤ 2 * ((α : ℤ) * y ^ 2 + β * y + γ) := by
      have h5 : y ^ 2 ≤ (2 * (α : ℤ) - g) * y ^ 2 := by
        have := mul_le_mul_of_nonneg_right (by omega : (1 : ℤ) ≤ 2 * (α : ℤ) - g) (sq_nonneg y)
        rwa [one_mul] at this
      have e2 : (2 * (α : ℤ) - g) * y ^ 2 = 2 * ((α : ℤ) * y ^ 2) - g * y ^ 2 := by ring
      omega
    have he0 : 0 ≤ g * y ^ 2 + u * y + v := by omega
    have hc0 : 0 ≤ (α : ℤ) * y ^ 2 + β * y + γ := by
      have := sq_nonneg y
      omega
    obtain ⟨c, hcc⟩ := Int.eq_ofNat_of_zero_le hc0
    obtain ⟨e, hee⟩ := Int.eq_ofNat_of_zero_le he0
    refine ⟨c, e, ?_, by omega, by omega, by rw [← hy]; exact hcc.symm, by rw [← hy]; exact hee.symm⟩
    have h6 := hk k (by omega)
    rw [← hy, hcc, hee] at h6
    exact_mod_cast h6
  have hsqrt : ∀ k c e : ℕ, L k = c ^ 2 + e → e ≤ 2 * c → Nat.sqrt (L k) = c := by
    intro k c e h1 h2
    refine (Nat.eq_sqrt'.2 ⟨by omega, ?_⟩).symm
    have e1 : (c + 1) ^ 2 = c ^ 2 + 2 * c + 1 := by ring
    omega
  have hlow : Tendsto (fun k => L k - Nat.sqrt (L k) ^ 2) atTop atTop := by
    refine tendsto_atTop.2 fun B => eventually_atTop.2 ⟨Y + S + B, fun k hkk => ?_⟩
    obtain ⟨c, e, h1, h2, h3, -, -⟩ := hbig k (by omega)
    rw [hsqrt k c e h1 (by omega)]
    omega
  have hup : Tendsto (fun k => (Nat.sqrt (L k) + 1) ^ 2 - L k) atTop atTop := by
    refine tendsto_atTop.2 fun B => eventually_atTop.2 ⟨Y + B, fun k hkk => ?_⟩
    obtain ⟨c, e, h1, h2, h3, -, -⟩ := hbig k (by omega)
    rw [hsqrt k c e h1 (by omega)]
    have e1 : (c + 1) ^ 2 = c ^ 2 + 2 * c + 1 := by ring
    omega
  -- constants for the conics
  obtain ⟨M, hM⟩ : ∃ M : ℕ, M = 2 * S + S := ⟨_, rfl⟩
  obtain ⟨z0, hz0⟩ : ∃ z0 : ℕ, z0 = S + (2 * S + M ^ 2) ^ 2 + 1 := ⟨_, rfl⟩
  have hbudget : ∀ Z N0 : ℕ, ∃ N, N0 ≤ N ∧ 1 ≤ N ∧
      ∑ z ∈ Finset.Icc 1 Z, ((Finset.Ioc (N / 2) N).filter fun n => z0 ≤ z ∧ DensBad L z n).card
        ≤ 1 * N := by
    intro Z N0
    obtain ⟨C1, hC1, htau⟩ := card_divisors_pow_le 128 (by omega)
    obtain ⟨c0, hc0⟩ : ∃ c0, c0 = 2 * α * (4 * (2 * α) * (1 + 2 * S + Z + S)) := ⟨_, rfl⟩
    obtain ⟨c1, hc1⟩ : ∃ c1, c1 = 192 * (c0 * 256 * 4 + 1) := ⟨_, rfl⟩
    obtain ⟨A, hA⟩ : ∃ A, A = 16 * (α + 2 * S) ^ 2 + 16 * (3 * S) := ⟨_, rfl⟩
    obtain ⟨W, hW⟩ : ∃ W, W = (2 * Z) ^ 128 * (C1 * A) := ⟨_, rfl⟩
    obtain ⟨t, ht⟩ : ∃ t, t = N0 + Y + 2 * Z * c1 + W + Z + 4 := ⟨_, rfl⟩
    have ht1 : 1 ≤ t := by omega
    have htY : Y ≤ t ^ 15 := le_trans (by omega) (Nat.le_self_pow (by norm_num) t)
    have htN : N0 ≤ t ^ 16 := le_trans (by omega) (Nat.le_self_pow (by norm_num) t)
    refine ⟨t ^ 16, htN, Nat.one_le_pow _ _ ht1, ?_⟩
    obtain ⟨T, hT⟩ : ∃ T, T = (Finset.range (t ^ 15) ×ˢ Finset.Icc 1 Z).sup
        (fun p => (L p.1 - p.2).divisors.card) := ⟨_, rfl⟩
    have hLtop : L (t ^ 15) ≤ A * t ^ 60 := by
      have e := hk (t ^ 15) (by omega)
      obtain ⟨y, hy⟩ : ∃ y : ℤ, y = ((t ^ 15 : ℕ) : ℤ) + 1 := ⟨_, rfl⟩
      rw [← hy] at e
      have hy1 : 1 ≤ y := by
        rw [hy]
        omega
      have hy2 : y ≤ 2 * ((t : ℤ) ^ 15) := by
        have : (1 : ℤ) ≤ (t : ℤ) ^ 15 := one_le_pow₀ (by exact_mod_cast ht1)
        rw [hy]
        push_cast
        omega
      have h1 : y ^ 4 ≤ 16 * (t : ℤ) ^ 60 := by
        have := pow_le_pow_left₀ (by omega : (0 : ℤ) ≤ y) hy2 4
        have e1 : (2 * ((t : ℤ) ^ 15)) ^ 4 = 16 * (t : ℤ) ^ 60 := by ring
        omega
      have h2 : y ≤ y ^ 2 := by nlinarith
      have h3 : y ^ 2 ≤ y ^ 4 := pow_le_pow_right₀ hy1 (by norm_num)
      have hS0 : (0 : ℤ) ≤ S := Int.natCast_nonneg _
      have hby : β * y ≤ (S : ℤ) * y ^ 2 :=
        le_trans (mul_le_mul_of_nonneg_right hβS.2 (by omega)) (mul_le_mul_of_nonneg_left h2 hS0)
      have hby' : -((S : ℤ) * y ^ 2) ≤ β * y := by
        have h4 := mul_le_mul_of_nonneg_right hβS.1 (by omega : (0 : ℤ) ≤ y)
        rw [neg_mul] at h4
        have h5 := mul_le_mul_of_nonneg_left h2 hS0
        omega
      have h1y : (1 : ℤ) ≤ y ^ 2 := one_le_pow₀ hy1
      have hSy : (S : ℤ) * 1 ≤ (S : ℤ) * y ^ 2 := mul_le_mul_of_nonneg_left h1y hS0
      have hP1 : (α : ℤ) * y ^ 2 + β * y + γ ≤ ((α : ℤ) + 2 * S) * y ^ 2 := by
        have e2 : ((α : ℤ) + 2 * S) * y ^ 2 = (α : ℤ) * y ^ 2 + 2 * ((S : ℤ) * y ^ 2) := by ring
        omega
      have hP0 : -(((α : ℤ) + 2 * S) * y ^ 2) ≤ (α : ℤ) * y ^ 2 + β * y + γ := by
        have e2 : ((α : ℤ) + 2 * S) * y ^ 2 = (α : ℤ) * y ^ 2 + 2 * ((S : ℤ) * y ^ 2) := by ring
        have : 0 ≤ (α : ℤ) * y ^ 2 := mul_nonneg (Int.natCast_nonneg _) (sq_nonneg y)
        omega
      have hPsq : ((α : ℤ) * y ^ 2 + β * y + γ) ^ 2 ≤ ((α : ℤ) + 2 * S) ^ 2 * y ^ 4 := by
        have h4 := sq_le_sq' hP0 hP1
        have e2 : (((α : ℤ) + 2 * S) * y ^ 2) ^ 2 = ((α : ℤ) + 2 * S) ^ 2 * y ^ 4 := by ring
        omega
      have hR : g * y ^ 2 + u * y + v ≤ (3 * (S : ℤ)) * y ^ 4 := by
        have h4 : g * y ^ 2 ≤ (S : ℤ) * y ^ 4 :=
          le_trans (mul_le_mul_of_nonneg_right (by omega : g ≤ (S : ℤ)) (sq_nonneg y))
            (mul_le_mul_of_nonneg_left h3 hS0)
        have h5 : u * y ≤ (S : ℤ) * y ^ 4 :=
          le_trans (mul_le_mul_of_nonneg_right huS.2 (by omega))
            (mul_le_mul_of_nonneg_left (h2.trans h3) hS0)
        have h6 : v ≤ (S : ℤ) * y ^ 4 := by
          have h7 : (S : ℤ) * 1 ≤ (S : ℤ) * y ^ 4 := mul_le_mul_of_nonneg_left (h1y.trans h3) hS0
          omega
        have e2 : (3 * (S : ℤ)) * y ^ 4 = 3 * ((S : ℤ) * y ^ 4) := by ring
        omega
      have h8 : (L (t ^ 15) : ℤ) ≤ (((α : ℤ) + 2 * S) ^ 2 + 3 * (S : ℤ)) * y ^ 4 := by
        rw [e, add_mul]
        exact add_le_add hPsq hR
      have h9 : (L (t ^ 15) : ℤ) ≤ (A : ℤ) * (t : ℤ) ^ 60 := by
        refine h8.trans ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_))
        rw [hA]
        push_cast
        ring
      exact_mod_cast h9
    have hTpow : T ^ 128 ≤ C1 * (A * t ^ 60) := by
      rcases (Finset.range (t ^ 15) ×ˢ Finset.Icc 1 Z).eq_empty_or_nonempty with he | hne
      · rw [hT, he, Finset.sup_empty, bot_eq_zero, zero_pow (by omega)]
        exact Nat.zero_le _
      · obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup _ hne (fun p => (L p.1 - p.2).divisors.card)
        rw [hT, hpe]
        rcases Nat.eq_zero_or_pos (L p.1 - p.2) with h0 | h0
        · rw [h0, Nat.divisors_zero, Finset.card_empty, zero_pow (by omega)]
          exact Nat.zero_le _
        · refine (htau _ h0.ne').trans (Nat.mul_le_mul_left C1 ?_)
          have h1 := Finset.mem_range.1 (Finset.mem_product.1 hp).1
          have h2 : L p.1 ≤ L (t ^ 15) := hL.monotone h1.le
          omega
    have hZT : 2 * Z * T ≤ t := by
      refine (Nat.pow_le_pow_iff_left (by norm_num : 128 ≠ 0)).1 ?_
      calc (2 * Z * T) ^ 128 = (2 * Z) ^ 128 * T ^ 128 := mul_pow _ _ _
        _ ≤ (2 * Z) ^ 128 * (C1 * (A * t ^ 60)) := Nat.mul_le_mul_left _ hTpow
        _ = W * t ^ 60 := by rw [hW]; ring
        _ ≤ t ^ 68 * t ^ 60 :=
            Nat.mul_le_mul_right _ (le_trans (by omega : W ≤ t) (Nat.le_self_pow (by norm_num) t))
        _ = t ^ 128 := by rw [← pow_add]
    have hper : ∀ z ∈ Finset.Icc 1 Z,
        ((Finset.Ioc (t ^ 16 / 2) (t ^ 16)).filter fun n => z0 ≤ z ∧ DensBad L z n).card
          ≤ t ^ 15 * T + t ^ 15 * c1 := by
      intro z hz
      have hz' := Finset.mem_Icc.1 hz
      by_cases hbz : z0 ≤ z
      swap
      · rw [Finset.filter_false_of_mem (fun n _ h => hbz h.1), Finset.card_empty]
        exact Nat.zero_le _
      obtain ⟨Dj, hDj⟩ : ∃ Dj : ℕ → ℕ, Dj = fun j => 2 * α * j - g.toNat := ⟨_, rfl⟩
      obtain ⟨Qj, hQj⟩ : ∃ Qj : ℕ → ℤ, Qj = fun j : ℕ =>
          4 * (Dj j : ℤ) * ((j : ℤ) ^ 2 + 2 * γ * (j : ℤ) + ((z : ℤ) - v)) - (2 * β * (j : ℤ) - u) ^ 2 := ⟨_, rfl⟩
      obtain ⟨Cj, hCj⟩ : ∃ Cj : ℕ → ℕ, Cj = fun j => Dj j * (Qj j).toNat := ⟨_, rfl⟩
      have hDge : ∀ j, 1 ≤ j → j ≤ Dj j ∧ Dj j ≤ 2 * α * j ∧ (Dj j : ℤ) = 2 * (α : ℤ) * (j : ℤ) - g := by
        intro j hj
        have h1 : g.toNat + 1 ≤ 2 * α := by omega
        have h2 : 2 * α * 1 ≤ 2 * α * j := Nat.mul_le_mul_left _ hj
        have h3 : 2 * 1 * (j - 1) ≤ 2 * α * (j - 1) := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hα)
        have h4 : 2 * α * j = 2 * α * (j - 1) + 2 * α := by
          rw [← Nat.mul_succ, show (j - 1).succ = j by omega]
        have h5 : g.toNat ≤ 2 * α * j := by omega
        rw [hDj]
        dsimp only
        refine ⟨by omega, by omega, ?_⟩
        rw [Nat.cast_sub h5, Int.toNat_of_nonneg hg0]
        push_cast
        ring
      have hQpos : ∀ j, 1 ≤ j → 1 ≤ Qj j := by
        intro j hj
        have hj' : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj
        obtain ⟨hD1, -, -⟩ := hDge j hj
        have hD' : (j : ℤ) ≤ (Dj j : ℤ) := by exact_mod_cast hD1
        have hsq : (2 * β * (j : ℤ) - u) ^ 2 ≤ ((M : ℤ) * (j : ℤ)) ^ 2 := by
          have h1 : β * (j : ℤ) ≤ (S : ℤ) * (j : ℤ) := mul_le_mul_of_nonneg_right hβS.2 (by omega)
          have h2 : -((S : ℤ) * (j : ℤ)) ≤ β * (j : ℤ) := by
            have := mul_le_mul_of_nonneg_right hβS.1 (by omega : (0 : ℤ) ≤ (j : ℤ))
            rwa [neg_mul] at this
          have h3 : (S : ℤ) * 1 ≤ (S : ℤ) * (j : ℤ) := mul_le_mul_of_nonneg_left hj' (Int.natCast_nonneg _)
          have e1 : (M : ℤ) * (j : ℤ) = 2 * ((S : ℤ) * (j : ℤ)) + (S : ℤ) * (j : ℤ) := by
            rw [hM]
            push_cast
            ring
          have e2 : 2 * β * (j : ℤ) = 2 * (β * (j : ℤ)) := by ring
          exact sq_le_sq' (by omega) (by omega)
        obtain ⟨K, hK⟩ : ∃ K : ℤ, K = 2 * (S : ℤ) + (M : ℤ) ^ 2 := ⟨_, rfl⟩
        have hK0 : 0 ≤ K := by
          rw [hK]
          positivity
        have hzK : K ^ 2 + 1 ≤ (z : ℤ) - v := by
          have h1 : (z0 : ℤ) ≤ (z : ℤ) := by exact_mod_cast hbz
          have e1 : (z0 : ℤ) = (S : ℤ) + K ^ 2 + 1 := by
            rw [hz0, hK]
            push_cast
            ring
          omega
        have hg2 : -((S : ℤ) * (j : ℤ)) ≤ γ * (j : ℤ) := by
          have := mul_le_mul_of_nonneg_right hγS.1 (by omega : (0 : ℤ) ≤ (j : ℤ))
          rwa [neg_mul] at this
        -- `4 * inner > M^2 * j`
        have hin : (M : ℤ) ^ 2 * (j : ℤ) + 1 ≤ 4 * ((j : ℤ) ^ 2 + 2 * γ * (j : ℤ) + ((z : ℤ) - v)) := by
          have h1 : K * (j : ℤ) * 4 ≤ 3 * (j : ℤ) ^ 2 + 4 * (K ^ 2 + 1) := by
            nlinarith [sq_nonneg (3 * (j : ℤ) - 2 * K), sq_nonneg K]
          have e1 : K * (j : ℤ) = 2 * ((S : ℤ) * (j : ℤ)) + (M : ℤ) ^ 2 * (j : ℤ) := by
            rw [hK]
            ring
          have e2 : 2 * γ * (j : ℤ) = 2 * (γ * (j : ℤ)) := by ring
          have h2 : 0 ≤ (S : ℤ) * (j : ℤ) := by positivity
          have h3 : 0 ≤ (M : ℤ) ^ 2 * (j : ℤ) := by positivity
          have h4 : (1 : ℤ) ≤ (j : ℤ) ^ 2 := one_le_pow₀ hj'
          omega
        have hin0 :0 ≤ (j : ℤ) ^ 2 + 2 * γ * (j : ℤ) + ((z : ℤ) - v) := by
          have : 0 ≤ (M : ℤ) ^ 2 * (j : ℤ) := by positivity
          omega
        have h5 : (j : ℤ) * (4 * ((j : ℤ) ^ 2 + 2 * γ * (j : ℤ) + ((z : ℤ) - v)))
            ≤ (Dj j : ℤ) * (4 * ((j : ℤ) ^ 2 + 2 * γ * (j : ℤ) + ((z : ℤ) - v))) :=
          mul_le_mul_of_nonneg_right hD' (by omega)
        have h6 : (j : ℤ) * ((M : ℤ) ^ 2 * (j : ℤ) + 1)
            ≤ (j : ℤ) * (4 * ((j : ℤ) ^ 2 + 2 * γ * (j : ℤ) + ((z : ℤ) - v))) :=
          mul_le_mul_of_nonneg_left hin (by omega)
        have e3 : (j : ℤ) * ((M : ℤ) ^ 2 * (j : ℤ) + 1) = ((M : ℤ) * (j : ℤ)) ^ 2 + (j : ℤ) := by ring
        have e4 : 4 * (Dj j : ℤ) * ((j : ℤ) ^ 2 + 2 * γ * (j : ℤ) + ((z : ℤ) - v))
            = (Dj j : ℤ) * (4 * ((j : ℤ) ^ 2 + 2 * γ * (j : ℤ) + ((z : ℤ) - v))) := by ring
        rw [hQj]
        dsimp only
        omega
      have hCpos : ∀ j, 1 ≤ j → 1 ≤ Cj j := by
        intro j hj
        have h1 := hQpos j hj
        have h2 : 1 ≤ (Qj j).toNat := by omega
        have h3 : 1 ≤ Dj j := le_trans hj (hDge j hj).1
        rw [hCj]
        exact Nat.mul_pos h3 h2
      have hCle : ∀ j, 1 ≤ j → Cj j ≤ c0 * j ^ 4 := by
        intro j hj
        have hj' : (1 : ℤ) ≤ (j : ℤ) := by exact_mod_cast hj
        obtain ⟨-, hD2, -⟩ := hDge j hj
        have hD' : (Dj j : ℤ) ≤ 2 * (α : ℤ) * (j : ℤ) := by exact_mod_cast hD2
        have hj2 : (j : ℤ) ≤ (j : ℤ) ^ 2 := by nlinarith
        have h1j : (1 : ℤ) ≤ (j : ℤ) ^ 2 := le_trans hj' hj2
        have hin : (j : ℤ) ^ 2 + 2 * γ * (j : ℤ) + ((z : ℤ) - v) ≤ (1 + 2 * (S : ℤ) + Z + S) * (j : ℤ) ^ 2 := by
          have h1 : γ * (j : ℤ) ≤ (S : ℤ) * (j : ℤ) ^ 2 :=
            le_trans (mul_le_mul_of_nonneg_right hγS.2 (by omega))
              (mul_le_mul_of_nonneg_left hj2 (Int.natCast_nonneg _))
          have h2 : (z : ℤ) - v ≤ ((Z : ℤ) + S) * (j : ℤ) ^ 2 := by
            refine le_trans ?_ (le_mul_of_one_le_right (by positivity) h1j)
            omega
          have e1 : (1 + 2 * (S : ℤ) + Z + S) * (j : ℤ) ^ 2
              = (j : ℤ) ^ 2 + 2 * ((S : ℤ) * (j : ℤ) ^ 2) + ((Z : ℤ) + S) * (j : ℤ) ^ 2 := by ring
          have e2 : 2 * γ * (j : ℤ) = 2 * (γ * (j : ℤ)) := by ring
          omega
        have hQ : Qj j ≤ 4 * (2 * (α : ℤ) * (j : ℤ)) * ((1 + 2 * (S : ℤ) + Z + S) * (j : ℤ) ^ 2) := by
          rw [hQj]
          dsimp only
          refine le_trans (sub_le_self _ (sq_nonneg _)) ?_
          refine le_trans (mul_le_mul_of_nonneg_left hin (by positivity)) ?_
          exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hD' (by norm_num)) (by positivity)
        have h1 : ((Cj j : ℕ) : ℤ) ≤ ((c0 * j ^ 4 : ℕ) : ℤ) := by
          have hQ0 : 0 ≤ Qj j := le_trans zero_le_one (hQpos j hj)
          rw [hCj]
          dsimp only
          rw [Nat.cast_mul, Int.toNat_of_nonneg hQ0]
          refine le_trans (mul_le_mul hD' hQ hQ0 (by positivity)) (le_of_eq ?_)
          rw [hc0]
          push_cast
          ring
        exact_mod_cast h1
      let E1 : Finset ℕ := (Finset.range (t ^ 15)).biUnion fun k =>
        (Finset.Icc 1 (t ^ 16)).filter fun n => ∃ m, n < m ∧ m ^ 2 = n ^ 2 + (L k - z)
      let E2 : Finset ℕ := (Finset.range t).biUnion fun r => (Finset.Icc 1 (4 * t ^ 2)).biUnion fun j =>
        (Finset.range 3).biUnion fun i =>
          ((Finset.Ico (2 ^ i * (Dj j * (2 ^ r * t ^ 15))) (2 * (2 ^ i * (Dj j * (2 ^ r * t ^ 15))))).filter
            fun y => ∃ x, x ^ 2 = Dj j * y ^ 2 + Cj j).image
              fun y => Nat.sqrt (Dj j * y ^ 2 + Cj j) / (2 * Dj j)
      have hsub : ((Finset.Ioc (t ^ 16 / 2) (t ^ 16)).filter fun n => z0 ≤ z ∧ DensBad L z n) ⊆ E1 ∪ E2 := by
        intro n hn
        obtain ⟨hnI, -, k, m, hnm, he⟩ := Finset.mem_filter.1 hn
        have hnI' := Finset.mem_Ioc.1 hnI
        have hsqm : n ^ 2 < m ^ 2 := Nat.pow_lt_pow_left hnm two_ne_zero
        rcases lt_or_ge k (t ^ 15) with hks | hkl
        · refine Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hks,
            Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hnI'.2⟩, m, hnm, by omega⟩⟩)
        · obtain ⟨c, e, h1, h2, h3, h4, h5⟩ := hbig k (le_trans htY hkl)
          have hZt : Z + S < t ^ 15 :=
            lt_of_lt_of_le (by omega : Z + S < t) (Nat.le_self_pow (by norm_num) t)
          have hcm : c < m := by
            by_contra hcon
            have : m ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (not_lt.1 hcon) 2
            omega
          obtain ⟨j, hj⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hcm)
          obtain ⟨J, hJ⟩ : ∃ J, J = j + 1 := ⟨_, rfl⟩
          have hm : m = c + J := by omega
          have hJ1 : 1 ≤ J := by omega
          obtain ⟨hDJ1, hDJ2, hDJz⟩ := hDge J hJ1
          obtain ⟨y, hy⟩ : ∃ y : ℤ, y = (k : ℤ) + 1 := ⟨_, rfl⟩
          rw [← hy] at h4 h5
          have hnz : (n : ℤ) ^ 2 = (Dj J : ℤ) * y ^ 2 + (2 * β * (J : ℤ) - u) * y
              + ((J : ℤ) ^ 2 + 2 * γ * (J : ℤ) + ((z : ℤ) - v)) := by
            have heZ : (m : ℤ) ^ 2 + (z : ℤ) = (c : ℤ) ^ 2 + (e : ℤ) + (n : ℤ) ^ 2 := by
              have h8 : m ^ 2 + z = c ^ 2 + e + n ^ 2 := by omega
              exact_mod_cast h8
            have h9 : (m : ℤ) = (c : ℤ) + (J : ℤ) := by exact_mod_cast hm
            rw [h9, h4, h5] at heZ
            rw [hDJz]
            linear_combination -heZ
          have hyS : (t : ℤ) ^ 15 + 1 ≤ y := by
            have : ((t ^ 15 : ℕ) : ℤ) ≤ (k : ℤ) := by exact_mod_cast hkl
            push_cast at this
            omega
          have hyY : 3 * (S : ℤ) ≤ y := by
            have h6 : 8 * S + 8 ≤ t ^ 15 := le_trans (by omega) htY
            have h7 : ((8 * S + 8 : ℕ) : ℤ) ≤ ((t ^ 15 : ℕ) : ℤ) := by exact_mod_cast h6
            push_cast at h7
            omega
          obtain ⟨X, hX⟩ : ∃ X : ℤ, X = 2 * (Dj J : ℤ) * y + (2 * β * (J : ℤ) - u) := ⟨_, rfl⟩
          have hJ' : (1 : ℤ) ≤ (J : ℤ) := by exact_mod_cast hJ1
          have hDz : (J : ℤ) ≤ (Dj J : ℤ) := by exact_mod_cast hDJ1
          have hlin : -((Dj J : ℤ) * y) ≤ 2 * β * (J : ℤ) - u ∧ 2 * β * (J : ℤ) - u ≤ (Dj J : ℤ) * y := by
            have h6 : β * (J : ℤ) ≤ (S : ℤ) * (J : ℤ) := mul_le_mul_of_nonneg_right hβS.2 (by omega)
            have h7 : -((S : ℤ) * (J : ℤ)) ≤ β * (J : ℤ) := by
              have := mul_le_mul_of_nonneg_right hβS.1 (by omega : (0 : ℤ) ≤ (J : ℤ))
              rwa [neg_mul] at this
            have h8 : (S : ℤ) * 1 ≤ (S : ℤ) * (J : ℤ) := mul_le_mul_of_nonneg_left hJ' (Int.natCast_nonneg _)
            have h9 : (3 * (S : ℤ)) * (J : ℤ) ≤ y * (Dj J : ℤ) :=
              mul_le_mul hyY hDz (by omega) (le_trans (by positivity) hyY)
            have e1 : (3 * (S : ℤ)) * (J : ℤ) = 3 * ((S : ℤ) * (J : ℤ)) := by ring
            have e2 : y * (Dj J : ℤ) = (Dj J : ℤ) * y := by ring
            have e3 : 2 * β * (J : ℤ) = 2 * (β * (J : ℤ)) := by ring
            constructor <;> omega
          have e2D : 2 * (Dj J : ℤ) * y = 2 * ((Dj J : ℤ) * y) := by ring
          have hXlo : (Dj J : ℤ) * y ≤ X := by omega
          have hXhi : X ≤ 3 * ((Dj J : ℤ) * y) := by omega
          have hDy0 : 0 ≤ (Dj J : ℤ) * y := mul_nonneg (Int.natCast_nonneg _) (le_trans (by positivity) hyY)
          have hX0 : 0 ≤ X := le_trans hDy0 hXlo
          obtain ⟨Xn, hXn⟩ := Int.eq_ofNat_of_zero_le hX0
          have hQ := hQpos J hJ1
          have hQdef : Qj J = 4 * (Dj J : ℤ) * ((J : ℤ) ^ 2 + 2 * γ * (J : ℤ) + ((z : ℤ) - v))
              - (2 * β * (J : ℤ) - u) ^ 2 := by rw [hQj]
          have hsq : (2 * (Dj J : ℤ) * (n : ℤ)) ^ 2 = (Dj J : ℤ) * X ^ 2 + (Dj J : ℤ) * Qj J := by
            have e1 : (2 * (Dj J : ℤ) * (n : ℤ)) ^ 2 = 4 * (Dj J : ℤ) ^ 2 * (n : ℤ) ^ 2 := by ring
            rw [e1, hnz, hQdef, hX]
            ring
          have hsqN : (2 * Dj J * n) ^ 2 = Dj J * Xn ^ 2 + Cj J := by
            have hCz : ((Cj J : ℕ) : ℤ) = (Dj J : ℤ) * Qj J := by
              rw [hCj]
              dsimp only
              rw [Nat.cast_mul, Int.toNat_of_nonneg (le_trans zero_le_one hQ)]
            have : ((2 * Dj J * n : ℕ) : ℤ) ^ 2 = ((Dj J * Xn ^ 2 + Cj J : ℕ) : ℤ) := by
              rw [Nat.cast_add, Nat.cast_mul (Dj J), Nat.cast_pow Xn, hCz,
                show (Xn : ℤ) = X from hXn.symm]
              push_cast
              exact hsq
            exact_mod_cast this
          -- `j k^2 ≤ 4 n^2`
          have h4n : (Dj J : ℤ) * y ^ 2 ≤ 4 * (n : ℤ) ^ 2 := by
            have h6 : ((Dj J : ℤ) * y) ^ 2 ≤ X ^ 2 := pow_le_pow_left₀ hDy0 hXlo 2
            have h7 : (Dj J : ℤ) * X ^ 2 ≤ (2 * (Dj J : ℤ) * (n : ℤ)) ^ 2 := by
              rw [hsq]
              exact le_add_of_nonneg_right (mul_nonneg (Int.natCast_nonneg _) (by omega))
            have hDpos : (0 : ℤ) < (Dj J : ℤ) := lt_of_lt_of_le (by omega) hDz
            have h8 : (Dj J : ℤ) ^ 2 * ((Dj J : ℤ) * y ^ 2) ≤ (Dj J : ℤ) ^ 2 * (4 * (n : ℤ) ^ 2) := by
              have e1 : (Dj J : ℤ) ^ 2 * ((Dj J : ℤ) * y ^ 2) = (Dj J : ℤ) * ((Dj J : ℤ) * y) ^ 2 := by ring
              have e2 : (Dj J : ℤ) ^ 2 * (4 * (n : ℤ) ^ 2) = (2 * (Dj J : ℤ) * (n : ℤ)) ^ 2 := by ring
              rw [e1, e2]
              exact le_trans (mul_le_mul_of_nonneg_left h6 (Int.natCast_nonneg _)) h7
            exact le_of_mul_le_mul_left h8 (pow_pos hDpos 2)
          have hJn : J * (k + 1) ^ 2 ≤ 4 * n ^ 2 := by
            have h6 : (J : ℤ) * y ^ 2 ≤ 4 * (n : ℤ) ^ 2 :=
              le_trans (mul_le_mul_of_nonneg_right hDz (sq_nonneg y)) h4n
            rw [hy] at h6
            exact_mod_cast h6
          have ht15 : 0 < t ^ 15 := Nat.pow_pos ht1
          have hkn : k + 1 ≤ 2 * n := by
            refine (Nat.pow_le_pow_iff_left two_ne_zero).1 ?_
            refine le_trans (Nat.le_mul_of_pos_left _ hJ1) (le_trans hJn (le_of_eq ?_))
            ring
          obtain ⟨q, hq⟩ : ∃ q, q = (k + 1) / t ^ 15 := ⟨_, rfl⟩
          have hq1 : 1 ≤ q := by
            rw [hq]
            exact (Nat.le_div_iff_mul_le ht15).2 (by omega)
          obtain ⟨r, hr⟩ : ∃ r, r = Nat.log 2 q := ⟨_, rfl⟩
          have hr1 : 2 ^ r ≤ q := hr ▸ Nat.pow_log_le_self 2 (by omega)
          have hr2 : q < 2 ^ (r + 1) := hr ▸ Nat.lt_pow_succ_log_self (by norm_num) q
          have e16 : t ^ 16 = t * t ^ 15 := by rw [← pow_succ']
          have h2t : 2 ≤ t := by omega
          have hqt : q < 2 * t + 1 := by
            rw [hq]
            refine (Nat.div_lt_iff_lt_mul ht15).2 ?_
            have e1 : (2 * t + 1) * t ^ 15 = 2 * (t * t ^ 15) + t ^ 15 := by ring
            omega
          have hrt : r < t := by
            have h6 : 2 ^ r ≤ 2 * t := le_trans hr1 (by omega)
            by_contra hcon
            have h7 : 2 ^ t ≤ 2 * t := le_trans (Nat.pow_le_pow_right (by norm_num) (not_lt.1 hcon)) h6
            have h8 : ∀ s : ℕ, 3 ≤ s → 2 * s < 2 ^ s := by
              intro s hs
              induction s, hs using Nat.le_induction with
              | base => norm_num
              | succ s _ ih =>
                rw [pow_succ]
                omega
            have := h8 t (by omega)
            omega
          have hklo : 2 ^ r * t ^ 15 ≤ k + 1 := by
            refine le_trans (Nat.mul_le_mul_right _ hr1) ?_
            rw [hq]
            exact Nat.div_mul_le_self _ _
          have hkhi : k + 1 < 2 * (2 ^ r * t ^ 15) := by
            have h6 : (k + 1) / t ^ 15 < 2 ^ (r + 1) := hq ▸ hr2
            have h7 := (Nat.div_lt_iff_lt_mul ht15).1 h6
            have e7 : 2 ^ (r + 1) * t ^ 15 = 2 * (2 ^ r * t ^ 15) := by ring
            omega
          have hJt : J ≤ 4 * t ^ 2 := by
            have h6 : J * (t ^ 15) ^ 2 ≤ J * (k + 1) ^ 2 :=
              Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) 2)
            have h7 : n ^ 2 ≤ (t ^ 16) ^ 2 := Nat.pow_le_pow_left hnI'.2 2
            have h8 : J * (t ^ 15) ^ 2 ≤ (4 * t ^ 2) * (t ^ 15) ^ 2 := by
              have e9 : 4 * (t ^ 16) ^ 2 = (4 * t ^ 2) * (t ^ 15) ^ 2 := by ring
              omega
            exact Nat.le_of_mul_le_mul_right h8 (Nat.pow_pos ht15)
          -- the three dyadic bands of `X`
          obtain ⟨B, hB⟩ : ∃ B, B = Dj J * (2 ^ r * t ^ 15) := ⟨_, rfl⟩
          have hXlo' : B ≤ Xn := by
            have h6 : Dj J * (k + 1) ≤ Xn := by
              have h7 : (Dj J : ℤ) * y ≤ (Xn : ℤ) := le_trans hXlo (le_of_eq hXn)
              rw [hy] at h7
              exact_mod_cast h7
            rw [hB]
            exact le_trans (Nat.mul_le_mul_left _ hklo) h6
          have hXhi' : Xn < 8 * B := by
            have h6 : Xn ≤ 3 * (Dj J * (k + 1)) := by
              have h7 : (Xn : ℤ) ≤ 3 * ((Dj J : ℤ) * y) := le_trans (le_of_eq hXn.symm) hXhi
              rw [hy] at h7
              exact_mod_cast h7
            have hDpos : 0 < Dj J := lt_of_lt_of_le hJ1 hDJ1
            have h8 : Dj J * (k + 1) < Dj J * (2 * (2 ^ r * t ^ 15)) := Nat.mul_lt_mul_of_pos_left hkhi hDpos
            have e1 : Dj J * (2 * (2 ^ r * t ^ 15)) = 2 * B := by rw [hB]; ring
            omega
          have hband : ∃ i, i < 3 ∧ 2 ^ i * B ≤ Xn ∧ Xn < 2 * (2 ^ i * B) := by
            rcases lt_or_ge Xn (2 * B) with h | h
            · exact ⟨0, by norm_num, by simpa using hXlo', by simpa using h⟩
            rcases lt_or_ge Xn (4 * B) with h' | h'
            · exact ⟨1, by norm_num, by simpa using h, by rw [pow_one]; omega⟩
            · refine ⟨2, by norm_num, ?_, ?_⟩
              · norm_num
                omega
              · norm_num
                omega
          obtain ⟨i, hi, hlo, hhi⟩ := hband
          rw [hB] at hlo hhi
          refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨r, Finset.mem_range.2 hrt,
            Finset.mem_biUnion.2 ⟨J, Finset.mem_Icc.2 ⟨hJ1, hJt⟩,
              Finset.mem_biUnion.2 ⟨i, Finset.mem_range.2 hi, Finset.mem_image.2 ⟨Xn, ?_, ?_⟩⟩⟩⟩)
          · simp only [Finset.mem_filter, Finset.mem_Ico]
            exact ⟨⟨hlo, hhi⟩, 2 * Dj J * n, hsqN⟩
          · rw [← hsqN, Nat.sqrt_eq']
            exact Nat.mul_div_cancel_left n (Nat.mul_pos (by norm_num) (lt_of_lt_of_le hJ1 hDJ1))
      have hE1 : E1.card ≤ t ^ 15 * T := by
        refine Finset.card_biUnion_le.trans ?_
        have : ∀ k ∈ Finset.range (t ^ 15), ((Finset.Icc 1 (t ^ 16)).filter
            fun n => ∃ m, n < m ∧ m ^ 2 = n ^ 2 + (L k - z)).card ≤ T := by
          intro k hkk
          refine (card_sqdiff_le (t ^ 16) (L k - z)).trans ?_
          rw [hT]
          exact Finset.le_sup (f := fun p : ℕ × ℕ => (L p.1 - p.2).divisors.card)
            (Finset.mem_product.2 ⟨hkk, hz⟩ : (k, z) ∈ Finset.range (t ^ 15) ×ˢ Finset.Icc 1 Z)
        simpa using Finset.sum_le_card_nsmul (Finset.range (t ^ 15)) _ T this
      have hE2 : E2.card ≤ t ^ 15 * c1 := by
        have hj : ∀ r ∈ Finset.range t, ∀ j ∈ Finset.Icc 1 (4 * t ^ 2),
            ((Finset.range 3).biUnion fun i =>
              ((Finset.Ico (2 ^ i * (Dj j * (2 ^ r * t ^ 15))) (2 * (2 ^ i * (Dj j * (2 ^ r * t ^ 15))))).filter
                fun y => ∃ x, x ^ 2 = Dj j * y ^ 2 + Cj j).image
                  fun y => Nat.sqrt (Dj j * y ^ 2 + Cj j) / (2 * Dj j)).card ≤ 3 * (4 * (c0 * (256 * t ^ 8)) + 2) := by
          intro r _ j hj
          have hj' := Finset.mem_Icc.1 hj
          have hDpos : 0 < Dj j := lt_of_lt_of_le hj'.1 (hDge j hj'.1).1
          have hCb : Cj j ≤ c0 * (256 * t ^ 8) := by
            refine (hCle j hj'.1).trans (Nat.mul_le_mul_left _ ?_)
            have h1 := Nat.pow_le_pow_left hj'.2 4
            have e : (4 * t ^ 2) ^ 4 = 256 * t ^ 8 := by ring
            omega
          have hi : ∀ i ∈ Finset.range 3,
              (((Finset.Ico (2 ^ i * (Dj j * (2 ^ r * t ^ 15))) (2 * (2 ^ i * (Dj j * (2 ^ r * t ^ 15))))).filter
                fun y => ∃ x, x ^ 2 = Dj j * y ^ 2 + Cj j).image
                  fun y => Nat.sqrt (Dj j * y ^ 2 + Cj j) / (2 * Dj j)).card ≤ 4 * (c0 * (256 * t ^ 8)) + 2 := by
            intro i _
            have hconic : ((Finset.Ico (2 ^ i * (Dj j * (2 ^ r * t ^ 15)))
                (2 * (2 ^ i * (Dj j * (2 ^ r * t ^ 15))))).filter
                  fun y => ∃ x, x ^ 2 = Dj j * y ^ 2 + Cj j).card ≤ 4 * Cj j + 2 := by
              have := card_conic_le (Dj j) (Cj j) (2 ^ i * (Dj j * (2 ^ r * t ^ 15))) hDpos (hCpos j hj'.1)
                (Nat.mul_pos (Nat.pow_pos (by norm_num))
                  (Nat.mul_pos hDpos (Nat.mul_pos (Nat.pow_pos (by norm_num)) (Nat.pow_pos ht1))))
              convert this
            refine Finset.card_image_le.trans (hconic.trans ?_)
            omega
          refine Finset.card_biUnion_le.trans ?_
          have := Finset.sum_le_card_nsmul (Finset.range 3) _ _ hi
          simpa using this
        have hr : ∀ r ∈ Finset.range t, ((Finset.Icc 1 (4 * t ^ 2)).biUnion fun j =>
            (Finset.range 3).biUnion fun i =>
              ((Finset.Ico (2 ^ i * (Dj j * (2 ^ r * t ^ 15))) (2 * (2 ^ i * (Dj j * (2 ^ r * t ^ 15))))).filter
                fun y => ∃ x, x ^ 2 = Dj j * y ^ 2 + Cj j).image
                  fun y => Nat.sqrt (Dj j * y ^ 2 + Cj j) / (2 * Dj j)).card
            ≤ (4 * t ^ 2) * (3 * (4 * (c0 * (256 * t ^ 8)) + 2)) := by
          intro r hrr
          refine Finset.card_biUnion_le.trans ?_
          simpa using Finset.sum_le_card_nsmul (Finset.Icc 1 (4 * t ^ 2)) _ _ (hj r hrr)
        refine Finset.card_biUnion_le.trans ?_
        have := Finset.sum_le_card_nsmul (Finset.range t) _ _ hr
        refine this.trans ?_
        rw [Finset.card_range, smul_eq_mul]
        have h1 : 4 * (c0 * (256 * t ^ 8)) + 2 ≤ (c0 * 256 * 4 + 2) * t ^ 8 := by
          have : 1 ≤ t ^ 8 := Nat.one_le_pow _ _ ht1
          have e : (c0 * 256 * 4 + 2) * t ^ 8 = 4 * (c0 * (256 * t ^ 8)) + 2 * t ^ 8 := by ring
          omega
        have h2 : 12 * (c0 * 256 * 4 + 2) ≤ c1 := by
          rw [hc1]
          omega
        calc t * (4 * t ^ 2 * (3 * (4 * (c0 * (256 * t ^ 8)) + 2)))
            ≤ t * (4 * t ^ 2 * (3 * ((c0 * 256 * 4 + 2) * t ^ 8))) :=
              Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ h1))
          _ = t ^ 11 * (12 * (c0 * 256 * 4 + 2)) := by ring
          _ ≤ t ^ 15 * c1 := Nat.mul_le_mul (Nat.pow_le_pow_right ht1 (by norm_num)) h2
      exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (add_le_add hE1 hE2))
    have hsum := Finset.sum_le_card_nsmul (Finset.Icc 1 Z) _ _ hper
    rw [Nat.card_Icc, smul_eq_mul, Nat.add_sub_cancel] at hsum
    refine hsum.trans ?_
    have h1 : Z * (T + c1) ≤ t := by
      have h2 : 2 * Z * c1 ≤ t := by omega
      have e : 2 * (Z * (T + c1)) = 2 * Z * T + 2 * Z * c1 := by ring
      omega
    calc Z * (t ^ 15 * T + t ^ 15 * c1) = t ^ 15 * (Z * (T + c1)) := by ring
      _ ≤ t ^ 15 * t := Nat.mul_le_mul_left _ h1
      _ = 1 * t ^ 16 := by rw [one_mul, ← pow_succ]
  refine rig_of_classes L hL (dyadic_of_square_distance L hlow hup) 1 fun h => ?_
  obtain ⟨p0, hp0⟩ := finite_incidence (fun z n => z0 ≤ z ∧ DensBad L z n) 1 hbudget
  refine ⟨p0 + z0 + 1, fun _ => 0, fun P hP' _ _ N0 => ?_⟩
  have hF : ∀ z ∈ (P ×ˢ Finset.Icc 1 h).image (fun q => q.1 + q.2), p0 < z := by
    intro z hz
    obtain ⟨q, hq, rfl⟩ := Finset.mem_image.1 hz
    obtain ⟨hq1, hq2⟩ := Finset.mem_product.1 hq
    have := hP' q.1 hq1
    have := (Finset.mem_Icc.1 hq2).1
    omega
  obtain ⟨n, hn, hgood⟩ := hp0 _ hF (N0 + 1)
  refine ⟨n - 1, by omega, fun p hp k m q hnm heq hlo hhi => ?_⟩
  have hn1 : n - 1 + 1 = n := by omega
  rw [hn1] at heq
  have hmem : p + (L k - q) ∈ (P ×ˢ Finset.Icc 1 h).image (fun q => q.1 + q.2) :=
    Finset.mem_image.2 ⟨(p, L k - q), Finset.mem_product.2 ⟨hp, Finset.mem_Icc.2 ⟨by omega, by omega⟩⟩, rfl⟩
  refine hgood _ hmem ⟨?_, k, m + 1, by omega, by omega⟩
  have := hP' p hp
  omega

/-- `L_k = k^4 + k` is rigid and `L_k = k^4 - k` is not (the polynomial is evaluated at `k + 1`;
the second sequence starts at `k + 2`, so that it is strictly increasing). -/
theorem rig_quartic_linear : Rig (dyseq fun k => (k + 1) ^ 4 + (k + 1)) := by
  have hmono : StrictMono (fun k : ℕ => (k + 1) ^ 4 + (k + 1)) := fun x y h =>
    Nat.add_lt_add (Nat.pow_lt_pow_left (by omega) (by norm_num)) (by omega)
  refine (rig_iff_quartic_general _ hmono 1 le_rfl 0 0 0 1 0 le_rfl (by norm_num) 0 (fun k _ => ?_)).2
    (Or.inr ⟨rfl, by norm_num⟩)
  push_cast
  ring

end Three
end PVG
