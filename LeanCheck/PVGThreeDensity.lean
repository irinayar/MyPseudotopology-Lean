import LeanCheck.PVGThreeBaire
import LeanCheck.PVGThreeUpperGap

/-!
# PVGthree: rigidity from a count of the distances to the next square

* `finite_incidence`: a counting lemma. If, along arbitrarily large `N`, there are at most `C N` bad pairs
  `(z, n)` with `z ≤ Z` and `N / 2 < n ≤ N`, then every finite set of large `z` is good for arbitrarily large `n`.
  It replaces the diagonal subsequence of the first hand proof.
* `rig_of_density`: if `L_k` grows faster than `k^4` by a power, the distances from `L_k` to the squares below
  and above tend to infinity, and at most `B N` indices have `(c_k+1)^2 - L_k ≤ N^2` for arbitrarily large `N`,
  then `δ_k = 2^(-L_k)` is rigid.
* `rig_iff_of_square_gap`: the case `(c_k+1)^2 - L_k ≥ c k^2`.

The growth `L_k ≥ c k^α` with `α > 4` is written as `(k+1)^(4s+1) ≤ C L_k^s` with integers `s ≥ 1` and `C`.
Sequences are indexed from `0`; `sT n = 2^((n+1)^2)`.
-/

open Filter Topology Set
open scoped Pointwise

namespace PVG
namespace Three
open Two Q95 Lac

/-! ## The counting lemma -/

lemma finite_incidence (R : ℕ → ℕ → Prop) [∀ z n, Decidable (R z n)] (C : ℕ)
    (h : ∀ Z N0 : ℕ, ∃ N, N0 ≤ N ∧ 1 ≤ N ∧
      ∑ z ∈ Finset.Icc 1 Z, ((Finset.Ioc (N / 2) N).filter (R z)).card ≤ C * N) :
    ∃ p0 : ℕ, ∀ F : Finset ℕ, (∀ z ∈ F, p0 < z) → ∀ N0 : ℕ, ∃ n, N0 ≤ n ∧ ∀ z ∈ F, ¬ R z n := by
  by_contra hc
  push Not at hc
  choose F hF T hT using hc
  let b : ℕ → ℕ := fun i => Nat.rec 0 (fun _ bi => max bi ((F bi).sup id)) i
  have hb : ∀ i, b (i + 1) = max (b i) ((F (b i)).sup id) := fun _ => rfl
  have bmono : Monotone b := monotone_nat_of_le_succ fun i => by
    rw [hb]
    exact le_max_left _ _
  set J := 2 * C + 1 with hJ
  set T0 := (Finset.range J).sup (fun i => T (b i)) with hT0
  obtain ⟨N, hN, hN1, hsum⟩ := h (b J) (2 * T0 + 2)
  have key : ∀ n ∈ Finset.Ioc (N / 2) N, J ≤ ((Finset.Icc 1 (b J)).filter (fun z => R z n)).card := by
    intro n hn
    rw [Finset.mem_Ioc] at hn
    have hx : ∀ i ∈ Finset.range J, ∃ z ∈ F (b i), R z n := by
      intro i hi
      refine hT (b i) n ?_
      have : T (b i) ≤ T0 := Finset.le_sup (f := fun i => T (b i)) hi
      omega
    choose! z hz hR using hx
    have hzb : ∀ i ∈ Finset.range J, b i < z i ∧ z i ≤ b (i + 1) := by
      intro i hi
      refine ⟨hF (b i) (z i) (hz i hi), ?_⟩
      rw [hb]
      exact le_trans (Finset.le_sup (f := id) (hz i hi)) (le_max_right _ _)
    have hcard : (Finset.range J).card ≤ ((Finset.Icc 1 (b J)).filter (fun z => R z n)).card := by
      refine Finset.card_le_card_of_injOn z (fun i hi => ?_) (fun i hi j hj hij => ?_)
      · have hi' : i ∈ Finset.range J := hi
        have h1 := hzb i hi'
        have h2 : b (i + 1) ≤ b J := bmono (Finset.mem_range.1 hi')
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, h1.2.trans h2⟩, hR i hi'⟩
      · have hi' : i ∈ Finset.range J := hi
        have hj' : j ∈ Finset.range J := hj
        rcases lt_trichotomy i j with h | h | h
        · have h1 := (hzb i hi').2
          have h2 := (hzb j hj').1
          have h3 : b (i + 1) ≤ b j := bmono h
          omega
        · exact h
        · have h1 := (hzb j hj').2
          have h2 := (hzb i hi').1
          have h3 : b (j + 1) ≤ b i := bmono h
          omega
    simpa using hcard
  have hdc : ∑ z ∈ Finset.Icc 1 (b J), ((Finset.Ioc (N / 2) N).filter (R z)).card
      = ∑ n ∈ Finset.Ioc (N / 2) N, ((Finset.Icc 1 (b J)).filter (fun z => R z n)).card := by
    simp only [Finset.card_filter]
    exact Finset.sum_comm
  have hlow : (Finset.Ioc (N / 2) N).card * J
      ≤ ∑ n ∈ Finset.Ioc (N / 2) N, ((Finset.Icc 1 (b J)).filter (fun z => R z n)).card := by
    have := Finset.card_nsmul_le_sum (Finset.Ioc (N / 2) N)
      (fun n => ((Finset.Icc 1 (b J)).filter fun z => R z n).card) J key
    simpa using this
  rw [Nat.card_Ioc, ← hdc] at hlow
  have h1 : (N - N / 2) * J ≤ C * N := hlow.trans hsum
  obtain ⟨m, hm⟩ : ∃ m, m = N - N / 2 := ⟨_, rfl⟩
  have h2m : N ≤ 2 * m := by omega
  have hm1 : 1 ≤ m := by omega
  rw [← hm, hJ] at h1
  have h3 : C * N ≤ C * (2 * m) := Nat.mul_le_mul_left C h2m
  nlinarith

/-! ## The number of bad pairs -/

/-- `n` (the shift, counted as in the article) is bad for the position `z`. -/
def DensBad (L : ℕ → ℕ) (z n : ℕ) : Prop := ∃ k M, n < M ∧ M ^ 2 + z = L k + n ^ 2

open Classical in
lemma density_budget (L : ℕ → ℕ) (hL : StrictMono L) (s C : ℕ) (_hs : 1 ≤ s)
    (hC : ∀ k, (k + 1) ^ (4 * s + 1) ≤ C * L k ^ s)
    (hup : Tendsto (fun k => (Nat.sqrt (L k) + 1) ^ 2 - L k) atTop atTop) (B : ℕ)
    (hB : ∀ N0 : ℕ, ∃ N, N0 ≤ N ∧ ∀ T : Finset ℕ,
      (∀ k ∈ T, (Nat.sqrt (L k) + 1) ^ 2 - L k ≤ N ^ 2) → T.card ≤ B * N) :
    ∀ Z N0 : ℕ, ∃ N, N0 ≤ N ∧ 1 ≤ N ∧
      ∑ z ∈ Finset.Icc 1 Z, ((Finset.Ioc (N / 2) N).filter (DensBad L z)).card ≤ (B + 1) * N := by
  intro Z N0
  obtain ⟨a, ha⟩ : ∃ a, a = 4 * s + 1 := ⟨_, rfl⟩
  obtain ⟨C1, hC1, htau⟩ := card_divisors_pow_le (8 * a) (by omega)
  obtain ⟨W, hW⟩ : ∃ W, W = Z ^ (8 * a) * C ^ 8 * C1 := ⟨_, rfl⟩
  obtain ⟨N, hN, hT⟩ := hB (N0 + 2 * Z + 2 + W)
  have hN2 : 2 ≤ N := by omega
  refine ⟨N, by omega, by omega, ?_⟩
  have hLs : ∀ k, L k < (Nat.sqrt (L k) + 1) ^ 2 := fun k => Nat.lt_succ_sqrt' (L k)
  have hsL : ∀ k, Nat.sqrt (L k) ^ 2 ≤ L k := fun k => Nat.sqrt_le' (L k)
  obtain ⟨k1, hk1⟩ := eventually_atTop.1 (hup.eventually_gt_atTop (N ^ 2))
  let T : Finset ℕ := (Finset.range k1).filter (fun k => (Nat.sqrt (L k) + 1) ^ 2 - L k ≤ N ^ 2)
  have hTc : T.card ≤ B * N := hT T (fun k hk => (Finset.mem_filter.1 hk).2)
  let K : Finset ℕ := (Finset.range (N ^ 4)).filter (fun k => L k < N ^ 4 ∧ (k + 1) ^ a ≤ C * N ^ (4 * s))
  let A : ℕ → Finset ℕ := fun z =>
    (Finset.Ioc (N / 2) N).filter (fun n => ∃ k, (Nat.sqrt (L k) + 1) ^ 2 + z = L k + n ^ 2)
  let E : ℕ → Finset ℕ := fun z =>
    K.biUnion (fun k => (Finset.Icc 1 N).filter (fun n => ∃ M, n < M ∧ M ^ 2 = n ^ 2 + (L k - z)))
  have hsplit : ∀ z ∈ Finset.Icc 1 Z, (Finset.Ioc (N / 2) N).filter (DensBad L z) ⊆ A z ∪ E z := by
    intro z hz n hn
    rw [Finset.mem_Icc] at hz
    obtain ⟨hnI, k, M, hnM, he⟩ := Finset.mem_filter.1 hn
    have hnI' := Finset.mem_Ioc.1 hnI
    have hnZ : Z < n := by omega
    have h2 := hsL k
    have h2' := hLs k
    rcases lt_trichotomy M (Nat.sqrt (L k) + 1) with h | h | h
    · exfalso
      have h1 : M ^ 2 ≤ Nat.sqrt (L k) ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h3 : n ≤ n ^ 2 := Nat.le_self_pow two_ne_zero n
      omega
    · refine Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hnI, k, ?_⟩)
      rw [← h]
      exact he
    · have hlt : n ^ 2 < M ^ 2 := Nat.pow_lt_pow_left hnM two_ne_zero
      refine Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨k, ?_,
        Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨by omega, hnI'.2⟩, M, hnM, by omega⟩⟩)
      obtain ⟨c, hc⟩ : ∃ c, c = Nat.sqrt (L k) := ⟨_, rfl⟩
      rw [← hc] at h h2 h2'
      have h1 : (c + 2) ^ 2 ≤ M ^ 2 := Nat.pow_le_pow_left (by omega) 2
      have h3 : (c + 2) ^ 2 = (c + 1) ^ 2 + 2 * c + 3 := by ring
      have h4 : 2 * c < n ^ 2 := by omega
      have h5 : n ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hnI'.2 2
      have h6 : c + 1 ≤ N ^ 2 := by
        have : 4 ≤ N ^ 2 := Nat.pow_le_pow_left hN2 2
        omega
      have h7 : L k < N ^ 4 := by
        have h8 : (c + 1) ^ 2 ≤ (N ^ 2) ^ 2 := Nat.pow_le_pow_left h6 2
        have e : (N ^ 2) ^ 2 = N ^ 4 := by ring
        omega
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 (lt_of_le_of_lt hL.le_apply h7), h7, ?_⟩
      rw [ha]
      refine le_trans (hC k) (Nat.mul_le_mul_left C ?_)
      rw [pow_mul]
      exact Nat.pow_le_pow_left h7.le s
  have hA : ∑ z ∈ Finset.Icc 1 Z, (A z).card ≤ T.card := by
    rw [← Finset.card_sigma]
    have hex : ∀ p ∈ (Finset.Icc 1 Z).sigma A, ∃ k, (Nat.sqrt (L k) + 1) ^ 2 + p.1 = L k + p.2 ^ 2 :=
      fun p hp => (Finset.mem_filter.1 (Finset.mem_sigma.1 hp).2).2
    choose! f hf using hex
    refine Finset.card_le_card_of_injOn f (fun p hp => ?_) (fun p hp q hq hpq => ?_)
    · have hp' : p ∈ (Finset.Icc 1 Z).sigma A := hp
      have h1 := hf p hp'
      have hn := (Finset.mem_sigma.1 hp').2
      have hnI := Finset.mem_Ioc.1 (Finset.mem_filter.1 hn).1
      have h5 : p.2 ^ 2 ≤ N ^ 2 := Nat.pow_le_pow_left hnI.2 2
      have hD : (Nat.sqrt (L (f p)) + 1) ^ 2 - L (f p) ≤ N ^ 2 := by omega
      refine Finset.mem_filter.2 ⟨Finset.mem_range.2 ?_, hD⟩
      by_contra hcon
      exact absurd (hk1 (f p) (not_lt.1 hcon)) (not_lt.2 hD)
    · have hp' : p ∈ (Finset.Icc 1 Z).sigma A := hp
      have hq' : q ∈ (Finset.Icc 1 Z).sigma A := hq
      have h1 := hf p hp'
      have h2 := hf q hq'
      rw [← hpq] at h2
      have hz1 := Finset.mem_Icc.1 (Finset.mem_sigma.1 hp').1
      have hz2 := Finset.mem_Icc.1 (Finset.mem_sigma.1 hq').1
      have hn1 := Finset.mem_Ioc.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hp').2).1
      have hn2 := Finset.mem_Ioc.1 (Finset.mem_filter.1 (Finset.mem_sigma.1 hq').2).1
      have key : p.2 = q.2 := by
        by_contra hne
        rcases Nat.lt_or_gt_of_ne hne with h | h
        · have h3 : (p.2 + 1) ^ 2 ≤ q.2 ^ 2 := Nat.pow_le_pow_left h 2
          have e : (p.2 + 1) ^ 2 = p.2 ^ 2 + 2 * p.2 + 1 := by ring
          omega
        · have h3 : (q.2 + 1) ^ 2 ≤ p.2 ^ 2 := Nat.pow_le_pow_left h 2
          have e : (q.2 + 1) ^ 2 = q.2 ^ 2 + 2 * q.2 + 1 := by ring
          omega
      have key1 : p.1 = q.1 := by
        rw [key] at h1
        omega
      exact Sigma.ext key1 (heq_of_eq key)
  have hE : ∑ z ∈ Finset.Icc 1 Z, (E z).card ≤ N := by
    obtain ⟨t, ht0⟩ : ∃ t, t = (K ×ˢ Finset.Icc 1 Z).sup (fun p => (L p.1 - p.2).divisors.card) := ⟨_, rfl⟩
    have h1 : ∀ z ∈ Finset.Icc 1 Z, (E z).card ≤ K.card * t := by
      intro z hz
      refine Finset.card_biUnion_le.trans ?_
      have : ∀ k ∈ K, ((Finset.Icc 1 N).filter (fun n => ∃ M, n < M ∧ M ^ 2 = n ^ 2 + (L k - z))).card ≤ t := by
        intro k hk
        refine (card_sqdiff_le N (L k - z)).trans ?_
        rw [ht0]
        exact Finset.le_sup (f := fun p : ℕ × ℕ => (L p.1 - p.2).divisors.card)
          (Finset.mem_product.2 ⟨hk, hz⟩ : (k, z) ∈ K ×ˢ Finset.Icc 1 Z)
      simpa using Finset.sum_le_card_nsmul K _ t this
    have h2 : ∑ z ∈ Finset.Icc 1 Z, (E z).card ≤ Z * (K.card * t) := by
      have := Finset.sum_le_card_nsmul (Finset.Icc 1 Z) (fun z => (E z).card) _ h1
      simpa using this
    refine h2.trans ?_
    have ht : t ^ (8 * a) ≤ C1 * N ^ 4 := by
      rcases (K ×ˢ Finset.Icc 1 Z).eq_empty_or_nonempty with he | hne
      · rw [ht0, he, Finset.sup_empty, bot_eq_zero, zero_pow (by omega)]
        exact Nat.zero_le _
      · obtain ⟨p, hp, hpe⟩ := Finset.exists_mem_eq_sup _ hne (fun p => (L p.1 - p.2).divisors.card)
        rw [ht0, hpe]
        rcases Nat.eq_zero_or_pos (L p.1 - p.2) with h0 | h0
        · rw [h0, Nat.divisors_zero, Finset.card_empty, zero_pow (by omega)]
          exact Nat.zero_le _
        · refine (htau _ h0.ne').trans (Nat.mul_le_mul_left C1 ?_)
          have hkK := (Finset.mem_product.1 hp).1
          have h7 : L p.1 < N ^ 4 := (Finset.mem_filter.1 hkK).2.1
          omega
    have hK : K.card ^ a ≤ C * N ^ (4 * s) := by
      rcases K.eq_empty_or_nonempty with he | hne
      · rw [he, Finset.card_empty, zero_pow (by omega)]
        exact Nat.zero_le _
      · have hmax := K.max'_mem hne
        have : K.card ≤ K.max' hne + 1 := by
          have hsub : K ⊆ Finset.range (K.max' hne + 1) := fun x hx =>
            Finset.mem_range.2 (Nat.lt_succ_of_le (K.le_max' x hx))
          simpa using Finset.card_le_card hsub
        exact (Nat.pow_le_pow_left this a).trans (Finset.mem_filter.1 hmax).2.2
    have main : (Z * (K.card * t)) ^ (8 * a) ≤ N ^ (8 * a) := by
      have e1 : (Z * (K.card * t)) ^ (8 * a) = Z ^ (8 * a) * (K.card ^ a) ^ 8 * t ^ (8 * a) := by
        rw [mul_pow, mul_pow, ← pow_mul K.card a 8, mul_comm a 8]
        ring
      have e2 : (C * N ^ (4 * s)) ^ 8 = C ^ 8 * N ^ (32 * s) := by
        rw [mul_pow, ← pow_mul]
        congr 2
        omega
      have e3 : 8 * a = 4 + (32 * s + 4) := by omega
      have hWN : W ≤ N ^ 4 := le_trans (by omega) (Nat.le_self_pow (by norm_num) N)
      calc (Z * (K.card * t)) ^ (8 * a)
          = Z ^ (8 * a) * (K.card ^ a) ^ 8 * t ^ (8 * a) := e1
        _ ≤ Z ^ (8 * a) * (C * N ^ (4 * s)) ^ 8 * (C1 * N ^ 4) :=
            Nat.mul_le_mul (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hK 8)) ht
        _ = W * N ^ (32 * s + 4) := by
            rw [e2, hW, pow_add]
            ring
        _ ≤ N ^ 4 * N ^ (32 * s + 4) := Nat.mul_le_mul_right _ hWN
        _ = N ^ (8 * a) := by rw [← pow_add, ← e3]
    exact (Nat.pow_le_pow_iff_left (by omega : 8 * a ≠ 0)).1 main
  calc ∑ z ∈ Finset.Icc 1 Z, ((Finset.Ioc (N / 2) N).filter (DensBad L z)).card
      ≤ ∑ z ∈ Finset.Icc 1 Z, ((A z).card + (E z).card) :=
        Finset.sum_le_sum fun z hz => (Finset.card_le_card (hsplit z hz)).trans (Finset.card_union_le _ _)
    _ = ∑ z ∈ Finset.Icc 1 Z, (A z).card + ∑ z ∈ Finset.Icc 1 Z, (E z).card := Finset.sum_add_distrib
    _ ≤ T.card + N := add_le_add hA hE
    _ ≤ (B + 1) * N := by
        rw [add_one_mul]
        omega

/-! ## Dyadic coefficients and rigidity -/

/-- If the distances from `L_k` to the squares tend to infinity, every dyadic rational is a coefficient. -/
lemma dyadic_of_square_distance (L : ℕ → ℕ)
    (hlow : Tendsto (fun k => L k - Nat.sqrt (L k) ^ 2) atTop atTop)
    (hup : Tendsto (fun k => (Nat.sqrt (L k) + 1) ^ 2 - L k) atTop atTop) :
    ∀ z j : ℕ, InA (dyseq L) sT ((z : ℝ) / 2 ^ j) := by
  intro z j ε hε
  have h1 : Tendsto (fun v : ℕ => (z : ℝ) * ((2 : ℝ)⁻¹) ^ v) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).const_mul (z : ℝ)
    rwa [mul_zero] at this
  obtain ⟨v, hv⟩ := eventually_atTop.1 (h1.eventually_le_const hε)
  filter_upwards [hlow.eventually_ge_atTop v, hup.eventually_gt_atTop j] with k hk1 hk2
  intro s
  have hsm : sT s = (2 : ℝ) ^ ((s + 1) ^ 2) := rfl
  have e1 : (z : ℝ) / 2 ^ j * dyseq L k * sT s = (z : ℝ) * 2 ^ ((s + 1) ^ 2) / 2 ^ (j + L k) := by
    rw [hsm, pow_add]
    unfold dyseq
    field_simp
  rw [e1]
  rcases le_or_gt (j + L k) ((s + 1) ^ 2) with hle | hlt
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hle
    have e2 : (z : ℝ) * 2 ^ ((s + 1) ^ 2) / 2 ^ (j + L k) = (((z : ℤ) * 2 ^ d : ℤ) : ℝ) := by
      rw [hd, pow_add]
      push_cast
      field_simp
    rw [e2, dint_intZ]
    exact hε.le
  · have hgap : (s + 1) ^ 2 + v ≤ j + L k := by
      have h2 := Nat.sqrt_le' (L k)
      have h3 := Nat.lt_succ_sqrt' (L k)
      rw [Nat.succ_eq_add_one] at h3
      rcases le_or_gt (s + 1) (Nat.sqrt (L k)) with h | h
      · have h4 := Nat.pow_le_pow_left h 2
        omega
      · have h4 : (Nat.sqrt (L k) + 1) ^ 2 ≤ (s + 1) ^ 2 := Nat.pow_le_pow_left h 2
        omega
    obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hgap
    have e3 : (z : ℝ) * 2 ^ ((s + 1) ^ 2) / 2 ^ (j + L k) = (z : ℝ) * ((2 : ℝ)⁻¹) ^ (v + g) := by
      rw [hg, add_assoc, pow_add, inv_pow]
      field_simp
    rw [e3]
    refine (dint_le_abs _).trans ?_
    rw [abs_of_nonneg (by positivity)]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) (hv v le_rfl)
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)

/-- **Rigidity from a count** (Theorem 4.24 of PVGthree). -/
theorem rig_of_density (L : ℕ → ℕ) (hL : StrictMono L) (s C : ℕ) (hs : 1 ≤ s)
    (hC : ∀ k, (k + 1) ^ (4 * s + 1) ≤ C * L k ^ s)
    (hlow : Tendsto (fun k => L k - Nat.sqrt (L k) ^ 2) atTop atTop)
    (hup : Tendsto (fun k => (Nat.sqrt (L k) + 1) ^ 2 - L k) atTop atTop) (B : ℕ)
    (hB : ∀ N0 : ℕ, ∃ N, N0 ≤ N ∧ ∀ T : Finset ℕ,
      (∀ k ∈ T, (Nat.sqrt (L k) + 1) ^ 2 - L k ≤ N ^ 2) → T.card ≤ B * N) :
    Rig (dyseq L) := by
  classical
  refine rig_of_classes L hL (dyadic_of_square_distance L hlow hup) 1 fun h => ?_
  obtain ⟨p0, hp0⟩ := finite_incidence (DensBad L) (B + 1) (density_budget L hL s C hs hC hup B hB)
  refine ⟨p0 + 1, fun _ => 0, fun P hP _ _ N0 => ?_⟩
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
  exact hgood _ hmem ⟨k, m + 1, by omega, by omega⟩

/-- **The case of a quadratic distance to the next square** (Corollary 4.25 of PVGthree). -/
theorem rig_iff_of_square_gap (L : ℕ → ℕ) (hL : StrictMono L) (s C C2 : ℕ) (hs : 1 ≤ s)
    (hC : ∀ k, (k + 1) ^ (4 * s + 1) ≤ C * L k ^ s)
    (hD : ∀ k, (k + 1) ^ 2 ≤ C2 * ((Nat.sqrt (L k) + 1) ^ 2 - L k)) :
    (Rig (dyseq L) ↔ Tendsto (fun k => L k - Nat.sqrt (L k) ^ 2) atTop atTop) ∧
      (Rig (dyseq L) ↔ ¬ Set.Countable {a | InA (dyseq L) sT a}) := by
  have hC2 : 1 ≤ C2 := by
    rcases Nat.eq_zero_or_pos C2 with h | h
    · have := hD 0
      rw [h] at this
      simp at this
    · exact h
  have hup : Tendsto (fun k => (Nat.sqrt (L k) + 1) ^ 2 - L k) atTop atTop := by
    refine tendsto_atTop.2 fun b => eventually_atTop.2 ⟨C2 * b, fun k hk => ?_⟩
    by_contra hcon
    have h1 : C2 * ((Nat.sqrt (L k) + 1) ^ 2 - L k) ≤ C2 * b := Nat.mul_le_mul_left _ (not_le.1 hcon).le
    have h2 : k + 1 ≤ (k + 1) ^ 2 := Nat.le_self_pow two_ne_zero _
    have h3 := hD k
    omega
  have hB : ∀ N0 : ℕ, ∃ N, N0 ≤ N ∧ ∀ T : Finset ℕ,
      (∀ k ∈ T, (Nat.sqrt (L k) + 1) ^ 2 - L k ≤ N ^ 2) → T.card ≤ C2 * N := by
    refine fun N0 => ⟨N0, le_rfl, fun T hT => ?_⟩
    have hsub : T ⊆ Finset.range (C2 * N0) := by
      intro k hk
      have h1 : (k + 1) ^ 2 ≤ (C2 * N0) ^ 2 := by
        refine (hD k).trans ((Nat.mul_le_mul_left C2 (hT k hk)).trans ?_)
        rw [mul_pow]
        exact Nat.mul_le_mul_right _ (Nat.le_self_pow two_ne_zero C2)
      have h2 : k + 1 ≤ C2 * N0 := (Nat.pow_le_pow_iff_left two_ne_zero).1 h1
      exact Finset.mem_range.2 (by omega)
    simpa using Finset.card_le_card hsub
  have h4 : ∀ k, k ^ 4 ≤ C * L k := by
    intro k
    have hC1 : 1 ≤ C := by
      rcases Nat.eq_zero_or_pos C with h | h
      · have := hC 0
        rw [h] at this
        simp at this
      · exact h
    have h1 : ((k + 1) ^ 4) ^ s ≤ (C * L k) ^ s := by
      rw [← pow_mul, mul_pow]
      refine (Nat.pow_le_pow_right (Nat.succ_pos k) (Nat.le_succ (4 * s))).trans ((hC k).trans ?_)
      exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) C)
    have h2 : (k + 1) ^ 4 ≤ C * L k := (Nat.pow_le_pow_iff_left (by omega : s ≠ 0)).1 h1
    exact (Nat.pow_le_pow_left (Nat.le_succ k) 4).trans h2
  have hgaps := gaps_unbounded_of_pow L C h4
  have hiff : Rig (dyseq L) ↔ Tendsto (fun k => L k - Nat.sqrt (L k) ^ 2) atTop atTop := by
    refine ⟨fun hrig => ?_, fun hlow => rig_of_density L hL s C hs hC hlow hup C2 hB⟩
    by_contra h
    obtain ⟨j, hj⟩ := shifted_squares_of_not_tendsto L h
    exact not_rig_of_infinite_shifted_squares L hL hgaps j hj hrig
  refine ⟨hiff, fun hrig hc => ?_, fun hu => ?_⟩
  · obtain ⟨G, hG⟩ := (rig_iff_bounded_of_countable L hL hc).1 hrig
    obtain ⟨k, hk⟩ := hgaps (G + 1)
    have := hG k
    omega
  · refine hiff.2 ?_
    by_contra h
    exact hu (countable_of_not_tendsto L hL h)

/-! ## The assumptions can hold -/

lemma pow_five_le_four_pow : ∀ k : ℕ, (k + 1) ^ 5 ≤ 256 * 4 ^ k := by
  intro k
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases lt_or_ge k 3 with h | h
    · interval_cases k <;> norm_num
    · have h1 : (4 * (k + 2)) ^ 5 ≤ (5 * (k + 1)) ^ 5 := Nat.pow_le_pow_left (by omega) 5
      rw [mul_pow, mul_pow] at h1
      have h2 : (k + 1 + 1) ^ 5 ≤ 4 * (k + 1) ^ 5 := by
        have e : k + 1 + 1 = k + 2 := rfl
        rw [e]
        omega
      calc (k + 1 + 1) ^ 5 ≤ 4 * (k + 1) ^ 5 := h2
        _ ≤ 4 * (256 * 4 ^ k) := Nat.mul_le_mul_left 4 ih
        _ = 256 * 4 ^ (k + 1) := by ring

/-- The example of PVGthree after Corollary 4.25: `L_k = m_k^2 - (k+1)^2 + 1` with `m_k = 2^(k+4)`
(here indexed from `0`). -/
def exL (k : ℕ) : ℕ := (2 ^ (k + 5)) ^ 2 - (k + 2) ^ 2 + 1

theorem rig_exL : Rig (dyseq exL) := by
  have h32 : ∀ k : ℕ, 32 ≤ 2 ^ (k + 5) := fun k =>
    calc (32 : ℕ) = 2 ^ 5 := rfl
      _ ≤ 2 ^ (k + 5) := Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : 5 ≤ k + 5)
  have hsmall : ∀ k : ℕ, (k + 2) ^ 2 ≤ 2 ^ (k + 5) := by
    intro k
    induction k with
    | zero => norm_num
    | succ k ih =>
      have e : 2 ^ (k + 1 + 5) = 2 * 2 ^ (k + 5) := by ring
      rcases Nat.eq_zero_or_pos k with h | h
      · subst h
        norm_num
      · have h1 : (k + 1 + 2) ^ 2 ≤ 2 * (k + 2) ^ 2 := by nlinarith
        omega
  have hbounds : ∀ k, (2 ^ (k + 5) - 1) ^ 2 ≤ exL k ∧ exL k < (2 ^ (k + 5)) ^ 2 ∧
      (2 ^ (k + 5)) ^ 2 - exL k = (k + 2) ^ 2 - 1 := by
    intro k
    unfold exL
    obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ (k + 5) := ⟨_, rfl⟩
    rw [← hm]
    have h1 := hsmall k
    rw [← hm] at h1
    have h2 : 4 ≤ (k + 2) ^ 2 := Nat.pow_le_pow_left (by omega : 2 ≤ k + 2) 2
    have h3 : 32 ≤ m := by
      rw [hm]
      exact h32 k
    obtain ⟨c, hc⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
    have e : m ^ 2 = c ^ 2 + 2 * c + 1 := by rw [hc]; ring
    have h4 : c ^ 2 = (m - 1) ^ 2 := by rw [hc, Nat.add_sub_cancel]
    have h5 : 32 * m ≤ m ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_right m h3
    omega
  have hsqrt : ∀ k, Nat.sqrt (exL k) + 1 = 2 ^ (k + 5) := by
    intro k
    have h1 : 1 ≤ 2 ^ (k + 5) := Nat.one_le_two_pow
    have h2 : Nat.sqrt (exL k) = 2 ^ (k + 5) - 1 := by
      refine (Nat.eq_sqrt'.2 ⟨(hbounds k).1, ?_⟩).symm
      rw [Nat.sub_add_cancel h1]
      exact (hbounds k).2.1
    omega
  have hmono : StrictMono exL := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have h1 := (hbounds k).2.1
    have h2 := (hbounds (k + 1)).1
    have h3 : 2 ^ (k + 5) ≤ 2 ^ (k + 1 + 5) - 1 := by
      have e : 2 ^ (k + 1 + 5) = 2 * 2 ^ (k + 5) := by ring
      have : 1 ≤ 2 ^ (k + 5) := Nat.one_le_two_pow
      omega
    exact lt_of_lt_of_le h1 (le_trans (Nat.pow_le_pow_left h3 2) h2)
  have hD : ∀ k, (k + 1) ^ 2 ≤ 1 * ((Nat.sqrt (exL k) + 1) ^ 2 - exL k) := by
    intro k
    rw [one_mul, hsqrt, (hbounds k).2.2]
    have : (k + 2) ^ 2 = (k + 1) ^ 2 + 2 * k + 3 := by ring
    omega
  have hC : ∀ k, (k + 1) ^ (4 * 1 + 1) ≤ 256 * exL k ^ 1 := by
    intro k
    rw [pow_one]
    refine (pow_five_le_four_pow k).trans (Nat.mul_le_mul_left 256 ?_)
    have h1 : 2 ^ k ≤ 2 ^ (k + 5) - 1 := by
      have e : 2 ^ (k + 5) = 32 * 2 ^ k := by rw [pow_add]; ring
      have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    have e : 4 ^ k = (2 ^ k) ^ 2 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [e]
    exact (Nat.pow_le_pow_left h1 2).trans (hbounds k).1
  have h := rig_iff_of_square_gap exL hmono 1 256 1 le_rfl hC hD
  refine h.1.2 (tendsto_atTop.2 fun b => eventually_atTop.2 ⟨b, fun k hk => ?_⟩)
  rw [show Nat.sqrt (exL k) = 2 ^ (k + 5) - 1 by have := hsqrt k; omega]
  have h1 := (hbounds k).2
  have h2 := hsmall k
  obtain ⟨m, hm⟩ : ∃ m, m = 2 ^ (k + 5) := ⟨_, rfl⟩
  rw [← hm] at h1 h2 ⊢
  have h3 : k < m := by
    rw [hm]
    exact lt_of_lt_of_le Nat.lt_two_pow_self
      (Nat.pow_le_pow_right (by norm_num : 0 < 2) (by omega : k ≤ k + 5))
  have h4 : 32 ≤ m := by
    rw [hm]
    exact h32 k
  obtain ⟨c, hc⟩ : ∃ c, m = c + 1 := ⟨m - 1, by omega⟩
  have e : m ^ 2 = c ^ 2 + 2 * c + 1 := by rw [hc]; ring
  have hsub : m - 1 = c := by omega
  try simp only [hsub]
  omega

end Three
end PVG
