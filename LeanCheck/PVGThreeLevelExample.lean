import LeanCheck.PVGThreeThreshold
import LeanCheck.PVGThreeLevelExampleData

/-!
# PVGthree: the shifted construction in Theorem 4.22

Positive construction indices match the manuscript. `Choices` encodes any admissible
pair enumeration and square heights; it contains no mathematical conclusions.
-/

open Filter Topology Set

namespace PVG
namespace Three
open Two Q95 Lac
namespace LevelExample

variable [S0 : Md] [C0 : Choices]

lemma spec (k : ℕ) : r (I k) < nn k ∧ nn k ^ 2 + rho k = D k + Mx (I k) ∧ e k = D k ^ 2 + I k := by
  have h := Choices.above k
  change r (I k) < nn k at h
  have h1 := D_ge h
  refine ⟨h, ?_, rfl⟩
  change nn k ^ 2 + rho k = (nn k ^ 2 - Mx (I k) + rho k) + Mx (I k)
  omega

lemma kept (k : ℕ) : nn k % Md.nu (I k) ≠ Md.omitted (I k) := Choices.kept k

lemma rho_le (k : ℕ) : rho k ≤ I k := by
  have h := Nat.mod_lt (nn k) (show 0 < Md.nu (I k) by have := Md.two (I k); omega)
  have h1 := Md.small (I k) (Choices.positive k)
  dsimp [rho]
  omega

lemma D_le_sq (k : ℕ) : D k ≤ nn k ^ 2 := by
  have h := spec k
  have h1 := rho_le k
  have h2 := r_gt (I k)
  have h3 : r (I k) ≤ Mx (I k) := by
    unfold Mx
    exact Nat.le_mul_of_pos_right _ (by omega)
  omega

lemma D_gt (k : ℕ) : r (I k) + 1 ≤ D k := by
  have h := spec k
  have h1 := D_ge h.1
  omega

lemma nn_le (k : ℕ) : nn k ≤ D k + 1 := by
  have h := spec k
  have h1 := D_gt k
  refine (Nat.pow_le_pow_iff_left (n := 2) two_ne_zero).1 ?_
  have h2 : Mx (I k) ≤ D k * D k := by
    unfold Mx
    exact Nat.mul_le_mul (by omega) (by omega)
  have h3 : (D k + 1) ^ 2 = D k * D k + 2 * D k + 1 := by ring
  omega

lemma D_mono : Monotone D := Choices.ordered

lemma m_ge (k : ℕ) : 8 * D k + 15 ≤ m k := by
  have := Choices.large k
  change 8 * D k + 2 ^ (k + 1) + 15 ≤ m k at this
  exact (Nat.add_le_add_right (Nat.le_add_right _ _) 15).trans this

lemma m_pow (k : ℕ) : 2 ^ k ≤ m k := by
  have := Choices.large k
  change 8 * D k + 2 ^ (k + 1) + 15 ≤ m k at this
  have h := Nat.pow_le_pow_right (show 0 < 2 by norm_num) (Nat.le_succ k)
  have h2 : 2 ^ (k + 1) ≤ 8 * D k + 2 ^ (k + 1) + 15 :=
    (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)
  exact h.trans (h2.trans this)

lemma m_step (k : ℕ) : 2 * m k + 16 ≤ m (k + 1) := Choices.step k

def L (k : ℕ) : ℕ := m k ^ 2 - D k

lemma D_lt_m (k : ℕ) : D k < m k := by
  have := m_ge k
  omega

lemma L_add (k : ℕ) : L k + D k = m k ^ 2 :=
  Nat.sub_add_cancel ((D_lt_m k).le.trans (Nat.le_self_pow two_ne_zero _))

lemma L_lower (k : ℕ) : m k ^ 2 < L k + m k := by
  rw [← L_add]
  exact Nat.add_lt_add_left (D_lt_m k) _

lemma L_mono : StrictMono L := strictMono_nat_of_lt_succ fun k => by
  have h1 := L_add k
  have h2 := L_lower (k + 1)
  have h3 := m_step k
  have h7 : m k ^ 2 + m (k + 1) ≤ m (k + 1) ^ 2 := by
    have h8 := Nat.mul_le_mul_left (m (k + 1)) h3
    nlinarith
  omega

lemma L_two : 2 ≤ L 0 := by
  have h1 := L_lower 0
  have h2 := m_ge 0
  have h3 : 2 * m 0 ≤ m 0 ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_right _ (by omega)
  omega

lemma sqrt_L (k : ℕ) : Nat.sqrt (L k) = m k - 1 := by
  have h1 := L_add k
  have h2 := m_ge k
  have h3 := D_gt k
  obtain ⟨c, hc⟩ : ∃ c, m k = c + 1 := ⟨m k - 1, by omega⟩
  have h4 : m k ^ 2 = c ^ 2 + 2 * c + 1 := by rw [hc]; ring
  have e1 : L k = c ^ 2 + (2 * c + 1 - D k) := by omega
  rw [e1, hc, Nat.add_sub_cancel]
  exact Nat.sqrt_add_eq' _ (by omega)

lemma upper_gap (k : ℕ) : (Nat.sqrt (L k) + 1) ^ 2 - L k = D k := by
  have h1 := L_add k
  have h2 := m_ge k
  rw [sqrt_L, Nat.sub_add_cancel (by omega : 1 ≤ m k)]
  omega

lemma lower_gap : Tendsto (fun k => L k - Nat.sqrt (L k) ^ 2) atTop atTop := by
  refine tendsto_atTop_mono (fun k => ?_) tendsto_id
  have h1 := L_add k
  have h2 := m_ge k
  have h3 : k < 2 ^ k := Nat.lt_two_pow_self
  have h5 := m_pow k
  have h6 := D_lt_m k
  rw [sqrt_L]
  obtain ⟨c, hc⟩ : ∃ c, m k = c + 1 := ⟨m k - 1, by omega⟩
  have h4 : m k ^ 2 = c ^ 2 + 2 * c + 1 := by rw [hc]; ring
  rw [hc, Nat.add_sub_cancel]
  simp only [id]
  omega

lemma gaps : ∀ G : ℕ, ∃ k, L k + G ≤ L (k + 1) := by
  intro G
  refine ⟨G, ?_⟩
  have h1 := L_add G
  have h2 := L_lower (G + 1)
  have h3 := m_step G
  have h4 := m_pow G
  have h5 : G < 2 ^ G := Nat.lt_two_pow_self
  have h6 := m_ge G
  nlinarith

lemma far : ∀ h : ℕ, ∀ᶠ i in atTop, ∀ k, Mx i + h ≤ L k ∨ L k < Mx i := by
  intro h
  filter_upwards [eventually_ge_atTop (2 * h)] with i hi k
  rcases lt_or_ge (L k) (Mx i) with hlt | hge
  · exact Or.inr hlt
  refine Or.inl ?_
  have h1 := L_add k
  have h2 := m_ge k
  have h3 := r_gt i
  have hrm : r i < m k := by
    by_contra hc
    have h4 : m k ^ 2 ≤ r i ^ 2 := Nat.pow_le_pow_left (not_lt.1 hc) 2
    have h5 : Mx i = r i ^ 2 + r i := by unfold Mx; ring
    have := L_lower k
    omega
  have h6 : Mx i + m k ≤ m k ^ 2 := by
    have h7 : Mx i ≤ (m k - 1) * m k := by
      unfold Mx
      exact Nat.mul_le_mul (by omega) (by omega)
    have h8 : (m k - 1) * m k + m k = m k ^ 2 := by
      rw [sq, ← Nat.succ_mul]
      congr 1
      omega
    omega
  omega

/-! ### Counting -/

lemma count_D (x : ℕ) (s : Finset ℕ) (hs : ∀ k ∈ s, D k ≤ x) :
    s.card ≤ (Nat.log 2 x + 1) * (Nat.sqrt x + 2) := by
  have hmap : ∀ k ∈ s, (I k, nn k - r (I k)) ∈
      Finset.range (Nat.log 2 x + 1) ×ˢ Finset.range (Nat.sqrt x + 2) := by
    intro k hk
    have hx := hs k hk
    have h1 := D_gt k
    have h2 := spec k
    refine Finset.mem_product.2 ⟨Finset.mem_range.2 ?_, Finset.mem_range.2 ?_⟩
    · have h3 : 2 ^ I k ≤ x := by
        have h4 : 2 ^ I k ≤ r (I k) := by
          unfold r
          exact Nat.pow_le_pow_left (by norm_num) _
        omega
      exact Nat.lt_succ_of_le (Nat.le_log_of_pow_le one_lt_two h3)
    · by_contra hc
      have h3 : r (I k) + Nat.sqrt x + 2 ≤ nn k := by omega
      have h4 : (r (I k) + Nat.sqrt x + 2) ^ 2 ≤ nn k ^ 2 := Nat.pow_le_pow_left h3 2
      have h5 : x < (Nat.sqrt x + 1) ^ 2 := Nat.lt_succ_sqrt' x
      have h6 : (Nat.sqrt x + 1) ^ 2 + r (I k) ^ 2 + r (I k) ≤ (r (I k) + Nat.sqrt x + 2) ^ 2 := by
        have h7 : (r (I k) + Nat.sqrt x + 2) ^ 2 =
            (Nat.sqrt x + 1) ^ 2 + r (I k) ^ 2 + r (I k) +
              (2 * r (I k) * Nat.sqrt x + 3 * r (I k) + 2 * Nat.sqrt x + 3) := by ring
        omega
      have h8 : Mx (I k) = r (I k) ^ 2 + r (I k) := by unfold Mx; ring
      omega
  refine (Finset.card_le_card_of_injOn (fun k => (I k, nn k - r (I k))) hmap ?_).trans (le_of_eq ?_)
  · intro a _ b _ hab
    obtain ⟨h1, h2⟩ := Prod.mk.injEq .. ▸ hab
    have ha := spec a
    have hb := spec b
    have h3 : nn a = nn b := by
      have e1 := ha.1
      have e2 := hb.1
      rw [h1] at h2 e1
      omega
    exact Choices.injective (Prod.ext h1 h3)
  · rw [Finset.card_product, Finset.card_range, Finset.card_range]

/-- `D_k` is at least about `k^2 / (log k)^2`. -/
lemma index_le (k : ℕ) : k + 1 ≤ (Nat.log 2 (D k) + 1) * (Nat.sqrt (D k) + 2) := by
  have h := count_D (D k) (Finset.range (k + 1)) fun j hj =>
    D_mono (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
  rwa [Finset.card_range] at h

/-! ### The coefficients -/

noncomputable def w (k : ℕ) : ℕ := Nat.log 2 (nn k)

lemma w_top : Tendsto w atTop atTop := by
  refine tendsto_atTop.2 fun t => ?_
  have h : ∀ᶠ k : ℕ in atTop, 2 ^ t ≤ nn k := by
    set B := 2 ^ t with hB
    set K := (Nat.log 2 (B ^ 2) + 1) * (Nat.sqrt (B ^ 2) + 2) with hK
    refine eventually_atTop.2 ⟨K, fun k hk => ?_⟩
    by_contra hc
    have h1 := spec k
    have h2 : D k ≤ B ^ 2 :=
      (D_le_sq k).trans (Nat.pow_le_pow_left (by omega) 2)
    have h3 := index_le k
    have h4 : (Nat.log 2 (D k) + 1) * (Nat.sqrt (D k) + 2) ≤ K := by
      exact Nat.mul_le_mul (Nat.add_le_add_right (Nat.log_mono_right h2) 1)
        (Nat.add_le_add_right (Nat.sqrt_le_sqrt h2) 2)
    omega
  exact h.mono fun k hk => Nat.le_log_of_pow_le one_lt_two hk

/-- The forced zero digits: those seen by `δ`, and the squares. -/
def Z : Set ℕ := {j | ∃ k s t : ℕ, 1 ≤ t ∧ t ≤ w k ∧ j + 1 + L k = s ^ 2 + t} ∪ {j | ∃ s, j = s ^ 2}

lemma w_le (k : ℕ) : w k ≤ nn k := Nat.log_le_self 2 _

open Classical in
lemma count_Z (N : ℕ) : Nat.count (fun j => j ∈ Z) N ≤
    (Nat.sqrt N + 1) + ((Nat.log 2 N + 1) * (Nat.sqrt N + 2)) * Nat.log 2 (N + 1) +
      ((Nat.log 2 N + 1) * (Nat.sqrt N + 1)) * Nat.log 2 N := by
  classical
  set sq : Finset ℕ := (Finset.range (Nat.sqrt N + 1)).image (fun s => s ^ 2) with hsq
  set KA : Finset ℕ := (Finset.range ((Nat.log 2 N + 1) * (Nat.sqrt N + 2) + 1)).filter (fun k => D k ≤ N) with hKA
  set A : Finset ℕ := KA.biUnion fun k => (Finset.Icc 1 (Nat.log 2 (N + 1))).image fun t => D k + t - 1 with hAdef
  set KB : Finset ℕ := (Finset.range (Nat.log 2 N + 1)).filter (fun k => m k < N) with hKB
  set B : Finset ℕ := KB.biUnion fun k => (Finset.Ioc (m k) (m k + Nat.sqrt N + 1)).biUnion fun s =>
    (Finset.Icc 1 (Nat.log 2 N)).image fun t => s ^ 2 + t - 1 - L k with hBdef
  have hsub : (Finset.range N).filter (fun j => j ∈ Z) ⊆ sq ∪ A ∪ B := by
    intro j hj
    obtain ⟨hjN, hjZ⟩ := Finset.mem_filter.1 hj
    have hjN' := Finset.mem_range.1 hjN
    rcases hjZ with ⟨k, s, t, ht1, ht2, heq⟩ | ⟨s, hs⟩
    swap
    · refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.2 ⟨s, ?_, hs.symm⟩))
      exact Finset.mem_range.2 (Nat.lt_succ_of_le (Nat.le_sqrt'.2 (by omega)))
    have h1 := L_add k
    have h2 := m_ge k
    have h3 := D_gt k
    have h4 := nn_le k
    have h5 := w_le k
    have htm : t ≤ D k + 1 := by omega
    rcases lt_trichotomy s (m k) with hs | hs | hs
    · exfalso
      have h6 : (s + 1) ^ 2 ≤ m k ^ 2 := Nat.pow_le_pow_left hs 2
      have h7 : (s + 1) ^ 2 = s ^ 2 + 2 * s + 1 := by ring
      have h8 : s ^ 2 + 2 * m k ≤ m k ^ 2 + 1 := by
        obtain ⟨c, hc⟩ : ∃ c, m k = c + 1 := ⟨m k - 1, by omega⟩
        have h9 : s ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h10 : m k ^ 2 = c ^ 2 + 2 * c + 1 := by rw [hc]; ring
        omega
      omega
    · have e1 : j + 1 = D k + t := by rw [hs] at heq; omega
      have hDN : D k ≤ N := by omega
      have hkc : k + 1 ≤ (Nat.log 2 N + 1) * (Nat.sqrt N + 2) := by
        refine (index_le k).trans (Nat.mul_le_mul (Nat.add_le_add_right (Nat.log_mono_right hDN) 1)
          (Nat.add_le_add_right (Nat.sqrt_le_sqrt hDN) 2))
      refine Finset.mem_union_left _ (Finset.mem_union_right _ ?_)
      rw [hAdef, Finset.mem_biUnion]
      refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hDN⟩,
        Finset.mem_image.2 ⟨t, Finset.mem_Icc.2 ⟨ht1, ?_⟩, by omega⟩⟩
      exact ht2.trans (Nat.log_mono_right (by omega))
    · have h6 : (m k + 1) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hs 2
      have h7 : (m k + 1) ^ 2 = m k ^ 2 + 2 * m k + 1 := by ring
      have hmN : 2 * m k < N := by omega
      have h8 : 2 ^ k ≤ N := by
        have := m_pow k
        omega
      have h9 : s ≤ m k + Nat.sqrt N + 1 := by
        by_contra hc
        have h10 : (m k + (Nat.sqrt N + 1)) ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h11 : N < (Nat.sqrt N + 1) ^ 2 := Nat.lt_succ_sqrt' N
        have h12 : m k ^ 2 + (Nat.sqrt N + 1) ^ 2 ≤ (m k + (Nat.sqrt N + 1)) ^ 2 := by
          have h13 : (m k + (Nat.sqrt N + 1)) ^ 2 =
              m k ^ 2 + (Nat.sqrt N + 1) ^ 2 + 2 * m k * (Nat.sqrt N + 1) := by ring
          omega
        omega
      refine Finset.mem_union_right _ ?_
      rw [hBdef, Finset.mem_biUnion]
      refine ⟨k, Finset.mem_filter.2 ⟨Finset.mem_range.2
        (Nat.lt_succ_of_le (Nat.le_log_of_pow_le one_lt_two h8)), by omega⟩, ?_⟩
      rw [Finset.mem_biUnion]
      refine ⟨s, Finset.mem_Ioc.2 ⟨hs, h9⟩, Finset.mem_image.2 ⟨t, Finset.mem_Icc.2 ⟨ht1, ?_⟩, by omega⟩⟩
      have h14 : nn k ≤ N := by omega
      exact ht2.trans (Nat.log_mono_right h14)
  rw [Nat.count_eq_card_filter_range]
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ?_)) ?_))
  · exact Finset.card_image_le.trans (Finset.card_range _).le
  · have hKAc : KA.card ≤ (Nat.log 2 N + 1) * (Nat.sqrt N + 2) :=
      count_D N KA fun k hk => (Finset.mem_filter.1 hk).2
    refine (Finset.card_biUnion_le_card_mul _ _ (Nat.log 2 (N + 1)) fun k _ => ?_).trans
      (Nat.mul_le_mul_right _ hKAc)
    exact Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
  · have hKBc : KB.card ≤ Nat.log 2 N + 1 := (Finset.card_filter_le _ _).trans (Finset.card_range _).le
    refine (Finset.card_biUnion_le_card_mul _ _ ((Nat.sqrt N + 1) * Nat.log 2 N) fun k _ => ?_).trans ?_
    · refine (Finset.card_biUnion_le_card_mul _ _ (Nat.log 2 N) fun s _ => ?_).trans (le_of_eq ?_)
      · exact Finset.card_image_le.trans (by rw [Nat.card_Icc, Nat.add_sub_cancel])
      · rw [Nat.card_Ioc]
        congr 1
        omega
    · rw [mul_assoc]
      exact Nat.mul_le_mul_right _ hKBc

open Classical in
lemma small_Z (c : ℝ) (hc : 0 < c) : ∀ᶠ N : ℕ in atTop, (Nat.count (fun j => j ∈ Z) N : ℝ) ≤ c * N := by
  have hlog : ∀ᶠ N : ℕ in atTop, (Real.log N) ^ 2 ≤ c / 100 * Real.sqrt N := by
    have h1 : (fun x : ℝ => Real.log x ^ 2) =o[atTop] fun x => x ^ ((1 : ℝ) / 2) :=
      isLittleO_log_rpow_rpow_atTop 2 (by norm_num) |>.congr_left (fun x => by norm_num [Real.rpow_two])
    have h2 := (h1.comp_tendsto tendsto_natCast_atTop_atTop).def (show 0 < c / 100 by positivity)
    filter_upwards [h2] with N hN
    simp only [Function.comp] at hN
    rw [Real.norm_of_nonneg (sq_nonneg _), Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _),
      ← Real.sqrt_eq_rpow] at hN
    exact hN
  have hlog1 : ∀ᶠ N : ℕ in atTop, (1 : ℝ) ≤ Real.log N :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop 1
  filter_upwards [hlog, hlog1, eventually_ge_atTop 4] with N h1 h2 h4
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast h4
  set q := Real.sqrt N with hq
  have hq0 : 0 ≤ q := Real.sqrt_nonneg _
  have hqq : q * q = N := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have hq2 : 2 ≤ q := by
    have : Real.sqrt 4 ≤ q := Real.sqrt_le_sqrt hN4
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at this
  have hsq : (Nat.sqrt N : ℝ) ≤ q := Real.nat_sqrt_le_real_sqrt
  have hl2 : (0.69 : ℝ) < Real.log 2 := lt_trans (by norm_num) Real.log_two_gt_d9
  have hlogb : ∀ M : ℕ, 1 ≤ M → M ≤ 2 * N → (Nat.log 2 M : ℝ) ≤ 3 * Real.log N := by
    intro M hM hMN
    have h5 : (2 : ℝ) ^ Nat.log 2 M ≤ M := by exact_mod_cast Nat.pow_log_le_self 2 (by omega : M ≠ 0)
    have h6 := Real.log_le_log (by positivity) (h5.trans (show (M : ℝ) ≤ 2 * N by exact_mod_cast hMN))
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity)] at h6
    have h7 : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) (by linarith)
    have h8 : (0 : ℝ) ≤ Nat.log 2 M := Nat.cast_nonneg _
    nlinarith
  have ha := hlogb N (by omega) (by omega)
  have hb := hlogb (N + 1) (by omega) (by omega)
  have hcount := count_Z N
  have hR : (Nat.count (fun j => j ∈ Z) N : ℝ) ≤
      (q + 1) + ((3 * Real.log N + 1) * (q + 2)) * (3 * Real.log N) +
        ((3 * Real.log N + 1) * (q + 1)) * (3 * Real.log N) := by
    refine le_trans (Nat.cast_le.2 hcount) ?_
    push_cast
    have ha0 : (0 : ℝ) ≤ Nat.log 2 N := Nat.cast_nonneg _
    have hb0 : (0 : ℝ) ≤ Nat.log 2 (N + 1) := Nat.cast_nonneg _
    have hs0 : (0 : ℝ) ≤ Nat.sqrt N := Nat.cast_nonneg _
    gcongr
  have hl := Real.log N
  have h3 : (q + 1) + ((3 * Real.log N + 1) * (q + 2)) * (3 * Real.log N) +
      ((3 * Real.log N + 1) * (q + 1)) * (3 * Real.log N) ≤ 60 * (Real.log N) ^ 2 * q := by
    have h4' : Real.log N ≤ (Real.log N) ^ 2 := by nlinarith
    have h5 : (3 * Real.log N + 1) * (3 * Real.log N) ≤ 12 * (Real.log N) ^ 2 := by nlinarith
    have h6 : ((3 * Real.log N + 1) * (q + 2)) * (3 * Real.log N) ≤ 12 * (Real.log N) ^ 2 * (2 * q) := by
      have e : ((3 * Real.log N + 1) * (q + 2)) * (3 * Real.log N) =
          ((3 * Real.log N + 1) * (3 * Real.log N)) * (q + 2) := by ring
      rw [e]
      exact mul_le_mul h5 (by linarith) (by linarith) (by positivity)
    have h7 : ((3 * Real.log N + 1) * (q + 1)) * (3 * Real.log N) ≤ 12 * (Real.log N) ^ 2 * (2 * q) := by
      have e : ((3 * Real.log N + 1) * (q + 1)) * (3 * Real.log N) =
          ((3 * Real.log N + 1) * (3 * Real.log N)) * (q + 1) := by ring
      rw [e]
      exact mul_le_mul h5 (by linarith) (by linarith) (by positivity)
    have h8 : q + 1 ≤ 2 * ((Real.log N) ^ 2 * q) := by
      have h9 : (1 : ℝ) ≤ (Real.log N) ^ 2 := by nlinarith
      have h10 : q ≤ (Real.log N) ^ 2 * q := le_mul_of_one_le_left hq0 h9
      linarith
    nlinarith
  refine hR.trans (h3.trans ?_)
  have h11 := mul_le_mul_of_nonneg_right h1 hq0
  have h12 : c / 100 * q * q = c / 100 * N := by rw [mul_assoc, hqq]
  have h13 : (0 : ℝ) ≤ c * N := by positivity
  nlinarith

lemma after_Z (j0 : ℕ) : ∃ j1 ∈ Z, j0 < j1 ∧ j1 ≤ j0 + 2 * Nat.sqrt (j0 + 5) + 1 := by
  refine ⟨(Nat.sqrt j0 + 1) ^ 2, Or.inr ⟨_, rfl⟩, Nat.lt_succ_sqrt' j0, ?_⟩
  have h1 : Nat.sqrt j0 ^ 2 ≤ j0 := Nat.sqrt_le' j0
  have h2 : Nat.sqrt j0 ≤ Nat.sqrt (j0 + 5) := Nat.sqrt_le_sqrt (by omega)
  have h3 : (Nat.sqrt j0 + 1) ^ 2 = Nat.sqrt j0 ^ 2 + 2 * Nat.sqrt j0 + 1 := by ring
  omega

lemma coeff (d : ℕ → Fin 2) (hd : ∀ j ∈ Z, d j = 0) : InA (dyseq L) sT (Real.ofDigits d) := by
  intro ε hε
  have h1 : Tendsto (fun v : ℕ => ((2 : ℝ)⁻¹) ^ v) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  filter_upwards [w_top.eventually (h1.eventually (Iio_mem_nhds hε))] with k hk s
  refine le_trans ?_ (le_of_lt hk)
  have e1 : sT s = (2 : ℝ) ^ ((s + 1) ^ 2) := rfl
  rw [e1, inv_pow]
  have hzero : ∀ j t, 1 ≤ t → t ≤ w k → j + 1 + L k = (s + 1) ^ 2 + t → d j = 0 :=
    fun j t ht1 ht2 h => hd j (Or.inl ⟨k, s + 1, t, ht1, ht2, h⟩)
  unfold dyseq
  rcases le_or_gt (L k) ((s + 1) ^ 2) with hle | hlt
  · obtain ⟨a, ha⟩ := Nat.exists_eq_add_of_le hle
    obtain ⟨z, hz⟩ := shift_digits d a
    have e2 : Real.ofDigits d * ((2 : ℝ) ^ L k)⁻¹ * 2 ^ ((s + 1) ^ 2) =
        Real.ofDigits (fun i => d (i + a)) - ((-z : ℤ) : ℝ) := by
      have e3 : Real.ofDigits d * ((2 : ℝ) ^ L k)⁻¹ * 2 ^ ((s + 1) ^ 2) = 2 ^ a * Real.ofDigits d := by
        rw [ha, pow_add]
        field_simp
      rw [e3, hz]
      push_cast
      ring
    rw [e2, dint_sub_int]
    refine (dint_le_abs _).trans ?_
    rw [abs_of_nonneg (Real.ofDigits_nonneg _)]
    refine ofDigits_le_of_zero _ (w k) fun i hi => ?_
    exact hzero (i + a) (i + 1) (by omega) (by omega) (by omega)
  · obtain ⟨g, hg⟩ := Nat.exists_eq_add_of_le hlt.le
    have e2 : Real.ofDigits d * ((2 : ℝ) ^ L k)⁻¹ * 2 ^ ((s + 1) ^ 2) = Real.ofDigits d * ((2 : ℝ) ^ g)⁻¹ := by
      rw [hg, pow_add]
      field_simp
    rw [e2]
    refine (dint_le_abs _).trans ?_
    rw [abs_of_nonneg (mul_nonneg (Real.ofDigits_nonneg _) (by positivity))]
    have h2 : Real.ofDigits d ≤ ((2 : ℝ) ^ (w k - g))⁻¹ := by
      refine ofDigits_le_of_zero _ _ fun j hj => ?_
      exact hzero j (j + 1 + g) (by omega) (by omega) (by omega)
    have h3 : (2 : ℝ) ^ w k ≤ 2 ^ (w k - g) * 2 ^ g := by
      rw [← pow_add]
      exact pow_le_pow_right₀ one_le_two (by omega)
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    rw [← mul_inv]
    exact inv_anti₀ (by positivity) h3

lemma dimH_coeff : dimH {a | InA (dyseq L) sT a} = 1 :=
  Dim.dimH_one Z small_Z after_Z _ coeff


/-! ### Dyadic rationals are coefficients -/

lemma dyadic_coeff (z j : ℕ) : InA (dyseq L) sT ((z : ℝ) / 2 ^ j) := by
  intro ε hε
  have h1 : Tendsto (fun v : ℕ => (z : ℝ) * ((2 : ℝ)⁻¹) ^ v) atTop (𝓝 0) := by
    have := (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).const_mul (z : ℝ)
    rwa [mul_zero] at this
  obtain ⟨v, hv⟩ := eventually_atTop.1 (h1.eventually_le_const hε)
  obtain ⟨k0, hk0⟩ := eventually_atTop.1 (w_top.eventually (eventually_ge_atTop (j + v + 1)))
  refine eventually_atTop.2 ⟨max k0 (2 ^ (j + v + 1)), fun k hk s => ?_⟩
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
  · -- the exponent is negative, and by more than `v`
    have hgap : (s + 1) ^ 2 + v ≤ j + L k := by
      have h2 := L_add k
      have h3 := m_ge k
      have h4 := D_gt k
      have h5 := m_pow k
      have h6 : 2 ^ (j + v + 1) ≤ m k := by
        have : k < 2 ^ k := Nat.lt_two_pow_self
        exact le_trans (le_trans (le_max_right _ _) (le_trans hk this.le)) h5
      have h7 : j + v < 2 ^ (j + v + 1) := lt_trans (Nat.lt_succ_self _) Nat.lt_two_pow_self
      rcases lt_trichotomy (s + 1) (m k) with h8 | h8 | h8
      · have h9 : (s + 1) ^ 2 + (2 * m k - 1) ≤ m k ^ 2 := by
          obtain ⟨c, hc⟩ : ∃ c, m k = c + 1 := ⟨m k - 1, by omega⟩
          have h10 : (s + 1) ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (by omega) 2
          have h11 : m k ^ 2 = c ^ 2 + 2 * c + 1 := by rw [hc]; ring
          omega
        omega
      · exfalso
        rw [h8] at hlt
        have h9 : j < D k := by
          have h10 : j + v + 1 ≤ D k := by
            have h11 : j + v + 1 ≤ w k := hk0 k (le_trans (le_max_left _ _) hk)
            have h12 : w k ≤ nn k := w_le k
            have h13 := nn_le k
            have h14 : w k ≤ D k := by
              have h15 : Nat.log 2 (nn k) < nn k := by
                refine Nat.log_lt_self 2 ?_
                have := (spec k).1
                omega
              unfold w
              omega
            omega
          omega
        omega
      · have h9 : m k ^ 2 + 2 * m k + 1 ≤ (s + 1) ^ 2 := by
          have h10 : (m k + 1) ^ 2 ≤ (s + 1) ^ 2 := Nat.pow_le_pow_left h8 2
          have h11 : (m k + 1) ^ 2 = m k ^ 2 + 2 * m k + 1 := by ring
          omega
        have h12 : j < 2 * m k := by omega
        omega
    obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt.le
    have hdv : v ≤ d := by omega
    have e2 : (z : ℝ) * 2 ^ ((s + 1) ^ 2) / 2 ^ (j + L k) = (z : ℝ) * ((2 : ℝ)⁻¹) ^ d := by
      rw [hd, pow_add, inv_pow]
      field_simp
    rw [e2]
    refine (dint_le_abs _).trans ?_
    rw [abs_of_nonneg (by positivity)]
    exact hv d hdv

/-! ### Growing blocks: not rigid -/

lemma Mx_gap {a b : ℕ} (h : a < b) : Mx a + 4 * b + 4 ≤ Mx b := by
  have h1 : 4 * r a ≤ r b := by
    unfold r
    have : 4 ^ (a + 1) ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [pow_succ] at this
    omega
  have h2 := r_gt a
  have h3 := r_gt b
  have h4 : Mx a = r a * r a + r a := by unfold Mx; ring
  have h5 : Mx b = r b * r b + r b := by unfold Mx; ring
  have h6 : (4 * r a) * (4 * r a) ≤ r b * r b := Nat.mul_le_mul h1 h1
  have h7 : r a ≤ r a * r a := Nat.le_mul_of_pos_left _ (by omega)
  have h8 : 4 * b + 4 ≤ r b * r b := by
    have : r b * 4 ≤ r b * r b := Nat.mul_le_mul_left _ (by
      have : (4 : ℕ) ^ 1 ≤ 4 ^ b := Nat.pow_le_pow_right (by norm_num) (by omega)
      unfold r
      omega)
    omega
  have h9 : (4 * r a) * (4 * r a) = 16 * (r a * r a) := by ring
  omega

lemma Mx_big (i : ℕ) : i + 2 ≤ Mx i := by
  have h1 := r_gt i
  have h2 : Mx i = r i * r i + r i := by unfold Mx; ring
  have h3 : 1 ≤ r i * r i := Nat.mul_pos (by omega) (by omega)
  omega


lemma eventually_log_square_small (A : ℕ) : ∃ u0 : ℕ, ∀ u, u0 ≤ u → A * (Nat.log 2 (u ^ 32) + 1) ^ 2 * (A * u) < u ^ 8 := by
  refine ⟨A * A * 4096 + 2, fun u hu => ?_⟩
  have hu2 : 2 ≤ u := by omega
  have hlog : Nat.log 2 (u ^ 32) + 1 ≤ 64 * u := by
    have h1 : Nat.log 2 (u ^ 32) < 32 * u + 1 := by
      refine Nat.log_lt_of_lt_pow (by positivity) ?_
      have h2 : u ≤ 2 ^ u := (Nat.lt_two_pow_self).le
      have h3 : u ^ 32 ≤ 2 ^ (32 * u) := by
        rw [mul_comm, pow_mul]
        exact Nat.pow_le_pow_left h2 32
      exact lt_of_le_of_lt h3 (Nat.pow_lt_pow_right one_lt_two (Nat.lt_succ_self _))
    omega
  have h4 : A * (Nat.log 2 (u ^ 32) + 1) ^ 2 * (A * u) ≤ (A * A * 4096) * u ^ 3 := by
    have hlog2 : (Nat.log 2 (u ^ 32) + 1) ^ 2 ≤ (64 * u) ^ 2 := Nat.pow_le_pow_left hlog 2
    refine (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hlog2)).trans (le_of_eq ?_)
    ring
  have h5 : (A * A * 4096) * u ^ 3 < u * u ^ 3 :=
    Nat.mul_lt_mul_of_pos_right (by omega) (by positivity)
  have h6 : u * u ^ 3 ≤ u ^ 8 := by
    rw [← pow_succ']
    exact Nat.pow_le_pow_right (by omega) (by norm_num)
  omega


/-- Every residue class has arbitrarily large shifts whose window coincidences are primary.
This counts the varying residues `rho k` explicitly, rather than treating them as fixed. -/
lemma primary_in_residue (N j : ℕ) (hN2 : 2 ≤ N) (hjN : j < N)
    (P : Finset ℕ) (h N0 : ℕ) :
    ∃ n : ℕ, N0 ≤ n ∧ (n + 1) % N = j ∧
      ∀ p ∈ P, ∀ k m' q : ℕ, n < m' →
        q + (n + 1) ^ 2 = (m' + 1) ^ 2 + p → L k ≤ q + h → q < L k →
        m' + 1 = m k ∧ n + 1 = nn k := by
  classical
  obtain ⟨C', hC'1, hC'⟩ := card_divisors_pow_le 32 (by norm_num)
  set Pm := P.sup id with hPm
  set A := 4 * (P.card + 1) * (h + 1) * (C' + 1) * N * 8 with hA
  obtain ⟨u0, hu0⟩ := eventually_log_square_small A
  obtain ⟨u, hu1, hu2, hu3, hu4⟩ : ∃ u, u0 ≤ u ∧ 2 * (N0 + h + Pm + 2) ≤ u ∧ 4 * N ≤ u ∧ 2 ≤ u :=
    ⟨u0 + 2 * (N0 + h + Pm + 2) + 4 * N + 2, by omega, by omega, by omega, by omega⟩
  set U := u ^ 8 with hU
  have huU : u ≤ U := Nat.le_self_pow (by norm_num) u
  set D0 := C' * u with hD0
  have hdiv : ∀ M, M ≤ U ^ 4 → M.divisors.card ≤ D0 := by
    intro M hM
    rcases eq_or_ne M 0 with h1 | h1
    · simp [h1]
    refine (Nat.pow_le_pow_iff_left (n := 32) (by norm_num)).1 ?_
    refine (hC' M h1).trans ?_
    have e1 : U ^ 4 = u ^ 32 := by rw [hU, ← pow_mul]
    rw [hD0, mul_pow]
    exact Nat.mul_le_mul (Nat.le_self_pow (by norm_num) C') (e1 ▸ hM)
  -- solutions of `a^2 + x = b^2 + y` in `a`
  set sol : ℕ → ℕ → Finset ℕ := fun x y => (Finset.Icc 1 U).filter fun a => ∃ b, a ^ 2 + x = b ^ 2 + y with hsol
  have hsolcard : ∀ x y, x ≠ y → x ≤ U ^ 4 → y ≤ U ^ 4 → (sol x y).card ≤ D0 := by
    intro x y hxy hx hy
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · -- `a^2 = b^2 + (y - x)`: count the values of `b`
      have h1 : (sol x y).card ≤ ((Finset.Icc 0 U).filter fun b => ∃ a, b < a ∧ a ^ 2 = b ^ 2 + (y - x)).card := by
        refine Finset.card_le_card_of_injOn (fun a => Nat.sqrt (a ^ 2 - (y - x))) (fun a ha => ?_) ?_
        · obtain ⟨hI, b, hb⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 ha)
          have e1 : a ^ 2 = b ^ 2 + (y - x) := by omega
          have e2 : Nat.sqrt (a ^ 2 - (y - x)) = b := by
            rw [e1, Nat.add_sub_cancel, Nat.sqrt_eq']
          have hba : b < a := (Nat.pow_lt_pow_iff_left two_ne_zero).1 (by omega)
          refine Finset.mem_coe.2 (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨Nat.zero_le _, ?_⟩, a, ?_, ?_⟩)
          · simp only
            rw [e2]
            have := (Finset.mem_Icc.1 hI).2
            omega
          · simp only; rw [e2]; exact hba
          · simp only; rw [e2]; exact e1
        · intro a1 h1 a2 h2 heq
          obtain ⟨_, b1, hb1⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h1)
          obtain ⟨_, b2, hb2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h2)
          have f1 : Nat.sqrt (a1 ^ 2 - (y - x)) = b1 := by
            rw [show a1 ^ 2 - (y - x) = b1 ^ 2 by omega, Nat.sqrt_eq']
          have f2 : Nat.sqrt (a2 ^ 2 - (y - x)) = b2 := by
            rw [show a2 ^ 2 - (y - x) = b2 ^ 2 by omega, Nat.sqrt_eq']
          simp only at heq
          rw [f1, f2] at heq
          refine (Nat.pow_left_injective two_ne_zero) ?_
          simp only
          rw [heq] at hb1
          omega
      refine h1.trans ?_
      have h2 : ((Finset.Icc 0 U).filter fun b => ∃ a, b < a ∧ a ^ 2 = b ^ 2 + (y - x)).card ≤ (y - x).divisors.card := by
        refine Finset.card_le_card_of_injOn (fun b => Nat.sqrt (b ^ 2 + (y - x)) - b) (fun b hb => ?_) ?_
        · obtain ⟨_, a, hab, ha⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 hb)
          have e1 : Nat.sqrt (b ^ 2 + (y - x)) = a := by rw [← ha, Nat.sqrt_eq']
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab.le
          have e2 : y - x = d * (d + 2 * b) := by
            have : a ^ 2 = b ^ 2 + d * (d + 2 * b) := by rw [hd]; ring
            omega
          refine Finset.mem_coe.2 (Nat.mem_divisors.2 ⟨?_, by omega⟩)
          show Nat.sqrt (b ^ 2 + (y - x)) - b ∣ y - x
          rw [e1, show a - b = d by omega]
          exact ⟨_, e2⟩
        · intro b1 h1 b2 h2 heq
          obtain ⟨_, a1, hab1, ha1⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h1)
          obtain ⟨_, a2, hab2, ha2⟩ := Finset.mem_filter.1 (Finset.mem_coe.1 h2)
          have f1 : Nat.sqrt (b1 ^ 2 + (y - x)) = a1 := by rw [← ha1, Nat.sqrt_eq']
          have f2 : Nat.sqrt (b2 ^ 2 + (y - x)) = a2 := by rw [← ha2, Nat.sqrt_eq']
          simp only at heq
          rw [f1, f2] at heq
          obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hab1.le
          have hd2 : a2 = b2 + d := by omega
          have e1 : a1 ^ 2 = b1 ^ 2 + d * (d + 2 * b1) := by rw [hd]; ring
          have e2 : a2 ^ 2 = b2 ^ 2 + d * (d + 2 * b2) := by rw [hd2]; ring
          have hd0 : 0 < d := by omega
          have e3 : d * (d + 2 * b1) = d * (d + 2 * b2) := by omega
          have := Nat.eq_of_mul_eq_mul_left hd0 e3
          omega
      exact h2.trans (hdiv _ (by omega))
    · -- `b^2 = a^2 + (x - y)`
      have h1 : sol x y ⊆ (Finset.Icc 1 U).filter fun a => ∃ b, a < b ∧ b ^ 2 = a ^ 2 + (x - y) := by
        intro a ha
        obtain ⟨hI, b, hb⟩ := Finset.mem_filter.1 ha
        have e1 : b ^ 2 = a ^ 2 + (x - y) := by omega
        exact Finset.mem_filter.2 ⟨hI, b, (Nat.pow_lt_pow_iff_left two_ne_zero).1 (by omega), e1⟩
      exact (Finset.card_le_card h1).trans ((card_sqdiff_le U _).trans (hdiv _ (by omega)))
  -- the bad shifts
  set lg := Nat.log 2 (u ^ 32) + 1 with hlg
  set B1 : Finset ℕ := P.biUnion fun p => (Finset.range lg).biUnion fun t =>
    (Finset.range lg).biUnion fun z => (Finset.range (h + 1)).biUnion fun s =>
    if Mx t ≠ p + s + z ∧ Mx t ≤ U ^ 4 ∧ p + s + z ≤ U ^ 4
      then sol (Mx t) (p + s + z) else ∅ with hB1
  set B2 : Finset ℕ := P.biUnion fun p => (Finset.range lg).biUnion fun k => (Finset.range (h + 1)).biUnion fun s =>
    if L k ≠ p + s ∧ L k ≤ U ^ 4 ∧ p + s ≤ U ^ 4 then sol (L k) (p + s) else ∅ with hB2
  have hthree : ∀ f : ℕ → ℕ → ℕ → Finset ℕ, (∀ p t s, (f p t s).card ≤ D0) →
      (P.biUnion fun p => (Finset.range lg).biUnion fun t => (Finset.range (h + 1)).biUnion fun s => f p t s).card ≤
        P.card * (lg * ((h + 1) * D0)) := by
    intro f hf
    refine Finset.card_biUnion_le_card_mul _ _ _ fun p _ => ?_
    refine (Finset.card_biUnion_le_card_mul _ _ ((h + 1) * D0) fun t _ => ?_).trans
      (le_of_eq (by rw [Finset.card_range]))
    exact (Finset.card_biUnion_le_card_mul _ _ D0 fun s _ => hf p t s).trans (le_of_eq (by rw [Finset.card_range]))
  have hite : ∀ x y : ℕ, (if x ≠ y ∧ x ≤ U ^ 4 ∧ y ≤ U ^ 4 then sol x y else ∅).card ≤ D0 := by
    intro x y
    split_ifs with hc
    · exact hsolcard x y hc.1 hc.2.1 hc.2.2
    · simp
  have hfour : ∀ f : ℕ → ℕ → ℕ → ℕ → Finset ℕ,
      (∀ p t z s, (f p t z s).card ≤ D0) →
      (P.biUnion fun p => (Finset.range lg).biUnion fun t =>
        (Finset.range lg).biUnion fun z => (Finset.range (h + 1)).biUnion fun s => f p t z s).card ≤
          P.card * (lg * (lg * ((h + 1) * D0))) := by
    intro f hf
    refine Finset.card_biUnion_le_card_mul _ _ _ fun p _ => ?_
    refine (Finset.card_biUnion_le_card_mul _ _ (lg * ((h + 1) * D0)) fun t _ => ?_).trans
      (le_of_eq (by rw [Finset.card_range]))
    refine (Finset.card_biUnion_le_card_mul _ _ ((h + 1) * D0) fun z _ => ?_).trans
      (le_of_eq (by rw [Finset.card_range]))
    exact (Finset.card_biUnion_le_card_mul _ _ D0 fun s _ => hf p t z s).trans
      (le_of_eq (by rw [Finset.card_range]))
  have hBad : (B1 ∪ B2).card ≤ 2 * (P.card * (lg * (lg * ((h + 1) * D0)))) := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [two_mul]
    refine Nat.add_le_add (hfour _ fun p t z s => hite _ _) ?_
    refine (hthree _ fun p k s => hite _ _).trans ?_
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _
      (Nat.le_mul_of_pos_left _ (by dsimp [lg]; omega)))
  have hAsmall : 4 * N * (B1 ∪ B2).card < U := by
    have h1 := hu0 u hu1
    have h2 : 4 * N * (2 * (P.card * (lg * (lg * ((h + 1) * D0))))) ≤ A * lg ^ 2 * (A * u) := by
      have h3 : 4 * N * (2 * (P.card * (h + 1) * C')) ≤ A := by
        have h4 : P.card * (h + 1) * C' ≤ (P.card + 1) * (h + 1) * (C' + 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul_right _ (Nat.le_succ _)) (Nat.le_succ _)
        calc 4 * N * (2 * (P.card * (h + 1) * C')) = 8 * N * (P.card * (h + 1) * C') := by ring
          _ ≤ 32 * N * ((P.card + 1) * (h + 1) * (C' + 1)) := Nat.mul_le_mul (by omega) h4
          _ = A := by rw [hA]; ring
      have h5 : 1 ≤ A := by
        rw [hA]
        exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by norm_num) (Nat.succ_pos _))
          (Nat.succ_pos _)) (Nat.succ_pos _)) (by omega)) (by norm_num)
      calc 4 * N * (2 * (P.card * (lg * (lg * ((h + 1) * D0)))))
          = (4 * N * (2 * (P.card * (h + 1) * C'))) * (lg ^ 2 * u) := by rw [hD0]; ring
        _ ≤ A * (lg ^ 2 * u) := Nat.mul_le_mul_right _ h3
        _ ≤ A * (lg ^ 2 * (A * u)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ h5))
        _ = A * lg ^ 2 * (A * u) := (mul_assoc _ _ _).symm
    exact lt_of_le_of_lt (le_trans (Nat.mul_le_mul_left _ hBad) h2) h1
  -- a shift in the right residue class that is not bad
  set q0 := U / (2 * N) with hq0
  set R : Finset ℕ := (Finset.Ioo q0 (U / N)).image (fun q => N * q + j) with hR
  have hq03 : 3 ≤ q0 := by
    rw [hq0, Nat.le_div_iff_mul_le (by omega)]
    have h1 : u * u ≤ U := by
      rw [hU, ← sq]
      exact Nat.pow_le_pow_right (by omega) (by norm_num)
    have h2 : 3 * (2 * N) ≤ u * u := by
      calc 3 * (2 * N) ≤ 2 * (4 * N) := by omega
        _ ≤ u * u := Nat.mul_le_mul hu4 hu3
    omega
  have h2q : 2 * q0 ≤ U / N := by
    rw [Nat.le_div_iff_mul_le (by omega)]
    have := Nat.div_mul_le_self U (2 * N)
    rw [← hq0] at this
    calc 2 * q0 * N = q0 * (2 * N) := by ring
      _ ≤ U := this
  have hRcard : (B1 ∪ B2).card < R.card := by
    have h1 : R.card = U / N - q0 - 1 := by
      rw [hR, Finset.card_image_of_injective _ (fun a b hab => ?_), Nat.card_Ioo]
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < N) (Nat.add_right_cancel hab)
    have h2 : U < 2 * N * (q0 + 1) := by
      rw [hq0]
      exact Nat.lt_mul_div_succ U (by omega)
    have h3 : 4 * N * (B1 ∪ B2).card < 2 * N * (q0 + 1) := lt_trans hAsmall h2
    have h4 : 2 * (B1 ∪ B2).card < q0 + 1 := by
      refine Nat.lt_of_mul_lt_mul_left (a := 2 * N) ?_
      calc 2 * N * (2 * (B1 ∪ B2).card) = 4 * N * (B1 ∪ B2).card := by ring
        _ < 2 * N * (q0 + 1) := h3
    omega
  obtain ⟨a, haR, haB⟩ := Finset.exists_mem_notMem_of_card_lt_card hRcard
  obtain ⟨qa, hqa, rfl⟩ := Finset.mem_image.1 haR
  obtain ⟨hqlo, hqhi⟩ := Finset.mem_Ioo.1 hqa
  set a := N * qa + j with ha
  have haU : a ≤ U := by
    have h1 : N * (qa + 1) ≤ U := by
      have h2 : qa + 1 ≤ U / N := hqhi
      exact le_trans (Nat.mul_le_mul_left _ h2) (Nat.mul_div_le U N)
    have h3 : N * (qa + 1) = N * qa + N := by ring
    omega
  have halo : U / 2 < a := by
    have h1 : N * (q0 + 1) ≤ N * qa := Nat.mul_le_mul_left _ hqlo
    have h2 : U < 2 * N * (q0 + 1) := by
      rw [hq0]
      exact Nat.lt_mul_div_succ U (by omega)
    have h3 : 2 * N * (q0 + 1) = 2 * (N * (q0 + 1)) := by ring
    omega
  have habig : N0 + h + Pm + 2 ≤ a := by omega
  have hamod : a % N = j := by
    rw [ha, Nat.mul_add_mod, Nat.mod_eq_of_lt hjN]
  have ha1 : 1 ≤ a := by omega
  refine ⟨a - 1, by omega, ?_, fun p hp k m' q hnm hbal hlo hhi => ?_⟩
  · simpa [Nat.sub_add_cancel ha1] using hamod
  · rw [Nat.sub_add_cancel ha1] at hbal
    set b := m' + 1 with hb
    have hab : a < b := by omega
    have hpPm : p ≤ Pm := Finset.le_sup (f := id) hp
    obtain ⟨s, hs⟩ : ∃ s, L k = q + s := ⟨L k - q, by omega⟩
    have hs1 : 1 ≤ s := by omega
    have hsh : s ≤ h := by omega
    have hmain : a ^ 2 + L k = b ^ 2 + (p + s) := by omega
    have hLk := L_add k
    have hmk := m_ge k
    have hpsU : p + s ≤ U := by omega
    have haU2 : a ^ 2 ≤ U ^ 2 := Nat.pow_le_pow_left haU 2
    have hU1 : 1 ≤ U := by omega
    have hU4 : U ≤ U ^ 4 := Nat.le_self_pow (by norm_num) U
    have hU24 : U ^ 2 ≤ U ^ 4 := Nat.pow_le_pow_right hU1 (by norm_num)
    have hpsU4 : p + s ≤ U ^ 4 := le_trans hpsU hU4
    have hu16 : U ^ 2 ≤ u ^ 32 := by
      rw [hU, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by norm_num)
    have hlog : ∀ i : ℕ, 2 ^ i ≤ U ^ 2 → i < lg := fun i hi =>
      Nat.lt_succ_of_le (Nat.le_log_of_pow_le one_lt_two (le_trans hi hu16))
    rcases lt_trichotomy b (m k) with hbm | hbm | hbm
    · -- below the square above `L k`: only small shifts
      have h1 : b ^ 2 + (2 * m k - 1) ≤ m k ^ 2 := by
        obtain ⟨c, hc⟩ : ∃ c, m k = c + 1 := ⟨m k - 1, by omega⟩
        have h2 : b ^ 2 ≤ c ^ 2 := Nat.pow_le_pow_left (by omega) 2
        have h3 : m k ^ 2 = c ^ 2 + 2 * c + 1 := by rw [hc]; ring
        omega
      omega
    · -- the square above `L k`
      have e1 : a ^ 2 = D k + (p + s) := by
        rw [hbm] at hmain
        omega
      have hsp := spec k
      have hD := D_gt k
      have e2 : a ^ 2 + Mx (I k) = nn k ^ 2 + (p + s + rho k) := by
        have := hsp.2.1
        omega
      by_cases hMx : Mx (I k) = p + s + rho k
      · have e3 : a = nn k := Nat.pow_left_injective two_ne_zero
          (show a ^ 2 = nn k ^ 2 by omega)
        exact ⟨hbm, by simpa [Nat.sub_add_cancel ha1] using e3⟩
      · have hDU : D k ≤ U ^ 2 := by omega
        have hr : r (I k) < U ^ 2 := by omega
        have ht : I k < lg := by
          refine hlog _ (le_trans ?_ hr.le)
          unfold r
          exact Nat.pow_le_pow_left (by norm_num) _
        have hMxU : Mx (I k) ≤ U ^ 4 := by
          have h1 : Mx (I k) ≤ D k * D k := by
            unfold Mx
            exact Nat.mul_le_mul (by omega) (by omega)
          refine le_trans h1 ?_
          have e : U ^ 4 = U ^ 2 * U ^ 2 := by rw [← pow_add]
          rw [e]
          exact Nat.mul_le_mul hDU hDU
        have hrho : rho k < lg := (rho_le k).trans_lt ht
        have hrhoU : rho k ≤ U ^ 2 := by
          have hri := r_gt (I k)
          have hrl := rho_le k
          omega
        have hpsrhoU : p + s + rho k ≤ U ^ 4 := by
          have hU2 : 2 ≤ U := by omega
          have hUle : U ≤ U ^ 2 := Nat.le_self_pow two_ne_zero U
          calc p + s + rho k ≤ U + U ^ 2 := Nat.add_le_add hpsU hrhoU
            _ ≤ U ^ 2 + U ^ 2 := Nat.add_le_add_right hUle _
            _ = 2 * U ^ 2 := by omega
            _ ≤ U ^ 2 * U ^ 2 := Nat.mul_le_mul_right _ (hU2.trans hUle)
            _ = U ^ 4 := by rw [← pow_add]
        exfalso
        refine haB (Finset.mem_union_left _ ?_)
        rw [hB1, Finset.mem_biUnion]
        refine ⟨p, hp, Finset.mem_biUnion.2 ⟨I k, Finset.mem_range.2 ht,
          Finset.mem_biUnion.2 ⟨rho k, Finset.mem_range.2 hrho,
          Finset.mem_biUnion.2 ⟨s, Finset.mem_range.2 (by omega), ?_⟩⟩⟩⟩
        rw [if_pos ⟨hMx, hMxU, hpsrhoU⟩]
        exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨ha1, haU⟩, nn k, e2⟩
    · -- above the square above `L k`
      have h1 : m k ^ 2 + 2 * m k + 1 ≤ b ^ 2 := by
        have h2 : (m k + 1) ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hbm 2
        have h3 : (m k + 1) ^ 2 = m k ^ 2 + 2 * m k + 1 := by ring
        omega
      have h4 : m k < U ^ 2 := by omega
      have hk : k < lg := hlog _ ((m_pow k).trans h4.le)
      have hLkU : L k ≤ U ^ 4 := by
        have h5 : m k ^ 2 ≤ (U ^ 2) ^ 2 := Nat.pow_le_pow_left h4.le 2
        have e : (U ^ 2) ^ 2 = U ^ 4 := by rw [← pow_mul]
        omega
      have hne : L k ≠ p + s := by
        intro h5
        have : a ^ 2 < b ^ 2 := Nat.pow_lt_pow_left hab two_ne_zero
        omega
      exfalso
      refine haB (Finset.mem_union_right _ ?_)
      rw [hB2, Finset.mem_biUnion]
      refine ⟨p, hp, Finset.mem_biUnion.2 ⟨k, Finset.mem_range.2 hk, Finset.mem_biUnion.2
        ⟨s, Finset.mem_range.2 (by omega), ?_⟩⟩⟩
      rw [if_pos ⟨hne, hLkU, hpsU4⟩]
      exact Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨ha1, haU⟩, b, hmain⟩

end LevelExample
end Three
end PVG
